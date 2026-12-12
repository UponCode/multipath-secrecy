"""The Lean reference receiver of IC-PILOT-3 against the Python receiver, on the same bytes.

Every case is a list of envelopes, each with the number of the input it arrived on. The same
envelopes go to three receivers:

* the Lean function `Retry.Receiver.pilot3Receiver`, run by `lake env lean --run
  pilot/Receiver.lean` on the whole envelopes; what it computes is proved in
  `proofs/Receiver.lean`;
* the Python receiver: `open_envelope`, `RoundSets.offer` and `Endpoint.receive_round`, the code
  the bench process runs (`link.receive_records`), on a real store;
* where its interface allows it, the independent JavaScript implementation: it has no envelope
  layer and no limits, so it gets each full set that the Python assembly produced.

The decisions, the confirmation frames, the masks Bob holds afterwards, the counter and the
names left with a partial set must agree, and must equal the expectation written in the case.
Agreement is a test on these inputs, not a proof about the Python or JavaScript programs. Keys
are synthetic, taken from the public stream of the reference vectors; no key value is printed.

Run from the repository root: python -B pilot/test_receiver.py. It needs `lake` on the path.
"""

from collections import Counter
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))

from link import KIND_CONFIRM, KIND_HEADER, KIND_SHARE, RoundSets, envelope, open_envelope
from oem_pilot import PILOT_3, Endpoint, SessionLimit, provision


def public_bytes(offset, count):
    return bytes((37 + 73 * i + 19 * (i // 7) + i // 251) % 256
                 for i in range(offset, offset + count))


SEED = public_bytes(0, 2160)            # the provisioning input of the reference vectors
ROUND_KEY = SEED[1032:2096]
MASKS = [(8 + k, SEED[2096 + 8 * k:2104 + 8 * k]) for k in range(8)]
LABEL = bytes(range(0xA1, 0xA9))
VECTOR = json.loads((HERE / "vectors-3.json").read_text(encoding="utf-8"))["rounds"][0]
FRAMES = [bytes.fromhex(frame) for frame in VECTOR["shares"]]   # the round named 8
ACK = VECTOR["ack"]


def renamed(frame, name):
    return name.to_bytes(4, "big") + frame[4:]


def flipped(frame, position):
    return frame[:position] + bytes([frame[position] ^ 1]) + frame[position + 1:]


def share(route, frame, label=LABEL, kind=KIND_SHARE, wire_route=None):
    """An envelope on input `route`; `wire_route` is the route byte it names, if different."""
    return (route, envelope(kind, label, route if wire_route is None else wire_route, frame))


def honest(name=8):
    return [share(j, renamed(frame, name)) for j, frame in enumerate(FRAMES)]


# name: (inputs, limit, strict, expected (outcome, name, decision) per window, extra checks)
CASES = {
    "honest": (honest(), None, False, [("complete", 8, "accepted")]),
    "noise_and_order": ([
        share(2, FRAMES[2]),
        share(0, renamed(FRAMES[0], 9)),                    # another name: stays partial
        share(2, flipped(FRAMES[2], 50)),                   # a repeat at an occupied place
        share(1, FRAMES[1], label=bytes(8)),                # another session label
        share(0, FRAMES[1], wire_route=1),                  # names route 1, came on input 0
        (1, envelope(KIND_SHARE, LABEL, 1, b"")[:9]),       # shorter than an envelope
        share(0, ACK.encode(), kind=KIND_CONFIRM),          # another kind
        share(0, FRAMES[0], kind=KIND_HEADER),              # a header in a veiled profile
        share(1, FRAMES[1][:-1]),                           # a frame one byte short
        share(1, renamed(FRAMES[1], 7)),                    # a reserved name
        share(0, FRAMES[0]),
        share(1, FRAMES[1]),
    ], None, False, [("complete", 8, "accepted")]),
    "incomplete": (honest()[:2], None, False, [("incomplete", None, None)]),
    "bad_tag_share": (honest()[:2] + [share(2, flipped(FRAMES[2], len(FRAMES[2]) - 1))],
                      None, False, [("complete", 8, "bad_tag")]),
    "bad_value_share": ([honest()[0], share(1, flipped(FRAMES[1], 100)), honest()[2]],
                        None, False, [("complete", 8, "bad_tag")]),
    "first_frame_wins_bad": ([honest()[0], share(1, flipped(FRAMES[1], 100)), honest()[1],
                              honest()[2]], None, False, [("complete", 8, "bad_tag")]),
    "first_frame_wins_good": ([honest()[0], honest()[1], share(1, flipped(FRAMES[1], 100)),
                               honest()[2]], None, False, [("complete", 8, "accepted")]),
    "no_mask": (honest(16), None, False, [("complete", 16, "no_mask")]),
    "no_children": (honest(2 ** 31) + honest(2 ** 32 - 1), None, False,
                    [("complete", 2 ** 31, "no_children"),
                     ("complete", 2 ** 32 - 1, "no_children")]),
    "last_parent": (honest(2 ** 31 - 1), None, False, [("complete", 2 ** 31 - 1, "no_mask")]),
    "reserved_name": (honest(7), None, False, [("incomplete", None, None)]),
    "limit_strict": (honest(), 0, True, [("complete", 8, "limit")]),
    "limit_loose": (honest(), 0, False, [("complete", 8, "limit")]),
    "strict_counts_without_mask": (honest(16), 5, True, [("complete", 16, "no_mask")]),
    "loose_counts_a_check": (honest(), 5, False, [("complete", 8, "accepted")]),
    "replay": (honest() + honest(), None, False,
               [("complete", 8, "accepted"), ("complete", 8, "no_mask")]),
    "empty": ([], None, False, [("incomplete", None, None)]),
}


def summary(result):
    """What is compared: decisions, confirmation frames, masks, counter, partial names."""
    return {
        "windows": [(w["outcome"], w.get("name"), w.get("decision"), w.get("ack", ""),
                     w["used"]) for w in result["windows"]],
        "masks": result["masks"], "checks": result["checks"], "pending": result["pending"],
    }


def differences(expected, got):
    return sorted(key for key in expected if expected[key] != got.get(key))


def run_lean(cases):
    lake = shutil.which("lake")
    if lake is None:
        raise RuntimeError("lake is not on the path: the Lean receiver cannot be run")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "cases.json"
        path.write_text(json.dumps({"cases": [{
            "name": name, "round_key": ROUND_KEY.hex(), "label": LABEL.hex(),
            "masks": [[n, value.hex()] for n, value in MASKS], "limit": limit,
            "strict": strict, "checks": 0,
            "inputs": [[route, data.hex()] for route, data in inputs]}
            for name, (inputs, limit, strict, _) in cases.items()]}), encoding="utf-8")
        done = subprocess.run([lake, "env", "lean", "--run", "pilot/Receiver.lean", str(path)],
                              cwd=str(ROOT), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              timeout=1800)
    if done.returncode != 0:
        raise RuntimeError("the Lean receiver failed: " + done.stderr.decode("utf-8", "replace"))
    return {case["name"]: case for case in json.loads(done.stdout)["cases"]}


def run_python(name, inputs, limit, strict, folder):
    """The Python receiver on the same envelopes, window after window, as the bench runs it."""
    path = Path(folder) / (name + ".sqlite")
    provision(path, "bob", SEED, "parity", PILOT_3, LABEL, max_checks=limit,
              max_answers=limit, strict=strict, status=False)
    endpoint = Endpoint(path)
    sets = RoundSets(PILOT_3, Counter())
    windows, start, full = [], 0, []
    try:
        for position, (route, data) in enumerate(inputs):
            opened = open_envelope(data, LABEL, route)
            if opened is None:
                continue
            kind, frame = opened
            if kind not in (KIND_SHARE, KIND_HEADER):
                continue
            frames = sets.offer(kind, route, frame)
            if frames is None:
                continue
            full.append(frames)
            number = int.from_bytes(frames.routes[0][:4], "big")
            held = endpoint.db.execute("SELECT 1 FROM masks WHERE name=?",
                                       (number,)).fetchone() is not None
            ack = None
            try:
                ack = endpoint.receive_round(frames)
                decision = "accepted" if ack is not None else ("bad_tag" if held else "no_mask")
            except SessionLimit:
                decision = "limit"
            except ValueError:
                decision = "no_children"
            windows.append({"outcome": "complete", "name": number, "decision": decision,
                            "ack": ack.hex() if ack is not None else "",
                            "used": position + 1 - start})
            start = position + 1
        if start < len(inputs) or not windows:
            windows.append({"outcome": "incomplete", "used": len(inputs) - start})
        masks = sorted(row[0] for row in endpoint.db.execute("SELECT name FROM masks"))
        checks = 0
        if endpoint.limited:
            checks = endpoint.db.execute("SELECT checks FROM limits WHERE id=1").fetchone()[0]
    finally:
        endpoint.close()
    return {"windows": windows, "masks": masks, "checks": checks,
            "pending": sorted(sets.pending)}, full


class ReceiverTests(unittest.TestCase):
    """One run of the Lean receiver for all cases; each test compares one aspect."""

    @classmethod
    def setUpClass(cls):
        cls.lean = run_lean(CASES)
        cls.folder = tempfile.mkdtemp()
        cls.python = {}
        cls.full = {}
        for name, (inputs, limit, strict, _) in CASES.items():
            cls.python[name], cls.full[name] = run_python(name, inputs, limit, strict,
                                                          cls.folder)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.folder, ignore_errors=True)

    def test_lean_and_python_agree_on_every_case(self):
        for name in CASES:
            with self.subTest(case=name):
                lean, python = summary(self.lean[name]), summary(self.python[name])
                self.assertEqual(differences(lean, python), [], name)

    def test_both_meet_the_written_expectation(self):
        for name, (_, _, _, expected) in CASES.items():
            with self.subTest(case=name):
                got = [(w["outcome"], w.get("name"), w.get("decision"))
                       for w in self.lean[name]["windows"]]
                self.assertEqual(got, expected)

    def test_an_honest_round_answers_with_the_reference_confirmation(self):
        self.assertEqual(self.lean["honest"]["windows"][0]["ack"], ACK)
        self.assertEqual(self.lean["honest"]["masks"], [9, 10, 11, 12, 13, 14, 15, 16, 17])

    def test_what_changes_and_what_does_not(self):
        # An incomplete set spends no mask and keeps its name pending; a bad tag spends it;
        # a refusal at the limit or for a name without children changes nothing.
        roots = [8, 9, 10, 11, 12, 13, 14, 15]
        self.assertEqual((self.lean["incomplete"]["masks"], self.lean["incomplete"]["pending"]),
                         (roots, [8]))
        self.assertEqual(self.lean["bad_tag_share"]["masks"], roots[1:])
        for name in ("limit_strict", "limit_loose", "no_children", "no_mask"):
            self.assertEqual(self.lean[name]["masks"], roots, name)
        self.assertEqual(self.lean["noise_and_order"]["pending"], [9])
        self.assertEqual(self.lean["strict_counts_without_mask"]["checks"], 1)
        self.assertEqual(self.lean["loose_counts_a_check"]["checks"], 1)
        self.assertEqual(self.lean["limit_strict"]["checks"], 0)

    def test_a_wrong_expectation_is_detected(self):
        # The comparison is not vacuous: a changed decision or a changed mask list in one of
        # two equal results is reported.
        lean = summary(self.lean["honest"])
        wrong = copy.deepcopy(lean)
        outcome, number, _, ack, used = wrong["windows"][0]
        wrong["windows"][0] = (outcome, number, "bad_tag", ack, used)
        self.assertEqual(differences(lean, wrong), ["windows"])
        wrong = copy.deepcopy(lean)
        wrong["masks"] = wrong["masks"][1:]
        self.assertEqual(differences(lean, wrong), ["masks"])

    def test_javascript_decides_the_same_full_sets(self):
        node = shutil.which("node")
        if node is None:
            self.skipTest("node is not on the path")
        program = HERE / "independent" / "ic3.js"
        for name, (inputs, limit, _, _) in CASES.items():
            if limit is not None:
                continue   # the JavaScript implementation has no session limits
            with self.subTest(case=name):
                peer = subprocess.Popen([node, str(program), "serve"], stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, universal_newlines=True)

                def call(**request):
                    peer.stdin.write(json.dumps(request) + "\n")
                    peer.stdin.flush()
                    return json.loads(peer.stdout.readline())

                try:
                    self.assertEqual(call(op="provision", role="bob", seed=SEED.hex(),
                                          mode="parity", profile=3, session=LABEL.hex()),
                                     {"ok": True})
                    decisions = []
                    for frames in self.full[name]:
                        number = int.from_bytes(frames.routes[0][:4], "big")
                        held = number in call(op="masks")["masks"]
                        answer = call(op="receive_round",
                                      frames=[frame.hex() for frame in frames.routes])
                        if "error" in answer:
                            decisions.append(("no_children", ""))
                        elif answer["ack"] is None:
                            decisions.append(("bad_tag" if held else "no_mask", ""))
                        else:
                            decisions.append(("accepted", answer["ack"]))
                    lean = [(w["decision"], w["ack"]) for w in self.lean[name]["windows"]
                            if w["outcome"] == "complete"]
                    self.assertEqual(decisions, lean)
                    self.assertEqual(sorted(call(op="masks")["masks"]), self.lean[name]["masks"])
                finally:
                    peer.stdin.close()
                    peer.wait(timeout=10)
                    peer.stdout.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
