"""The Lean reference receiver of IC-PILOT-3 against the Python receiver, on the same bytes.

Every case is a list of envelopes, each with the number of the input it arrived on.

* Lean and Python get the same envelopes in every case. Lean: the function
  `Retry.Receiver.pilot3Receiver`, run by `lake env lean --run pilot/Receiver.lean` on the whole
  envelopes; what it computes is proved in `proofs/Receiver.lean`. Python: `open_envelope`,
  `RoundSets.offer` and `Endpoint.receive_round`, the code the bench process runs
  (`link.receive_records`), on a real store. Compared: for each window the outcome, the name,
  the decision, the confirmation frame and the number of inputs consumed; at the end the counter
  and the NAMES of the masks Bob holds and of the names left with a partial set. Not compared
  directly: the values of the masks, the contents of partial sets and the issued material. The
  values of the child masks are exercised by the cases that accept round 17 of the reference
  vectors, which needs the mask that accepting round 8 produced.
* The JavaScript implementation has no envelope layer and no limits. In the cases without a
  limit it gets each full set that the Python assembly produced; compared are its decisions,
  its confirmation frames and the names of the masks it holds at the end.
* Each case also has a written expectation of the outcome, name and decision of each window;
  some cases add the counter and the partial names, or the confirmation frame.

Agreement is a test on these inputs, not a proof about the Python or JavaScript programs. The
harness tests at the end check that `pilot/Receiver.lean` refuses a configuration of the wrong
size and prints no part of an input value on an error. Keys are synthetic, taken from the public
stream of the reference vectors; no key value is printed.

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
ROUNDS = json.loads((HERE / "vectors-3.json").read_text(encoding="utf-8"))["rounds"]
VECTOR = ROUNDS[0]
FRAMES = [bytes.fromhex(frame) for frame in VECTOR["shares"]]   # the round named 8
ACK = VECTOR["ack"]
CHILD = [bytes.fromhex(frame) for frame in ROUNDS[1]["shares"]]  # the round named 17
CHILD_ACK = ROUNDS[1]["ack"]
NO_CHILDREN = "no encodable children for this attempt"   # Python's message for 2^31 and up


def renamed(frame, name):
    return name.to_bytes(4, "big") + frame[4:]


def flipped(frame, position):
    return frame[:position] + bytes([frame[position] ^ 1]) + frame[position + 1:]


def share(route, frame, label=LABEL, kind=KIND_SHARE, wire_route=None):
    """An envelope on input `route`; `wire_route` is the route byte it names, if different."""
    return (route, envelope(kind, label, route if wire_route is None else wire_route, frame))


def honest(name=8):
    return [share(j, renamed(frame, name)) for j, frame in enumerate(FRAMES)]


def child():
    return [share(j, frame) for j, frame in enumerate(CHILD)]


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
    # Round 17 is accepted only with the mask that accepting round 8 produced (its second child).
    "parent_then_child": (honest() + child(), None, False,
                          [("complete", 8, "accepted"), ("complete", 17, "accepted")]),
    "child_frames_before_parent": (child()[:2] + honest() + child()[2:], None, False,
                                   [("complete", 8, "accepted"), ("complete", 17, "accepted")]),
    "child_first": (child() + honest() + child(), None, False,
                    [("complete", 17, "no_mask"), ("complete", 8, "accepted"),
                     ("complete", 17, "accepted")]),
    "partial_child_left": (honest() + child()[:2], None, False,
                           [("complete", 8, "accepted"), ("incomplete", None, None)]),
    "frame_one_byte_long": ([share(0, FRAMES[0] + b"x")] + honest()[1:], None, False,
                            [("incomplete", None, None)]),
    "limit_after_first_strict": (honest() + child(), 1, True,
                                 [("complete", 8, "accepted"), ("complete", 17, "limit")]),
    "limit_after_first_loose": (honest() + child(), 1, False,
                                [("complete", 8, "accepted"), ("complete", 17, "limit")]),
    "strict_counts_a_missing_mask": (child() + honest(), 1, True,
                                     [("complete", 17, "no_mask"), ("complete", 8, "limit")]),
    "loose_skips_a_missing_mask": (child() + honest(), 1, False,
                                   [("complete", 17, "no_mask"), ("complete", 8, "accepted")]),
    "strict_no_children_is_not_counted": (honest(2 ** 31) + honest(), 1, True,
                                          [("complete", 2 ** 31, "no_children"),
                                           ("complete", 8, "accepted")]),
}
for order in ((0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)):
    CASES["order_%d%d%d" % order] = ([honest()[j] for j in order], None, False,
                                     [("complete", 8, "accepted")])

# The counter and the partial names written down in advance for some cases.
STATE = {
    "incomplete": (0, [8]),
    "noise_and_order": (1, [9]),
    "partial_child_left": (1, [17]),
    "frame_one_byte_long": (0, [8]),
    "limit_after_first_strict": (1, []),
    "limit_after_first_loose": (1, []),
    "strict_counts_a_missing_mask": (1, []),
    "loose_skips_a_missing_mask": (1, []),
    "strict_no_children_is_not_counted": (1, []),
    "child_frames_before_parent": (2, []),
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
        raise RuntimeError("the Lean receiver failed: " + done.stderr.decode("utf-8", "replace")
                           + done.stdout.decode("utf-8", "replace"))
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
            except ValueError as error:
                # Only the refusal of a name without encodable children is a decision; any
                # other error of the Python receiver is a failure of the test.
                if number < 2 ** 31 or str(error) != NO_CHILDREN:
                    raise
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
        # Round 17 needs the value of the mask that accepting round 8 stored under 17.
        for name in ("parent_then_child", "child_frames_before_parent"):
            acks = [w["ack"] for w in self.lean[name]["windows"]]
            self.assertEqual(acks, [ACK, CHILD_ACK], name)
            self.assertEqual(self.lean[name]["masks"],
                             [9, 10, 11, 12, 13, 14, 15, 16, 34, 35], name)

    def test_written_counter_and_partial_names(self):
        for name, (checks, pending) in STATE.items():
            with self.subTest(case=name):
                self.assertEqual((self.lean[name]["checks"], self.lean[name]["pending"]),
                                 (checks, pending))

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
                            # The JavaScript program reports a format error; the only one
                            # expected on these sets is a name from 2^31.
                            self.assertEqual(answer, {"error": "format"})
                            self.assertGreaterEqual(number, 2 ** 31)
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


MARKER = "0123456789abcd"     # a recognisable fragment written into broken input values


class HarnessTests(unittest.TestCase):
    """`pilot/Receiver.lean` refuses a configuration of the wrong size before any decision and
    names no part of an input value in its messages. The envelopes are not checked by it."""

    def run_harness(self, key=ROUND_KEY.hex(), mask=MASKS[0][1].hex(), label=LABEL.hex(),
                    inputs=None):
        lake = shutil.which("lake")
        if lake is None:
            raise RuntimeError("lake is not on the path")
        item = {"name": "synthetic", "round_key": key, "label": label, "masks": [[8, mask]],
                "checks": 0, "limit": None, "strict": False,
                "inputs": [[route, data.hex()] for route, data in
                           (honest() if inputs is None else inputs)]}
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "case.json"
            path.write_text(json.dumps({"cases": [item]}), encoding="utf-8")
            return subprocess.run([lake, "env", "lean", "--run", "pilot/Receiver.lean",
                                   str(path)], cwd=str(ROOT), stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=600)

    def test_wrong_configuration_is_refused_without_printing_values(self):
        key, mask = ROUND_KEY.hex(), MASKS[0][1].hex()
        broken = {
            "malformed key": dict(key=MARKER + "zz" + key[16:]),
            "malformed mask": dict(mask=MARKER + "zz"),
            "characters after a mask": dict(mask=MARKER + "ef" + "zz"),
            "key one byte long": dict(key=key + "00"),
            "mask one byte long": dict(mask="ff" + mask),
            "key one byte short": dict(key=key[:-2]),
            "mask one byte short": dict(mask=mask[2:]),
            "label one byte short": dict(label=LABEL.hex()[:-2]),
        }
        for what, change in broken.items():
            with self.subTest(case=what):
                done = self.run_harness(**change)
                self.assertEqual(done.returncode, 2, what)
                self.assertEqual(done.stdout, b"", what)
                self.assertNotIn(MARKER.encode(), done.stderr, what)
                self.assertNotIn(key[:16].encode(), done.stderr, what)

    def test_envelopes_of_any_bytes_reach_the_receiver(self):
        done = self.run_harness(inputs=[(0, b""), (1, b"\x01"), (5, bytes(2000))] + honest())
        self.assertEqual(done.returncode, 0)
        windows = json.loads(done.stdout)["cases"][0]["windows"]
        self.assertEqual([(w["decision"], w["used"]) for w in windows], [("accepted", 6)])


if __name__ == "__main__":
    unittest.main(verbosity=2)
