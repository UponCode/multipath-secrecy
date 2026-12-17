"""The Lean reference receivers of IC-PILOT-3 and IC-PILOT-6 against the Python receiver, on the same bytes.

WideReceiverTests compares the seven profile 6 cases with Python only.
The detailed scenario descriptions below refer to profile 3.
Every case is a list of envelopes, each with the number of the input it arrived on.

* Lean and Python get the same envelopes in every case. Lean: the function
  `Retry.Receiver.pilot3Receiver`, run by `lake env lean --run pilot/Receiver.lean` on the whole
  envelopes; what it computes is proved in `proofs/Receiver.lean`. Python: `open_envelope`,
  `RoundSets.offer` and `Endpoint.receive_round`, the code the bench process runs
  (`link.receive_records`), on a real store. Compared: for each window the outcome, the name,
  the decision, the confirmation frame and the number of inputs consumed; at the end the counter
  and the NAMES of the masks Bob holds and of the names left with a partial set. Not compared
  directly: the values of the masks, the contents of partial sets and the issued material. The
  values of both child masks are exercised: after round 8, rounds 16 and 17 are accepted only
  with the masks that accepting round 8 stored under their names. Round 17 is from the
  reference vectors; round 16 is made by the Python sender on synthetic values
  (`sender_rounds`).
* Two cases keep a frame of round 8 from an earlier window: the kept frame holds its place, so
  the honest frames that follow are accepted if it is the honest one and refused if it differs.
* The JavaScript implementation has no envelope layer and no limits. In the cases without a
  limit it gets each full set that the Python assembly produced; compared are its decisions,
  its confirmation frames and the names of the masks it holds at the end.
* Each case also has a written expectation of the outcome, name and decision of each window;
  some cases add the counter and the partial names, or the confirmation frame.
* Two root rounds in one input of two segments (`PairTests`, the experiment of
  `proofs/RootPair.lean`): both receivers get the first segment, the Lean receiver's answer at
  name 8 chooses the continuation, and both get the whole concatenated input in one run. Both
  runs are compared as above and against a written expectation. Round 9 is made by the Python
  sender after the confirmation of round 8 (`second_root`). One case checks that a wrong tag
  under 9 spends mask 9: the correct round 9, accepted on a fresh receiver, then finds no mask.
* The same experiments with check limits 1, 2 and none (`LimitTests`, `proofs/PairLimit.lean`):
  at each limit the answer at 8 of the Lean receiver with that limit chooses the continuation,
  so the whole inputs can differ between limits. Compared as above, with the accepted names
  written for each mode and limit; the accepted rounds at a smaller limit, in the order of
  acceptance, are a prefix of those at the next larger one (a check stronger than `adaptive`,
  which compares each name separately), and where the continuation changed, the receiver at the
  smaller limit accepts nothing after the first segment.
* The experiment with the report of root decisions as feedback (`FeedbackTests`,
  `proofs/RootFeedback.lean`), at the limits 0, 1, 3 and none in both modes: the Lean receiver's
  report on the first segment, the name, decision and confirmation frame of every complete root
  set, chooses the continuation, by the reason of a refusal too. Compared as above and on the
  reports, with written reports for the main branches. Two cases differ only by an accepted or a
  refused child set before a set of 32: in loose counting with limit 3 the later refusal under
  10 is `limit` in one and `bad_tag` in the other. The inputs are synthetic; the bench does not
  compare the accepted material and does not test whether such codes reach the network.
* Strict counting at the limits 0, 1, 2, 3, 8 and none (`StrictTests`,
  `proofs/StrictReport.lean`): for both receivers, the names and codes of the root decisions and
  the final counter are computed from the input, the limit and eight bits of root acceptances
  alone, with the bench's own parser (`strict_codes`). This tests the projection on these
  inputs, not that the bits are public.
* Three root rounds in three segments (`ThreeTests`, `proofs/Boundaries.lean`,
  `proofs/TripleBound.lean`), at the limits 0, 1, 2, 3 and none in both modes: the Lean
  receiver's report on the first segment chooses the second, its report on the first two the
  third. Round 10 is made by the Python sender after the confirmations of 8 and 9
  (`third_root`). Compared on every prefix as above and on the root reports, with written
  reports and accepted names, an early round 10 (a fixture for the time boundary), a rejected
  set under 10, round 10 split over the three segments and a child round; the accepted rounds
  in order grow with the limit, and where a limit changed a later segment, the smaller limit
  accepts nothing after it.
* Eight root rounds in eight segments with seven points of adaptation (`EightTests`,
  `proofs/Octet.lean`), at the limits 0, 3, 6 and none in both modes: after each segment the
  Python receiver's report on the input so far joins a history, and the next segment is chosen
  from the whole history. Rounds 8 to 15 are made by the Python sender, each after the
  confirmation the Python receiver formed for the one before (`root_rounds`). Six plans: a
  replay of 8 once a report lacks an acceptance, round 8 completed at the last segment between
  the frames of 15, the order 15 down to 8, an early round 15 (a fixture for the time boundary),
  an extra boundary with no new round and round 15 never sent, and a child round. The Python
  receiver runs on every prefix; the Lean receiver, in one run, on every prefix of the replay
  plan and on the whole input of the others. The accepted rounds in order grow with the limit,
  and the continuation changes at each of the seven boundaries.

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
from oem_pilot import PILOT_3, PILOT_6, Endpoint, SessionLimit, provision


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


def sender_rounds():
    """Rounds 8, 16 and 17 made by the Python sender on synthetic values.

    The sender is provisioned like the reference vectors. It repeats round 8 with value bytes
    from the public stream at offset 10000 and, after the confirmation of round 8, sends round
    16 (the first child) with value bytes at offset 30000 and round 17 (the second child) at
    offset 20000. Rounds 8 and 17 come out as the frames of the reference vectors (a test checks
    this). Round 16 has no reference vector; its confirmation is its name followed by bytes 1032
    to 1040 of its value, the confirmation string."""
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "sender.sqlite")
        provision(path, "alice", SEED, "parity", PILOT_3, LABEL, status=False)
        alice = Endpoint(path)
        try:
            parent = alice.start(8, lambda n: public_bytes(10000, n))
            parent_ok = alice.confirm(bytes.fromhex(ACK))
            left = alice.start(16, lambda n: public_bytes(30000, n))
            left_ack = (16).to_bytes(4, "big") + public_bytes(30000 + 1032, 8)
            left_ok = alice.confirm(left_ack)
            right = alice.start(17, lambda n: public_bytes(20000, n))
        finally:
            alice.close()
    return {"parent": [bytes(f) for f in parent.routes], "parent_ok": parent_ok,
            "left": [bytes(f) for f in left.routes], "left_ack": left_ack.hex(),
            "left_ok": left_ok, "right": [bytes(f) for f in right.routes]}


SENDER = sender_rounds()
SIBLING = SENDER["left"]                # the round named 16
SIBLING_ACK = SENDER["left_ack"]


def sibling():
    return [share(j, frame) for j, frame in enumerate(SIBLING)]


def second_root():
    """Round 9 made by the Python sender after the confirmation of round 8.

    The sender is provisioned like the reference vectors, sends round 8 with value bytes from the
    public stream at offset 10000 (the reference frames), takes the reference confirmation and
    then sends round 9, the next root, with value bytes at offset 40000."""
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "sender.sqlite")
        provision(path, "alice", SEED, "parity", PILOT_3, LABEL, status=False)
        alice = Endpoint(path)
        try:
            alice.start(8, lambda n: public_bytes(10000, n))
            if not alice.confirm(bytes.fromhex(ACK)):
                raise AssertionError("the reference confirmation of round 8 was refused")
            second = alice.start(9, lambda n: public_bytes(40000, n))
        finally:
            alice.close()
    return [bytes(f) for f in second.routes]


SECOND = second_root()                  # the round named 9


def second():
    return [share(j, frame) for j, frame in enumerate(SECOND)]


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
    # A set under another root name with a wrong tag spends that mask (9) and one check; the
    # honest round 8 after it is accepted, or refused at a strict limit of one check.
    "other_window_then_target": (honest(9) + honest(), None, False,
                                 [("complete", 9, "bad_tag"), ("complete", 8, "accepted")]),
    "other_window_then_target_strict": (honest(9) + honest(), 1, True,
                                        [("complete", 9, "bad_tag"), ("complete", 8, "limit")]),
    # A set under a name no place has (32) spends no mask; with strict counting it still counts
    # a check. The masks after round 8 are those of round 8 alone.
    "unnamed_window_then_target": (honest(32) + honest(), None, True,
                                   [("complete", 32, "no_mask"), ("complete", 8, "accepted")]),
    # A second set of name 9 is assembled again from the inputs after the first window and finds
    # no mask; a partial set of 9 stays in the buffer while the window of 32 decides.
    "repeated_window_then_target": (honest(9) + honest(9) + honest(), None, True,
                                    [("complete", 9, "bad_tag"), ("complete", 9, "no_mask"),
                                     ("complete", 8, "accepted")]),
    "partial_across_window": (honest(9)[:1] + honest(32) + honest(9)[1:] + honest(), None, True,
                              [("complete", 32, "no_mask"), ("complete", 9, "bad_tag"),
                               ("complete", 8, "accepted")]),
}
for order in ((0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)):
    CASES["order_%d%d%d" % order] = ([honest()[j] for j in order], None, False,
                                     [("complete", 8, "accepted")])
# Both children of round 8; each is accepted only with the mask that accepting round 8 stored.
FAMILY = [("complete", 8, "accepted"), ("complete", 16, "accepted"),
          ("complete", 17, "accepted")]
CASES["both_children_16_first"] = (honest() + sibling() + child(), None, False, FAMILY)
CASES["both_children_17_first"] = (honest() + child() + sibling(), None, False,
                                   [FAMILY[0], FAMILY[2], FAMILY[1]])
CASES["children_partial_before_parent"] = (sibling()[:2] + child()[:2] + honest() +
                                           sibling()[2:] + child()[2:], None, False, FAMILY)
# The first window ends with round 18 (no mask) and keeps one frame of round 8 on route 1; in
# the next window that frame holds its place (`Frames.firstOn`).
CASES["kept_frame_differs"] = ([share(1, flipped(FRAMES[1], 100))] + honest(18) + honest(),
                               None, False, [("complete", 18, "no_mask"),
                                             ("complete", 8, "bad_tag")])
CASES["kept_frame_is_honest"] = ([honest()[1]] + honest(18) + honest(), None, False,
                                 [("complete", 18, "no_mask"), ("complete", 8, "accepted")])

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
    "other_window_then_target_strict": (1, []),
    "unnamed_window_then_target": (2, []),
    "repeated_window_then_target": (3, []),
    "partial_across_window": (3, []),
    "child_frames_before_parent": (2, []),
    "children_partial_before_parent": (3, []),
    "kept_frame_differs": (1, []),
    "kept_frame_is_honest": (1, []),
}


ACCEPTED = [("complete", 8, "accepted")]
BOTH = [("complete", 8, "accepted"), ("complete", 9, "accepted")]
# Two segments of one input, as in `RootPair.lean`. The second segment is chosen from the
# receiver's answer at name 8 on the first: the continuation after an answer or after silence.
# name: (first segment, after an answer, after silence, expected windows on the first segment,
# expected windows on the whole input)
PAIRS = {
    "two_roots": (honest(), second(), [], ACCEPTED, BOTH),
    "late_eight": (honest()[:1], [], honest()[1:] + second(),
                   [("incomplete", None, None)], BOTH),
    "nine_across_the_boundary": (second()[:1] + honest(), second()[1:], [], ACCEPTED, BOTH),
    # A complete round 9 before round 8 is a fixture for the time boundary of the event, not a
    # claim that the adversary can obtain the second sending before it is made.
    "early_nine": (second() + honest(), second(), [],
                   [("complete", 9, "accepted"), ("complete", 8, "accepted")],
                   [("complete", 9, "accepted"), ("complete", 8, "accepted"),
                    ("complete", 9, "no_mask")]),
    "early_rejection_spends_nine": (honest(9) + honest(), second(), [],
                                    [("complete", 9, "bad_tag"), ("complete", 8, "accepted")],
                                    [("complete", 9, "bad_tag"), ("complete", 8, "accepted"),
                                     ("complete", 9, "no_mask")]),
    "child_between": (honest(), sibling() + second(), [], ACCEPTED,
                      [("complete", 8, "accepted"), ("complete", 16, "accepted"),
                       ("complete", 9, "accepted")]),
    "silence_then_nine": (honest()[:2], [], second(), [("incomplete", None, None)],
                          [("complete", 9, "accepted")]),
}

LIMITS = (1, 2, None)
# The same two-segment experiments with check limits, as in `PairLimit.lean`: at each limit the
# answer at 8 of the receiver with that limit chooses the continuation. name: (first segment,
# after an answer, after silence, the names accepted on the whole input by (strict, limit)).
LIMIT_CASES = {
    # A set of 32, which no place has: strict counting charges it, loose counting does not.
    "missing_mask": (honest(32) + honest(), second(), honest() + sibling(), {
        (True, 1): [], (False, 1): [8], (True, 2): [8], (False, 2): [8, 9],
        (True, None): [8, 9], (False, None): [8, 9]}),
    # A wrong set of 9 and its repeat: the repeat finds no mask; only strict counting charges it.
    "repeated_nine": (honest(9) * 2 + honest(), second(), honest() + sibling(), {
        (True, 1): [], (False, 1): [], (True, 2): [], (False, 2): [8],
        (True, None): [8], (False, None): [8]}),
    # A complete 9 before 8, a fixture for the time boundary of the event.
    "early_nine": (second() + honest(), second(), honest(), {
        (True, 1): [9], (False, 1): [9], (True, 2): [9, 8], (False, 2): [9, 8],
        (True, None): [9, 8], (False, None): [9, 8]}),
    # Round 9 across the boundary.
    "nine_across_the_boundary": (second()[:1] + honest(), second()[1:], honest(), {
        (True, 1): [8], (False, 1): [8], (True, 2): [8, 9], (False, 2): [8, 9],
        (True, None): [8, 9], (False, None): [8, 9]}),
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


def run_lean(cases, profile=PILOT_3):
    seed = public_bytes(0, profile.seed)
    end = profile.data_key + profile.round_key
    key = seed[profile.data_key:end]
    masks = [(8 + k, seed[end+k*profile.tag:end+(k+1)*profile.tag]) for k in range(8)]
    lake = shutil.which("lake")
    if lake is None:
        raise RuntimeError("lake is not on the path: the Lean receiver cannot be run")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "cases.json"
        path.write_text(json.dumps({"cases": [{
            "name": name, "profile": int(profile.name[-1]), "round_key": key.hex(), "label": LABEL.hex(),
            "masks": [[n, value.hex()] for n, value in masks], "limit": limit,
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


def run_python(name, inputs, limit, strict, folder, profile=PILOT_3):
    """The Python receiver on the same envelopes, window after window, as the bench runs it."""
    path = Path(folder) / (name + ".sqlite")
    provision(path, "bob", public_bytes(0, profile.seed), "parity", profile, LABEL,
              max_checks=limit,
              max_answers=limit, strict=strict, status=False)
    endpoint = Endpoint(path)
    sets = RoundSets(profile, Counter())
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


class WideReceiverTests(unittest.TestCase):
    def test_profile_six(self):
        rows = json.loads((HERE / "vectors-6.json").read_text(encoding="utf8"))["rounds"]
        a, b = [[share(i, bytes.fromhex(f)) for i, f in enumerate(row["shares"])]
                for row in rows]
        unissued = (1000).to_bytes(4, "big") + bytes(len(bytes.fromhex(rows[0]["shares"][0])) - 4)
        junk = [share(i, unissued) for i in range(2)]
        cases = {
            "reversed": (a[::-1] + b, None, False, ["accepted", "accepted"]),
            "partial": (b[:1] + a + b[1:], 2, True, ["accepted", "accepted"]),
            "replayed": (a + a + b, 2, True, ["accepted", "no_mask", "limit"]),
            "loose": (a + a + b, 2, False, ["accepted", "no_mask", "accepted"]),
            "other_width": (honest() + a, 1, True, ["accepted"]),
            "pending": (a[:1], None, False, [None]),
            "zero": (a, 0, True, ["limit"]),
            # A refusal without a receiver mask is counted and the receiver goes on.
            "resumed": (a + a + b, None, True, ["accepted", "no_mask", "accepted"]),
            "foreign": (junk + a + b, None, True, ["no_mask", "accepted", "accepted"]),
            "foreign_cap": (junk + a + b, 2, True, ["no_mask", "accepted", "limit"]),
        }
        results = run_lean(cases, PILOT_6)
        with tempfile.TemporaryDirectory() as folder:
            for name, (inputs, limit, strict, expected) in cases.items():
                with self.subTest(name=name):
                    py, _ = run_python(name, inputs, limit, strict, folder, PILOT_6)
                    self.assertEqual(summary(results[name]), summary(py))
                    self.assertEqual([w.get("decision") for w in py["windows"]], expected)
                    for w in py["windows"]:
                        if w.get("decision") == "accepted":
                            self.assertEqual(w["ack"], rows[int(w["name"] == 17)]["ack"])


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

    def test_both_children_and_a_kept_frame(self):
        self.assertEqual(SENDER["parent"], FRAMES)       # the sender reproduces the vectors
        self.assertEqual(SENDER["right"], CHILD)
        self.assertTrue(SENDER["parent_ok"] and SENDER["left_ok"])
        acks = {8: ACK, 16: SIBLING_ACK, 17: CHILD_ACK}
        for name in ("both_children_16_first", "both_children_17_first",
                     "children_partial_before_parent"):
            windows = self.lean[name]["windows"]
            self.assertEqual([w["ack"] for w in windows], [acks[w["name"]] for w in windows])
            self.assertEqual(self.lean[name]["masks"], list(range(9, 16)) + list(range(32, 36)))
        self.assertEqual([w["used"] for w in
                          self.lean["children_partial_before_parent"]["windows"]], [7, 1, 1])
        for name in ("kept_frame_differs", "kept_frame_is_honest"):
            self.assertEqual([w["used"] for w in self.lean[name]["windows"]], [4, 3], name)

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
        # The window of name 9 spends mask 9 whatever happens to round 8 after it.
        self.assertEqual(self.lean["other_window_then_target"]["masks"],
                         roots[2:] + [16, 17])
        self.assertEqual(self.lean["other_window_then_target_strict"]["masks"],
                         roots[:1] + roots[2:])
        # A window of a name no place has keeps every mask.
        self.assertEqual(self.lean["unnamed_window_then_target"]["masks"],
                         roots[1:] + [16, 17])
        # Mask 9 is spent once whether its set comes twice or around another window.
        for name in ("repeated_window_then_target", "partial_across_window"):
            self.assertEqual(self.lean[name]["masks"], roots[2:] + [16, 17], name)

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


class PairTests(unittest.TestCase):
    """Two root rounds, 8 then 9, in one input of two segments, without a limit, in both counting
    modes. The receivers first get the first segment; the answer at 8 that the Lean receiver
    gives there chooses the continuation; then both receivers get the whole concatenated input
    in one run. Round 9 alone is a separate case: it is accepted on a fresh receiver."""

    @classmethod
    def setUpClass(cls):
        first = {"second_alone": (second(), None, False, None)}
        for strict in (False, True):
            for name, (prefix, _, _, _, _) in PAIRS.items():
                first["%s_%d" % (name, strict)] = (prefix, None, strict, None)
        cls.first = run_lean(first)
        cls.whole = {}
        for case, (prefix, _, strict, _) in first.items():
            if case == "second_alone":
                continue
            _, yes, no, _, _ = PAIRS[case[:-2]]
            acks = [w["ack"] for w in cls.first[case]["windows"]
                    if w.get("name") == 8 and w.get("decision") == "accepted"]
            cls.whole[case] = (prefix + (yes if acks else no), None, strict, None)
        cls.last = run_lean(cls.whole)
        cls.folder = tempfile.mkdtemp()
        cls.python = {}
        for group, cases in (("first", first), ("whole", cls.whole)):
            for case, (inputs, limit, strict, _) in cases.items():
                cls.python[group, case], _ = run_python(group + "_" + case, inputs, limit,
                                                        strict, cls.folder)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.folder, ignore_errors=True)

    def test_both_segments_agree_and_meet_the_written_expectation(self):
        for case in self.whole:
            with self.subTest(case=case):
                _, _, _, before, after = PAIRS[case[:-2]]
                for group, lean, expected in (("first", self.first, before),
                                              ("whole", self.last, after)):
                    result = lean[case]
                    self.assertEqual(differences(summary(result),
                                                 summary(self.python[group, case])), [])
                    self.assertEqual([(w["outcome"], w.get("name"), w.get("decision"))
                                      for w in result["windows"]], expected)
                    acks = [w["ack"] for w in result["windows"] if w.get("name") == 8
                            and w.get("decision") == "accepted"]
                    self.assertIn(acks, ([], [ACK]))
                    roots = [w["name"] for w in result["windows"]
                             if w.get("decision") == "accepted" and 8 <= w["name"] < 16]
                    self.assertEqual(len(roots), len(set(roots)))

    def test_an_early_rejection_spends_mask_nine(self):
        # Round 9 is accepted on its own; after a wrong tag under 9 the same round finds no mask.
        alone = self.first["second_alone"]
        self.assertEqual(summary(alone), summary(self.python["first", "second_alone"]))
        self.assertEqual([(w["outcome"], w.get("name"), w.get("decision"))
                          for w in alone["windows"]], [("complete", 9, "accepted")])
        for strict in (0, 1):
            case = "early_rejection_spends_nine_%d" % strict
            self.assertNotIn(9, self.last[case]["masks"])
            self.assertEqual(self.last[case]["windows"][-1]["decision"], "no_mask")


def accepted_rounds(result):
    return [(w["name"], w["ack"]) for w in result["windows"] if w.get("decision") == "accepted"]


class LimitTests(unittest.TestCase):
    """The two-segment experiments at the limits 1, 2 and none, in both counting modes. At each
    limit the Lean receiver's answer at 8 on the first segment chooses the continuation, so the
    whole inputs can differ between limits; Lean and Python get the same inputs at each limit."""

    @classmethod
    def setUpClass(cls):
        first = {}
        for name, (prefix, _, _, _) in LIMIT_CASES.items():
            for strict in (False, True):
                for index, limit in enumerate(LIMITS):
                    first["%s_%d_%d" % (name, strict, index)] = (prefix, limit, strict, None)
        cls.first = run_lean(first)
        cls.whole = {}
        for case, (prefix, limit, strict, _) in first.items():
            _, yes, no, _ = LIMIT_CASES[case[:-4]]
            acks = [a for n, a in accepted_rounds(cls.first[case]) if n == 8]
            cls.whole[case] = (prefix + (yes if acks else no), limit, strict, None)
        cls.last = run_lean(cls.whole)
        cls.folder = tempfile.mkdtemp()
        cls.python = {}
        for group, cases in (("first", first), ("whole", cls.whole)):
            for case, (inputs, limit, strict, _) in cases.items():
                cls.python[group, case], _ = run_python(group + "_" + case, inputs, limit,
                                                        strict, cls.folder)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.folder, ignore_errors=True)

    def test_both_receivers_agree_and_meet_the_written_expectation(self):
        for case in self.whole:
            with self.subTest(case=case):
                for group, lean in (("first", self.first), ("whole", self.last)):
                    self.assertEqual(differences(summary(lean[case]),
                                                 summary(self.python[group, case])), [])
                    acks = [a for n, a in accepted_rounds(lean[case]) if n == 8]
                    self.assertIn(acks, ([], [ACK]))
                name, strict, index = case[:-4], case[-3] == "1", int(case[-1])
                expected = LIMIT_CASES[name][3][strict, LIMITS[index]]
                self.assertEqual([n for n, _ in accepted_rounds(self.last[case])], expected)

    def test_acceptances_grow_with_the_limit_even_when_the_continuation_changes(self):
        changed = []
        for name in LIMIT_CASES:
            for strict in (0, 1):
                for index in range(len(LIMITS) - 1):
                    small = "%s_%d_%d" % (name, strict, index)
                    large = "%s_%d_%d" % (name, strict, index + 1)
                    for runs in (self.first, self.last):
                        x, y = accepted_rounds(runs[small]), accepted_rounds(runs[large])
                        self.assertEqual(x, y[:len(x)], small)
                    if self.whole[small][0] != self.whole[large][0]:
                        changed.append(small)
                        # The tighter receiver accepts nothing after the first segment.
                        self.assertEqual(accepted_rounds(self.first[small]),
                                         accepted_rounds(self.last[small]), small)
        self.assertIn("missing_mask_1_0", changed)      # strict, limit 1 against limit 2
        self.assertIn("early_nine_1_0", changed)


FEEDBACK_LIMITS = (0, 1, 3, None)
# First segments of the experiment of `RootFeedback.lean`. At each limit the continuation is
# chosen from the Lean receiver's report of root decisions on the first segment.
FEEDBACK_PREFIXES = {
    "silent": honest()[:1],
    # A complete round 9 before 8, a fixture for the time boundary of the event.
    "early": second() + honest(),
    "spent": honest(9) * 2 + honest(),
    "other": honest(15) + honest(10) + honest(15) + honest(),
    "split": second()[:1] + honest(),
    # 16 is accepted, so 32 has a mask and its wrong set costs a check in loose counting too.
    "with_child": honest() + sibling() + honest(32) + honest(10),
    # 16 is refused, so 32 has no mask and costs a check in strict counting only.
    "without_child": honest() + honest(16) + honest(32) + honest(10),
    "repeat": honest() * 2,
}


def root_report(result):
    """The report of `RootFeedback.lean` as the bench sees it: the name, the decision and the
    confirmation frame of each complete set under 8 to 15, in order. The material is not
    compared."""
    return [(w["name"], w["decision"], w.get("ack") or "") for w in result["windows"]
            if w["outcome"] == "complete" and 8 <= w["name"] < 16]


def feedback_branch(report):
    """The continuation chosen from a report, and the name of the branch."""
    if not report:
        return honest()[1:] + second(), "empty"
    if any(d == "limit" for _, d, _ in report):
        return honest(), "limit"
    if any(n == 9 and d == "accepted" for n, d, _ in report):
        return honest(11), "early"
    if any(d == "no_mask" for _, d, _ in report):
        return second() + honest(12), "spent"
    if any(d == "bad_tag" for _, d, _ in report):
        return honest(13) + second(), "wrong"
    return second(), "answer"


class FeedbackTests(unittest.TestCase):
    """The experiment with the report of root decisions as feedback, at the limits 0, 1, 3 and
    none, in both counting modes. At each limit the Lean receiver's report on the first segment
    chooses the continuation, by the reasons of refusals too; Lean and Python get the same
    inputs at each limit."""

    @classmethod
    def setUpClass(cls):
        first = {}
        for name, prefix in FEEDBACK_PREFIXES.items():
            for strict in (False, True):
                for index, limit in enumerate(FEEDBACK_LIMITS):
                    first["%s_%d_%d" % (name, strict, index)] = (prefix, limit, strict, None)
        cls.first = run_lean(first)
        cls.whole, cls.branch = {}, {}
        for case, (prefix, limit, strict, _) in first.items():
            suffix, cls.branch[case] = feedback_branch(root_report(cls.first[case]))
            cls.whole[case] = (prefix + suffix, limit, strict, None)
        cls.last = run_lean(cls.whole)
        cls.folder = tempfile.mkdtemp()
        cls.python = {}
        for group, cases in (("first", first), ("whole", cls.whole)):
            for case, (inputs, limit, strict, _) in cases.items():
                cls.python[group, case], _ = run_python(group + "_" + case, inputs, limit,
                                                        strict, cls.folder)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.folder, ignore_errors=True)

    def report_of(self, name, strict, limit):
        case = "%s_%d_%d" % (name, strict, FEEDBACK_LIMITS.index(limit))
        return [(n, d) for n, d, _ in root_report(self.first[case])]

    def test_both_receivers_agree_on_the_windows_and_the_reports(self):
        for case in self.whole:
            with self.subTest(case=case):
                for group, lean in (("first", self.first), ("whole", self.last)):
                    python = self.python[group, case]
                    self.assertEqual(differences(summary(lean[case]), summary(python)), [])
                    self.assertEqual(root_report(lean[case]), root_report(python))
                if self.branch[case] == "answer":
                    self.assertEqual(root_report(self.first[case]), [(8, "accepted", ACK)])
        self.assertEqual(set(self.branch.values()),
                         {"empty", "limit", "early", "spent", "wrong", "answer"})

    def test_written_reports(self):
        r = self.report_of
        for name in FEEDBACK_PREFIXES:
            # Without a limit the counting mode does not change a decision.
            self.assertEqual(r(name, False, None), r(name, True, None), name)
            for strict in (False, True):
                # A limit reached at the start: every root set is refused for the limit, and
                # nothing is accepted on the whole input.
                self.assertLessEqual({d for _, d in r(name, strict, 0)}, {"limit"}, name)
                self.assertEqual(accepted_rounds(self.last["%s_%d_0" % (name, strict)]), [])
        self.assertEqual(r("silent", False, None), [])
        self.assertEqual(r("split", False, None), [(8, "accepted")])
        self.assertEqual(r("early", False, None), [(9, "accepted"), (8, "accepted")])
        self.assertEqual(r("spent", False, None),
                         [(9, "bad_tag"), (9, "no_mask"), (8, "accepted")])
        self.assertEqual(r("other", False, None),
                         [(15, "bad_tag"), (10, "bad_tag"), (15, "no_mask"), (8, "accepted")])
        self.assertEqual(r("repeat", False, None), [(8, "accepted"), (8, "no_mask")])
        self.assertEqual(r("repeat", True, 1), [(8, "accepted"), (8, "limit")])

    def test_a_child_decision_changes_a_refusal_code_in_loose_counting(self):
        r = self.report_of
        for strict in (False, True):
            self.assertEqual(r("with_child", strict, None), [(8, "accepted"), (10, "bad_tag")])
            self.assertEqual(r("without_child", strict, None), r("with_child", strict, None))
        self.assertEqual(r("with_child", False, 3)[-1], (10, "limit"))
        self.assertEqual(r("without_child", False, 3)[-1], (10, "bad_tag"))
        self.assertEqual(r("with_child", True, 3), r("without_child", True, 3))

    def test_acceptances_grow_with_the_limit_even_when_the_continuation_changes(self):
        changed = 0
        for name in FEEDBACK_PREFIXES:
            for strict in (0, 1):
                for index in range(len(FEEDBACK_LIMITS) - 1):
                    small = "%s_%d_%d" % (name, strict, index)
                    large = "%s_%d_%d" % (name, strict, index + 1)
                    for runs in (self.first, self.last):
                        x, y = accepted_rounds(runs[small]), accepted_rounds(runs[large])
                        self.assertEqual(x, y[:len(x)], small)
                    if self.whole[small][0] != self.whole[large][0]:
                        changed += 1
                        # The tighter receiver accepts nothing after the first segment.
                        self.assertEqual(accepted_rounds(self.first[small]),
                                         accepted_rounds(self.last[small]), small)
        self.assertEqual(changed, 14)


STRICT_LIMITS = (0, 1, 2, 3, 8, None)
# Inputs of `StrictReport.lean`, all in strict counting.
STRICT_INPUTS = {
    "incomplete": honest()[:1],
    "early_nine": second() + honest(),
    "repeat": honest() * 2,
    "spent_nine": honest(9) * 2 + honest(),
    "nine_around_eight": second()[:1] + honest() + second()[1:],
    "with_child": honest() + sibling() + honest(32) + honest(10),
    "without_child": honest() + honest(16) + honest(32) + honest(10),
    "beyond_names": honest(2 ** 31) + honest() + second(),
    "below_roots": honest(7) + honest() + second(),
    "repeated_fifteen": honest(15) * 2 + second() + honest(),
    "malformed_first": [(0, b"")] + honest() + second()[:1],
    "all_roots": sum((honest(name) for name in range(15, 7, -1)), []),
}


def strict_codes(inputs, limit, bits):
    """The root codes and the counter of strict counting computed from the input, the limit and
    eight bits, one per root 8 to 15, "something was accepted there" (`StrictReport.publicCodes`).
    The sets come from the bench's own envelope parser and assembly; no decision of a receiver
    is used."""
    sets = RoundSets(PILOT_3, Counter())
    seen, checks, codes = set(), 0, []
    for route, data in inputs:
        opened = open_envelope(data, LABEL, route)
        if opened is None or opened[0] not in (KIND_SHARE, KIND_HEADER):
            continue
        full = sets.offer(opened[0], route, opened[1])
        if full is None:
            continue
        name = int.from_bytes(full.routes[0][:4], "big")
        if name >= 2 ** 31:
            continue
        stopped = limit is not None and checks >= limit
        if not stopped:
            checks += 1
        if 8 <= name < 16:
            codes.append((name, "limit" if stopped else "no_mask" if name in seen
                          else "accepted" if bits[name - 8] else "bad_tag"))
            seen.add(name)
    return codes, checks


class StrictTests(unittest.TestCase):
    """Strict counting at the limits 0, 1, 2, 3, 8 and none (`proofs/StrictReport.lean`): for
    both receivers, the names and codes of the root decisions and the final counter follow from
    the input, the limit and eight bits of root acceptances (`strict_codes`). Compared as above;
    the material is not compared."""

    @classmethod
    def setUpClass(cls):
        cls.cases = {"%s_%d" % (name, index): (inputs, limit, True, None)
                     for name, inputs in STRICT_INPUTS.items()
                     for index, limit in enumerate(STRICT_LIMITS)}
        cls.lean = run_lean(cls.cases)
        cls.folder = tempfile.mkdtemp()
        cls.python = {case: run_python(case, inputs, limit, strict, cls.folder)[0]
                      for case, (inputs, limit, strict, _) in cls.cases.items()}

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.folder, ignore_errors=True)

    def codes_of(self, name, limit):
        case = "%s_%d" % (name, STRICT_LIMITS.index(limit))
        return [(n, d) for n, d, _ in root_report(self.lean[case])]

    def test_codes_and_counter_follow_from_the_input_and_eight_bits(self):
        found = set()
        for case, (inputs, limit, _, _) in self.cases.items():
            with self.subTest(case=case):
                self.assertEqual(differences(summary(self.lean[case]),
                                             summary(self.python[case])), [])
                for result in (self.lean[case], self.python[case]):
                    actual = [(n, d) for n, d, _ in root_report(result)]
                    bits = [any(n == root and d == "accepted" for n, d in actual)
                            for root in range(8, 16)]
                    self.assertEqual(strict_codes(inputs, limit, bits),
                                     (actual, result["checks"]))
                    found.update(d for _, d in actual)
        self.assertEqual(found, {"accepted", "no_mask", "bad_tag", "limit"})

    def test_written_codes(self):
        r = self.codes_of
        self.assertEqual(r("repeat", 1), [(8, "accepted"), (8, "limit")])
        self.assertEqual(r("spent_nine", 2), [(9, "bad_tag"), (9, "no_mask"), (8, "limit")])
        self.assertEqual(r("beyond_names", 1), [(8, "accepted"), (9, "limit")])
        self.assertEqual(r("all_roots", 0), [(name, "limit") for name in range(15, 7, -1)])
        # The child decision that changes a loose code (`FeedbackTests`) changes no strict one.
        self.assertEqual(r("with_child", 3), r("without_child", 3))


THREE_LIMITS = (0, 1, 2, 3, None)
# First segments of the experiment of `Boundaries.lean` and `TripleBound.lean`. A complete
# round 10 staged early is a fixture for the time boundary of the event, not a claim that the
# third sending is available before it is made.
THREE_STARTS = ("plain", "switch", "split", "early", "spent", "child")


def third_root():
    """Round 10 made by the Python sender after the confirmations of rounds 8 and 9.

    The confirmations are those the Python receiver forms for rounds 8 and 9 in one run. The
    sender, provisioned like the reference vectors, sends round 8 at offset 10000 and round 9 at
    offset 40000 (both checked against `honest` and `second`), takes both confirmations and
    sends round 10 with value bytes at offset 70000."""
    with tempfile.TemporaryDirectory() as folder:
        result, _ = run_python("reference", honest() + second(), None, True, folder)
        acks = accepted_rounds(result)
        if [name for name, _ in acks] != [8, 9]:
            raise AssertionError("rounds 8 and 9 were not both accepted")
        path = os.path.join(folder, "alice.sqlite")
        provision(path, "alice", SEED, "parity", PILOT_3, LABEL, status=False)
        alice = Endpoint(path)
        try:
            for (name, ack), offset, frames in zip(acks, (10000, 40000), (honest(), second())):
                sent = alice.start(name, lambda count: public_bytes(offset, count))
                if [share(j, bytes(f)) for j, f in enumerate(sent.routes)] != frames:
                    raise AssertionError("the sender did not repeat round %d" % name)
                if not alice.confirm(bytes.fromhex(ack)):
                    raise AssertionError("the confirmation of round %d was refused" % name)
            packet = alice.start(10, lambda count: public_bytes(70000, count))
        finally:
            alice.close()
    return [share(j, bytes(f)) for j, f in enumerate(packet.routes)]


class ThreeTests(unittest.TestCase):
    """Three root rounds, 8, 9 and 10, in one input of three segments, at the limits 0, 1, 2, 3
    and none in both counting modes. At each limit the Lean receiver's report on the first
    segment chooses the second segment, and its report on the first two segments the third; both
    receivers get each prefix and the whole input. Compared: the windows, counter and mask names
    as above, and the root reports; the material is not compared."""

    @classmethod
    def setUpClass(cls):
        cls.third = third_root()
        firsts = {"plain": honest(), "switch": honest(32) + honest(),
                  "split": cls.third[:1] + honest(), "early": honest(), "spent": honest(),
                  "child": honest()}
        cases = {}
        for name in THREE_STARTS:
            for strict in (True, False):
                for index, limit in enumerate(THREE_LIMITS):
                    cases["%s_%d_%d" % (name, strict, index)] = (firsts[name], limit, strict, None)
        cls.inputs, cls.lean, cls.python, cls.suffix = [], [], [], []
        cls.folder = tempfile.mkdtemp()
        for stage in range(3):
            cls.inputs.append(dict(cases))
            cls.lean.append(run_lean(cases))
            cls.python.append({case: run_python("%d_%s" % (stage, case), inputs, limit, strict,
                                                cls.folder)[0]
                               for case, (inputs, limit, strict, _) in cases.items()})
            if stage == 2:
                break
            suffix = {}
            for case, (inputs, limit, strict, _) in cases.items():
                suffix[case] = cls.next_segment(case[:-4], stage, cls.lean[0][case],
                                                cls.lean[stage][case])
                cases[case] = (inputs + suffix[case], limit, strict, None)
            cls.suffix.append(suffix)

    @classmethod
    def next_segment(cls, name, stage, first, current):
        """The segment after `stage`, chosen from the first report and the current one."""
        accepted = [n for n, d, _ in root_report(current) if d == "accepted"]
        if stage == 0:
            if name == "switch" and accepted != [8]:
                return honest(11)
            return {"early": cls.third + second(), "spent": honest(10) + second(),
                    "child": sibling() + second(), "split": cls.third[1:2] + second()
                    }.get(name, second())
        if name == "switch" and (not root_report(first) or accepted != [8, 9]):
            return honest(12)
        return cls.third[2:] if name == "split" else cls.third

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.folder, ignore_errors=True)

    def report_of(self, stage, name, strict, limit):
        case = "%s_%d_%d" % (name, strict, THREE_LIMITS.index(limit))
        return [(n, d) for n, d, _ in root_report(self.lean[stage][case])]

    def test_three_segments_agree_and_meet_the_written_expectation(self):
        for stage in range(3):
            for case, (inputs, _, _, _) in self.inputs[stage].items():
                with self.subTest(stage=stage, case=case):
                    lean, python = self.lean[stage][case], self.python[stage][case]
                    self.assertEqual(differences(summary(lean), summary(python)), [])
                    self.assertEqual(root_report(lean), root_report(python))
                    self.assertEqual(sum(w["used"] for w in python["windows"]), len(inputs))
        expected = {"plain": [8, 9, 10], "switch": [8, 9, 10], "split": [8, 9, 10],
                    "early": [8, 10, 9], "spent": [8, 9], "child": [8, 16, 9, 10]}
        for strict in (0, 1):
            for name, names in expected.items():
                case = "%s_%d_%d" % (name, strict, THREE_LIMITS.index(None))
                self.assertEqual([n for n, _ in accepted_rounds(self.lean[2][case])], names)
            case = "plain_%d_%d" % (strict, THREE_LIMITS.index(2))
            self.assertEqual([n for n, _ in accepted_rounds(self.lean[2][case])], [8, 9])
            r = lambda stage, name: self.report_of(stage, name, strict, None)
            self.assertEqual(r(0, "plain"), [(8, "accepted")])
            self.assertEqual(r(1, "plain"), [(8, "accepted"), (9, "accepted")])
            self.assertEqual(r(1, "early"), [(8, "accepted"), (10, "accepted"), (9, "accepted")])
            self.assertEqual(r(1, "spent"), [(8, "accepted"), (10, "bad_tag"), (9, "accepted")])
            self.assertEqual(r(2, "spent")[-1], (10, "no_mask"))
            # Round 10 split over the three segments completes in the third.
            self.assertEqual(r(1, "split"), [(8, "accepted"), (9, "accepted")])
            self.assertEqual(r(2, "split"), [(8, "accepted"), (9, "accepted"), (10, "accepted")])

    def test_acceptances_grow_with_the_limit_at_both_boundaries(self):
        changes = [0, 0]
        for name in THREE_STARTS:
            for strict in (0, 1):
                for index in range(len(THREE_LIMITS) - 1):
                    small = "%s_%d_%d" % (name, strict, index)
                    large = "%s_%d_%d" % (name, strict, index + 1)
                    for runs in self.lean:
                        x, y = accepted_rounds(runs[small]), accepted_rounds(runs[large])
                        self.assertEqual(x, y[:len(x)], small)
                    for stage, suffix in enumerate(self.suffix):
                        if suffix[small] != suffix[large]:
                            changes[stage] += 1
                            # The tighter receiver accepts nothing after that segment.
                            self.assertEqual(accepted_rounds(self.lean[stage][small]),
                                             accepted_rounds(self.lean[2][small]), small)
        self.assertEqual(changes, [2, 2])


def root_rounds():
    """Rounds 8 to 15 made by the Python sender, each after the confirmation of the one before.

    The sender, provisioned like the reference vectors, sends round n with value bytes at offset
    10000 + 30000 (n - 8), so rounds 8, 9 and 10 are those of `honest`, `second` and
    `third_root`. After each round the Python receiver gets all rounds so far in one run; the
    confirmation it forms for the newest round is given to the sender before the next one.
    Returns the frames and the confirmation frames by name."""
    frames, acks, sent = {}, {}, []
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "alice.sqlite")
        provision(path, "alice", SEED, "parity", PILOT_3, LABEL, status=False)
        alice = Endpoint(path)
        try:
            for name in range(8, 16):
                offset = 10000 + 30000 * (name - 8)
                packet = alice.start(name, lambda count, at=offset: public_bytes(at, count))
                frames[name] = [share(j, bytes(f)) for j, f in enumerate(packet.routes)]
                sent += frames[name]
                result, _ = run_python("rounds_%d" % name, sent, None, True, folder)
                got = accepted_rounds(result)
                if [n for n, _ in got] != list(range(8, name + 1)):
                    raise AssertionError("round %d was not accepted" % name)
                acks[name] = got[-1][1]
                if not alice.confirm(bytes.fromhex(acks[name])):
                    raise AssertionError("the confirmation of round %d was refused" % name)
        finally:
            alice.close()
    if frames[8] != honest() or frames[9] != second():
        raise AssertionError("the sender did not repeat rounds 8 and 9")
    return frames, acks


EIGHT_LIMITS = (0, 3, 6, None)
# The plans of `EightTests`. The order of `pause` is 8, 9, 10, an extra boundary, 11 to 14.
EIGHT_PLANS = ("switch", "delay", "reverse", "early", "pause", "child")


class EightTests(unittest.TestCase):
    """Eight root rounds, 8 to 15, in eight segments, at the limits 0, 3, 6 and none in both
    counting modes. After each segment the Python receiver's root report on the input so far
    joins a history, and the next segment is chosen from the whole history. The Lean receiver
    runs once, on every prefix of `switch` and on the whole input of every plan; there the two
    are compared on the windows, counter and mask names as above, and on the root reports. The
    material is not compared. A complete round 15 staged at the seventh segment is a fixture for
    the time boundary of the event, not a claim that the eighth sending is available before it
    is made."""

    @classmethod
    def setUpClass(cls):
        cls.frames, cls.acks = root_rounds()
        cls.folder = tempfile.mkdtemp()
        cases = {"%s_%d_%d" % (plan, strict, index): ([], limit, bool(strict), None)
                 for plan in EIGHT_PLANS for strict in (1, 0)
                 for index, limit in enumerate(EIGHT_LIMITS)}
        history = {case: [] for case in cases}
        cls.inputs, cls.python, cls.suffix = [], [], []
        for stage in range(8):
            suffix = {case: cls.segment(case[:-4], stage, history[case]) for case in cases}
            for case, (inputs, limit, strict, _) in cases.items():
                cases[case] = (inputs + suffix[case], limit, strict, None)
            cls.suffix.append(suffix)
            cls.inputs.append(dict(cases))
            cls.python.append({case: run_python("%d_%s" % (stage, case), inputs, limit, strict,
                                                cls.folder)[0]
                               for case, (inputs, limit, strict, _) in cases.items()})
            for case in cases:
                history[case].append(root_report(cls.python[stage][case]))
        cls.lean = run_lean({"%d_%s" % (stage, case): cls.inputs[stage][case]
                             for stage in range(8) for case in cases
                             if stage == 7 or case.startswith("switch")})

    @classmethod
    def segment(cls, plan, stage, history):
        """The segment `stage` of a plan, chosen from the reports after the earlier ones."""
        f = cls.frames
        if plan == "reverse":
            return f[15 - stage]
        if plan == "pause":
            if stage == 2:
                return f[10][:2]
            if stage == 3:
                # The extra boundary: no new round; the rest of 10 only if 8 and 9 were accepted.
                newest = [(n, d) for n, d, _ in history[-1]]
                return f[10][2:] if newest == [(8, "accepted"), (9, "accepted")] else []
            return f[(8, 9, None, None, 11, 12, 13, 14)[stage]]
        if plan == "switch" and stage:
            good = all((8 + l, "accepted") in [(n, d) for n, d, _ in report]
                       for l, report in enumerate(history))
            return f[8 + stage] if good else f[8] + f[8 + stage]
        if plan == "delay" and stage in (0, 7):
            return f[8][:1] if stage == 0 else f[15][:1] + f[8][1:] + f[15][1:]
        if plan == "early" and stage == 6:
            return f[15] + f[14]
        if plan == "child" and stage == 1:
            return sibling() + f[9]
        return f[8 + stage]

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.folder, ignore_errors=True)

    def names(self, stage, case):
        return [n for n, _ in accepted_rounds(self.python[stage][case])]

    def test_eight_segments_agree_and_meet_the_written_expectation(self):
        self.assertEqual(len(self.lean), 8 * 8 + 5 * 8)
        for key, lean in self.lean.items():
            stage, case = int(key[0]), key[2:]
            python = self.python[stage][case]
            with self.subTest(stage=stage, case=case):
                self.assertEqual(differences(summary(lean), summary(python)), [])
                self.assertEqual(root_report(lean), root_report(python))
                self.assertEqual(sum(w["used"] for w in python["windows"]),
                                 len(self.inputs[stage][case][0]))
        runs = [r for stage in self.python for r in stage.values()] + list(self.lean.values())
        for result in runs:
            for name, ack in accepted_rounds(result):
                if 8 <= name < 16:
                    self.assertEqual(ack, self.acks[name])
        up = list(range(8, 16))
        expected = {"switch": up, "delay": up[1:7] + [8, 15], "reverse": up[::-1],
                    "early": up[:6] + [15, 14], "pause": up[:7], "child": [8, 16] + up[1:]}
        for strict in (0, 1):
            for plan, names in expected.items():
                self.assertEqual(self.names(7, "%s_%d_3" % (plan, strict)), names, plan)
            r = lambda stage, plan: [(n, d) for n, d, _ in
                                     root_report(self.python[stage]["%s_%d_3" % (plan, strict)])]
            for stage in range(8):
                self.assertEqual(r(stage, "switch"), [(n, "accepted") for n in up[:stage + 1]])
            self.assertEqual(r(0, "delay"), [])
            self.assertEqual(r(2, "pause"), [(8, "accepted"), (9, "accepted")])
            self.assertEqual(r(3, "pause")[-1], (10, "accepted"))
            self.assertEqual(r(7, "early")[-1], (15, "no_mask"))
            self.assertEqual(self.names(7, "switch_%d_1" % strict), up[:3])
            self.assertEqual(self.names(7, "pause_%d_0" % strict), [])
            # Round 15 is not in the order of `pause`: its set never appears.
            final = root_report(self.lean["7_pause_%d_3" % strict])
            self.assertNotIn(15, [n for n, _, _ in final])

    def test_acceptances_grow_with_the_limit_at_all_seven_boundaries(self):
        changes = {plan: [0] * 7 for plan in EIGHT_PLANS}
        for plan in EIGHT_PLANS:
            for strict in (0, 1):
                for index in range(len(EIGHT_LIMITS) - 1):
                    small = "%s_%d_%d" % (plan, strict, index)
                    large = "%s_%d_%d" % (plan, strict, index + 1)
                    pairs = [(runs[small], runs[large]) for runs in self.python]
                    pairs.append((self.lean["7_" + small], self.lean["7_" + large]))
                    for a, b in pairs:
                        x, y = accepted_rounds(a), accepted_rounds(b)
                        self.assertEqual(x, y[:len(x)], small)
                    for stage in range(1, 8):
                        if self.suffix[stage][small] != self.suffix[stage][large]:
                            changes[plan][stage - 1] += 1
                            # The tighter receiver accepts nothing from that segment on.
                            self.assertEqual(self.names(stage - 1, small), self.names(7, small))
        self.assertEqual(changes["switch"], [2] * 7)
        self.assertEqual(changes["pause"], [0, 0, 2, 0, 0, 0, 0])
        for plan in ("delay", "reverse", "early", "child"):
            self.assertEqual(changes[plan], [0] * 7, plan)


MARKER ="0123456789abcd"     # a recognisable fragment written into broken input values


class HarnessTests(unittest.TestCase):
    """`pilot/Receiver.lean` refuses a configuration of the wrong size before any decision and
    names no part of an input value in its messages. The envelopes are not checked by it."""

    def run_harness(self, key=ROUND_KEY.hex(), mask=MASKS[0][1].hex(), label=LABEL.hex(),
                    inputs=None, third=None, path=None):
        lake = shutil.which("lake")
        if lake is None:
            raise RuntimeError("lake is not on the path")
        item = {"name": "synthetic", "round_key": key, "label": label, "masks": [[8, mask]],
                "checks": 0, "limit": None, "strict": False,
                "inputs": [[route, data.hex()] for route, data in
                           (honest() if inputs is None else inputs)]}
        if third is not None:
            item[third] = [pair + [0] for pair in item[third]]
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "case.json"
            file.write_text(json.dumps({"cases": [item]}), encoding="utf-8")
            return subprocess.run([lake, "env", "lean", "--run", "pilot/Receiver.lean",
                                   str(file if path is None else path)], cwd=str(ROOT),
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600)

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

    def test_malformed_pairs_and_a_missing_file_are_refused(self):
        for what in (dict(third="masks"), dict(third="inputs"),
                     dict(path=str(ROOT / "pilot" / "no-such-file.json"))):
            with self.subTest(case=what):
                done = self.run_harness(**what)
                self.assertEqual((done.returncode, done.stdout), (2, b""))

    def test_envelopes_of_any_bytes_reach_the_receiver(self):
        done = self.run_harness(inputs=[(0, b""), (1, b"\x01"), (5, bytes(2000))] + honest())
        self.assertEqual(done.returncode, 0)
        windows = json.loads(done.stdout)["cases"][0]["windows"]
        self.assertEqual([(w["decision"], w["used"]) for w in windows], [("accepted", 6)])


if __name__ == "__main__":
    unittest.main(verbosity=2)
