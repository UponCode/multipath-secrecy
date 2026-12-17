"""Reference endpoint against the independent implementation. Python 3.8+, Node.js.

    python -B pilot/test_interop.py

The JS peer in `independent/ic3.js` implements the wire protocol. Here the Python
endpoint and that program exchange rounds and data frames, hand keys for another cipher to
each other and roll a session over, in both role assignments and in the profiles
`IC-PILOT-3`, `-4`, `-5` and `-6`. Without Node.js every test is skipped.

Another implementation is checked the same way: set `IC_PEER` to a JSON array with the command
that starts its line protocol (SPEC.md, section 11), for example

    IC_PEER='["./gateway-sim", "serve"]' python -B pilot/test_interop.py

and, to compare its reference vectors too, `IC_PEER_VECTORS` to the command that prints them.
With `--report FILE` the run also writes what was checked, case by case, as JSON; with
`--strict` a skipped case, for example for want of Node.js, is a failure.
"""

import hashlib
import json
import os
import secrets
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from oem_pilot import (PILOT_3, PILOT_4, PILOT_5, PILOT_6, Endpoint, RoundFrames, SessionClosed,
                       provision, wire_id)

HERE = Path(__file__).resolve().parent
PROGRAM = HERE / "independent" / "ic3.js"
NODE = shutil.which("node")


def command(variable, default):
    """Command of the implementation under test: from the environment, else the default."""
    text = os.environ.get(variable)
    if text is None:
        return default
    value = json.loads(text)
    if not (isinstance(value, list) and value and all(isinstance(item, str) for item in value)):
        raise ValueError(variable + " must be a JSON array of strings")
    return value


EXTERNAL = "IC_PEER" in os.environ
SERVE = command("IC_PEER", [NODE, str(PROGRAM), "serve"] if NODE else None)
VECTORS = command("IC_PEER_VECTORS",
                  None if EXTERNAL or not NODE else [NODE, str(PROGRAM), "vectors"])


def public_bytes(offset, count):
    return bytes((37 + 73 * i + 19 * (i // 7) + i // 251) % 256
                 for i in range(offset, offset + count))


class Peer:
    """One endpoint of the independent program, driven over its line protocol."""

    def __init__(self, role, seed, mode="parity", profile=None, session=None):
        self.process = subprocess.Popen(SERVE, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        universal_newlines=True)
        request = {"op": "provision", "role": role, "seed": seed.hex(), "mode": mode}
        if profile is not None:
            request["profile"] = profile
        if session is not None:
            request["session"] = session.hex()
        assert self.call(**request) == {"ok": True}

    def call(self, **request):
        self.process.stdin.write(json.dumps(request) + "\n")
        self.process.stdin.flush()
        return json.loads(self.process.stdout.readline())

    def close(self):
        """Close both pipes and wait for this peer's own process. A peer that does not exit
        within the timeout is killed and the timeout is raised; a nonzero exit code fails."""
        try:
            self.process.stdin.close()
            code = self.process.wait(timeout=10)
        except BaseException:
            self.process.kill()
            self.process.wait()
            raise
        finally:
            self.process.stdout.close()
        if code != 0:
            raise AssertionError("the program under test exited with code %d" % code)


PILOTS = {3: PILOT_3, 4: PILOT_4, 5: PILOT_5, 6: PILOT_6}
LABEL = bytes(range(0xA1, 0xA9))        # The label of the first session of a pair.
ERROR = "error"                         # A request refused as malformed or out of place.


def unhex(value):
    return None if value is None else bytes.fromhex(value)


class Reference:
    """The reference endpoint behind the calls the harness makes, in mode `alice-to-bob`.
    Like one process of the line protocol it answers for one session at a time."""

    def __init__(self, case, role, seed, code, session):
        self.case, self.profile = case, PILOTS[code]
        self.folder = Path(tempfile.mkdtemp(dir=str(case.folder)))
        self.count = 0
        provision(self.folder / "session-0.sqlite", role, seed, "alice-to-bob", self.profile,
                  session)
        self.endpoint = self._open(self.folder / "session-0.sqlite")
        self.waiting = self.place = None    # Alice's new session before the receipt.

    def _open(self, path):
        endpoint = Endpoint(path)
        self.case.addCleanup(endpoint.close)
        return endpoint

    def _next(self):
        self.count += 1
        return self.folder / ("session-%d.sqlite" % self.count)

    def start(self, name, entropy):
        try:
            frames = self.endpoint.start(name, lambda size: entropy)
        except SessionClosed:
            return ERROR
        return None if frames is None else list(frames.routes)

    def receive_round(self, frames):
        try:
            return self.endpoint.receive_round(RoundFrames(b"", tuple(frames)))
        except SessionClosed:
            return ERROR

    def confirm(self, frame):
        return self.endpoint.confirm(frame)

    def send_data(self, name, message):
        try:
            return self.endpoint.send_data(name, message)
        except (ValueError, SessionClosed):
            return ERROR

    def receive_data(self, frame):
        try:
            return self.endpoint.receive_data(frame)
        except (ValueError, SessionClosed):
            return ERROR

    def keys(self):
        return [name for name, in self.endpoint.db.execute(
            "SELECT name FROM chunks ORDER BY name")]

    def session(self):
        return self.endpoint.session, "closed" if self.endpoint.closed else "open"

    def issue_keys(self, count):
        try:
            pairs, grants = self.endpoint.issue_keys(count)
        except (ValueError, SessionClosed):
            return ERROR
        return {"keys": [(identifier, bytes(key)) for identifier, key in pairs],
                "grants": [bytes(grant) for grant in grants]}

    def fetch_keys(self, identifiers, grants):
        try:
            return self.endpoint.keys_by_id(identifiers, grants)
        except (ValueError, SessionClosed):
            return ERROR

    def hand_over(self):
        if self.place is None:
            self.place = self._next()
        try:
            out = self.endpoint.hand_over(self.place)
        except (ValueError, SessionClosed):
            return ERROR
        if out is None:
            self.place = None
            return {"ticket": None}
        if out["state"] != "handed_out":
            return ERROR                    # The new session was given up.
        if self.waiting is None:
            self.waiting = self._open(self.place)
        return {"ticket": out["document"], "new_session": out["new_session"]}

    def hand_over_again(self):
        try:
            out = self.endpoint.hand_over(again=True)
        except (ValueError, SessionClosed):
            return ERROR
        if out is not None and out["state"] != "handed_out":
            return ERROR
        return {"ticket": None if out is None else out["document"]}

    def take_over(self, ticket):
        place = self._next()
        try:
            out = self.endpoint.take_over(ticket, place)
        except (ValueError, SessionClosed):
            return ERROR
        if out["state"] != "taken":
            return {"receipt": None, "final": out["final"]}
        self.endpoint = self._open(place)
        return {"receipt": out["document"], "new_session": out["new_session"]}

    def open(self, receipt, old_session):
        if self.waiting is None:
            return ERROR
        try:
            out = self.waiting.open_with_receipt(receipt, old_session)
        except (ValueError, SessionClosed):
            return ERROR
        if out["state"] == "opened":
            self.endpoint, self.waiting, self.place = self.waiting, None, None
            return {"opened": True}
        if "attempts_left" not in out:
            return ERROR                    # Given up after the last check.
        return {"opened": False, "checks_left": out["attempts_left"]}


class Program:
    """The program under test behind the same calls, over its line protocol."""

    def __init__(self, case, role, seed, code, session):
        self.peer = Peer(role, seed, "alice-to-bob", code, session)
        case.addCleanup(self.peer.close)

    def ask(self, **request):
        answer = self.peer.call(**request)
        return ERROR if "error" in answer else answer

    def start(self, name, entropy):
        answer = self.ask(op="start", name=name, entropy=entropy.hex())
        if answer == ERROR or answer["frames"] is None:
            return answer if answer == ERROR else None
        return [bytes.fromhex(frame) for frame in answer["frames"]]

    def receive_round(self, frames):
        answer = self.ask(op="receive_round", frames=[frame.hex() for frame in frames])
        return answer if answer == ERROR else unhex(answer["ack"])

    def confirm(self, frame):
        return self.ask(op="confirm", frame=frame.hex())["issued"]

    def send_data(self, name, message):
        answer = self.ask(op="send_data", name=name, message=message.hex())
        return answer if answer == ERROR else unhex(answer["frame"])

    def receive_data(self, frame):
        answer = self.ask(op="receive_data", frame=frame.hex())
        return answer if answer == ERROR else unhex(answer["message"])

    def keys(self):
        return self.ask(op="keys")["keys"]

    def session(self):
        answer = self.ask(op="session")
        return bytes.fromhex(answer["session"]), answer["state"]

    def issue_keys(self, count):
        answer = self.ask(op="issue_keys", count=count)
        if answer == ERROR:
            return answer
        return {"keys": [(key["key_ID"], bytes.fromhex(key["key"])) for key in answer["keys"]],
                "grants": [bytes.fromhex(grant) for grant in answer["grants"]]}

    def fetch_keys(self, identifiers, grants):
        answer = self.ask(op="fetch_keys", ids=list(identifiers),
                          grants=[grant.hex() for grant in grants])
        return answer if answer == ERROR else [unhex(key) for key in answer["keys"]]

    def hand_over(self):
        answer = self.ask(op="hand_over")
        if answer == ERROR or answer["ticket"] is None:
            return answer
        return {"ticket": bytes.fromhex(answer["ticket"]),
                "new_session": bytes.fromhex(answer["new_session"])}

    def hand_over_again(self):
        answer = self.ask(op="hand_over_again")
        return answer if answer == ERROR else {"ticket": unhex(answer["ticket"])}

    def take_over(self, ticket):
        answer = self.ask(op="take_over", ticket=ticket.hex())
        if answer == ERROR or answer["receipt"] is None:
            return answer
        return {"receipt": bytes.fromhex(answer["receipt"]),
                "new_session": bytes.fromhex(answer["new_session"])}

    def open(self, receipt, old_session):
        return self.ask(op="open", receipt=receipt.hex(), old_session=old_session.hex())


@unittest.skipUnless(EXTERNAL or (NODE and PROGRAM.exists()),
                     "Node.js or the independent program is missing")
class InteropTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        self.seed = public_bytes(0, PILOT_3.seed)

    def reference(self, role):
        path = self.folder / (role + ".sqlite")
        provision(path, role, self.seed, profile=PILOT_3)
        endpoint = Endpoint(path)
        self.addCleanup(endpoint.close)
        return endpoint

    def peer(self, role):
        peer = Peer(role, self.seed)
        self.addCleanup(peer.close)
        return peer

    def test_vectors_of_the_independent_program_match_lean(self):
        if VECTORS is None:
            self.skipTest("IC_PEER_VECTORS is not set")
        done = subprocess.run(VECTORS, stdout=subprocess.PIPE, timeout=120, check=True)
        stored = json.loads((HERE / "vectors-3.json").read_text(encoding="utf-8"))
        self.assertEqual(json.loads(done.stdout.decode("utf-8")), stored)

    def test_vectors_of_the_other_profiles_match_lean(self):
        if VECTORS is None:
            self.skipTest("IC_PEER_VECTORS is not set")
        for code in (4, 5, 6):
            with self.subTest(profile=code):
                done = subprocess.run(VECTORS + [str(code)], stdout=subprocess.PIPE,
                                      timeout=120, check=True)
                stored = json.loads((HERE / ("vectors-%d.json" % code)).read_text(
                    encoding="utf-8"))
                self.assertEqual(json.loads(done.stdout.decode("utf-8")), stored)

    def test_reference_sender_and_independent_receiver(self):
        alice, bob = self.reference("alice"), self.peer("bob")
        for name, entropy in ((8, public_bytes(10000, 3184)), (17, secrets.token_bytes(3184))):
            frames = alice.start(name, lambda size, entropy=entropy: entropy)
            ack = bob.call(op="receive_round", frames=[f.hex() for f in frames.routes])["ack"]
            self.assertTrue(alice.confirm(bytes.fromhex(ack)))
        message = secrets.token_bytes(PILOT_3.block)
        frame = alice.send_data(8, message)             # Even name: Alice sends.
        self.assertEqual(bob.call(op="receive_data", frame=frame.hex())["message"],
                         message.hex())
        reply = secrets.token_bytes(PILOT_3.block)
        frame = bob.call(op="send_data", name=17, message=reply.hex())["frame"]
        self.assertEqual(alice.receive_data(bytes.fromhex(frame)), reply)   # Odd name: Bob.
        held = [name for name, in alice.db.execute("SELECT name FROM masks ORDER BY name")]
        self.assertEqual(bob.call(op="masks")["masks"], held)   # The same masks remain.

    def test_independent_sender_and_reference_receiver(self):
        alice, bob = self.peer("alice"), self.reference("bob")
        for name in (8, 17):
            frames = alice.call(op="start", name=name,
                                entropy=secrets.token_bytes(3184).hex())["frames"]
            ack = bob.receive_round(RoundFrames(b"", tuple(bytes.fromhex(f) for f in frames)))
            self.assertEqual(alice.call(op="confirm", frame=ack.hex()), {"issued": True})
        message = secrets.token_bytes(PILOT_3.block)
        frame = alice.call(op="send_data", name=8, message=message.hex())["frame"]
        self.assertEqual(bob.receive_data(bytes.fromhex(frame)), message)
        reply = secrets.token_bytes(PILOT_3.block)
        frame = bob.send_data(17, reply)
        self.assertEqual(alice.call(op="receive_data", frame=frame.hex())["message"],
                         reply.hex())

    def test_a_name_past_the_names_of_rounds_has_no_key_but_keeps_its_direction(self):
        # SPEC.md, section 6: the format checks come before the key is looked up. In mode
        # `parity` Alice sends under even names and Bob under odd ones, whatever the name.
        alice, bob = self.reference("alice"), self.peer("bob")
        even, odd = 2 ** 31 + 8, 2 ** 31 + 9
        message, rest = bytes(PILOT_3.block), bytes(PILOT_3.data_bytes - 4)
        self.assertIsNone(alice.send_data(even, message))
        with self.assertRaises(ValueError):
            alice.send_data(odd, message)
        self.assertEqual(bob.call(op="send_data", name=odd, message=message.hex()),
                         {"frame": None})
        self.assertIn("error", bob.call(op="send_data", name=even, message=message.hex()))
        self.assertIsNone(alice.receive_data(odd.to_bytes(4, "big") + rest))
        with self.assertRaises(ValueError):
            alice.receive_data(even.to_bytes(4, "big") + rest)
        self.assertEqual(bob.call(op="receive_data", frame=(even.to_bytes(4, "big") + rest).hex()),
                         {"message": None})
        self.assertIn("error", bob.call(op="receive_data",
                                        frame=(odd.to_bytes(4, "big") + rest).hex()))

    def test_both_sides_reject_what_the_other_side_changed(self):
        alice, bob = self.reference("alice"), self.peer("bob")
        frames = [bytearray(f) for f in alice.start(8).routes]
        frames[2][-1] ^= 1                              # One bit of a tag share.
        self.assertIsNone(bob.call(op="receive_round", frames=[f.hex() for f in frames])["ack"])
        self.assertNotIn(8, bob.call(op="masks")["masks"])      # The mask is spent.
        self.assertIsNone(bob.call(op="start", name=9, entropy=bytes(3184).hex())["frames"])
        other_alice, other_bob = self.peer("alice"), self.reference("bob")
        frames = other_alice.call(op="start", name=9,
                                  entropy=secrets.token_bytes(3184).hex())["frames"]
        changed = bytearray(bytes.fromhex(frames[0]))
        changed[700] ^= 0x20                            # One bit of a value share.
        routes = (bytes(changed),) + tuple(bytes.fromhex(f) for f in frames[1:])
        self.assertIsNone(other_bob.receive_round(RoundFrames(b"", routes)))
        self.assertEqual(other_alice.call(op="confirm", frame=(wire_id(9) + bytes(8)).hex()),
                         {"issued": False})             # A wrong string closes the wait.
        self.assertIsNone(other_alice.call(op="start", name=18,
                                           entropy=bytes(3184).hex())["frames"])


CASES = [(code, kinds) for code in (3, 4, 5, 6)
         for kinds in ((Reference, Program), (Program, Reference))]


def next_label(label, names):
    """SPEC.md, section 13.1: the label of the session made of the keys with these names."""
    text = "\n".join("%s-%08x" % (label.hex(), name) for name in names)
    return hashlib.sha256(text.encode("ascii")).digest()[:8]


def flipped(frame, position):
    changed = bytearray(frame)
    changed[position] ^= 0x04
    return bytes(changed)


@unittest.skipUnless(EXTERNAL or (NODE and PROGRAM.exists()),
                     "Node.js or the independent program is missing")
class SupplyAndRolloverTests(unittest.TestCase):
    """Sections 13 and 13.1 between the reference and the program under test: each case runs
    with the reference as Alice and the program as Bob, then the other way round."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def pair(self, kinds, code, seed=None):
        seed = secrets.token_bytes(PILOTS[code].seed) if seed is None else seed
        return tuple(kind(self, role, seed, code, LABEL)
                     for kind, role in zip(kinds, ("alice", "bob")))

    def rounds(self, alice, bob, names, code, entropy=secrets.token_bytes):
        profile = PILOTS[code]
        for name in names:
            frames = alice.start(name, entropy(profile.fresh))
            self.assertEqual([len(frame) for frame in frames],
                             [4 + profile.share] * profile.routes)
            self.assertIs(alice.confirm(bob.receive_round(frames)), True)

    def test_rounds_and_data_in_every_profile(self):
        for code, kinds in CASES:
            with self.subTest(profile=code, alice=kinds[0].__name__):
                alice, bob = self.pair(kinds, code)
                self.rounds(alice, bob, (8, 9), code)
                self.assertEqual((alice.keys(), bob.keys()), ([8, 9], [8, 9]))
                message = secrets.token_bytes(PILOTS[code].block)
                frame = alice.send_data(8, message)
                self.assertEqual(len(frame), PILOTS[code].data_bytes)
                self.assertEqual(bob.receive_data(frame), message)
                # A reserved name is a format error. A name past the names of rounds is not:
                # it has no key, so nothing is sent under it and a frame under it is ignored.
                high, rest = 2 ** 31 + 8, bytes(PILOTS[code].data_bytes - 4)
                self.assertEqual(alice.send_data(5, message), ERROR)
                self.assertIsNone(alice.send_data(high, message))
                self.assertEqual(bob.receive_data((5).to_bytes(4, "big") + rest), ERROR)
                self.assertIsNone(bob.receive_data(high.to_bytes(4, "big") + rest))
                self.assertEqual((alice.keys(), bob.keys()), ([9], [9]))
                frame = alice.send_data(9, message)
                self.assertIsNone(bob.receive_data(flipped(frame, 200)))
                self.assertEqual((alice.keys(), bob.keys()), ([], []))   # Spent all the same.

    def test_keys_handed_out_by_one_program_are_fetched_by_the_other(self):
        for code, kinds in CASES:
            with self.subTest(profile=code, alice=kinds[0].__name__):
                alice, bob = self.pair(kinds, code)
                self.rounds(alice, bob, range(8, 13), code)
                first = alice.issue_keys(32)        # Cuts the key 8; the key 9 carries.
                second = alice.issue_keys(40)       # Cuts 10 and 11; the key 12 carries.
                self.assertEqual(alice.keys(), [])
                names = [identifier for identifier, _ in first["keys"] + second["keys"]]
                self.assertEqual(names, ["%s-%08x-%02x" % (LABEL.hex(), name, part)
                                         for name, parts in ((8, 32), (10, 32), (11, 8))
                                         for part in range(parts)])
                self.assertEqual([len(first["grants"]), len(second["grants"])], [1, 1])
                one, two = ([identifier for identifier, _ in out["keys"]]
                            for out in (first, second))
                # An identifier alone makes Bob cut nothing, and so does a grant under a
                # name he holds no key for.
                self.assertEqual(bob.fetch_keys(one, []), [None] * 32)
                unknown = (99).to_bytes(4, "big") + bytes(PILOTS[code].data_bytes - 4)
                self.assertEqual(bob.fetch_keys(one, [unknown]), [None] * 32)
                reserved = (5).to_bytes(4, "big") + bytes(PILOTS[code].data_bytes - 4)
                self.assertEqual(bob.fetch_keys(one, [reserved]), ERROR)
                self.assertEqual(bob.keys(), [8, 9, 10, 11, 12])
                # A grant changed on the way spends its carrying key and nothing else; the
                # true grant then comes too late.
                self.assertEqual(bob.fetch_keys(one, [flipped(first["grants"][0], 40)]),
                                 [None] * 32)
                self.assertEqual(bob.keys(), [8, 10, 11, 12])
                self.assertEqual(bob.fetch_keys(one, first["grants"]), [None] * 32)
                self.assertEqual(bob.keys(), [8, 10, 11, 12])
                self.assertEqual(bob.fetch_keys(two, [second["grants"][0][:-1]]), ERROR)
                # With its grant every key is the key Alice handed out, once.
                # Not identifiers of a key: another session, capital digits, a part past 31.
                others = ["%s-%08x-%02x" % (bytes(8).hex(), 10, 0),
                          "%s-%08X-%02x" % (LABEL.hex(), 11, 31),
                          "%s-%08x-%02x" % (LABEL.hex(), 11, 32)]
                fetched = bob.fetch_keys(two + others, second["grants"])
                self.assertEqual(fetched, [key for _, key in second["keys"]] + [None] * 3)
                self.assertEqual(len(set(fetched[:40])), 40)
                self.assertEqual({len(key) for key in fetched[:40]}, {32})
                self.assertEqual(bob.keys(), [8])
                self.assertEqual(bob.fetch_keys(two, second["grants"]), [None] * 40)
                # The rest of the key 11 comes with the same grant, which changes nothing now.
                rest = alice.issue_keys(100)
                self.assertEqual((len(rest["keys"]), rest["grants"]), (24, second["grants"]))
                self.assertEqual(bob.fetch_keys([identifier for identifier, _ in rest["keys"]],
                                                rest["grants"]),
                                 [key for _, key in rest["keys"]])
                self.assertEqual(alice.issue_keys(1), {"keys": [], "grants": []})
                self.assertEqual(bob.issue_keys(1), {"keys": [], "grants": []})

    def test_rollover_then_rounds_and_data_in_the_next_sessions(self):
        for code, kinds in CASES:
            with self.subTest(profile=code, alice=kinds[0].__name__):
                profile = PILOTS[code]
                alice, bob = self.pair(kinds, code)
                self.rounds(alice, bob, range(8, 13), code)
                handed = alice.hand_over()          # Names 8, 9, 10; the key 11 carries.
                label = next_label(LABEL, (8, 9, 10))
                self.assertEqual((len(handed["ticket"]), handed["new_session"]),
                                 (profile.data_bytes, label))
                self.assertEqual(handed["ticket"][:4], wire_id(11))
                self.assertEqual((alice.keys(), alice.session()), ([12], (LABEL, "closed")))
                self.assertEqual(alice.start(13, bytes(profile.fresh)), ERROR)
                self.assertEqual(alice.send_data(12, bytes(profile.block)), ERROR)
                self.assertEqual(alice.hand_over(), handed)     # The same ticket again.
                taken = bob.take_over(handed["ticket"])
                parts = 4 if code in (5, 6) else 3
                self.assertEqual((len(taken["receipt"]), taken["new_session"]),
                                 (parts * profile.tag, label))
                self.assertEqual(bob.session(), (label, "open"))
                self.assertEqual(alice.open(taken["receipt"], LABEL), {"opened": True})
                self.assertEqual(alice.session(), (label, "open"))
                # The second session works.
                self.rounds(alice, bob, range(8, 14), code)
                message = secrets.token_bytes(profile.block)
                self.assertEqual(bob.receive_data(alice.send_data(8, message)), message)
                # The ticket of the first session, given to the second, is a frame with a
                # wrong tag under the name 11: it spends that key of Bob's and is refused.
                self.assertEqual(bob.take_over(handed["ticket"]),
                                 {"receipt": None, "final": False})
                self.assertEqual((bob.keys(), bob.session()),
                                 ([9, 10, 12, 13], (label, "open")))
                self.assertIsNone(bob.receive_data(alice.send_data(11, message)))
                # The second session rolls over to a third.
                handed = alice.hand_over()          # Names 9, 10, 12; the key 13 carries.
                third = next_label(label, (9, 10, 12))
                self.assertEqual((handed["new_session"], handed["ticket"][:4]),
                                 (third, wire_id(13)))
                taken = bob.take_over(handed["ticket"])
                self.assertEqual(alice.open(taken["receipt"], label), {"opened": True})
                self.assertEqual((alice.session(), bob.session()),
                                 ((third, "open"), (third, "open")))
                self.rounds(alice, bob, (8,), code)
                self.assertEqual(bob.receive_data(alice.send_data(8, message)), message)

    def test_incompatible_profiles_and_unknown_code(self):
        for kind in (Reference, Program):
            with self.subTest(receiver=kind.__name__):
                seed = public_bytes(0, PILOT_6.seed)
                bob = kind(self, "bob", seed, 6, LABEL)
                for code in (4, 5):
                    profile = PILOTS[code]
                    other = Reference(self, "alice", seed[:profile.seed], code, LABEL)
                    frames = other.start(8, public_bytes(10000, profile.fresh))
                    if kind is Program:
                        self.assertEqual(bob.receive_round(frames), ERROR)
                    else:
                        with self.assertRaises(ValueError):
                            bob.receive_round(frames)
                if kind is Program:
                    self.assertIn("error", bob.peer.call(op="provision", role="bob",
                                                        seed=seed.hex(), profile=246,
                                                        mode="alice-to-bob"))
                alice = Reference(self, "alice", seed, 6, LABEL)
                self.rounds(alice, bob, (8,), 6)

    def test_profile_code_changes_the_receipt(self):
        # Identical synthetic raw words, labels and material in both profiles.
        # The control code is part of the authenticated text.
        for kinds in ((Reference, Program), (Program, Reference)):
            with self.subTest(sender=kinds[0].__name__):
                receipts = {}
                for code in (5, 6):
                    alice, bob = self.pair(kinds, code, public_bytes(0, PILOT_6.seed))
                    offsets = iter(range(10000, 30000, 5000))
                    self.rounds(alice, bob, range(8, 12), code,
                                lambda size: public_bytes(next(offsets), size))
                    receipts[code] = bob.take_over(alice.hand_over()["ticket"])["receipt"]
                self.assertNotEqual(receipts[5], receipts[6])
                self.assertEqual(alice.open(receipts[5], LABEL),
                                 {"opened": False, "checks_left": 7})
                self.assertEqual(alice.open(receipts[6], LABEL), {"opened": True})

    def test_same_inputs_give_the_same_ticket_and_receipt_in_both_programs(self):
        for code in (3, 4, 5, 6):
            with self.subTest(profile=code):
                profile, runs = PILOTS[code], []
                for kinds in ((Reference, Program), (Program, Reference)):
                    offsets = iter(range(10000, 90000, 5000))
                    alice, bob = self.pair(kinds, code, public_bytes(0, profile.seed))
                    self.rounds(alice, bob, range(8, 12), code,
                                lambda size: public_bytes(next(offsets), size))
                    handed = alice.hand_over()
                    taken = bob.take_over(handed["ticket"])
                    self.assertEqual(alice.open(taken["receipt"], LABEL), {"opened": True})
                    runs.append((handed["ticket"], handed["new_session"], taken["receipt"],
                                 taken["new_session"]))
                # Alice of one program and Alice of the other sealed the same ticket; Bob of
                # one and Bob of the other computed the same receipt.
                self.assertEqual(runs[0], runs[1])

    def test_a_changed_ticket_a_ticket_sealed_again_and_a_changed_receipt(self):
        for code, kinds in CASES:
            with self.subTest(profile=code, alice=kinds[0].__name__):
                alice, bob = self.pair(kinds, code)
                self.rounds(alice, bob, range(8, 15), code)
                handed = alice.hand_over()          # Names 8, 9, 10; the key 11 carries.
                ticket = handed["ticket"]
                self.assertEqual(bob.take_over(ticket[:-1]), ERROR)
                self.assertEqual(bob.keys(), [8, 9, 10, 11, 12, 13, 14])
                self.assertEqual(bob.take_over(flipped(ticket, 30)),
                                 {"receipt": None, "final": False})
                self.assertEqual(bob.keys(), [8, 9, 10, 12, 13, 14])    # Only the key 11.
                self.assertEqual(bob.take_over(ticket), {"receipt": None, "final": False})
                self.assertEqual((bob.keys(), bob.session()),
                                 ([8, 9, 10, 12, 13, 14], (LABEL, "open")))
                again = alice.hand_over_again()     # The same ticket under the key 12.
                self.assertEqual((again["ticket"][:4], alice.keys()), (wire_id(12), [13, 14]))
                taken = bob.take_over(again["ticket"])
                self.assertEqual(taken["new_session"], handed["new_session"])
                receipt = taken["receipt"]
                # A receipt of another length or for another session uses up no check.
                self.assertEqual(alice.open(receipt[:-1], LABEL), ERROR)
                self.assertEqual(alice.open(receipt, bytes(8)), ERROR)
                self.assertEqual(alice.open(flipped(receipt, 3), LABEL),
                                 {"opened": False, "checks_left": 7})
                self.assertEqual(alice.session(), (LABEL, "closed"))
                self.assertEqual(alice.open(receipt, LABEL), {"opened": True})
                self.assertEqual(alice.hand_over_again(), ERROR)    # After the opening.
                self.rounds(alice, bob, (8,), code)

    def test_a_ticket_for_a_key_the_taker_lost_and_eight_wrong_receipts(self):
        for code, kinds in CASES:
            with self.subTest(profile=code, alice=kinds[0].__name__):
                profile = PILOTS[code]
                alice, bob = self.pair(kinds, code)
                self.assertEqual(alice.hand_over_again(), ERROR)    # No hand-over yet.
                self.rounds(alice, bob, range(8, 11), code)
                self.assertEqual(alice.hand_over(), {"ticket": None})   # Three keys only.
                self.assertEqual((alice.keys(), alice.session()), ([8, 9, 10], (LABEL, "open")))
                self.rounds(alice, bob, (11,), code)
                # A frame of the adversary under the name 9 spends Bob's copy of that key.
                forged = wire_id(9) + secrets.token_bytes(profile.block + profile.tag)
                self.assertIsNone(bob.receive_data(forged))
                handed = alice.hand_over()          # Names 8, 9, 10; the key 11 carries.
                self.assertEqual(bob.take_over(handed["ticket"]),
                                 {"receipt": None, "final": True})
                self.assertEqual((bob.keys(), bob.session()), ([8, 10], (LABEL, "open")))
                self.assertEqual(alice.hand_over_again(), {"ticket": None})  # No key left.
                size = (4 if code in (5, 6) else 3) * profile.tag
                for left in range(7, -1, -1):
                    self.assertEqual(alice.open(secrets.token_bytes(size), LABEL),
                                     {"opened": False, "checks_left": left})
                self.assertEqual(alice.open(bytes(size), LABEL), ERROR)     # Given up.
                self.assertEqual((alice.hand_over(), alice.hand_over_again()), (ERROR, ERROR))
                self.assertEqual(alice.session(), (LABEL, "closed"))

    def test_control_blocks_are_not_application_data(self):
        for code, kinds in CASES:
            with self.subTest(profile=code, alice=kinds[0].__name__):
                profile = PILOTS[code]
                alice, bob = self.pair(kinds, code)
                self.rounds(alice, bob, range(8, 13), code)
                reserved = b"IC-CTL" + bytes(profile.block - 6)
                self.assertEqual(alice.send_data(8, reserved), ERROR)   # Rule 7, section 8.
                self.assertEqual(alice.keys(), [8, 9, 10, 11, 12])
                # A frame under a reserved name is a format error; one under a name Bob
                # holds no key for is refused as a ticket. Neither spends anything.
                rest = bytes(profile.block + profile.tag)
                self.assertEqual(bob.take_over((5).to_bytes(4, "big") + rest), ERROR)
                self.assertEqual(bob.take_over(wire_id(77) + rest),
                                 {"receipt": None, "final": False})
                self.assertEqual(bob.keys(), [8, 9, 10, 11, 12])
                self.assertEqual(bob.take_over(wire_id(8) + bytes(profile.block + profile.tag)),
                                 {"receipt": None, "final": False})     # Not a ticket.
                self.assertEqual(bob.keys(), [9, 10, 11, 12])
                handed = alice.hand_over()          # Names 8, 9, 10: Bob lacks the key 8.
                # A ticket given to data reception spends its key and returns nothing.
                self.assertIsNone(bob.receive_data(handed["ticket"]))
                self.assertEqual((bob.keys(), bob.session()), ([9, 10, 12], (LABEL, "open")))


class Report(unittest.TextTestResult):
    """One line for every case, profile and role assignment: the compatibility report."""

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.lines = []
        self.split = set()      # Tests that reported their cases one by one.

    def _line(self, test, outcome, **fields):
        line = {"case": test._testMethodName[len("test_"):].replace("_", " ")}
        line.update(fields)
        line["outcome"] = outcome
        self.lines.append(line)

    def addSubTest(self, test, subtest, err):
        super().addSubTest(test, subtest, err)
        self.split.add(test.id())
        self._line(test, "passed" if err is None else "failed", **dict(subtest.params))

    def addSuccess(self, test):
        super().addSuccess(test)
        if test.id() not in self.split:
            self._line(test, "passed")

    def addFailure(self, test, err):
        super().addFailure(test, err)
        self._line(test, "failed")

    def addError(self, test, err):
        super().addError(test, err)
        self._line(test, "failed")

    def addSkip(self, test, reason):
        super().addSkip(test, reason)
        self._line(test, "skipped", reason=reason)


def main(arguments):
    """`--report FILE` also writes what was checked, case by case, as JSON. `--strict` makes
    a skipped case a failure: a release is checked with the second program present."""
    target = None
    strict = "--strict" in arguments
    if strict:
        arguments.remove("--strict")
    if "--report" in arguments:
        place = arguments.index("--report")
        if place + 1 >= len(arguments):
            sys.exit("--report needs a file name")
        target = arguments[place + 1]
        del arguments[place:place + 2]
    runner = unittest.TextTestRunner(verbosity=2, resultclass=Report)
    result = unittest.main(argv=arguments, testRunner=runner, exit=False).result
    if target is not None:
        counts = {outcome: sum(line["outcome"] == outcome for line in result.lines)
                  for outcome in ("passed", "failed", "skipped")}
        report = {"program": SERVE, "specification": "SPEC.md, section 11",
                  "reference": "oem_pilot.py of this kit", "cases": result.lines}
        report.update(counts)
        report["strict"] = strict
        Path(target).write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8")
    if strict and result.skipped:
        sys.stderr.write("--strict: %d cases were skipped\n" % len(result.skipped))
        sys.exit(1)
    sys.exit(0 if result.wasSuccessful() else 1)


if __name__ == "__main__":
    main(sys.argv)
