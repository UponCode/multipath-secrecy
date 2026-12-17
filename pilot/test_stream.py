"""Synthetic tests for streaming epochs. Never print key or frame contents."""
from dataclasses import replace
from pathlib import Path
import secrets
import subprocess
import tempfile
import unittest

from core import Core, create, NotReady
from lifetime import estimate
from oem_pilot import PILOT_6, SessionClosed, SessionLimit, wire_id
from test_core import fill, paths, junk


class Streaming(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def files(self, who, n=0):
        return paths(self.root, who + str(n))

    def open(self, who, n=0):
        ep = Core(*self.files(who, n))
        self.addCleanup(ep.close)
        return ep

    def pair(self, cap=2, base=17, stream=True):
        seed = secrets.token_bytes(PILOT_6.seed)
        for who in ("alice", "bob"):
            create(*self.files(who), who, seed, base.to_bytes(8, "big"), limit=32,
                   session_cap=cap, rotation_starts=24, stream=stream)
        return self.open("alice"), self.open("bob")

    def rotate(self, a, b, n):
        old = a.session
        b.prepare_rotation()
        t = a.offer_rotation(*self.files("alice", n))["document"]
        z = b.take_rotation(t, *self.files("bob", n))["document"]
        self.assertTrue(z == b.take_rotation(t, *self.files("bob", n))["document"])
        a.close()
        b.close()
        a, b = self.open("alice", n), self.open("bob", n)
        self.assertEqual(b.status()["state"], "waiting_activation")
        with self.assertRaises(NotReady):
            b.receive(junk(12))
        with self.assertRaises(SessionClosed):
            a.issue_local(1)
        with self.assertRaises(ValueError):
            b.resume(old, n)
        self.assertEqual(a.activate(z, old)["state"], "opened")
        b.resume(a.session, n)
        self.assertTrue(a._ep._held_secret() == b._ep._held_secret())
        self.assertTrue(a.session == b.session)
        self.assertEqual(int.from_bytes(a.session, "big"), int.from_bytes(old, "big") + 1)
        return a, b

    def test_adaptive_use_every_epoch(self):
        a, b = self.pair(4)
        ids = set()
        for i in range(4):
            self.assertEqual(a.plan(1)["refill_rounds"], 5)
            fill(a, b, 2)
            self.assertIsNone(b.receive(junk(800)))
            fill(a, b, 3)
            first = a.issue_local(1)
            self.assertEqual(first.request.names, (12,))
            self.assertTrue(first == b.fetch_local(first.request))
            self.assertIsNone(b.fetch_local(first.request))
            size = 1 + (first.keys[0][0] & 1)
            fill(a, b, size)
            other = a.issue_local(size)
            self.assertTrue(b.fetch_local(other.request) == other)
            for result in (first, other):
                self.assertTrue(ids.isdisjoint(result.identifiers))
                ids.update(result.identifiers)
                self.assertNotIn("keys=", repr(result))
            self.assertEqual(a.status()["whole_blocks"], 4)
            self.assertEqual(b.status()["released_keys"], 32 * (1 + size))
            if i < 3:
                a, b = self.rotate(a, b, i+1)
                with self.assertRaises(ValueError):
                    b.fetch_local(first.request)
        with self.assertRaises(SessionLimit):
            a.offer_rotation(*self.files("alice", 4))
        with self.assertRaises(SessionLimit):
            b.prepare_rotation()

    def test_request_validation_and_transaction(self):
        a, b = self.pair()
        fill(a, b, 6)
        req = a.issue_local(2).request
        for bad in ((11,), (12, 12), (13, 12), (), (True,), (2**31,), [12]):
            with self.assertRaises(ValueError):
                b.fetch_local(replace(req, names=bad))
        self.assertIsNone(b.fetch_local(replace(req, names=(12, 100))))
        self.assertEqual(b.status()["released_keys"], 0)
        self.assertEqual(len(b.fetch_local(req).keys), 64)
        a.close()
        b.close()
        with self.assertRaises(NotReady):
            self.open("alice").issue_local(1)
        self.assertIsNone(self.open("bob").fetch_local(req))

    def test_timeout_restart_fence(self):
        a, b = self.pair()
        fill(a, b, 4)
        late = a.start()
        pos = a.status()["outstanding"]
        with self.assertRaises(NotReady):
            a.discard_pending()
        a.close()
        a = self.open("alice")
        self.assertEqual(a.status()["outstanding"], pos)
        for op in (a.start, lambda: a.issue_local(1),
                   lambda: a.offer_rotation(*self.files("alice", 1))):
            with self.assertRaises(NotReady):
                op()
        done = b.fence(pos)
        b.close()
        b = self.open("bob")
        self.assertEqual(b.fence(pos), done)
        with self.assertRaises(ValueError):
            a.settle(replace(done, position=replace(pos, name=13)))
        a.settle(done)
        checks = b.status()["remaining_checks"]
        self.assertIsNone(b.receive(late))
        self.assertEqual(b.status()["remaining_checks"], checks - 1)
        fill(a, b, 1)
        self.assertEqual(a.issue_local(1).request.names, (13,))
        self.rotate(a, b, 1)

    def test_false_answer_then_fence(self):
        a, b = self.pair()
        fill(a, b, 4)
        ack = b.receive(a.start())
        bad = ack[:-1] + bytes([ack[-1] ^ 1])
        self.assertFalse(a.finish(bad))
        self.assertFalse(a.finish(ack))
        with self.assertRaises(NotReady):
            a.start()
        a.settle(b.fence(a.status()["outstanding"]))
        fill(a, b, 1)
        out = a.issue_local(1)
        self.assertTrue(out == b.fetch_local(out.request))
        self.assertEqual(out.request.names, (13,))

    def test_unsolicited_with_missing_ack(self):
        a, b = self.pair()
        fill(a, b, 3)
        self.assertIsNotNone(b.receive(a.start()))
        a.settle(b.fence(a.status()["outstanding"]))
        self.assertTrue(a.status()["prefix_failed"])
        fake = wire_id(11) + bytes(1040)
        with self.assertRaises(NotReady):
            b.take_rotation(fake, *self.files("bob", 1))
        b.prepare_rotation()
        for _ in range(3):
            self.assertEqual(b.take_rotation(fake, *self.files("bob", 1))["state"], "ticket_refused")
            self.assertEqual(b.status()["whole_blocks"], 3)
        with self.assertRaises(NotReady):
            b.receive(junk(12))
        self.assertFalse(self.files("bob", 1)[0].exists())

    def test_changed_ticket_consumes_carrier(self):
        a, b = self.pair()
        fill(a, b, 5)
        b.prepare_rotation()
        b.close()
        b = self.open("bob")
        t = a.offer_rotation(*self.files("alice", 1))["document"]
        with self.assertRaises(ValueError):
            b.take_rotation(t[:-1], *self.files("bob", 1))
        self.assertEqual(b.status()["whole_blocks"], 5)
        bad = t[:-1] + bytes([t[-1] ^ 1])
        self.assertTrue(b.take_rotation(bad, *self.files("bob", 1))["final"])
        self.assertEqual(b.take_rotation(t, *self.files("bob", 1))["state"], "ticket_refused")
        self.assertEqual(b.status()["whole_blocks"], 4)

    def test_marker_three_store_guard(self):
        a, b = self.pair(stream=False)
        fill(a, b, 7)
        with self.assertRaises(NotReady):
            a._ep.issue(1, 0)
        with self.assertRaises(NotReady):
            b._ep.fetch(wire_id(12) + bytes(1040))
        with self.assertRaises(SessionClosed):
            a._ep.send_data(12, bytes(1024))
        self.assertEqual(a.status()["whole_blocks"], 7)
        a.offer_rotation(*self.files("alice", 1))
        with self.assertRaises(SessionLimit):
            a._ep.hand_over(*self.files("alice", 1), again=True)

    def test_no_grant_in_terminal_stream(self):
        a, b = self.pair(1)
        fill(a, b, 6)
        for op in (lambda: a.issue(1), lambda: b.fetch(b""), lambda: a._ep.issue(1, 0),
                   lambda: b._ep.fetch(b"")):
            with self.assertRaises(NotReady):
                op()
        out = a.issue_local(2)
        self.assertTrue(out == b.fetch_local(out.request))

    def test_label_limit(self):
        with self.assertRaises(ValueError):
            self.pair(2, 2**64 - 1)
        self.assertFalse(self.files("alice")[0].exists())
        a, b = self.pair(2, 2**64 - 2)
        fill(a, b, 4)
        self.rotate(a, b, 1)

    def test_anchor_and_staging(self):
        a, b = self.pair()
        fill(a, b, 4)
        target = self.root / "duplicate"
        with self.assertRaises(ValueError):
            a.offer_rotation(target, target)
        self.assertFalse(target.exists())
        self.assertEqual(a.status()["whole_blocks"], 4)
        a.close()
        self.files("alice")[1].write_text("0", encoding="ascii")
        with self.assertRaises(RuntimeError):
            self.open("alice")

    def test_gate_and_key_cut_against_lean(self):
        vector = subprocess.check_output(
            ["lake", "env", "lean", "-s", "65536", "--run", "pilot/StreamVectors.lean"],
            cwd=Path(__file__).resolve().parents[1], timeout=180).decode().splitlines()
        a, b = self.pair()
        names = []

        def present(routes):
            ack = b.receive(routes)
            if ack is not None:
                names.append(int.from_bytes(ack[:4], "big"))
            return ack

        for _ in range(4):
            self.assertTrue(a.finish(present(a.start())))
        late = a.start()
        a.settle(b.fence(a.status()["outstanding"]))
        b.close()
        b = self.open("bob")
        self.assertIsNone(present(late))
        ok = a.start()
        self.assertTrue(a.finish(present(ok)))
        self.assertIsNone(present(ok))
        self.assertTrue(a.finish(present(a.start())))
        floor = b._ep.db.execute("SELECT value FROM options WHERE name='last_accepted'").fetchone()[0]
        self.assertEqual([floor, b.status()["remaining_checks"]] + names,
                         list(map(int, vector[0].split(","))))
        # Replace a synthetic test block with a public fixture inside this disposable store.
        payload = bytes((11*n + n//32) % 256 for n in range(1024))
        with a._ep._step():
            a._ep.db.execute("UPDATE chunks SET value=? WHERE name=13", (payload + bytes(16),))
        keys = a.issue_local(1).keys
        self.assertTrue(keys == tuple(bytes(map(int, row.split(","))) for row in vector[1:]))

    def test_anchor_staging_does_not_overwrite_neighbors(self):
        target = self.files("alice")[1].with_name("alice0.anchor.tmp")
        target.write_bytes(b"existing")
        a, b = self.pair()
        fill(a, b, 1)
        self.assertEqual(target.read_bytes(), b"existing")

    def test_stream_charge(self):
        for n in (0, 1, 1000, 1365, 1366):
            u = estimate(n, 2**20, 2**20, stream=True)
            self.assertEqual(u["meets_target"], n <= 1365)
            self.assertEqual(u["numerator_over_2_pow_128"], (3*2**20 + 1)*n)
        with self.assertRaises(ValueError):
            estimate(1, 1, 1, documents=True, stream=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
