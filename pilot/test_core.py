"""Whole-batch acceptance checks with disposable storage and synthetic traffic."""
import secrets
import sqlite3
import tempfile
import unittest
from pathlib import Path

from core import Core, NotReady, create
from oem_pilot import Endpoint, PILOT_6, SessionClosed, SessionLimit, provision


def paths(folder, role):
    return folder / (role + ".sqlite"), folder / (role + ".anchor")


def pair(folder, limit):
    seed = secrets.token_bytes(PILOT_6.seed)
    label = secrets.token_bytes(8)
    for role in ("alice", "bob"):
        create(*paths(folder, role), role, seed, label, limit=limit)


def fill(a, b, n):
    for _ in range(n):
        if not a.finish(b.receive(a.start())):
            raise RuntimeError("round failed")


class BatchTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        pair(self.folder, 20)
        self.a, self.b = self.endpoint("alice"), self.endpoint("bob")

    def endpoint(self, role):
        ep = Core(*paths(self.folder, role))
        self.addCleanup(ep.close)
        return ep

    def test_exact_batch_and_restart(self):
        a, b = self.a, self.b
        self.assertEqual(a.plan(11)["minimum_fresh_bytes"], 12 * 2192)
        fill(a, b, 12)
        with self.assertRaises(NotReady):
            a.issue(12)
        self.assertEqual(a.status()["next_batch_keys"], 352)
        first = a.issue(11)
        self.assertEqual(repr(first), "Batch(count=352)")
        self.assertEqual(len(set(first.identifiers)), 352)
        self.assertTrue(all(len(k) == 32 for k in first.keys))
        self.assertEqual(b.fetch(first.grant), first)
        a.close()
        b.close()
        a, b = self.endpoint("alice"), self.endpoint("bob")
        self.assertIsNone(b.fetch(first.grant))
        self.assertEqual([ep.status()["released_keys"] for ep in (a, b)], [352, 352])
        fill(a, b, 2)
        second = a.issue(1)
        self.assertTrue(set(first.identifiers).isdisjoint(second.identifiers))
        self.assertEqual(b.fetch(second.grant), second)

    def test_missing_mask_is_an_ordinary_refusal(self):
        frames = self.a.start()
        self.assertTrue(self.a.finish(self.b.receive(frames)))
        self.assertIsNone(self.b.receive(frames))
        self.assertEqual(self.b.status()["remaining_checks"], 18)
        self.assertEqual(self.b.status()["state"], "open")
        self.b.close()
        bob = self.endpoint("bob")
        self.assertIsNone(bob.receive(frames))
        self.assertEqual(bob.status()["remaining_checks"], 17)
        fill(self.a, bob, 2)
        batch = self.a.issue(1)
        self.assertEqual(bob.fetch(batch.grant), batch)

    def test_pending_discard_and_first_answer(self):
        frames = self.a.start()
        with self.assertRaises(NotReady):
            self.a.start()
        with self.assertRaises(NotReady):
            self.a.issue(1)
        ack = self.b.receive(frames)
        self.a.discard_pending()
        self.assertFalse(self.a.finish(ack))
        frames = self.a.start()
        ack = self.b.receive(frames)
        self.assertFalse(self.a.finish(ack[:-1] + bytes([ack[-1] ^ 1])))
        self.assertFalse(self.a.finish(ack))
        self.assertEqual(self.a.status()["whole_blocks"], 0)
        fill(self.a, self.b, 2)
        batch = self.a.issue(1)
        self.assertEqual(self.b.fetch(batch.grant), batch)

    def test_no_partial_release(self):
        fill(self.a, self.b, 3)
        batch = self.a.issue(2)
        # Simulate one unavailable named block with a fixture in an offline store.
        self.b.close()
        with sqlite3.connect(str(paths(self.folder, "bob")[0])) as db:
            db.execute("DELETE FROM chunks WHERE name=9")
        db.close()
        bob = self.endpoint("bob")
        self.assertIsNone(bob.fetch(batch.grant))
        self.assertEqual(bob.status()["released_keys"], 0)
        self.assertEqual(bob.status()["state"], "retired")

    def test_grant_refusal_spends_the_carrier_only(self):
        fill(self.a, self.b, 3)
        packet = self.a.issue(2).grant
        with self.assertRaises(ValueError):
            self.b.fetch(packet[:-1])
        self.assertIsNone(self.b.fetch(packet[:-1] + bytes([packet[-1] ^ 1])))
        self.assertIsNone(self.b.fetch(packet))
        self.assertEqual(self.b.status()["whole_blocks"], 2)
        self.assertEqual(self.b.status()["released_keys"], 0)

    def test_rotation_and_recovery(self):
        a, b = self.a, self.b
        self.assertEqual(a.plan(2, keep_rotation=True)["refill_rounds"], 7)
        fill(a, b, 6)
        with self.assertRaises(NotReady):
            a.issue(2, keep_rotation=True)
        fill(a, b, 1)
        first = a.issue(2, keep_rotation=True)
        self.assertEqual(first, b.fetch(first.grant))
        self.assertTrue(a.status()["can_offer_rotation"])
        ticket = a.offer_rotation(*paths(self.folder, "a2"))["document"]
        with self.assertRaises(SessionClosed):
            a.start()
        old = a.session
        a.close()
        ticket2 = self.endpoint("alice").offer_rotation(*paths(self.folder, "a2"))["document"]
        self.assertEqual(ticket, ticket2)
        receipt = b.take_rotation(ticket, *paths(self.folder, "b2"))["document"]
        aa, bb = self.endpoint("a2"), self.endpoint("b2")
        self.assertEqual(aa.status()["state"], "waiting_receipt")
        self.assertEqual(aa.activate(receipt, old)["state"], "opened")
        self.assertNotEqual(aa.session, old)
        self.assertEqual(aa.status()["generation"], 1)
        fill(aa, bb, 2)
        second = aa.issue(1)
        self.assertEqual(second, bb.fetch(second.grant))
        self.assertTrue(set(first.identifiers).isdisjoint(second.identifiers))

    def test_exhaustion_before_emission(self):
        fill(self.a, self.b, 20)
        before = self.a.status()
        self.assertEqual(before["remaining_answers"], 0)
        with self.assertRaises(SessionLimit):
            self.a.start()
        self.assertEqual(before, self.a.status())

    def test_role_and_shape_checks(self):
        for bad in (0, -1, 251, True, 1.5):
            with self.assertRaises(ValueError):
                self.a.issue(bad)
        with self.assertRaises(ValueError):
            self.b.start()
        with self.assertRaises(ValueError):
            self.a.receive([])
        with self.assertRaises(ValueError):
            self.b.receive([b""])
        self.assertEqual(self.b.status()["remaining_checks"], 20)

    def test_store_interfaces_do_not_mix(self):
        with self.assertRaises(ValueError):
            Endpoint(*paths(self.folder, "alice"))
        store, anchor = paths(self.folder, "legacy")
        provision(store, "alice", secrets.token_bytes(PILOT_6.seed), profile=PILOT_6,
                  anchor=anchor)
        with self.assertRaises(ValueError):
            Core(store, anchor)
        with self.assertRaises(ValueError):
            create(*paths(self.folder, "bad"), "alice", bytes(PILOT_6.seed),
                   bytes(8), limit=5)
        self.assertFalse(paths(self.folder, "bad")[0].exists())


def junk(name):
    """A well-formed complete pair under `name` that needs no secret."""
    return [name.to_bytes(4, "big") + bytes(PILOT_6.share)] * 2


def secrets_of(endpoint):
    db = endpoint._ep.db
    return [db.execute("SELECT name, value FROM %s ORDER BY name" % t).fetchall()
            for t in ("masks", "chunks")]


class ContinuationTests(unittest.TestCase):
    """A complete set without a receiver mask is a counted refusal, never a stop."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)

    def open(self, limit=20):
        pair(self.folder, limit)
        return self.endpoint("alice"), self.endpoint("bob")

    def endpoint(self, role):
        ep = Core(*paths(self.folder, role))
        self.addCleanup(ep.close)
        return ep

    def batch(self, a, b, rounds=2):
        fill(a, b, rounds)
        made = a.issue(1)
        self.assertEqual(b.fetch(made.grant), made)
        return made

    def test_injected_set_for_an_unissued_name(self):
        a, b = self.open()
        fill(a, b, 1)
        before, status = secrets_of(b), b.status()
        self.assertIsNone(b.receive(junk(1000)))
        status["remaining_checks"] -= 1
        self.assertEqual(b.status(), status)
        self.assertTrue(secrets_of(b) == before)
        b.close()
        b = self.endpoint("bob")
        self.assertEqual(b.status(), status)
        self.batch(a, b)

    def test_spent_root_at_bob_then_timeout(self):
        a, b = self.open()
        self.assertIsNone(b.receive(junk(8)))
        frames = a.start()
        self.assertEqual(int.from_bytes(frames[0][:4], "big"), 8)
        self.assertIsNone(b.receive(frames))
        self.assertEqual(b.status()["state"], "open")
        self.assertEqual(b.status()["remaining_checks"], 18)
        self.assertEqual(a.status()["state"], "pending")
        a.discard_pending()
        frames = a.start()
        self.assertEqual(int.from_bytes(frames[0][:4], "big"), 9)
        self.assertTrue(a.finish(b.receive(frames)))
        self.batch(a, b)
        self.assertEqual(a.status()["mask_count"], b.status()["mask_count"])

    def test_limit_boundaries(self):
        a, b = self.open(limit=3)
        with self.assertRaises(ValueError):
            b.receive([b"\x00" * 7, b"\x00" * 7])
        self.assertEqual(b.status()["remaining_checks"], 3)
        self.assertIsNone(b.receive(junk(1000)))
        fill(a, b, 1)
        self.assertIsNone(b.receive(junk(9)))
        frozen = b.status()
        self.assertEqual(frozen["remaining_checks"], 0)
        with self.assertRaises(SessionLimit):
            b.receive(junk(1000))
        with self.assertRaises(SessionLimit):
            b.receive(a.start())
        self.assertEqual(b.status(), frozen)
        b.close()
        b = self.endpoint("bob")
        self.assertEqual(b.status(), frozen)
        with self.assertRaises(SessionLimit):
            b.receive(junk(1000))

    def test_sender_mail(self):
        a, b = self.open()
        frames = a.start()
        ack = b.receive(frames)
        self.assertIsNone(b.receive(frames))
        answers = a.status()["remaining_answers"]
        self.assertTrue(a.finish(ack))
        self.assertFalse(a.finish(ack))
        self.assertEqual(a.status()["remaining_answers"], answers - 2)
        frames = a.start()
        ack9 = b.receive(frames)
        self.assertFalse(a.finish(ack9[:-1] + bytes([ack9[-1] ^ 1])))
        self.assertFalse(a.finish(ack9))
        self.assertEqual(a.status()["state"], "open")
        frames = a.start()
        late = b.receive(frames)
        a.discard_pending()
        self.assertFalse(a.finish(late))
        frames = a.start()
        current = b.receive(frames)
        a.close()
        a = self.endpoint("alice")
        self.assertEqual(a.status()["state"], "open")
        self.assertFalse(a.finish(current))
        frames = a.start()
        fresh = b.receive(frames)
        self.assertFalse(a.finish(ack))
        self.assertEqual(a.status()["state"], "pending")
        self.assertTrue(a.finish(fresh))
        self.batch(a, b, rounds=1)

    def test_children_after_refusals(self):
        a, b = self.open(limit=30)
        frames = a.start()
        lost = b.receive(frames)
        self.assertIsNotNone(lost)
        a.discard_pending()
        self.assertIsNone(b.receive(junk(16)))
        fill(a, b, 1)
        self.assertIsNone(b.receive(junk(18)))
        fill(a, b, 6)
        frames = a.start()
        self.assertEqual(int.from_bytes(frames[0][:4], "big"), 18)
        self.assertIsNone(b.receive(frames))
        a.discard_pending()
        frames = a.start()
        self.assertEqual(int.from_bytes(frames[0][:4], "big"), 19)
        self.assertTrue(a.finish(b.receive(frames)))
        self.assertEqual(b.status()["state"], "open")
        self.batch(a, b)

    def test_rotation_after_a_refusal(self):
        a, b = self.open()
        fill(a, b, 5)
        self.assertIsNone(b.receive(junk(12)))
        self.assertIsNone(b.receive(junk(1000)))
        fill(a, b, 2)
        first = a.issue(2, keep_rotation=True)
        self.assertEqual(first, b.fetch(first.grant))
        ticket = a.offer_rotation(*paths(self.folder, "a2"))["document"]
        receipt = b.take_rotation(ticket, *paths(self.folder, "b2"))["document"]
        old = a.session
        a.close()
        b.close()
        aa, bb = self.endpoint("a2"), self.endpoint("b2")
        self.assertEqual(aa.activate(receipt, old)["state"], "opened")
        self.batch(aa, bb)


if __name__ == "__main__":
    unittest.main(verbosity=2)
