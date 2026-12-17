"""Disposable rotation-first tests. Do not print seeds, frames or released keys."""
from pathlib import Path
import secrets
import tempfile
import unittest

from core import Core, NotReady, create
from lifetime import estimate
from oem_pilot import PILOT_6, SessionLimit, wire_id
from test_core import fill, paths


class LifetimeTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def files(self, role, i=0):
        return paths(self.root, role + str(i))

    def open(self, role, i=0):
        ep = Core(*self.files(role, i))
        self.addCleanup(ep.close)
        return ep

    def pair(self, starts=7):
        seed, lab = secrets.token_bytes(PILOT_6.seed), secrets.token_bytes(8)
        for role in ("alice", "bob"):
            create(*self.files(role), role, seed, lab, limit=20, rotation_starts=starts)
        return self.open("alice"), self.open("bob")

    def test_missing_never_checked_restart_and_cap(self):
        a, b = self.pair(5)
        fill(a, b, 3)
        checks = b.status()["remaining_checks"]
        first = a.start()
        a.close()
        a = self.open("alice")
        self.assertEqual(a.status()["remaining_starts"], 1)
        self.assertFalse(a.plan(1)["fits_local_budget"])
        self.assertEqual(a.status()["remaining_answers"], 17)
        second = a.start()
        self.assertTrue(first[0][:4] != second[0][:4])
        a.discard_pending()
        self.assertEqual(b.status()["remaining_checks"], checks)
        self.assertEqual(a.status()["whole_blocks"], 3)
        before = a.status()
        with self.assertRaises(SessionLimit):
            a.start()
        self.assertEqual(a.status(), before)

    def test_prefix_timeout(self):
        a, b = self.pair()
        fill(a, b, 1)
        a.start()
        a.discard_pending()
        a.close()
        a = self.open("alice")
        self.assertTrue(a.status()["prefix_failed"])
        self.assertFalse(a.plan(1)["fits_local_budget"])
        with self.assertRaises(NotReady):
            a.start()
        with self.assertRaises(NotReady):
            a.issue(1)
        self.assertIsNone(a.offer_rotation(*self.files("alice", 1)))

    def test_prefix_missing_reply(self):
        a, b = self.pair()
        reply = b.receive(a.start())
        a.discard_pending()
        self.assertFalse(a.finish(reply))
        self.assertTrue(a.status()["prefix_failed"])
        self.assertEqual(b.status()["whole_blocks"], 1)

    def test_no_reserved_carrier(self):
        a, b = self.pair()
        fill(a, b, 4)
        self.assertEqual(a.status()["next_batch_keys"], 0)
        with self.assertRaises(NotReady):
            a.issue(1)
        packet = wire_id(9) + bytes(PILOT_6.data_key)
        self.assertIsNone(b.fetch(packet))
        self.assertEqual(b.take_rotation(packet, *self.files("bob", 1))["state"], "ticket_refused")
        self.assertEqual(b.status()["whole_blocks"], 4)

    def test_invalid_configuration(self):
        for cap in (True, -1, 0, 3, 4.0, 2**63):
            with self.assertRaises(ValueError):
                self.pair(cap)
            self.assertFalse(self.files("alice")[0].exists())

    def test_many_rotations(self):
        a, b = self.pair()
        seen = set()
        for i in range(6):
            self.assertTrue(a.status()["rotation_first"] and b.status()["rotation_first"])
            self.assertEqual(a.status()["remaining_starts"], 7)
            self.assertEqual(a.status()["generation"], i)
            self.assertTrue(a.session == b.session and a.session not in seen)
            seen.add(a.session)
            self.assertEqual(a.plan(1, keep_rotation=True)["refill_rounds"], 6)
            fill(a, b, 3)
            prefix = a._ep._whole()
            self.assertEqual([n for n, _ in prefix], [8, 9, 10])
            # Independent byte slice for the two fields modelled by ReserveCut.
            expected = b"".join(v[:1024] for _, v in prefix)[1040:2272]
            a.start()
            a.discard_pending()
            fill(a, b, 3)
            batch = a.issue(1, keep_rotation=True)
            self.assertTrue(batch == b.fetch(batch.grant))
            self.assertEqual(len(batch.keys), 32)
            self.assertTrue(prefix == a._ep._whole()[:3])
            self.assertEqual(a.status()["remaining_starts"], 0)
            self.assertEqual(b.status()["remaining_checks"], 14)
            self.assertTrue(a.status()["can_offer_rotation"])
            if i == 5:
                break
            ticket = a.offer_rotation(*self.files("alice", i+1))["document"]
            receipt = b.take_rotation(ticket, *self.files("bob", i+1))["document"]
            old = a.session
            a.close()
            b.close()
            a, b = self.open("alice", i+1), self.open("bob", i+1)
            self.assertEqual(a.activate(receipt, old)["state"], "opened")
            for ep in (a, b):
                self.assertTrue(ep._ep._held_secret()[1040:] == expected)

    def test_budget_rounding(self):
        self.assertFalse(estimate(1, 1, 0, 127)["meets_target"])
        self.assertTrue(estimate(1, 0, 2, 127)["meets_target"])
        self.assertIsNone(estimate(0, 3, 7)["guaranteed_bits"])
        self.assertEqual(estimate(1, 0, 1, 128)["max_sessions_at_target"], 1)
        self.assertEqual(estimate(1, 2**20, 2**20)["guaranteed_bits"], 106)
        self.assertFalse(estimate(2**63-1, 2**63-1, 2**63-1)["meets_target"])
        for bad in (True, -1, 1.0, 2**63):
            with self.assertRaises(ValueError):
                estimate(bad, 2, 3)


if __name__ == "__main__":
    unittest.main()
