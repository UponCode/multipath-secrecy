"""Bounded handoff tests with disposable stores and a public Lean fixture."""
from pathlib import Path
import secrets
import subprocess
import tempfile
import unittest

from core import Core, create, NotReady
from lifetime import estimate
from oem_pilot import (Endpoint, move_once, PILOT_6, SessionLimit, ToeplitzHash, receipt_cut,
                       receipt_parts, receipt_tags, wire_id)
from test_core import fill, paths


class ChainTests(unittest.TestCase):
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

    def pair(self, cap=2):
        seed = secrets.token_bytes(PILOT_6.seed)
        for who in ("alice", "bob"):
            create(*self.files(who), who, seed, b"initial!", limit=32, rotation_starts=16,
                   session_cap=cap)
        return self.open("alice"), self.open("bob")

    def rotate(self, a, b, n):
        old = a.session
        ticket = a.offer_rotation(*self.files("alice", n))["document"]
        self.assertTrue(ticket[:4] == wire_id(11))
        self.assertTrue(a.offer_rotation(*self.files("alice", n))["document"] == ticket)
        proof = b.take_rotation(ticket, *self.files("bob", n))["document"]
        self.assertTrue(b.take_rotation(ticket, *self.files("bob", n))["document"] == proof)
        a.close()
        b.close()
        a, b = self.open("alice", n), self.open("bob", n)
        self.assertEqual(a.activate(proof, old)["state"], "opened")
        self.assertTrue(a.session == b.session)
        self.assertTrue(a._ep._held_secret() == b._ep._held_secret())
        return a, b

    def test_displaced_names_and_horizon(self):
        a, b = self.pair(5)
        for i in range(1, 5):
            # Receiver refusals at different positions, never using a reserved parent.
            fill(a, b, i-1)
            self.assertIsNone(b.receive([wire_id(40) + bytes(PILOT_6.share)]*2))
            fill(a, b, 5-i)
            self.assertEqual(b.status()["remaining_checks"], 27)
            self.assertEqual(a.status()["remaining_rotations"], 5-i)
            self.assertTrue(a.status()["can_offer_rotation"])
            self.assertEqual(a.status()["next_batch_keys"], 0)
            a, b = self.rotate(a, b, i)
        self.assertFalse(a.status()["control_only"])
        fill(a, b, 5)
        self.assertFalse(a.status()["can_offer_rotation"])
        with self.assertRaises(SessionLimit):
            a.offer_rotation(*self.files("alice", 5))
        with self.assertRaises(SessionLimit):
            b.take_rotation(b"", *self.files("bob", 5))
        self.assertFalse(self.files("alice", 5)[0].exists())
        batch = a.issue(1)
        self.assertTrue(b.fetch(batch.grant) == batch)

    def test_no_mixed_release_or_second_carrier(self):
        a, b = self.pair()
        fill(a, b, 6)
        with self.assertRaises(NotReady):
            a.plan(1)
        with self.assertRaises(NotReady):
            a.issue(1)
        with self.assertRaises(NotReady):
            b.fetch(b"")
        ticket = a.offer_rotation(*self.files("alice", 1))["document"]
        with self.assertRaises(NotReady):
            a.offer_rotation(*self.files("alice", 1), again=True)
        changed = wire_id(12) + ticket[4:]
        before = b.status()["whole_blocks"]
        self.assertEqual(b.take_rotation(changed, *self.files("bob", 1))["state"], "ticket_refused")
        self.assertEqual(before, b.status()["whole_blocks"])
        self.rotate(a, b, 1)

    def test_overtaken_after_reopen(self):
        a, b = self.pair()
        fill(a, b, 4)
        first = a.start()
        a.discard_pending()
        fill(a, b, 1)
        b.close()
        b = self.open("bob")
        before = b.status()
        self.assertIsNone(b.receive(first))
        after = b.status()
        self.assertEqual(after["remaining_checks"], before["remaining_checks"]-1)
        self.assertEqual(after["mask_count"], before["mask_count"])
        self.assertEqual(after["whole_blocks"], before["whole_blocks"])
        self.rotate(a, b, 1)

    def test_wrong_ticket_spends_once(self):
        a, b = self.pair()
        fill(a, b, 4)
        t = a.offer_rotation(*self.files("alice", 1))["document"]
        bad = t[:-1] + bytes([t[-1] ^ 1])
        for packet in (bad, t):
            self.assertEqual(b.take_rotation(packet, *self.files("bob", 1))["state"],
                             "ticket_refused")
            self.assertEqual(b.status()["whole_blocks"], 3)
        self.assertFalse(self.files("bob", 1)[0].exists())

    def test_receipt_cap_persists(self):
        a, b = self.pair()
        fill(a, b, 4)
        ticket = a.offer_rotation(*self.files("alice", 1))["document"]
        z = b.take_rotation(ticket, *self.files("bob", 1))["document"]
        self.assertEqual(len(z), 64)
        for n in range(8):
            aa = self.open("alice", 1)
            bad = bytes([z[0] ^ (1+n)]) + z[1:]
            result = aa.activate(bad, a.session)
            self.assertEqual(result["attempts_left"], 7-n)
            aa.close()
        aa = self.open("alice", 1)
        self.assertNotEqual(aa.activate(z, a.session)["state"], "opened")

    def test_missing_carrier_cannot_be_substituted(self):
        a, b = self.pair()
        fill(a, b, 3)
        a.start()
        a.discard_pending()
        self.assertTrue(a.status()["prefix_failed"])
        with self.assertRaises(NotReady):
            a.start()

    def test_publish_without_replacement(self):
        a, b = self.root / "a.tmp", self.root / "b.tmp"
        a.write_bytes(b"staged")
        b.write_bytes(b"existing")
        with self.assertRaises(FileExistsError):
            move_once(a, b)
        self.assertEqual(a.read_bytes(), b"staged")
        self.assertEqual(b.read_bytes(), b"existing")
        c = self.root / "new.tmp"
        move_once(a, c)
        self.assertEqual(c.read_bytes(), b"staged")
        self.assertFalse(a.exists())

    def test_invalid_horizon(self):
        for bad in (0, True, 1.5, 2**63):
            with self.assertRaises(ValueError):
                self.pair(bad)
            self.assertFalse(self.files("alice")[0].exists())

    def test_planner(self):
        for n in (1, 99, 1365, 1366):
            r = estimate(n, 2**20, 2**20, 96, documents=True)
            self.assertEqual(r["meets_target"], n <= 1365)
            self.assertEqual(r["additional_numerator_over_2_pow_512"], 8*n)
            self.assertEqual(r["numerator_over_2_pow_128"], (3*2**20+1)*n)
        self.assertFalse(estimate(1, 0, 0, 128, documents=True)["meets_target"])

    def test_lean_document_bytes(self):
        # Disposable, reproducible constants only. No live endpoint inputs.
        def sample(salt):
            return bytes((i*73 + i//251 + salt) % 256 for i in range(1040))

        old = bytes.fromhex("0102030405060708")
        new = bytes.fromhex("1122334455667788")
        class Fixture:
            role, profile, session = "alice", PILOT_6, old
            data_hash = ToeplitzHash(sample(19), 1024, 16)
        t = Endpoint._ticket(Fixture(), new, [8, 9, 10], 11, sample(87))
        seed, key, masks = receipt_cut(PILOT_6, b"".join(sample(i)[:1024] for i in (37, 47, 57)))
        parts = receipt_parts(PILOT_6, "alice", old, new, seed)
        z = receipt_tags(PILOT_6, key, masks, parts)
        output = subprocess.check_output(
            ["lake", "env", "lean", "-s", "65536", "--run", "pilot/DocumentVectors.lean"],
            cwd=Path(__file__).resolve().parents[1], timeout=180)
        self.assertTrue(output.decode().splitlines() == [t.hex(), z.hex()])


if __name__ == "__main__":
    unittest.main(verbosity=2)
