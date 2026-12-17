"""Marker 4 integration tests. All roots are owned disposable fixtures."""
from dataclasses import replace
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from controller import Controller, Request, provision_pair
from core import NotReady, StreamPosition
from site_ledger import create_registry
from stream_rules import answer_action, at_least, fence_floor, receive_action
from test_core import junk


class Epoch(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.base = Path(scratch.name)
        self.root = self.base / "pair"
        self.ledger = self.base / "site.sqlite"
        create_registry(self.ledger)

    def new(self, site=False):
        self.registry = self.ledger if site else None
        self.pair = self.provision(self.root, 101)
        self.open()

    def provision(self, root, label):
        return provision_pair(root, "device", "evaluation", label.to_bytes(8, "big"),
                              limit=32, starts=26, sessions=3, registry=self.registry)

    def open(self):
        self.c = Controller(self.root, self.pair, registry=self.registry)
        self.addCleanup(self.c.close)

    def restart(self):
        self.c.close()
        self.open()

    def req(self):
        serial, a, _ = self.c.status()
        return Request(self.pair, "device", "evaluation", a["generation"], serial+1)

    def fill(self, n):
        for _ in range(n):
            frames = self.c.start(self.req())
            ack = self.c.receive(self.req(), frames)
            self.assertTrue(self.c.finish(self.req(), ack))

    def test_device_checkpoints_before_open(self):
        self.new()
        self.fill(5)
        self.c.close()
        old = self.base / "previous"
        shutil.copytree(self.root, old)
        self.open()
        self.c.release(self.req(), (12,))
        self.c.close()
        for role in ("bob", "alice"):
            for ext in ("anchor", "sqlite"):
                filename = role + "-0." + ext
                shutil.copyfile(old / filename, self.root / filename)
            for _ in range(3):
                with self.assertRaises(PermissionError):
                    self.open()
            filename = role + "-0.anchor"
            self.assertTrue((old / filename).read_bytes() == (self.root / filename).read_bytes())

    def test_single_step_rollback(self):
        self.new()
        self.fill(5)
        files = ("alice-0.sqlite", "alice-0.anchor")
        old = self.base / "older"
        old.mkdir()
        for name in files:
            shutil.copyfile(self.root / name, old / name)
        self.c.release(self.req(), (12,))
        self.c.close()
        for name in files:
            shutil.copyfile(old / name, self.root / name)
        with self.assertRaises(PermissionError):
            self.open()

    def test_site_rejects_pair_restore_and_omission(self):
        self.new(True)
        self.fill(5)
        self.c.close()
        old = self.base / "older"
        shutil.copytree(self.root, old)
        self.open()
        self.c.release(self.req(), (12,))
        self.c.close()
        with self.assertRaises(PermissionError):
            Controller(old, self.pair, registry=self.registry)
        with self.assertRaises(PermissionError):
            Controller(old, self.pair)
        with self.assertRaises(PermissionError):
            Controller(self.root, self.pair)
        fresh = self.base / "other.sqlite"
        create_registry(fresh)
        with self.assertRaises(PermissionError):
            Controller(self.root, self.pair, registry=fresh)

    def test_overlap_and_revocation_across_epochs(self):
        self.new(True)
        for start in (99, 100, 101, 102, 103):
            with self.assertRaises(PermissionError):
                self.provision(self.base / ("conflict%d" % start), start)
        self.provision(self.base / "adjacent", 104)
        self.fill(5)
        self.c.release(self.req(), (12,))
        ticket = self.c.offer(self.req())
        self.assertEqual(self.c.rotate(self.req(), ticket), 1)
        self.restart()
        self.fill(5)
        self.c.close()
        old = self.base / "old"
        shutil.copytree(self.root, old)
        self.open()
        self.c.revoke()
        self.c.close()
        with self.assertRaises(PermissionError):
            Controller(old, self.pair, registry=self.registry)

    def test_site_checkpoint_failure_returns_nothing(self):
        import site_ledger
        self.new(True)
        self.fill(6)
        original = site_ledger.witness

        def fail(*args, **kwargs):
            if kwargs.get("publish"):
                raise OSError("fixture interruption")
            return original(*args, **kwargs)

        with patch.object(site_ledger, "witness", fail):
            with self.assertRaises(OSError):
                self.c.release(self.req(), (12,))
        self.restart()
        with self.assertRaises(PermissionError):
            self.c.release(self.req(), (12,))
        self.assertEqual(self.c.release(self.req(), (13,)).request.names, (13,))

    def test_prefix_exact_frames_ack_and_retirement(self):
        self.new(True)
        for n in range(8,12):
            frames = self.c.start(self.req())
            pos = self.c.status()[1]["outstanding"]
            self.assertEqual(pos.name, n)
            with self.assertRaises(NotReady):
                self.c.settle(self.req(), pos)
            self.restart()
            retried = self.c.recover_prefix(self.req())
            self.assertTrue(retried == frames)
            ack = self.c.receive(self.req(), retried)
            self.restart()
            self.assertTrue(self.c.recover_prefix(self.req()) == ack)
            self.assertTrue(self.c.finish(self.req(), ack))
            with self.assertRaises(NotReady):
                self.c.recover_prefix(self.req())
        _, a, b = self.c.status()
        self.assertEqual((a["remaining_starts"], b["remaining_checks"]), (22, 28))
        ticket = self.c.offer(self.req())
        self.c.rotate(self.req(), ticket)
        self.restart()
        self.c.start(self.req())
        pos = self.c.status()[1]["outstanding"]
        with self.assertRaises(NotReady):
            self.c.settle(self.req(), pos, retire_pair=1)
        self.assertEqual(self.c.settle(self.req(), pos, retire_pair=True), "retired")
        self.c.close()
        with self.assertRaises(PermissionError):
            self.open()

    def test_first_answer_only_after_reopen(self):
        self.new()
        frames = self.c.start(self.req())
        ack = self.c.receive(self.req(), frames)
        self.assertFalse(self.c.finish(self.req(), ack[:-1] + bytes([ack[-1] ^ 1])))
        self.restart()
        with self.assertRaises(NotReady):
            self.c.recover_prefix(self.req())
        self.assertFalse(self.c.finish(self.req(), ack))
        self.assertEqual(self.c.status()[1]["whole_blocks"], 0)

    def test_unavailable_control_slot(self):
        self.new()
        self.c.start(self.req())
        self.assertIsNone(self.c.receive(self.req(), junk(8)))
        self.restart()
        with self.assertRaises(NotReady):
            self.c.recover_prefix(self.req())
        with self.assertRaises(NotReady):
            self.c.settle(self.req(), self.c.status()[1]["outstanding"])

    def test_lower_fence_never_lowers_floor(self):
        self.new()
        self.fill(5)
        bob = self.c._b
        bob.fence(StreamPosition(bob.session, 0, 9))
        actual, = bob._ep.db.execute(
            "SELECT value FROM options WHERE name='last_accepted'").fetchone()
        self.assertEqual(actual, 12)

    def test_mismatched_payload_disables_pair(self):
        self.new()
        self.fill(5)
        fetch = self.c._b.fetch_local

        def mismatch(request):
            actual = fetch(request)
            first = actual.keys[0]
            other = first[:-1] + bytes([first[-1] ^ 1])
            return replace(actual, keys=(other,) + actual.keys[1:])

        with patch.object(self.c._b, "fetch_local", mismatch):
            with self.assertRaises(RuntimeError):
                self.c.release(self.req(), (12,))
        self.c.close()
        with self.assertRaises(PermissionError):
            self.open()

    def test_generated_decisions(self):
        for a in (0, 1, 8, 9, 2**31-1, 2**63-1):
            for b in (0, 1, 8, 9, 2**31-1, 2**63-1):
                self.assertEqual(fence_floor(a,b), max(a,b))
                self.assertEqual(at_least(a,b), int(a >= b))
                for left in (0, 1, 2**63-1):
                    for mask in (0,1):
                        for ok in (0,1):
                            charge = 0 if not left else (1 if not mask else 2+ok)
                            self.assertEqual(answer_action(left,mask,ok), charge)
                            self.assertEqual(receive_action(a,left,b,mask,ok),
                                             1 if left and b <= a else charge)


if __name__ == "__main__":
    unittest.main(verbosity=2)
