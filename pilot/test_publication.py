"""Synthetic policy, retirement and storage regression tests."""
from dataclasses import replace
import shutil
import sqlite3
from unittest.mock import patch
import unittest

from controller import Controller
from core import NotReady, Fence
import site_ledger
from test_epoch import Epoch as _Fixture


class Publication(unittest.TestCase):
    setUp = _Fixture.setUp
    new = _Fixture.new
    provision = _Fixture.provision
    open = _Fixture.open
    restart = _Fixture.restart
    req = _Fixture.req
    fill = _Fixture.fill

    def test_unavailable_revocation(self):
        self.new(True)
        previous = self.base / "previous"
        shutil.copytree(self.root, previous)
        with patch.object(site_ledger, "witness", side_effect=sqlite3.OperationalError):
            with self.assertRaisesRegex(RuntimeError, "locally revoked"):
                self.c.revoke()
            self.assertEqual(self.c._row()[5], 1)
            self.c.close()
            with self.assertRaises(PermissionError):
                self.open()
        with self.assertRaises(PermissionError):
            self.open()
        with self.assertRaises(PermissionError):
            Controller(previous, self.pair, registry=self.registry)
        self.assertEqual(self.read_site()[0], 1)

    def read_site(self):
        db = sqlite3.connect(self.registry)
        try:
            return db.execute("SELECT revoked,epoch,serial,sender,receiver FROM ranges "
                              "WHERE pair=?", (self.pair,)).fetchone()
        finally:
            db.close()

    def test_automatic_failure_preserves_reason(self):
        self.new(True)
        self.fill(5)
        direct = site_ledger.witness

        def unavailable(*args, **kw):
            if kw.get("revoke"):
                raise sqlite3.OperationalError
            return direct(*args, **kw)

        with patch.object(site_ledger, "witness", unavailable), patch.object(
                self.c._b, "fetch_local", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "unmatched issue.*locally revoked"):
                self.c.release(self.req(), (12,))
        self.c.close()
        with self.assertRaises(PermissionError):
            self.open()
        self.assertEqual(self.read_site()[0], 1)

    def test_owner_changes_between_authorization_and_publication(self):
        self.new(True)
        self.fill(5)
        root = self.base / "copy"
        issue = self.c._a.issue_local
        handles = []

        def interleave(count):
            shutil.copytree(self.root, root)
            other = Controller(root, self.pair, registry=self.registry)
            handles.append(other)
            self.addCleanup(other.close)
            return issue(count)

        with patch.object(self.c._a, "issue_local", interleave):
            with self.assertRaises(PermissionError):
                self.c.release(self.req(), (12,))
        with self.assertRaises(PermissionError):
            self.c.start(self.req())
        self.c = handles[0]
        self.assertEqual(self.c.release(self.req(), (12,)).request.names, (12,))

    def test_site_independent_limits(self):
        self.new(True)
        self.fill(1)
        _, epoch, serial, a, b = self.read_site()
        for e, s, x, y in ((epoch,serial-1,a,b),(epoch,serial,a-1,b),(epoch,serial,a,b-1)):
            with self.assertRaises(PermissionError):
                site_ledger.witness(self.registry,self.pair,e,s,(x,y),owner=self.c._owner,
                                    expected=(self.c._stamp,))
        self.c.revoke()
        with self.assertRaises(PermissionError):
            site_ledger.witness(self.registry,self.pair,epoch,serial,(a,b),owner=self.c._owner,
                                expected=(self.c._stamp,))

    def test_settlement_marks_and_control_guard(self):
        self.new(True)
        self.c.start(self.req())
        pos = self.c.status()[1]["outstanding"]
        with self.assertRaises(NotReady):
            self.c._a.settle(Fence(pos))
        self.assertEqual(self.c.status()[1]["outstanding"], pos)
        self.assertTrue(self.c._a.finish(self.c._b.receive(self.c.recover_prefix(self.req()))))
        self.fill(3)
        self.c.start(self.req())
        self.c.settle(self.req(), self.c.status()[1]["outstanding"])
        actual = self.c._a._ep.mark, self.c._b._ep.mark
        self.assertEqual(self.c._floor(), actual)
        self.assertEqual(self.read_site()[3:], actual)

    def test_rotation_removes_saved_replies(self):
        self.new(True)
        self.fill(4)
        db = self.c._b._ep.db
        self.assertEqual(db.execute("SELECT count(*) FROM recovery").fetchone(), (4,))
        ticket = self.c.offer(self.req())
        self.c.rotate(self.req(),ticket)
        self.assertEqual(db.execute("SELECT count(*) FROM recovery").fetchone(), (0,))
        with self.assertRaises(PermissionError):
            site_ledger.witness(self.registry,self.pair,0,self.c.status()[0],(999,999),
                                owner=self.c._owner, expected=(self.c._stamp,))

    def test_stale_copy_can_revoke(self):
        self.new(True)
        self.fill(4)
        old = self.c
        other = self.base / "current"
        shutil.copytree(self.root, other)
        with Controller(other, self.pair, registry=self.registry) as current:
            self.c = current
            ticket = current.offer(self.req())
            current.rotate(self.req(), ticket)
        old.revoke()
        self.assertEqual(self.read_site()[0], 1)
        with self.assertRaises(PermissionError):
            Controller(other, self.pair, registry=self.registry)

    def test_authorize_before_local_change(self):
        self.new(True)
        req = self.req()
        before = self.c.status()
        with patch.object(site_ledger, "witness", side_effect=OSError):
            with self.assertRaises(OSError):
                self.c.start(req)
        self.assertEqual(self.c.status(), before)
        self.assertTrue(self.c.start(req))

    def test_local_write_failure(self):
        self.new(True)
        req = self.req()
        self.c._policy.execute("PRAGMA query_only=ON")
        with self.assertRaisesRegex(RuntimeError, "local revocation unconfirmed, site revoked"):
            self.c.revoke()
        self.c._policy.execute("PRAGMA query_only=OFF")
        self.assertEqual(self.read_site()[0], 1)
        with self.assertRaisesRegex(PermissionError, "disabled"):
            self.c.start(req)
        self.c.revoke()
        self.assertEqual(self.c._row()[5], 1)

    def test_both_writes_fail_and_retry(self):
        self.new(True)
        req = self.req()
        self.c._policy.execute("PRAGMA query_only=ON")
        with patch.object(site_ledger, "witness", side_effect=OSError):
            with self.assertRaisesRegex(RuntimeError, "unconfirmed, site update pending"):
                self.c.revoke()
        self.c._policy.execute("PRAGMA query_only=OFF")
        with self.assertRaisesRegex(PermissionError, "disabled"):
            self.c.start(req)
        self.c.revoke()
        self.assertEqual(self.read_site()[0], 1)

    def test_site_history_at_equal_point(self):
        self.new(True)
        point = self.read_site()
        expected = self.c._history()
        self.restart()
        _, e, s, a, b = self.read_site()
        self.assertEqual(point[1:3], (e, s))
        with self.assertRaisesRegex(PermissionError, "different site history"):
            site_ledger.witness(self.registry, self.pair, e, s, (a,b), claim=True,
                                owner="stale", expected=expected)

    def test_recovery_on_either_side_of_site_commit(self):
        self.new(True)
        self.fill(7)
        real = site_ledger.witness
        for committed, name in ((False, 12), (True, 13)):
            def interrupt(*args, **kw):
                if kw.get("publish"):
                    if committed:
                        real(*args, **kw)
                    raise OSError("lost response")
                return real(*args, **kw)
            with patch.object(site_ledger, "witness", interrupt):
                with self.assertRaises(OSError):
                    self.c.release(self.req(), (name,))
            self.restart()
            with self.assertRaises(PermissionError):
                self.c.release(self.req(), (name,))
        self.assertEqual(self.c.release(self.req(), (14,)).request.names, (14,))

    def test_spent_conflict_is_atomic(self):
        self.new(True)
        self.fill(6)
        self.c.release(self.req(), (12,))
        _, e, s, a, b = self.read_site()
        for names in ((13,12), (13,13)):
            with self.assertRaisesRegex(PermissionError, "already published"):
                site_ledger.witness(self.registry, self.pair, e, s, (a,b), publish=True,
                                    owner=self.c._owner, expected=(self.c._stamp,),
                                    successor="denied", names=names, label=self.c._label)
        self.assertEqual(self.c.release(self.req(), (13,)).request.names, (13,))

    def test_wrong_label_cannot_spend(self):
        self.new(True)
        self.fill(5)
        _, epoch, serial, a, b = self.read_site()
        for label in (None, b"", (102).to_bytes(8, "big")):
            with self.assertRaisesRegex(PermissionError, "release label"):
                site_ledger.witness(self.registry, self.pair, epoch, serial, (a, b),
                                    publish=True, owner=self.c._owner, expected=(self.c._stamp,),
                                    successor="ignored", names=(12,), label=label)
        self.assertEqual(len(self.c.release(self.req(), (12,)).identifiers), 32)

    def test_public_identifiers_across_adjacent_ranges(self):
        self.new(True)
        self.fill(6)
        first = self.c.release(self.req(), (12, 13))
        self.assertEqual(first.identifiers, tuple(
            "%016x-%08x-%02x" % (101, n, j) for n in (12, 13) for j in range(32)))
        self.c.close()
        self.root = self.base / "second"
        self.pair = self.provision(self.root, 104)
        self.open()
        self.fill(5)
        second = self.c.release(self.req(), (12,))
        self.assertTrue(set(first.identifiers).isdisjoint(second.identifiers))
        self.assertEqual(second.identifiers[-1], "0000000000000068-0000000c-1f")

    def test_match_contract(self):
        self.new(True)
        self.fill(5)
        batch = self.c.release(self.req(), (12,))
        self.assertTrue(self.c._matches(batch, (12,)))
        def request(**changes):
            return replace(batch, request=replace(batch.request, **changes))
        for item in (None, request(session=bytes(8)), request(generation=False),
                     request(generation=1), request(names=(13,)), request(names=(12.0,)),
                     replace(batch, keys=batch.keys[:-1]),
                     replace(batch, keys=(bytes(31),) + batch.keys[1:]),
                     replace(batch, identifiers=batch.identifiers[::-1])):
            self.assertFalse(self.c._matches(item, (12,)))

    def test_wrong_sender_identifiers(self):
        self.new(True)
        self.fill(5)
        issue = self.c._a.issue_local
        def wrong(count):
            actual = issue(count)
            return replace(actual, identifiers=actual.identifiers[::-1])
        with patch.object(self.c._a, "issue_local", wrong), patch.object(
                self.c._b, "fetch_local") as fetch:
            with self.assertRaisesRegex(RuntimeError, "unexpected issue"):
                self.c.release(self.req(), (12,))
            fetch.assert_not_called()
        self.assertEqual(self.read_site()[0], 1)

    def test_receiver_request_is_bound(self):
        self.new(True)
        self.fill(5)
        fetch = self.c._b.fetch_local
        def wrong(request):
            return replace(fetch(request), request=replace(request, generation=1))
        with patch.object(self.c._b, "fetch_local", wrong):
            with self.assertRaisesRegex(RuntimeError, "unmatched issue"):
                self.c.release(self.req(), (12,))
        self.assertEqual(self.read_site()[0], 1)

    def test_secure_delete_and_no_literal_in_main_file(self):
        self.new(True)
        self.fill(5)
        self.restart()
        for db in (self.c._a._ep.db, self.c._b._ep.db, self.c._policy):
            self.assertEqual(db.execute("PRAGMA secure_delete").fetchone(), (1,))
        batch = self.c.release(self.req(), (12,))
        self.c.close()
        for role in ("alice", "bob"):
            data = (self.root / (role + "-0.sqlite")).read_bytes()
            self.assertFalse(any(k in data for k in batch.keys))


if __name__ == "__main__":
    del _Fixture
    unittest.main(verbosity=2)
