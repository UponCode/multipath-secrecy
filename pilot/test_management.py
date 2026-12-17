"""Synthetic offline recovery and trusted dispatch tests, including process exits."""
from contextlib import contextmanager
from dataclasses import replace
import os
from pathlib import Path
import secrets
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import oem_pilot as wire
from controller import Controller, Request, provision_pair
from core import Core, NotReady, StreamPosition, create
from test_core import fill, paths


LABEL = (53).to_bytes(8, "big")


def repair(files, **overrides):
    context = dict(role="alice", session=LABEL, depth=0)
    context.update(overrides)
    return wire.recover_stream_anchor(*files, **context)


def interrupt(root, side, point):
    # Disposable subprocess. Exit without closing handles or flushing Python state.
    with Core(*paths(Path(root), side)) as core:
        transaction = wire.transaction
        replace_file = os.replace

        @contextmanager
        def stop(db):
            initial = db.total_changes
            with transaction(db):
                yield
                changed = db.total_changes != initial
                if changed and point == "before":
                    os._exit(73)
            if changed and point == "commit":
                os._exit(73)

        def publish(source, destination):
            if point == "replace":
                os._exit(73)
            replace_file(source, destination)
            if point == "after":
                os._exit(73)

        with patch.object(wire, "transaction", stop), patch.object(os, "replace", publish):
            if side == "alice":
                core.issue_local(1)
            else:
                from core import LocalRequest
                core.fetch_local(LocalRequest(LABEL, 0, (12,)))
    raise RuntimeError("missing interruption")


class Recovery(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)

    def stores(self, tag, size=5):
        directory = self.root / tag
        directory.mkdir()
        seed = secrets.token_bytes(wire.PILOT_6.seed)
        left, right = (paths(directory, side) for side in ("alice", "bob"))
        for side, files in (("alice", left), ("bob", right)):
            create(*files, side, seed, LABEL, limit=20, rotation_starts=20,
                   session_cap=2, stream=True)
        with Core(*left) as a, Core(*right) as b:
            fill(a, b, size)
        return left, right

    def test_interrupted_issuance(self):
        for side in ("alice", "bob"):
            for point in ("before", "commit", "replace", "after"):
                with self.subTest(side=side, point=point):
                    left, right = self.stores(side + point, 6)
                    files = left if side == "alice" else right
                    rc = subprocess.run([sys.executable, "-B", str(Path(__file__).resolve()),
                                         "--interrupt", str(files[0].parent), side, point],
                                        timeout=60).returncode
                    self.assertEqual(rc, 73)
                    if point in ("commit", "replace"):
                        with self.assertRaises(RuntimeError):
                            Core(*files)
                        repair(files, role=side)
                    with self.assertRaises(RuntimeError):
                        repair(files, role=side)
                    with Core(*files) as c:
                        remaining = [n for n, in c._ep.db.execute(
                            "SELECT name FROM chunks WHERE name>=12 ORDER BY name")]
                        self.assertEqual(remaining, [12, 13] if point == "before" else [13])
                        self.assertEqual(c.status()["released_keys"], 0 if point == "before" else 32)
                        if side == "alice":
                            actual = c.issue_local(1)
                        else:
                            from core import LocalRequest
                            actual = c.fetch_local(LocalRequest(LABEL, 0, (remaining[0],)))
                        self.assertEqual(actual.request.names, (remaining[0],))
                        self.assertEqual(len(actual.keys), 32)

    def test_interrupted_open_repair_retry_and_stale_owner(self):
        left, right = self.stores("retry")
        with patch.object(os, "replace", side_effect=OSError):
            with self.assertRaises(OSError):
                Core(*left)
            with self.assertRaises(OSError):
                repair(left)
        target = repair(left)
        with Core(*left) as a:
            rows = a._ep.db.execute("SELECT target FROM stream_repairs ORDER BY seq").fetchall()
            self.assertEqual(rows, [(target,), (target,)])
            with patch.object(wire, "_publish_mark", side_effect=OSError):
                with self.assertRaises(OSError):
                    a.start()
            repair(left)
            with self.assertRaises(RuntimeError):
                a.status()
        with Core(*left) as a, Core(*right) as b:
            pos = a.status()["outstanding"]
            self.assertEqual(pos.name, 13)
            a.settle(b.fence(pos))
            fill(a, b, 1)
            self.assertEqual(a.issue_local(2).request.names, (12, 14))

    def test_reject_wrong_identity_context_and_distance(self):
        left, right = self.stores("identity")
        other, _ = self.stores("other")
        with patch.object(wire, "_publish_mark", side_effect=OSError):
            with self.assertRaises(OSError):
                Core(*left)
        for context in ({"role": "bob"}, {"depth": 1}, {"session": bytes(8)}):
            with self.assertRaises(RuntimeError):
                repair(left, **context)
        good = left[1].read_text(encoding="ascii")
        header, mark = good.rsplit(":", 1)
        for value in (right[1].read_text(), other[1].read_text(), mark, "bad",
                      header + ":" + str(int(mark)-1), header + ":" + str(int(mark)+2)):
            left[1].write_text(value, encoding="ascii")
            with self.assertRaises(RuntimeError):
                repair(left)
            with self.assertRaises(RuntimeError):
                Core(*left)
        left[1].unlink()
        with self.assertRaises(RuntimeError):
            repair(left)
        left[1].write_text(good, encoding="ascii")
        repair(left)

    def test_pre_identity_format_opens_but_cannot_repair(self):
        left, _ = self.stores("old")
        mark = left[1].read_text().rsplit(":", 1)[1]
        db = sqlite3.connect(left[0])
        db.execute("DROP TABLE stream_identity")
        db.execute("DROP TABLE stream_repairs")
        db.close()
        left[1].write_text(mark, encoding="ascii")
        with Core(*left):
            pass
        left[1].write_text(mark, encoding="ascii")
        with self.assertRaises(RuntimeError):
            repair(left)
        with self.assertRaises(RuntimeError):
            Core(*left)


class Dispatch(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name) / "pair"
        self.pair = provision_pair(self.root, "app", "test", LABEL,
                                   limit=24, starts=20, sessions=3)
        self.connect()

    def connect(self):
        self.c = Controller(self.root, self.pair)
        self.addCleanup(self.c.close)

    def req(self):
        serial, status, _ = self.c.status()
        return Request(self.pair, "app", "test", status["generation"], serial+1)

    def exchange(self, count):
        for _ in range(count):
            frames = self.c.start(self.req())
            ack = self.c.receive(self.req(), frames)
            self.assertTrue(self.c.finish(self.req(), ack))

    def snapshot(self):
        def state(core):
            db = core._ep.db
            return (core.status(), dict(db.execute("SELECT name,value FROM options")),
                    tuple(db.execute("SELECT name FROM chunks ORDER BY name")))
        return state(self.c._a), state(self.c._b)

    def denied(self, op):
        old = self.snapshot()
        with self.assertRaises(PermissionError):
            op()
        self.assertEqual(self.snapshot(), old)

    def test_uncredited_and_replayed_release(self):
        self.exchange(4)
        frames = self.c.start(self.req())
        ack = self.c.receive(self.req(), frames)
        pos = self.c.status()[1]["outstanding"]
        self.c.settle(self.req(), pos)
        self.assertFalse(self.c.finish(self.req(), ack))
        self.exchange(1)
        self.denied(lambda: self.c.release(self.req(), (12,)))
        token = self.req()
        self.assertEqual(self.c.release(token, (13,)).request.names, (13,))
        self.c.close()
        self.connect()
        self.denied(lambda: self.c.release(token, (13,)))
        self.denied(lambda: self.c.release(self.req(), (13,)))
        self.assertEqual(self.c.status()[2]["application_blocks"], 1)

    def test_identity_replay_revocation_and_barrier(self):
        self.exchange(4)
        high = StreamPosition(LABEL, 0, 2**31-1)
        self.denied(lambda: self.c.settle(self.req(), high))
        self.c.start(self.req())
        pos = self.c.status()[1]["outstanding"]
        for p in (high, replace(pos, generation=1), replace(pos, name=13)):
            self.denied(lambda: self.c.settle(self.req(), p))
        for key, value in (("pair", "wrong"), ("client", "other"), ("purpose", "other"),
                           ("epoch", 1), ("epoch", False), ("serial", 1)):
            self.denied(lambda: self.c.settle(replace(self.req(), **{key: value}), pos))
        token = self.req()
        self.c.settle(token, pos)
        self.denied(lambda: self.c.settle(token, pos))
        self.c.revoke()
        self.denied(lambda: self.c.start(self.req()))
        self.c.close()
        with self.assertRaises(PermissionError):
            self.connect()

    def test_pins_even_for_equal_labels(self):
        self.c.close()
        other = self.root.parent / "synthetic"
        with self.assertRaises(PermissionError):
            Controller(self.root, "wrong")
        # Same-label configuration error in an isolated fixture.
        provision_pair(other, "app", "test", LABEL, limit=24, starts=20, sessions=3)
        for suffix in (".sqlite", ".anchor"):
            filename = "bob-0" + suffix
            (self.root / filename).write_bytes((other / filename).read_bytes())
        with self.assertRaises(PermissionError):
            self.connect()

    def test_only_bound_ticket_reaches_receiver(self):
        other = self.root.parent / "other"
        pair = provision_pair(other, "app", "test", (70).to_bytes(8, "big"),
                              limit=24, starts=20, sessions=3)
        with Controller(other, pair) as alt:
            fill(alt._a, alt._b, 4)
            foreign = alt.offer(Request(pair, "app", "test", 0, 1))
        self.exchange(4)
        with patch.object(self.c._b, "take_rotation", side_effect=AssertionError):
            self.denied(lambda: self.c.rotate(self.req(), foreign))
            ticket = self.c.offer(self.req())
            self.denied(lambda: self.c.rotate(self.req(), foreign))
            bad = ticket[:-1] + bytes([ticket[-1] ^ 1])
            self.denied(lambda: self.c.rotate(self.req(), bad))
        self.c.close()
        self.connect()
        self.assertTrue(self.c.offer(self.req()) == ticket)
        with self.assertRaises(NotReady):
            self.c.receive(self.req(), ())
        self.assertEqual(self.c.rotate(self.req(), ticket), 1)
        self.c.close()
        self.connect()
        self.denied(lambda: self.c.start(replace(self.req(), epoch=0)))
        self.denied(lambda: self.c.rotate(self.req(), ticket))
        self.exchange(5)
        self.assertEqual(len(self.c.release(self.req(), (12,)).keys), 32)

    def test_no_partial_result_on_fetch_interruption(self):
        self.exchange(6)
        token = self.req()
        with patch.object(self.c._b, "fetch_local", side_effect=OSError):
            with self.assertRaises(OSError):
                self.c.release(token, (12,))
        self.c.close()
        self.connect()
        self.denied(lambda: self.c.release(token, (12,)))
        self.denied(lambda: self.c.release(self.req(), (12,)))
        self.assertEqual(self.c.release(self.req(), (13,)).request.names, (13,))

    def test_missing_peer_block_disables_pair(self):
        self.exchange(5)
        with patch.object(self.c._b, "fetch_local", return_value=None):
            with self.assertRaises(RuntimeError):
                self.c.release(self.req(), (12,))
        self.denied(lambda: self.c.start(self.req()))
        self.c.close()
        with self.assertRaises(PermissionError):
            self.connect()

    def test_resume_after_persisted_take(self):
        self.exchange(4)
        ticket = self.c.offer(self.req())
        with patch.object(Core, "activate", side_effect=OSError):
            with self.assertRaises(OSError):
                self.c.rotate(self.req(), ticket)
        self.c.close()
        self.connect()
        self.assertEqual(self.c.rotate(self.req(), ticket), 1)
        self.c.close()
        self.connect()
        self.exchange(1)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--interrupt"]:
        interrupt(*sys.argv[2:])
    else:
        unittest.main(verbosity=2)
