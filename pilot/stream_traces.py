"""Seeded marker 4 differential schedules. Synthetic state only, no keys in logs.

Reference transcribed from the admission gate and slot rules, independent of SQL.
The scale run uses actual Core operations on private in-memory SQLite connections.
Disk publication faults are also exercised separately by test_management.py.
"""
import argparse
import hashlib
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack
from pathlib import Path
import random
import secrets
import sqlite3
import tempfile
from unittest.mock import patch

import oem_pilot as wire
from core import Core, NotReady, create
from test_core import paths, junk, fill


CAP = 10
LABEL = (71).to_bytes(8, "big")
ROLES = ("alice", "bob")


class Reference:
    """Names only. The fixture classifies honest deliveries and nonmatching inputs."""

    def __init__(self, prefix):
        self.masks = [set(range(8, 16)) for _ in ROLES]
        self.credits = [set(), set()]
        self.floor = 0
        self.left = self.answers = self.starts = CAP - prefix
        self.wait = self.live = 0
        for i in range(8, 8 + prefix):
            self.floor = i
            for side in (0, 1):
                self.masks[side].remove(i)
                self.grant(side, i)

    def grant(self, side, name):
        self.masks[side].update((2*name, 2*name+1))
        self.credits[side].add(name)

    def step(self, event, name):
        if event == "start":
            if self.wait or len(self.credits[0] & {8, 9, 10, 11}) < min(4, CAP-self.starts):
                return "blocked"
            if not self.starts or not self.answers:
                return "limit"
            if not self.masks[0]:
                return "blocked"
            self.wait = self.live = min(self.masks[0])
            self.masks[0].remove(self.wait)
            self.starts -= 1
            return self.wait
        if event in ("deliver", "duplicate", "noise"):
            if not self.left:
                return "limit"
            self.left -= 1
            if name <= self.floor or name not in self.masks[1]:
                return False
            self.masks[1].remove(name)
            if event == "noise":
                return False
            self.grant(1, name)
            self.floor = name
            return True
        if event in ("ack", "incorrect"):
            if not self.answers:
                return "limit"
            self.answers -= 1
            if self.live != name:
                return False
            self.live = 0
            if event == "incorrect":
                return False
            self.grant(0, name)
            self.wait = 0
            return True
        if event == "fence":
            self.floor = max(self.floor, name)
        elif event == "settle":
            self.wait = self.live = 0
        elif event == "ticket":
            return "blocked"
        elif event == "reopen" and name == 0:
            self.live = 0
        return None

    def state(self):
        return (self.floor, self.left, self.answers, self.starts, self.wait,
                {self.live} if self.live else set(), *self.masks, *self.credits)


class Cut(Exception):
    pass


class Connection(sqlite3.Connection):
    cut = None

    def commit(self):
        if self.cut and self.total_changes == self.initial:
            return super().commit()
        if self.cut == "before":
            self.cut = None
            raise Cut
        super().commit()
        if self.cut == "commit":
            self.cut = None
            raise Cut


class Bench:
    def __init__(self, root, stack, managed=False):
        self.managed = managed
        self.files = [paths(root, role) for role in ROLES]
        self.marks = {}
        self.seed = secrets.token_bytes(wire.PILOT_6.seed)
        connect = sqlite3.connect
        self.memory = {}
        self.copies = {}
        for i, (store, anchor) in enumerate(self.files):
            create(store, anchor, ROLES[i], self.seed, LABEL, limit=CAP,
                   rotation_starts=CAP, session_cap=2, stream=True, managed=managed)
            uri = store.resolve().as_uri() + "?mode=rw"
            alias = "file:bench%d?mode=memory&cache=shared" % i
            self.memory[uri] = alias
            keeper = connect(alias, uri=True)
            stack.callback(keeper.close)
            disk = connect(store)
            disk.backup(keeper)
            disk.close()
            self.marks[anchor] = anchor.read_text(encoding="ascii")

        def memory(location, **kwargs):
            return connect(self.memory[location], factory=Connection, **kwargs)

        def publish(path, identity, mark):
            if self.fault == "replace":
                raise Cut
            self.marks[path] = wire._anchor_text(identity, mark)
            if self.fault == "after":
                raise Cut

        self.fault = None
        stack.enter_context(patch.object(sqlite3, "connect", memory))
        stack.enter_context(patch.object(wire, "_publish_mark", publish))
        # Avoid real file lookups for these two synthetic paths only.
        fixed = {store: store.resolve() for store, _ in self.files}
        resolve, read = Path.resolve, Path.read_text
        stack.enter_context(patch.object(Path, "resolve", lambda p, **kw:
                                         fixed[p] if p in fixed else resolve(p, **kw)))
        stack.enter_context(patch.object(Path, "read_text", lambda p, **kw:
                                         self.marks[p] if p in self.marks else read(p, **kw)))
        self.handles = [Core(*f) for f in self.files]
        stack.callback(self.close)
        for prefix in range(5):
            if prefix:
                fill(*self.handles, 1)
            for i, core in enumerate(self.handles):
                snap = connect(":memory:")
                stack.callback(snap.close)
                core._ep.db.backup(snap)
                self.copies[prefix, i] = snap, core._ep.mark, core._ep.generation

    def close(self):
        for h in self.handles:
            h.close()

    def reset(self, prefix):
        for i, h in enumerate(self.handles):
            ep = h._ep
            snap, ep.mark, ep.generation = self.copies[prefix, i]
            snap.backup(ep.db)
            ep._write_anchor()
            ep.pending.clear()
        self.frames, self.acks = {}, {}
        self.barrier = None

    def reopen(self, side):
        self.handles[side].close()
        self.handles[side] = Core(*self.files[side])

    def state(self):
        a, b = (c._ep for c in self.handles)
        floor, = b.db.execute("SELECT value FROM options WHERE name='last_accepted'").fetchone()
        left, = b.db.execute("SELECT max_checks-checks FROM limits").fetchone()
        answers, = a.db.execute("SELECT max_answers-answers FROM limits").fetchone()
        opts = dict(a.db.execute("SELECT name,value FROM options WHERE name IN "
                                 "('starts','outstanding')"))
        sets = [{i for i, in ep.db.execute("SELECT name FROM " + t)}
                for t in ("masks", "chunks") for ep in (a, b)]
        return (floor, left, answers, CAP-opts["starts"], opts["outstanding"],
                set(a.pending), *sets)

    def execute(self, event, name):
        a, b = self.handles
        if event == "start":
            frame = a.start()
            n = int.from_bytes(frame[0][:4], "big")
            self.frames[n] = frame
            return n
        if event in ("deliver", "duplicate", "noise"):
            ack = b.receive(junk(name) if event == "noise" else self.frames[name])
            if ack is not None:
                self.acks[name] = ack
            return ack is not None
        if event == "ack":
            return a.finish(self.acks[name])
        if event == "incorrect":
            return a.finish(wire.wire_id(name) + bytes(16))
        if event == "fence":
            self.barrier = b.fence(a.status()["outstanding"])
        if event == "settle":
            a.settle(self.barrier)
            self.barrier = None
        if event == "ticket":
            b.take_rotation(wire.wire_id(11) + bytes(1040), *self.files[1])
        if event == "reopen":
            self.reopen(name)

    def run(self, rng, index, stats):
        prefix = rng.choice((0, 1, 2, 3, 4, 4, 4, 4, 4, 4))
        self.reset(prefix)
        ref = Reference(prefix)
        if ref.state() != self.state():
            raise RuntimeError("prefix mismatch")
        history = []
        for _ in range(rng.randrange(12, 22)):
            wait = ref.wait
            options = [("start", 0), ("ticket", 11), ("reopen", rng.randrange(2)),
                       ("noise", rng.randrange(8, 24)), ("noise", rng.randrange(30, 1000))]
            if wait:
                options += [("fence", wait)] * 2 + [("incorrect", wait), ("noise", wait)]
                if wait in self.frames:
                    options += [("deliver", wait)] * 6
                if wait in self.acks:
                    options += [("ack", wait)] * 9
            else:
                options += [("start", 0)] * 6
            if self.frames:
                options.append(("duplicate", rng.choice(tuple(self.frames))))
            if self.acks:
                options.append(("ack", rng.choice(tuple(self.acks))))
            if self.barrier and self.barrier.position.name == wait:
                options = [("settle", wait)] * 4 + [("reopen", rng.randrange(2)),
                                                   ("noise", wait), ("fence", wait)]
                if wait in self.frames:
                    options.append(("duplicate", wait))
            event, name = rng.choice(options)
            side = int(event in ("deliver", "duplicate", "noise", "fence"))
            fault = None
            if event not in ("ticket", "reopen") and rng.randrange(12) == 0:
                fault = rng.choice(("before", "commit", "replace", "after"))
            ep = self.handles[side]._ep
            ep.db.cut = self.fault = fault
            ep.db.initial = ep.db.total_changes
            cut = False
            try:
                result = self.execute(event, name)
            except NotReady:
                result = "blocked"
            except wire.SessionLimit:
                result = "limit"
            except Cut:
                cut = True
                result = None
            finally:
                ep.db.cut = self.fault = None
            stats[event] += 1
            if cut:
                stats["cut_" + fault] += 1
                if fault in ("commit", "replace"):
                    wire.recover_stream_anchor(*self.files[side], role=ROLES[side],
                                               session=LABEL, depth=0)
                self.reopen(side)
            if self.managed and event == "settle" and name < 12:
                expected = "blocked"
            elif self.managed and event == "reopen" and name == 0 and ref.live < 12:
                expected = None
            else:
                expected = None if cut and fault == "before" else ref.step(event, name)
            if cut and side == 0 and not (self.managed and ref.live < 12):
                ref.live = 0
            history.append((event, name, fault if cut else None))
            state = self.state()
            if (not cut and result != expected) or state != ref.state():
                raise RuntimeError((index, prefix, history, expected, result, ref.state(), state))
        return (prefix, tuple(history))


def batch(spec):
    seed, count = spec
    rng, stats, seen = random.Random(seed), Counter(), set()
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        bench = Bench(Path(tmp), stack)
        for i in range(count):
            history = bench.run(rng, i, stats)
            seen.add(hashlib.sha256(repr(history).encode()).digest())
    return stats, seen


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--count", type=int, default=100000)
    parser.add_argument("--seed", type=int, default=15122026)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.count <= 0 or not 1 <= args.jobs <= 16:
        parser.error("positive count and 1 to 16 workers required")
    specs = [(args.seed+i//2500, min(2500, args.count-i)) for i in range(0, args.count, 2500)]
    stats, seen = Counter(), set()
    with ExitStack() as stack:
        run = map if args.jobs == 1 else stack.enter_context(ProcessPoolExecutor(args.jobs)).map
        for counts, hashes in run(batch, specs):
            stats.update(counts)
            seen.update(hashes)
            print("distinct", len(seen), flush=True)
    attempts = args.count
    for extra in range(32):
        if len(seen) == args.count:
            break
        needed = args.count - len(seen)
        counts, hashes = batch((args.seed + len(specs) + extra, needed))
        stats.update(counts)
        seen.update(hashes)
        attempts += needed
    print("seed", args.seed, "distinct", len(seen), "replacements", attempts - args.count,
          "counts including repeats", dict(sorted(stats.items())))
    if len(seen) < args.count:
        raise RuntimeError("insufficient distinct traces after replenishment")


if __name__ == "__main__":
    main()
