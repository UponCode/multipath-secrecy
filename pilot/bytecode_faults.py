"""Failures at every disk operation of the Python controller, for `check_bytecode.py`.

`World` of the Lean model takes one decision for every operation on a disk. Here the same operations
of the real program take their decisions from a list of letters (`plan`):

  .  nothing          r  refused: raises before any effect    l  late: raises after the effect
  d  process lost before the effect                           D  process lost after the effect

A statement inside a database and a read have no effect to report late; `l` acts there as `r`, and
`D` as `d`. A lost process does nothing any more: every later operation raises `Lost`, open
transactions are rolled back and the controller object is dropped.

The operations of a frozen function (`host_table.LOCKED`) count as the contract of that function
says (`proofs/BCRun/Prim.lean`): one for `_row`, `_record`, `_tables`, `_whole`, `_held_secret`,
`inventory`, `_anchor_id`, `_read_mark`, `_publish_mark`, `peek` and `_open`. A failure between two
operations inside such a function is not tried. `write_durably` (the file, its text) and `move_once`
(the new name, the old one) are two operations each, so they are replaced: the real `write_durably`
has no place between its two for a failure of this program, and the real `move_once` is one rename on
Windows. The real ones run in the scripts without failures only.

`Endpoint._tables` is replaced as well, except with `F.real`. The model does not tell a missing table
from an empty one: `_sweep` of a store without the table `intent` returns at once, while the model
asks for the row and for the record first and finds neither, two decisions more. So the table is made
before it is looked for. With `F.real` the real `_tables` runs, and `F.model`, the list of decisions
for the model, gets the two decisions `none` at this place.
"""
from collections import Counter
import os
from pathlib import Path
import sqlite3
import sys
from types import SimpleNamespace

import controller
import core
import oem_pilot
import site_ledger


class Lost(BaseException):
    """The process does not exist any more."""


MANY = 500      # more decisions than any command takes


class Faults:
    def __init__(self):
        self.dead, self.active, self.quiet, self.open, self.real = False, False, 0, [], False
        self.used = Counter()       # the decisions of all commands
        # (kind, k, letter): the decision for operation number k of a kind in the command: "look" at a
        # file, "change" one, set the "mark" of the anchor, or "sql". `hit`: there was such an operation.
        # `reached`: which function has asked for which operation on a file.
        self.aim, self.reached = None, Counter()
        self.begin("")
        self.active = False

    def begin(self, plan):
        """A command. `plan`: the decisions that are left; `taken`: those that the program has taken;
        `model`: the same for the model; `effects`: which operations have an effect to report late."""
        self.plan, self.dead, self.active, self.quiet = plan + "." * MANY, False, True, 0
        self.taken, self.model, self.effects, self.seen, self.hit = "", "", [], Counter(), False

    def end(self):
        """Close what a lost process had open."""
        self.active = False
        if self.dead:
            for db in self.open:
                db.close()
            self.open = []
        return self.dead

    def decide(self, kind, effect):
        """The next letter of the plan, or the one that the aim says."""
        x, self.plan = self.plan[0], self.plan[1:]
        if self.aim and self.aim[:2] == (kind, self.seen[kind]):
            x, self.hit = self.aim[2], True
        self.seen[kind] += 1
        self.used[x] += 1
        self.taken += x
        self.model += x
        self.effects.append(effect)
        return x

    def take(self, error, before=None, effect=None, kind=None):
        """One operation. `before` raises if the operation is impossible; `effect` is its effect."""
        if not self.active or self.quiet:
            if before:
                before()
            return effect() if effect else None
        if self.dead:
            raise Lost()
        x = self.decide(kind or ("change" if error is OSError else "sql"), True)
        if x == "r" or x == "l" and kind == "mark":     # an error leaves the old mark in place
            raise error("injected")
        if x == "d":
            self.dead = True
            raise Lost()
        if x == "D":
            self.dead = True
            try:
                self.quietly(effect)
            except Exception:
                pass
            raise Lost()
        out = self.quietly(effect)
        if x == "l":
            if hasattr(out, "close"):       # a file whose `open` has failed is not open
                out.close()
            raise error("injected late")
        return out

    def quietly(self, f):
        self.quiet += 1
        try:
            return f()
        finally:
            self.quiet -= 1

    def plain(self, error, f):
        """An operation without a lasting effect of its own."""
        if not self.active or self.quiet:
            return f()
        if self.dead:
            raise Lost()
        x = self.decide("look" if error is OSError else "sql", False)
        if x in "rl":
            raise error("injected")
        if x in "dD":
            self.dead = True
            raise Lost()
        return self.quietly(f)


F = Faults()


class Connection(sqlite3.Connection):
    def execute(self, *args):
        return F.plain(sqlite3.OperationalError, lambda: sqlite3.Connection.execute(self, *args))

    def executemany(self, text, rows):
        # The rows are made before the statement, as in the contract.
        rows = list(rows) if F.active and not F.quiet else rows
        return F.plain(sqlite3.OperationalError, lambda: sqlite3.Connection.executemany(self, text, rows))

    def commit(self):
        return F.take(sqlite3.OperationalError, effect=lambda: sqlite3.Connection.commit(self))


def connect(*args, **kw):
    db = F.plain(sqlite3.OperationalError,
                 lambda: sqlite3.connect(*args, factory=Connection, **kw))
    F.open.append(db)
    return db


def once(error, f):
    """A frozen function that is one operation."""
    def call(*args, **kw):
        return F.plain(error, lambda: f(*args, **kw))
    return call


# Which table a caller of `_tables` looks for.
LOOKED_FOR = {"_sweep": "intent", "open_with_receipt": "opening", "abandon": "opening"}


def tables(f):
    """`Endpoint._tables`, see above."""
    def call(self):
        def go():
            if not F.real:
                sqlite3.Connection.execute(self.db, "CREATE TABLE IF NOT EXISTS intent (id INTEGER PRIMARY KEY"
                                           " CHECK(id=1), new_store TEXT NOT NULL, new_anchor TEXT)")
            return f(self)
        counted, caller = F.active and not F.quiet, sys._getframe(1).f_code.co_name
        found = F.plain(sqlite3.OperationalError, go)
        if counted and LOOKED_FOR[caller] not in found:
            assert caller == "_sweep", "a store without the table `opening`"
            F.model += ".."
        return found
    return call


def publish_mark(f):
    def call(*args):
        return F.take(OSError, effect=lambda: f(*args), kind="mark")
    return call


def write_durably(path, text):
    path = Path(path)

    def create():
        with path.open("x"):
            pass

    def fill():
        with path.open("w", encoding="ascii") as handle:
            handle.write(text)
    F.take(OSError, effect=create)
    F.take(OSError, effect=fill)


def move_once(source, target):
    # The POSIX branch. A rename on Windows is one operation and gives the last state only.
    F.take(OSError, effect=lambda: os.link(str(source), str(target)))
    F.take(OSError, effect=lambda: os.unlink(str(source)))


def install():
    proxy = SimpleNamespace(connect=connect, Error=sqlite3.Error, IntegrityError=sqlite3.IntegrityError,
                            OperationalError=sqlite3.OperationalError)
    for module in (oem_pilot, controller, site_ledger):
        module.sqlite3 = proxy
    sql, E = sqlite3.OperationalError, oem_pilot.Endpoint
    for name in ("_record", "_whole", "_held_secret"):
        setattr(E, name, once(sql, getattr(E, name)))
    E._tables = tables(E._tables)
    core._Store.inventory = once(sql, core._Store.inventory)
    controller.Controller._row = once(sql, controller.Controller._row)
    oem_pilot._anchor_id = once(sql, oem_pilot._anchor_id)
    oem_pilot._read_mark = once(RuntimeError, oem_pilot._read_mark)
    oem_pilot._publish_mark = publish_mark(oem_pilot._publish_mark)
    oem_pilot.peek = once(sql, oem_pilot.peek)
    oem_pilot.write_durably, oem_pilot.move_once = write_durably, move_once
    site_ledger._open = once(sql, site_ledger._open)
    kinds = {"exists": F.plain, "samefile": F.plain}
    for name in ("exists", "samefile", "unlink", "mkdir", "open"):
        setattr(Path, name, disk(getattr(Path, name), kinds.get(name, F.take)))


def disk(f, kind):
    names = {oem_pilot.__file__, controller.__file__, core.__file__, site_ledger.__file__}

    def call(self, *args, **kw):
        caller = sys._getframe(1).f_code
        if not F.active or F.quiet or caller.co_filename not in names:
            return f(self, *args, **kw)
        if not F.dead:
            F.reached[caller.co_name, f.__name__] += 1
        if kind == F.take:
            return F.take(OSError, effect=lambda: f(self, *args, **kw))
        return F.plain(OSError, lambda: f(self, *args, **kw))
    return call
