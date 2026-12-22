"""Run the same random scripts on the Python controller and on its captured bytecode in Lean.

The scripts are those of `check_host.py`: the same seeds, commands, random bytes and tokens. Lean
runs the code objects of CPython 3.13.14 (`BCRun.callF`) with the contracts of the primitives. After
every command are compared: how it ended (returned, raised with this class of exception, process
lost), the result, and what the files hold of the fields of `World` for the epochs 0 to 3: stores and
anchors under final and staging names, the policy and the site registry. A byte string is compared by
its length and its value modulo 2^61-1. In scripts with failures also the number of decisions of the
surroundings that a call has left over, so the number of its disk operations. Not compared: the tables,
columns and options that `World` does not have (section 12 of docs/BYTECODE_ACCOUNT.md). A file that is
there without its committed tables looks like no file, except under a staging name. A run that reaches
a primitive without a contract is reported. Disposable synthetic pairs only.

  check_bytecode.py --count 6 --length 80             the scripts of check_host.py
  check_bytecode.py --faults --count 6 --length 80    with failures at disk operations, lost processes,
                                                      restarts and arguments of wrong types: chosen
                                                      scripts (`Directed`), then `count` random ones
  check_bytecode.py --sweep [NAMES]                   a failure at every disk operation of every command
                                                      (`Sweep`); takes more than an hour
  check_bytecode.py --coverage ...                    also list what was executed of every code object
  check_bytecode.py --uses FILE ...                   also write which primitives were used, with the sorts
                                                      of their arguments and their outcomes
  check_bytecode.py --changed                         a changed code object must be noticed
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import inspect
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

import check_host
from check_host import LABEL, read, token

ROOT = Path(__file__).resolve().parents[1]
NAMES = {"client": 1, "purpose": 2}


# What a pair has on the disk and `World` does not show: how often after a command.
UNSEEN = Counter()
# The tables with their columns, and the options, of all files, and the tables that every store has; for
# `scripts/bytecode_account.py`.
SCHEMA, ALWAYS = {}, []


def brief(b):
    """Length and value modulo 2^61-1 of a byte string."""
    return "%dx%d" % (len(b), check_host.brief(b))


def table(rows):
    return ",".join("%d:%s" % (n, "/".join(map(brief, bs))) for n, *bs in sorted(rows))


def place(path):
    name = Path(path).name.split(".")[0]
    role, index = name.split("-")
    return "%d.%s" % (role == "bob", index)


def store(path):
    """The contents of a store file; None without a committed store."""
    tables = {t for t, in read(path, ["SELECT name FROM sqlite_master WHERE type='table'"])[0]}
    if "config" not in tables:
        return None
    cfg, opts, limits, masks, chunks, saved, ident = read(path, [
        "SELECT role,session,round_key,data_key,generation FROM config", "SELECT name,value FROM options",
        "SELECT max_checks,max_answers,checks,answers FROM limits", "SELECT name,value FROM masks",
        "SELECT name,value FROM chunks", "SELECT name,first,second FROM recovery",
        "SELECT identity FROM stream_identity"])
    o = dict(opts)
    role, label, round_key, data_key, generation = cfg[0]
    checks, answers = limits[0][2:]
    row = [role == "bob", int.from_bytes(label, "big"), o["depth"], brief(round_key), brief(data_key),
           generation, o["starts"], checks, answers, o["outstanding"], o["last_accepted"],
           o["stream_phase"], o["closed"], o["locked"], o["abandoned"], o["released"],
           token(ident[0][0]), o["mark"], o["max_starts"], *limits[0][:2], o["session_cap"]]
    text = "[" + " ".join(x if type(x) is str else str(int(x)) for x in row)
    text += " m=%s c=%s r=%s" % (table(masks), table(chunks), table(saved))

    def rows(name, query):
        return read(path, [query])[0] if name in tables else []
    move = rows("transition", "SELECT role,new_session,document,new_store FROM transition")
    text += " d=%d %d %s %s" % (move[0][0] == "issuer", int.from_bytes(move[0][1], "big"),
                                brief(move[0][2]), place(move[0][3])) if move else " d-"
    wait = rows("opening", "SELECT key,masks,old_session,attempts_left FROM opening")
    text += " o=%s %s %d %d" % (brief(wait[0][0]), brief(wait[0][1]),
                                int.from_bytes(wait[0][2], "big"), wait[0][3]) if wait else " o-"
    plan = rows("intent", "SELECT new_store FROM intent")
    return text + " i=%s]" % (place(plan[0][0]) if plan else "-")


def files(root, role, depth):
    out = ""
    for mark, tail in (("F", ""), ("T", ".staged")):
        base = root / ("%s-%d.sqlite%s" % (role, depth, tail))
        side = root / ("%s-%d.anchor%s" % (role, depth, tail))
        text = store(base) if base.exists() else ""
        if text is None:
            UNSEEN["a final store file without its tables"] += not tail
            text = "[empty]" if tail else ""
        if not text and not side.exists():
            continue
        anchor = "a-"
        if side.exists():
            parts = side.read_text().split(":")
            anchor = "a=%d:%s" % (token(parts[1]), parts[2]) if len(parts) == 3 else "a=0:0"
        out += " %s%d.%d%s%s" % (mark, role == "bob", depth, text, anchor)
    return out


def without_tables(path):
    """Is the policy file there, and the transaction of `provision_pair` that fills it is not committed?"""
    return path.exists() and not read(path, ["SELECT name FROM sqlite_master WHERE name='binding'"])[0]


def world(root, site):
    text = "".join(files(root, role, i) for i in range(4) for role in ("alice", "bob"))
    known = {"policy.sqlite"} | {"%s-%d.%s%s" % (role, i, kind, tail) for role in ("alice", "bob") for i in range(4)
                                 for kind in ("sqlite", "anchor") for tail in ("", ".staged")}
    other = {p.name for p in root.iterdir()} - known if root.exists() else set()
    if other:
        raise SystemExit("files that are not compared: " + " ".join(sorted(other)))
    policy = root / "policy.sqlite"
    UNSEEN["a policy file without its tables"] += without_tables(policy)
    if policy.exists() and not without_tables(policy):
        (p,), (c,), (h,) = read(policy, ["SELECT * FROM binding", "SELECT sender,receiver FROM checkpoint",
                                        "SELECT prior,pending FROM history"])
        text += " P" + " ".join(map(str, [
            token(p[1]), NAMES[p[2]], NAMES[p[3]], *p[4:7], int.from_bytes(p[7], "big"), token(p[8]),
            token(p[9]), *c, token(h[0]), token(h[1])]))
    else:
        text += " P-"
    rs, spent = read(site, [
        "SELECT pair,low,high,epoch,serial,sender,receiver,revoked,owner,stamp FROM ranges",
        "SELECT epoch,name FROM spent ORDER BY epoch,name"])
    if not rs:
        return text + " S-"
    r, = rs
    return text + " S" + " ".join(map(str, [
        token(r[0]), int.from_bytes(r[1], "big"), int.from_bytes(r[2], "big"), *r[3:8], token(r[8]),
        token(r[9]), *(x for row in spent for x in row)]))


def schema(root, site):
    """Add the tables, columns and options of these files to `SCHEMA`, and look which tables the stores have."""
    for path in [*(root.iterdir() if root.exists() else ()), site]:
        kind = "site" if path == site else "policy" if path.stem == "policy" else "store"
        if ".sqlite" not in path.name:
            continue
        names = [name for name, in read(path, ["SELECT name FROM sqlite_master WHERE type='table'"])[0]]
        if kind == "store" and names:
            ALWAYS[:] = [x for x in ALWAYS or names if x in names]
        for name in names:
            columns = [c[1] for c in read(path, ["PRAGMA table_info(%s)" % name])[0]]
            if name == "options":
                columns = [n for n, in read(path, ["SELECT name FROM options"])[0]]
            known = SCHEMA.setdefault(kind, {}).setdefault(name, [])
            known += [c for c in columns if c not in known]


def words(text, pair):
    """A line of a `check_host` script in the form of `ByteRun.lean`."""
    kind, *f = text.split(" ")
    if kind == "construct":
        return "construct %d" % pair
    if kind in ("close", "revoke"):
        return kind
    req = "%d,1,2,%s,%s" % (pair, f[0], f[1])
    rest = f[2:]
    if kind == "receive":
        rest = [",".join(rest)]
    if kind == "settle":
        rest = ["%s,%s,%s" % (rest[0], f[0], rest[1]), rest[2]]
    if kind == "release":
        rest = [",".join(rest)]
    return " ".join([kind, req, *rest])


class Skipped(Exception):
    """A command without a controller: no method is called."""


# The classes of exceptions that have another name in `BCRun.Cls`.
CLASSES = {"Error": "SqlError", "OperationalError": "SqlOperational", "IntegrityError": "SqlIntegrity",
           "ProgrammingError": "SqlProgramming"}


def raised(error):
    name = type(error).__name__
    return "skipped" if isinstance(error, Skipped) else "raised " + CLASSES.get(name, name)


class Run(check_host.Run):
    """The runs of `check_host.py` with the full contents of the files after every command, and how it
    ended: returned, raised (with the class of the exception), lost, or no method was called."""

    def __init__(self, folder, seed):
        super().__init__(folder, seed)
        self.number = token(self.pair)
        self.script[0] += "|"
        self.same = {}
        self.expected = ["boot end=returned %d%s" % (self.number, world(self.root, self.site))]

    def call(self, name, *args, **kw):
        if self.c is None:
            raise Skipped()
        return super().call(name, *args, **kw)

    def do(self, text, action):
        kind, ok, end = text.split(" ")[0], True, "returned"
        try:
            shown = action()
        except Exception as e:
            shown, ok, end = "-", False, raised(e)
        end = "skipped" if kind == "close" else end
        key = (kind, end.split(" ")[0])
        self.kinds[key] = self.kinds.get(key, 0) + 1
        self.script.append(words(text, self.number) + self.source.taken() + "|")
        self.expected.append("%s end=%s live=%d%s" % (
            shown, end, self.c is not None, world(self.root, self.site)))
        return ok


class Faulty(Run):
    """Commands with failures at disk operations, lost processes and arguments of wrong types.

    Lean gets the same decisions as the program, with two exceptions (section 12 of the account):

    * `sqlite3.connect` with `mode=rw` finds a policy file without its tables, because provisioning has
      stopped inside its last transaction. SQLite opens it, and the constructor fails three operations
      later at the first query. The model refuses at once: it has no value for this file. Lean gets the
      decisions without those before the last one that the constructor takes.
    * With `real=True` the frozen `_tables` runs, and Lean gets two decisions `none` more in `_sweep`
      (see `bytecode_faults.py`).

    With these lists everything must be equal. `same` holds, for the commands concerned, the line with
    the same decisions as the program and what the model must answer then: `variant` makes the script."""

    form = ""

    def __init__(self, folder, seed, real=False):
        import bytecode_faults as faults
        rng = check_host.random.Random(seed)
        # after a failure between a store and its anchor a pair takes no further command
        self.f, self.rate, self.lost = faults.F, rng.choice((0.02, 0.06, 0.3)), 0
        self.f.real, self.same, self.script, self.expected = real, {}, [], []
        self.bare, self.fewer, self.calls = [], [], []
        self.rng, self.source = rng, check_host.Source(seed + 1)
        self.root, self.site = folder / "pair", folder / "site.sqlite"
        for module in (check_host.controller, check_host.oem_pilot):
            module.secrets = self.source
        check_host.oem_pilot.Endpoint.start.__defaults__ = (self.source.token_bytes,)
        check_host.site_ledger.create_registry(self.site)
        self.limit, self.starts = rng.choice(((60, 30), (60, 40), (14, 14), (60, 30), (4, 30), (60, 3)))
        self.noise = 0.0
        self.f.begin(self.plan(0.1, 60))
        self.pair, self.c, self.kinds = "site-" + "0" * 31 + "1", None, {}
        end = None
        try:
            self.pair = check_host.provision_pair(
                self.root, "client", "purpose", LABEL.to_bytes(8, "big"), limit=self.limit,
                starts=self.starts, sessions=3, registry=self.site)
        except Exception as e:
            end = raised(e)
        except check_host_lost():
            end = "lost"
        self.f.end()
        self.number = token(self.pair)
        self.note("boot", "%d %d %d 3" % (LABEL, self.limit, self.starts), "boot end=" + (
            end or "returned %d" % self.number))
        self.frames, self.old, self.ack, self.ticket = None, [], None, None

    def note(self, kind, words, shown, bare=False):
        """The line for the script and the line that Lean must answer, for a command that has just ended."""
        f, state, coins = self.f, world(self.root, self.site), self.source.taken()
        taken, model, n = f.taken, f.model, len(f.plan)
        self.calls.append((kind, f.effects))
        if bare:
            self.bare.append(taken)
            model = taken[-1:]
            refused = "- end=raised SqlOperational live=0"
            if len(taken) > 1:
                self.same[len(self.script)] = (words + coins + "|" + taken + f.plan, "%s%s left=%d" % (
                    refused, state, n + len(taken) - 1))
        elif model != taken:
            self.fewer.append((kind, len(taken), len(model)))
            if not taken.strip("."):
                self.same[len(self.script)] = (words + coins + "|" + taken + f.plan, "%s%s left=%d" % (
                    shown, state, n + len(taken) - len(model)))
        self.script.append(words + coins + "|" + model + f.plan)
        self.expected.append(shown + state + ("" if "end=skipped" in shown else " left=%d" % n))

    def variant(self):
        """The script and the answers for the same decisions as the program."""
        lines = [self.same.get(i, x) for i, x in enumerate(zip(self.script, self.expected))]
        return [a for a, _ in lines], [b for _, b in lines]

    def plan(self, rate, reach):
        """Decisions for one command: most have none, some have several failures."""
        out = ""
        while self.rng.random() < rate:
            out += "." * self.rng.randrange(reach) + self.rng.choice("rrlldD")
            rate = 0.25
        return out

    def do(self, text, action, plain=False):
        kind, ok, end = text.split(" ")[0], True, "returned"
        bare = kind == "construct" and without_tables(self.root / "policy.sqlite")
        self.f.begin(self.plan(self.rate, 70 if kind == "construct" else 90 if kind == "rotate" else 45))
        try:
            shown = action()
        except Exception as e:
            shown, ok, end = "-", False, raised(e)
        except check_host_lost():
            shown, ok = "-", False
        end = "skipped" if kind == "close" else end
        if self.f.end():
            self.c, end = None, "lost"
            self.lost += 1
        key = (kind, end.split(" ")[0])
        self.kinds[key] = self.kinds.get(key, 0) + 1
        self.note(kind, (text if plain else words(text, self.number)) + self.form,
                  "%s end=%s live=%d" % (shown, end, self.c is not None), bare)
        return ok

    def construct(self):
        def action():
            if self.c is not None:
                self.f.active = False
                self.c.close()
                self.f.active = True
                self.c = None
            self.c = check_host.Controller(self.root, self.pair, registry=self.site)
            return "-"
        self.do("construct", action)

    def close(self):
        if self.c is not None:
            super().close()

    def position(self):
        return self.quiet(super().position) or check_host.StreamPosition(LABEL.to_bytes(8, "big"), 0, 12)

    def quiet(self, f):
        """A look at the state between two commands."""
        try:
            return f()
        except Exception:
            return None

    def epoch_serial(self):
        return self.quiet(super().epoch_serial) or (0, 1)

    def release(self):
        names = self.quiet(lambda: [n for n, in self.c._a._ep.db.execute(
            "SELECT name FROM chunks WHERE name>=12 ORDER BY name LIMIT ?", (self.rng.randrange(1, 4),))])
        names = names or [self.rng.randrange(5, 30) for _ in range(self.rng.randrange(1, 3))]
        req, text = self.command("release", *names)
        self.do(text, lambda: batch(self.call("release", req, tuple(names))))

    def odd(self):
        """A command with an argument of a wrong type or out of range."""
        rng, wrong = self.rng, lambda: rng.choice((None, object(), 1.5, True, [1], "x", {}))
        e, n = self.epoch_serial()
        fields = [(self.pair, str(self.number)), ("client", "1"), ("purpose", "2"), (e, str(e)), (n, str(n))]
        if rng.random() < 0.5:
            i = rng.randrange(5)
            other = [("other", "7"), ("client", "1"), (-3, "-3"), (2**63, str(2**63)), (2**70, str(2**70))]
            fields[i] = (b"wrong", "*") if rng.random() < 0.5 else other[i if i > 2 else 0]
        req, text = check_host.Request(*(a for a, _ in fields)), ",".join(b for _, b in fields)
        if rng.random() < 0.1:
            req, text = wrong(), "*"
        kind = rng.choice(("start", "receive", "finish", "settle", "release", "rotate", "offer",
                           "recover", "construct"))
        if kind == "construct":
            pair, text = rng.choice(((wrong(), "*"), ("site-" + "0" * 31 + "9", "9")))

            def action():
                if self.c is not None:
                    self.f.active = False
                    self.c.close()
                    self.f.active = True
                    self.c = None
                self.c = check_host.Controller(self.root, pair, registry=self.site)
                return "-"
            return self.do("construct " + text, action, True)
        if kind == "receive":
            x = rng.choice((bytes(1108), bytes([0, 0, 0, 8]) + bytes(1104), bytes(7)))
            args, more = rng.choice(((wrong(), "*"), ((x,), x.hex()), ((x, None), x.hex() + ",*"),
                                     ((x, x), x.hex() + "," + x.hex()), ((), "")))
            return self.do("receive %s %s" % (text, more), lambda: reply(self.call("receive", req, args)), True)
        if kind == "finish":
            x = rng.choice((bytes(20), bytes([0, 0, 0, 12]) + bytes(16), bytes(3)))
            args, more = rng.choice(((None, "*"), (x, x.hex())))
            return self.do("finish %s %s" % (text, more),
                           lambda: "verdict %d" % self.call("finish", req, args), True)
        if kind == "settle":
            pos = self.position()
            fs = [(pos.session, str(int.from_bytes(pos.session, "big"))), (pos.generation, str(pos.generation)),
                  (pos.name, str(pos.name))]
            if rng.random() < 0.6:
                fs[rng.randrange(3)] = ("wrong", "*")
            args, more = check_host.StreamPosition(*(a for a, _ in fs)), ",".join(b for _, b in fs)
            if rng.random() < 0.2:
                args, more = None, "*"
            retire, last = rng.choice(((True, "1"), (False, "0"), (1, "*"), (None, "*")))
            return self.do("settle %s %s %s" % (text, more, last), lambda: "settled %d" % (
                self.call("settle", req, args, retire_pair=retire) == "retired"), True)
        if kind == "release":
            args, more = rng.choice((((), ""), (None, "*"), ((12, None), "12,*"), ((-1,), "-1"),
                                     ((2**31,), str(2**31)), (tuple(range(12, 263)),
                                                              ",".join(map(str, range(12, 263))))))
            return self.do("release %s %s" % (text, more), lambda: batch(self.call("release", req, args)), True)
        if kind == "rotate":
            args, more = rng.choice(((None, "*"), (bytes(1044), bytes(1044).hex()), (b"", "-")))
            return self.do("rotate %s %s" % (text, more), lambda: "epoch %d" % self.call("rotate", req, args), True)
        if kind == "offer":
            return self.do("offer " + text, lambda: "document " + self.call("offer", req).hex(), True)
        if kind == "recover":
            return self.do("recover " + text, lambda: saved(self.call("recover_prefix", req)), True)
        return self.do("start " + text, lambda: "frames " + " ".join(
            f.hex() for f in self.call("start", req)), True)

    def play(self, length):
        self.construct()
        stuck = 0
        while len(self.script) < length and stuck < 2:
            stuck = stuck + 1 if self.c is None else 0
            x = self.rng.random()
            if self.c is None and self.rng.random() < 0.9:
                self.construct()
            elif x < 0.50:
                self.exchange()
            elif x < 0.60:
                self.release()
            elif x < 0.66:
                self.settle()
            elif x < 0.72:
                self.recover()
                self.finish()
            elif x < 0.76 and self.old:
                self.receive(self.rng.choice(self.old))
            elif x < 0.80:
                self.construct()
            elif x < 0.90:
                self.odd()
            elif x < 0.995:
                self.offer()
                if self.rng.random() < 0.3:
                    self.offer()
                self.rotate()
            else:
                self.revoke()
        self.revoke()
        self.construct()
        if self.c is not None:
            self.c.close()


FORMS = ("missing", "twice", "named", "more", "unknown", "last")


def formed(form, name, args, kw):
    """The same arguments in the form of `formOf` in ByteRun.lean."""
    if form == "missing":
        return args[1:], kw
    if form == "twice":
        return args, {**kw, "req": args[0]}
    if form == "named":
        return args[1:], {**kw, "req": args[0]}
    if form == "more":
        return (*args, None), kw
    if form == "unknown":
        return args, {**kw, "other": None}
    names = list(inspect.signature(getattr(check_host.Controller, name)).parameters)
    return args[:-1], {**kw, names[len(args)]: args[-1]}


class Directed(Faulty):
    """One pair without random choices. `strike` lets a command meet a decision at a chosen operation (`Faults.aim`);
    what follows repairs it."""

    def __init__(self, folder, name, seed=16123026):
        # after a "-": provisioning meets this decision at this operation
        self.name, _, stop = name.partition("-")
        self.next = "." * int(stop[:-1]) + stop[-1] if stop else ""
        super().__init__(folder, seed, name == "tables")

    def plan(self, rate, reach):
        out, self.next = self.next, ""
        return out

    def strike(self, command, kind, k, letter):
        """False if the command has no operation number `k` of this kind."""
        self.f.aim = (kind, k, letter)
        command()
        self.f.aim = None
        return self.f.hit

    def exchanges(self, n):
        for _ in range(n):
            self.start(), self.receive(), self.finish()

    def begin(self):
        self.construct()
        self.exchanges(6)

    def play(self, length):
        getattr(self, "run_" + self.name)()
        self.leave()

    def leave(self):
        if self.c is not None:
            self.c.close()

    def run_lost(self):
        """Every kind of command loses its process, most of them after the first mark of an anchor. The first
        rotation is lost between the two steps of `move_once` for the store, the second one with files under
        staging names."""
        self.construct()
        steps = (self.start, self.receive, self.finish)
        for k, step in enumerate(steps):
            for before in steps[:k]:
                before()
            self.strike(step, "mark", 0, "D")
            self.strike(self.construct, "sql", 9, "D")
            self.construct()
            self.strike(self.recover, "sql", 9, "D")
            self.construct(), self.recover()
            if self.ack is None:
                self.receive()
            self.finish()
        self.exchanges(3)
        for command in (self.release, self.settle, self.offer):
            if command == self.settle:
                self.start()
            self.strike(command, "mark", 0, "D")
            self.construct(), command()
            self.exchanges(1)
        self.strike(self.rotate, "change", 5, "D")
        self.construct(), self.rotate()
        self.exchanges(6)
        self.offer()
        self.strike(self.rotate, "change", 1, "D")
        self.construct(), self.rotate()
        self.exchanges(1)

    # The same with the real `_tables`. Every store meets its first `_sweep` without the table `intent`.
    run_tables = run_lost

    def errors(self, kind, letter):
        """A rotation in which one operation after the other fails. The same process tries again."""
        self.begin(), self.offer()
        k = 0
        while self.strike(self.rotate, kind, k, letter):
            k += 1
        self.construct(), self.rotate()
        self.exchanges(1)

    def run_constructor(self):
        """The constructor fails at one statement after the other and closes what it has opened."""
        k = 0
        while self.strike(self.construct, "sql", k, "r"):
            k += 1
        self.exchanges(1)

    def run_looks(self):
        self.errors("look", "r")

    def run_refused(self):
        self.errors("change", "r")

    def run_late(self):
        self.errors("change", "l")

    def run_anchor(self):
        """A store that is ahead of its anchor is never opened again."""
        self.begin()
        self.strike(self.start, "mark", 0, "r")
        self.construct()

    def revoked(self, plan):
        self.construct(), self.exchanges(1)
        self.next = plan
        self.revoke()
        self.start(), self.construct()

    def run_revoke_done(self):
        self.revoked("")

    def run_revoke_local(self):
        self.revoked(".r")

    def run_revoke_site(self):
        self.revoked("...r")

    def run_revoke_none(self):
        self.revoked(".rr")

    def run_revoke_later(self):
        """The registry learns of the revocation at the second construction."""
        self.revoked("...r")
        self.strike(self.construct, "sql", 9, "r")
        self.construct()

    def run_retire(self):
        """`settle` of a control name with `retire_pair=True` revokes the pair."""
        self.construct(), self.start()
        pos = self.position()
        req, text = self.command("settle", int.from_bytes(pos.session, "big"), pos.name, 1)
        self.do(text, lambda: "settled %d" % (self.call("settle", req, pos, retire_pair=True) == "retired"))
        self.start(), self.construct()

    def call(self, name, *args, **kw):
        if self.form:
            args, kw = formed(self.form[2:], name, args, kw)
        return super().call(name, *args, **kw)

    def run_forms(self):
        """The commands with a missing argument, with one that is given twice, and so on."""
        self.construct()
        for form in FORMS:
            for command in (self.start, self.receive, self.finish, self.settle):
                self.form = " @" + form
                command()
                self.form = ""
            if self.position().name < 12 and self.c._a.status()["outstanding"]:
                self.receive(), self.finish()
            self.exchanges(1)

    def run_boot(self):
        """Provisioning has made one store and does not finish. No controller opens this pair."""
        self.construct()

    def run_policy(self):
        """Provisioning has stopped inside the transaction that fills the policy file. The constructor meets every
        decision at each of the four operations that it comes to."""
        for plan in ["", *("." * k + x for k in range(4) for x in "rldD")]:
            self.next = plan
            self.construct()

    # The operations of provisioning from the first pragma on the new policy file to the commit.
    POLICY = range(136, 146)
    ALL = ("boot-20D", "boot-20r", *("policy-%d%s" % (k, x) for k in POLICY for x in "rd"), "lost", "tables", "constructor",
           "looks", "refused", "late", "anchor", "revoke_done", "revoke_local", "revoke_site", "revoke_none", "revoke_later",
           "retire", "forms")


class Sweep(Directed):
    """One pair on which a command meets one failure after the other, each at a chosen operation. After each of them the
    pair is repaired and used; the scripts go on with a new pair if it cannot be."""

    # what comes before the command; "again" is a command that finds its work done
    BEFORE = {"construct": "", "start": "", "receive": "start", "receive again": "start receive", "recover": "start",
              "recover again": "start receive recover receive", "finish": "start receive", "release": "", "settle": "start",
              "revoke": "", "offer": "", "rotate": "offer"}
    # exchanges on a new pair: a ticket needs four blocks, `release` and `settle` one that is not reserved
    FIRST = {"release": 6, "settle": 6, "offer": 4, "rotate": 4}

    def __init__(self, folder, boot=""):
        self.next = boot
        Faulty.__init__(self, folder, 16123026)

    def begin(self, name):
        self.construct(), self.exchanges(self.FIRST.get(name, 1))

    def meet(self, name, plan):
        for x in self.BEFORE[name].split():
            getattr(self, x)()
        self.next = plan
        getattr(self, name.split()[0])()

    def ended(self):
        return self.expected[-1].split("end=")[1].split(" ")[0]

    def alive(self):
        for _ in range(2):
            if self.c is None:
                self.construct()
        return self.c is not None

    def repaired(self, name):
        """Is the pair at the point before `BEFORE[name]` again?"""
        if name == "revoke" or not self.alive():
            self.construct()
            return False
        if name in ("offer", "rotate"):
            for x in ("offer", "rotate")[name == "rotate":]:
                getattr(self, x)()
                if self.ended() != "returned":
                    return False
            self.exchanges(self.FIRST[name])
            return self.ended() == "returned" and self.epoch_serial()[0] < 2
        if self.quiet(lambda: self.c._a.status()["outstanding"]):
            self.recover(), self.receive(), self.finish()
        self.start()
        first = self.ended()
        self.receive(), self.finish()
        return first == self.ended() == "returned"

    @classmethod
    def of(cls, name, part, parts, count):
        """The scripts for every `parts`-th failure of one command. `count` gets the number of its operations without a
        failure, and that of the failures it has met."""
        kind = "boot" if name == "provision" else name.split()[0]

        def last():
            return [x for y, x in run.calls if y == kind][-1]
        with TemporaryDirectory(ignore_cleanup_errors=True) as pair:
            run = cls(Path(pair).resolve())
            if name != "provision":
                run.begin(name), run.meet(name, "")
            effects = last()
            run.leave()
        todo = [(k, x) for k, late in enumerate(effects) for x in ("rldD" if late else "rd")][part::parts]
        count["operations"] = len(effects)
        while todo:
            with TemporaryDirectory(ignore_cleanup_errors=True) as pair:
                if name == "provision":
                    k, x = todo.pop(0)
                    run = cls(Path(pair).resolve(), "." * k + x)
                    count["failures"] += len(last()) > k
                    run.construct(), run.start()
                else:
                    run, met, more = cls(Path(pair).resolve()), 0, True
                    run.begin(name)
                    while todo and more:
                        k, x = todo[0]
                        run.meet(name, "." * k + x)
                        hit = len(last()) > k
                        if hit:
                            todo.pop(0)
                            met += 1
                        elif not met:
                            raise SystemExit("%s: no operation %d" % (name, k))
                        # a command that has refused before this operation meets it on the next pair
                        more = hit and run.repaired(name)
                    count["failures"] += met
                run.leave()
            yield run


# What the runs with failures must contain: commands with this end, and repairs after a lost process.
ENDS = [(x, "lost") for x in ("construct", "start", "receive", "finish", "recover", "settle", "release",
                             "offer", "rotate")] + [
    ("rotate", "raised"), ("revoke", "raised"), ("revoke", "returned"), ("boot", "raised"), ("boot", "lost")]
REPAIRS = {("_finish", "samefile"): "both names of a moved file are there", ("_finish", "unlink"): "the staging name is removed",
           ("_sweep", "unlink"): "a staged file of an unfinished rotation is removed"}


# The two errors that the binding of `guarded(self, req, *args, **kwargs)` can give.
BINDING = {" @missing": "without the request", " @twice": "with the request twice"}


def first(runs):
    """With the real `_tables`: for every kind of command the decisions of the program and of the model in the first
    call where they differ."""
    out = {}
    for _, run in runs:
        for kind, *ns in getattr(run, "fewer", ()):
            out.setdefault(kind, ns)
    return out


def reach(totals, reached, runs):
    """Print which of them the scripts have reached; fail if one is missing."""
    print("reached: " + ", ".join("%s %s %d" % (*x, totals.get(x, 0)) for x in ENDS))
    print("reached: " + ", ".join("%s: %s %d" % (x[0], text, reached[x]) for x, text in REPAIRS.items()))
    bound = {x: sum(s.startswith("start ") and x + "|" in s and "end=raised TypeError" in e
                    for _, run in runs for s, e in zip(run.script, run.expected)) for x in BINDING}
    print("reached: TypeError of `guarded`: " + ", ".join("%s %d" % (BINDING[x], n) for x, n in bound.items()))
    missing = [" ".join(x) for x in ENDS if not totals.get(x)] + [" ".join(x) for x in REPAIRS if not reached[x]]
    missing += [BINDING[x] for x, n in bound.items() if not n]
    stops, bare = [k for k, run in runs if run.bare], Counter(x for _, run in runs for x in run.bare)
    print("reached: a policy file without its tables after %d provisionings; constructors there: %d without a failure, "
          "%s" % (len(stops), bare["...."], ", ".join("%d with one at operation %d" % (
              sum(n for x, n in bare.items() if len(x) == k + 1 and x[-1] != "."), k) for k in range(4))))
    missing += [k for k in Directed.ALL if k.startswith("policy") and k not in stops]
    missing += ["constructor " + x for x in ["....", *("." * k + y for k in range(4) for y in "rldD")] if not bare[x]]
    missing += ["constructor " + x for x in bare if len(x) > 4 or x[:-1].strip(".")]
    fewer = first(runs)
    print("reached: %d calls with the real `_tables` and a store without `intent`; decisions of the program and of the "
          "model for the first ones: %s" % (sum(len(run.fewer) for _, run in runs), ", ".join(
              "%s %d and %d" % (kind, *ns) for kind, ns in fewer.items())))
    missing += ["the real `_tables`"] * (not {"boot", "construct"} <= set(fewer))
    print("on the disk and not in `World`: " + ", ".join("%s after %d commands" % (x, n) for x, n in UNSEEN.items()))
    if missing:
        raise SystemExit("not as before: " + ", ".join(missing))


def check_host_lost():
    import bytecode_faults
    return bytecode_faults.Lost


def reply(x):
    return "reply " + ("none" if x is None else x.hex())


def saved(x):
    return "ack " + x.hex() if isinstance(x, bytes) else "saved " + " ".join(f.hex() for f in x)


def batch(b):
    ids = [int(x, 16) for i in b.identifiers for x in i.split("-")]
    return "batch %d %d %s ids %s keys %s" % (
        int.from_bytes(b.request.session, "big"), b.request.generation,
        " ".join(map(str, b.request.names)), " ".join(map(str, ids)), " ".join(k.hex() for k in b.keys))


def lean(scripts, *options):
    """One Lean process for some scripts. The exit code, and the trace or the errors. The transcript of the script
    `x` is in the file `x.got`."""
    with TemporaryDirectory() as tmp:
        request, trace = Path(tmp, "request"), Path(tmp, "trace")
        request.write_text("\n".join([str(trace), "\t".join(options), *map(str, scripts)]), encoding="utf8", newline="\n")
        r = subprocess.run(["lake", "env", "lean", "pilot/ByteRun.lean"], cwd=ROOT, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, env={**os.environ, "BYTERUN": str(request)})
        if r.returncode or not trace.exists():
            return r.returncode or 1, r.stdout.decode()
        return 0, trace.read_bytes().decode()


def lines_of(path):
    return Path(path).read_bytes().decode().replace("\r\n", "\n").rstrip("\n").split("\n")


def judge(items, jobs, *options):
    """Run the scripts `(name, file)` with `jobs` Lean processes. The differences as texts, and the traces."""
    parts = [[] for _ in range(jobs)]
    for item in sorted(items, key=lambda x: -x[1].stat().st_size):
        min(parts, key=lambda p: sum(x[1].stat().st_size for x in p)).append(item)
    parts = [p for p in parts if p]
    with ThreadPoolExecutor(jobs) as ex:
        results = list(ex.map(lambda p: lean([x[1] for x in p], *options), parts))
    bad = [err[-800:] for code, err in results if code]
    for name, script in items if not bad else ():
        d = compare("script %s" % name, lines_of(script), lines_of("%s.expected" % script), lines_of("%s.got" % script))
        bad += [d] if d else []
    return bad, "\n".join(err for _, err in results)


def written(folder, name, script, expected):
    """A script and what Lean must answer, as files."""
    path = folder / ("script-%s.txt" % name)
    path.write_bytes(("\n".join(script) + "\n").encode("ascii"))
    Path("%s.expected" % path).write_bytes("\n".join(expected).encode("ascii"))
    return name, path


def compare(name, script, expected, got):
    """The first difference between two transcripts as text, or None."""
    for i, (a, b) in enumerate(zip(expected, got)):
        if a != b:
            at = next((j for j, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            return "%s, line %d (%s)\npython ...%s\nlean   ...%s" % (
                name, i, script[i].split("|")[0][:70], a[max(0, at-150):at+90], b[max(0, at-150):at+90])
    if len(expected) != len(got):
        return "%s: %d lines instead of %d" % (name, len(got), len(expected))
    return None


def executed(frames):
    """For every code object: name, the instructions executed (their names), the number of instructions."""
    import bytecode_dump as dump
    import dis
    seen = {}
    for f, i, mask in frames:
        seen[f, i] = seen.get((f, i), 0) | mask
    rows = []
    for k, (name, node, ob, s, imp) in enumerate(dump.listed()):
        names, _ = dump.function(name, node, ob.__code__)
        for j, (nm, _, c) in enumerate(names):
            at = [i.offset // 2 for i in dis.get_instructions(c, adaptive=False) if i.opname != "EXTENDED_ARG"]
            mask = seen.get((k, j), 0)
            # an instruction with EXTENDED_ARG begins at its first prefix
            starts, first = [], None
            for i in dis.get_instructions(c, adaptive=False):
                first = i.offset // 2 if first is None else first
                if i.opname != "EXTENDED_ARG":
                    starts.append(first)
                    first = None
            ops = [i.opname for i in dis.get_instructions(c, adaptive=False) if i.opname != "EXTENDED_ARG"]
            rows.append((nm, [op for p, op in zip(starts, ops) if mask >> p & 1], len(at)))
    return rows


def coverage(frames):
    """Which of the 109 code objects ran, and how many of their instructions."""
    rows = [(nm, len(ops), n) for nm, ops, n in executed(frames)]
    for row in rows:
        print("%-32s %4d of %4d" % row)
    print("%d of %d code objects executed, %d of %d instructions" % (
        sum(hit > 0 for _, hit, _ in rows), len(rows), sum(r[1] for r in rows), sum(r[2] for r in rows)))


def write_uses(path, runs, trace, frames, totals, steps, lost):
    """What the runs used, for `scripts/bytecode_account.py`: every primitive with the sorts of its
    arguments and its outcomes, the decisions of the surroundings, instructions, commands."""
    uses, opcodes, rows = Counter(), Counter(), executed(frames)
    uses.update(x[4:].rstrip("\r") for x in trace.split("\n") if x.startswith("USE "))
    for _, ops, _ in rows:
        opcodes.update(ops)
    decisions = sys.modules["bytecode_faults"].F.used if "bytecode_faults" in sys.modules else {}
    Path(path).write_text(json.dumps({
        "schema": SCHEMA, "always": ALWAYS, "fewer": first(runs), "unseen": UNSEEN,
        "policy": [Directed.POLICY[0], Directed.POLICY[-1],
                   sum(len(x) > 1 for _, run in runs for x in getattr(run, "bare", ()))],
        "uses": dict(sorted(uses.items())), "decisions": dict(sorted(decisions.items())),
        "executed": {n: [len(a), b] for n, a, b in rows}, "opcodes": dict(sorted(opcodes.items())),
        "scripts": len(runs), "commands": steps, "lost": lost,
        "kinds": {" ".join(k): n for k, n in sorted(totals.items())}}, indent=0), encoding="ascii")


def changes():
    """Small changes of captured code: a constant, a jump, a call that is left out."""
    import bytecode_dump as dump
    import dis
    index = {name: (k, ob.__code__) for k, (name, _, ob, _, _) in enumerate(dump.listed())}

    def code(name):
        k, c = index[name]
        return str(k), c, list(dis.get_instructions(c, adaptive=False))
    k, c, _ = code("Endpoint_step")
    yield "the constant 1 of Endpoint._step is 2", [k, "", "%d:2" % c.co_consts.index(1)]
    k, _, ins = code("Endpoint_released")
    jump = next(i for i in ins if i.opname == "POP_JUMP_IF_FALSE")
    yield "the first jump of Endpoint._released is inverted", [
        k, "%d:%d:%d" % (jump.offset // 2, dis.opmap["POP_JUMP_IF_TRUE"], jump.arg % 256), ""]
    k, _, ins = code("Endpoint_step")
    at = next(j for j, i in enumerate(ins) if i.argval == "_write_anchor")
    first, last = ins[at - 1].offset // 2, ins[at + 2].offset // 2
    assert [i.opname for i in ins[at-1:at+3]] == ["LOAD_FAST", "LOAD_ATTR", "CALL", "POP_TOP"]
    yield "Endpoint._step does not call _write_anchor", [
        k, ",".join("%d:%d:0" % (u, dis.opmap["NOP"]) for u in range(first, last + 1)), ""]
    k, c, _ = code("Controller_select")
    yield "Controller._select asks for names from 13 on", [k, "", "%d:13" % c.co_consts.index(1)]


def check_changes(folder, seed, jobs):
    """Every changed program must differ from Python on one script."""
    with TemporaryDirectory() as pair:
        run = Run(Path(pair).resolve(), seed)
        run.noise = 0
        run.construct()
        for _ in range(6):
            run.start(), run.receive(), run.finish()
        run.release()
        run.start(), run.close()
    todo = [("no change", ["0", "", ""])] + list(changes())
    scripts = [written(folder, k, run.script, run.expected)[1] for k in range(len(todo))]
    with ThreadPoolExecutor(jobs) as ex:
        results = list(ex.map(lambda t: lean([t[0]], "--change", *t[1][1]), zip(scripts, todo)))
    for (name, _), script, (code, err) in zip(todo, scripts, results):
        if code:
            raise SystemExit("%s: %s" % (name, err[-800:]))
        d = compare(name, run.script, run.expected, lines_of("%s.got" % script))
        if (d is None) != (name == "no change"):
            raise SystemExit("%s: %s" % (name, d or "not noticed"))
        print("%s: %s" % (name, "equal" if d is None else "noticed at " + d.split("\n")[0].split(", ", 1)[1]))


def swept(name, part, parts, folder):
    """The scripts for a part of the failures of one command, as files."""
    import bytecode_faults
    bytecode_faults.install()
    items, count = [], Counter()
    for i, run in enumerate(Sweep.of(name, part, parts, count)):
        label = "%s-%d-%d" % (name.replace(" ", "-"), part, i)
        items.append(written(folder, label, run.script, run.expected))
        if run.same:
            items.append(written(folder, label + "-same", *run.variant()))
        count.update(scripts=1, commands=len(run.script) - 1, lost=run.lost, same=len(run.same))
    return items, count


def sweep(names, folder, jobs, parts=6):
    """A failure at every operation of these commands. The scripts are made by `parts` processes, before Lean runs."""
    items, total = [], Counter()
    with ProcessPoolExecutor(parts) as ex:
        for name in names:
            count, operations = Counter(), 0
            for more, n in ex.map(swept, *zip(*[(name, k, parts, folder) for k in range(parts)])):
                items += more
                operations = n.pop("operations")
                count.update(n)
            total.update(count)
            print("%s: %d operations, %d failures, %d scripts, %d commands" % (
                name, operations, count["failures"], count["scripts"], count["commands"]), flush=True)
    bad, _ = judge(items, jobs, "--left")
    if bad:
        raise SystemExit("\n".join(bad))
    print("A failure at every operation: %d failures, %d scripts, %d commands, %d lost processes, no difference" % (
        total["failures"], total["scripts"], total["commands"], total["lost"]))
    if total["same"]:
        print("%d commands once more with the same decisions as the program: the documented differences and no other" % (
            total["same"]))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=3)
    ap.add_argument("--length", type=int, default=60)
    ap.add_argument("--seed", type=int, default=16122026)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--keep", help="write scripts and transcripts to this folder")
    ap.add_argument("--faults", action="store_true")
    ap.add_argument("--sweep", nargs="?", const=",".join(["provision", *Sweep.BEFORE]), metavar="NAMES")
    ap.add_argument("--coverage", action="store_true")
    ap.add_argument("--uses", help="write to this file which primitives the runs have used")
    ap.add_argument("--changed", action="store_true")
    args = ap.parse_args()
    sys.path.insert(0, str(ROOT / "scripts"))
    if args.changed:
        with TemporaryDirectory() as tmp:
            return check_changes(Path(tmp), args.seed, args.jobs)
    if args.faults:
        import bytecode_faults
        bytecode_faults.install()
    totals, runs, items, steps, lost = {}, [], [], 0, 0
    with TemporaryDirectory() as tmp:
        folder = Path(args.keep or tmp).resolve()
        folder.mkdir(exist_ok=True)
        if args.sweep:
            return sweep(args.sweep.split(","), folder, args.jobs)
        for k in list(Directed.ALL) * args.faults + list(range(args.count)):
            with TemporaryDirectory(ignore_cleanup_errors=True) as pair:
                here = Path(pair).resolve()
                run = (Directed(here, k) if type(k) is str else
                       Faulty(here, args.seed + 1000 * k, k % 2 == 1) if args.faults else
                       Run(here, args.seed + 1000 * k))
                run.play(args.length)
                lost += getattr(run, "lost", 0)
                schema(run.root, run.site)
            runs.append((k, run))
            items.append(written(folder, k, run.script, run.expected))
            if run.same:
                items.append(written(folder, "%s-same" % k, *run.variant()))
            steps += len(run.expected) - 1
            for key, n in run.kinds.items():
                totals[key] = totals.get(key, 0) + n
        options = ["--uses"] * bool(args.uses) + ["--left"] * args.faults
        options = options or ["--trace"] * args.coverage
        bad, trace = judge(items, args.jobs, *options)
        if not bad and args.faults and args.coverage and not args.uses:
            trace = lean([x[1] for x in items], "--trace")[1]
    if bad:
        raise SystemExit("\n".join(bad))
    frames = [tuple(map(int, x.split()[1:])) for x in trace.split("\n") if x.startswith("FRAME ")]
    if args.coverage:
        coverage(frames)
    if args.uses:
        write_uses(args.uses, runs, trace, frames, totals, steps, lost)
    print("Captured bytecode%s: %d scripts, %d commands%s; all ends, results and fields of `World` equal%s" % (
        " with failures" if args.faults else "", len(runs), steps,
        ", %d lost processes" % lost if args.faults else "",
        ", also the number of decisions of every call" if args.faults else ""))
    if len(items) > len(runs):
        print("%d of the scripts once more with the same decisions as the program: the %d documented differences and "
              "no other" % (len(items) - len(runs), sum(len(run.same) for _, run in runs)))
    print(", ".join("%s %s %d" % (*key, n) for key, n in sorted(totals.items())))
    if args.faults:
        for _, run in runs:
            end = "boot", run.expected[0].split("end=")[1].split(" ")[0]
            totals[end] = totals.get(end, 0) + 1
        reach(totals, bytecode_faults.F.reached, runs)


if __name__ == "__main__":
    main()
