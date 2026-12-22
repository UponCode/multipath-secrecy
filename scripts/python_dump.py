"""Dump Python functions of the controller as terms of the Lean semantics of a Python subset
(`proofs/Python/Sem.lean`), into `proofs/Python/Ast.lean`.

Structure (statements, operators, comparisons, calls, loops, `with`, `try`) is written out as
syntax. Of `try`, three forms: a handler that re-raises (`Stmt.cleanup`), `except E: raise F`
(the body alone: an exception stays an exception), and `except Exception [as x]` with any handler
(`Stmt.tryExcept`, see `Dumper.catching`); `raise` operands are checked to have no effect
(`Dumper.raise_operands`). A subtree that matches an entry of the leaf tables of `scripts/host_table.py` becomes a
leaf whose meaning is the Lean text of that entry, as in the translation of `scripts/host_ast.py`;
so does one that matches an entry of `DUMP_LEAVES`, a leaf of the dump alone (`issued.request` in
`Controller.release`, a representation named in the notes). The entries of `DUMP_PY` (in
`Controller.rotate`) are not applied: their Python is dumped, with its calls. A call of another dumped function stays a call: the callee runs as Python, by its Lean name.
Every function of `host_table.FUNCTIONS` is dumped unless the dump refuses it; the refused ones
are listed with the reason in the header of the file. Each substitution is named in the notes of
the dumped function, except the type tests and the tests of `None` that a table entry fixes to a
constant, whose entries are in `scripts/host_table.py`.

Usage: python scripts/python_dump.py [--write]. Without `--write` the file is compared with the
dump of the current sources, as step 4 of `scripts/check.sh` does.
"""
import ast
import builtins
import hashlib
import os
import re
import sys
import textwrap

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "scripts"))
import host_table as T  # noqa: E402
import host_ast as H  # noqa: E402

GENS = {"Endpoint.step": "oem_pilot.Endpoint._step"}


HINTS = {("Core.start", "i"): "Status", ("Endpoint.start", "x", "sample"): "Bytes"}
# Types of Python locals that the Lean text of a leaf does not determine.
LOCAL_TYPES = {("Endpoint.start", "shares"): "List Bytes", ("Endpoint.start", "parts"): "List Bytes",
               ("Endpoint.start", "prefix"): "Bytes", ("Endpoint.start", "share"): "Bytes",
               ("Endpoint.start", "part"): "Bytes", ("Core.status", "options"): "Device",
               ("Core.status", "pending"): "Option Spot", ("Core.status", "width"): "Nat",
               ("Core.status", "starts"): "Nat",
               ("witness", "row"): "SiteRow", ("witness", "low"): "Nat",
               ("witness", "eligible"): "Nat"}
# COV: types of locals of the newly covered functions.
COV_LOCAL_TYPES = {("Endpoint.receiveRound", "routes"): "List (Nat × Bytes)",
                   ("Endpoint.receiveRound", "name"): "Nat",
                   ("Controller.recoverPrefix", "pos"): "Spot",
                   ("Controller.recoverPrefix", "row"): "Bytes × Bytes",
                   ("Controller.recoverPrefix", "frames"): "Option (Bytes × Bytes)",
                   ("Controller.open", "marks"): "Nat × Nat", ("Controller.open", "depth"): "Nat",
                   ("Controller.open", "serial"): "Nat", ("Controller.open", "label"): "Nat",
                   ("Controller.open", "saved"): "Nat",
                   ("Endpoint.open", "row"): "Store", ("Endpoint.open", "options"): "Store",
                   ("Endpoint.open", "pending"): "Nat", ("Endpoint.open", "anchored"): "Nat",
                   ("Endpoint.openWithReceipt", "row"): "Opening",
                   ("Endpoint.openWithReceipt", "masks"): "Bytes",
                   ("Endpoint.openWithReceipt", "secret"): "Option Bytes",
                   ("Endpoint.openWithReceipt", "left"): "Int",
                   ("provision", "masks"): "Nat", ("provision", "offset"): "Nat", ("provision", "i"): "Nat",
                   ("provision", "identity"): "Nat", ("provision", "phase"): "Nat"}
for _f in ("Endpoint.handOver", "Endpoint.takeOver"):
    COV_LOCAL_TYPES.update({(_f, "record"): "Handover", (_f, "count"): "Nat", (_f, "names"): "List Nat",
                            (_f, "seed"): "Bytes", (_f, "key"): "Bytes", (_f, "masks"): "Bytes",
                            (_f, "carrier"): "Nat", (_f, "label"): "Nat", (_f, "state"): "Word"})
COV_LOCAL_TYPES.update({("Endpoint.handOver", "rows"): "List (Nat × Bytes)",
                        ("Endpoint.handOver", "carrier_key"): "Bytes", ("Endpoint.handOver", "ticket"): "Bytes",
                        ("Endpoint.takeOver", "block"): "Nat", ("Endpoint.takeOver", "payload"): "Bytes",
                        ("Endpoint.takeOver", "chunk"): "Bytes", ("Endpoint.takeOver", "expected"): "Bytes",
                        ("Endpoint.takeOver", "text"): "Bytes", ("Endpoint.takeOver", "receipt"): "Bytes",
                        ("Endpoint.takeOver", "head"): "Nat", ("Endpoint.takeOver", "fields"): "Bytes",
                        ("Endpoint.takeOver", "other"): "Role",
                        ("Endpoint.takeOver", "chunks"): "List (Option Bytes)"})
# Types of locals in the other functions, from the translation in `proofs/HostSource.lean`.
COV_LOCAL_TYPES.update({
    ("Endpoint.streamReceive", "row"): "Option Bytes", ("Endpoint.streamReceive", "material"): "Material",
    ("Endpoint.streamAnswer", "material"): "Option Material",
    ("Core.settle", "pos"): "Spot",
    ("localBatch", "chunk"): "Bytes", ("localBatch", "keys"): "List Bytes",
    ("Core.issueLocal", "names"): "List Nat",
    ("Controller.publish", "marks"): "Nat × Nat",
    ("Controller.settle", "current"): "Option Spot",
    ("Controller.select", "eligible"): "List Nat",
    ("reserve", "last"): "Nat",
    ("Endpoint.finish", "seen"): "Store",
    ("Controller.offer", "record"): "Answer",
    ("Controller.matches", "request"): "Batch", ("Controller.matches", "expected"): "List KeyId",
    ("Controller.rotate", "record"): "Handover", ("Controller.rotate", "taken"): "Answer",
    ("Controller.rotate", "pins"): "Nat × Nat", ("Controller.rotate", "marks"): "Nat × Nat",
    ("Controller.rotate", "depth"): "Nat", ("Controller.rotate", "label"): "Nat"})
LOCAL_TYPES.update(COV_LOCAL_TYPES)
COV_HINTS = {("Endpoint.receiveRound", "x", "frames.routes"): "List Bytes"}
COV_HINTS.update({("Core.fetchLocal", "x", "request.names"): "List Nat",
                  ("Controller.agree", "x", "fetched.keys"): "List Bytes",
                  ("Controller.agree", "x", "issued.keys"): "List Bytes",
                  ("Controller.agree", "x", ast.unparse(ast.parse('b"".join(fetched.keys)'))): "Bytes",
                  ("Controller.agree", "y", ast.unparse(ast.parse('b"".join(issued.keys)'))): "Bytes"})
for _x in ("b.status()", "x.status()", "y.status()"):
    COV_HINTS[("Controller.rotate", "r", _x)] = "Status"
# `len(names)` in `Controller.release`, after `self._select(names)` has checked that `names` is
# a tuple of integers in [12, PARENT_LIMIT).
COV_HINTS[("Controller.release", "x", "names")] = "List Nat"
COV_HINTS[("Controller.matches", "x", "batch.keys")] = "List Bytes"
COV_HINTS[("provision", "x", "tuple(opening) + (RECEIPT_ATTEMPTS,)")] = "Opening"
COV_HINTS[("Endpoint.takeOver", "x", "CONTROL_PREFIX")] = "Bytes"
for _x in ("fields[2:10]", "fields[10:18]"):
    COV_HINTS[("Endpoint.takeOver", "x", _x)] = "Bytes"
HINTS.update(COV_HINTS)
# The owner of a pair in the site ledger is an `OwnerId` (`Python.Rows`): the number 0 of the
# translation is Python's `None` (the default `owner=None`, `NULL` in the ledger), any other
# number is a text. A local or a parameter of that type is read with this encoding, before the
# types of the translation; a leaf whose Python text is listed writes its value with it.
OWNER_LOCALS = {("witness", "owner")}
OWNER_RESULTS = {(None, "self._owner"), ("witness", "row[5]")}
# Calls that the table writes as leaves with the translation's meaning and that run as Python:
# methods called on the handles of the controller, and on the endpoint `ep` of `Core.__init__`.
RECEIVERS = {("Controller", "self._a"): "Core", ("Controller", "self._b"): "Core",
             ("Core.open", "ep"): "Endpoint"}
# The locals of `Controller.rotate` that hold a `Core`: `a, b = self._a, self._b`, and `x`, `y` of
# `with Core(*left) as x, Core(*right) as y`. Their calls of `offer_rotation`, `take_rotation` and
# `activate` run as Python (`DUMP_PY`).
RECEIVERS.update({("Controller.rotate", "a"): "Core", ("Controller.rotate", "b"): "Core",
                  ("Controller.rotate", "x"): "Core", ("Controller.rotate", "y"): "Core"})
# The parameter `ep` of `_local_batch` is an endpoint: its call of `_take_chunk` runs as Python.
RECEIVERS[("localBatch", "ep")] = "Endpoint"
# A function imported by name from another module of the controller (`from core import create`).
# `create` calls `oem_pilot.provision`.
IMPORTED = {("provisionPair", "create"): "create", ("create", "provision"): "provision"}
# Constructors whose `__init__` is a translated function. The new object is a handle: a `Core`
# is the handle of its files, and the endpoint of a `Core` (class `_Store`, which inherits
# `Endpoint.__init__`) is the handle of that `Core`.
CTORS = {"Core": "Core.open", "_Store": "Endpoint.open"}
# Entries of the tables whose Python reads the value of a call of a translated function in an
# operation outside the subset: the call runs as Python, and the leaf is the rest of the entry
# over the values of the listed operands, in Python's order of evaluation.
OVER_CALL = {("Controller.stage", "self._stamp not in self._history()"):
             ([("s", "self._stamp", "Nat"), ("h", "self._history()", "List Nat")], "!h.contains s"),
             ("Controller.publish", "any((now < old for now, old in zip(marks, self._floor())))"):
             ([("marks", "marks", "Nat × Nat"), ("f", "self._floor()", "Nat × Nat")],
              "decide (marks.1 < f.1 ∨ marks.2 < f.2)"),
             ("Core.takeRotation", "self.status()['state'] not in ('frozen', 'closed')"):
             ([("s", 'self.status()["state"]', "Word")], "decide (s ≠ .frozen ∧ s ≠ .closed)")}
# Statement entries whose statements call a translated function: not applied, the statements are
# dumped one by one (by the Python text of the first line of the entry).
STRUCT_STMTS = {("Controller.publish", "row = self._row()")}
# Entries whose Python calls a translated function and is in the subset: dumped as Python.
STRUCT = {("Endpoint.streamReceive", "wire_id(name) + material.ack")}
# Entries whose Lean text is the translation's representation of a Python value that the dump
# computes as Python: the string `'retired'` that `settle` returns (the translation's `true`), and
# the tests of the exceptions that `revoke` records (the translation's Bool "an exception was
# recorded"; the Python local holds the exception or `None`). Dumped as Python, like STRUCT.
PY_VALUES = {("Endpoint.paths", "(new_store, new_anchor)"), ("Controller.settle", "'retired'"), ("Controller.revoke", "local_error is not None"),
             ("Controller.revoke", "site_error is not None")}
# COV: a parameter bound again by a statement leaf, and the type of its new value.
COV_REBOUND = {("Controller.open", "pair"): "Nat", ("Controller.settle", "current"): "Spot",
               ("Controller.select", "names"): "List Nat", ("Controller.matches", "batch"): "Batch"}


def cov_line(line):
    """COV: one line of a statement leaf, run among others joined by `; `. A do-`if` without
    `else` would take the following lines into its branch; the same step with `else pure ()`,
    in parentheses, does not."""
    m = re.fullmatch(r"if (.+) then raise", line.strip())
    return "(if %s then raise else pure ())" % m.group(1) if m else line


SRC = open(os.path.join(REPO, "proofs", "HostSource.lean"), encoding="utf-8").read()


def ptypes(lean):
    m = re.search(r"^def %s (?:\{[^}]*\} )?(.*?) : M " % re.escape(lean), SRC, re.M)
    out = {}
    if m:
        for xs, t in re.findall(r"\(([\w ]+?) : ((?:[^()]|\([^()]*\))*)\)", m.group(1)):
            for x in xs.split():
                out[x] = t
    return out


def fill(text, names):
    """Substitute holes as str.format does in the translator, braces included."""
    out = text
    for k in names:
        out = out.replace("{%s}" % k, "h_" + k)
    return out.replace("{{", "{").replace("}}", "}")


# Python values the translation has no counterpart for; each is named in the dump.
OPAQUE = {("Controller.authorize", "self._registry"):
          ("(.const (.obj .other))", "self._registry is a configured registry path, not None")}
# The profile `PILOT_6` that `create` passes to `provision`, which reads it in refusals, in the
# leaves of its widths and in the row of `config`, whose leaf leaves its name out.
OPAQUE[("create", "PILOT_6")] = ("(.const (.obj .other))", "PILOT_6 is the placeholder of the profile"
                                 " of every store of the controller")
# Two values that a handoff passes on and the translation drops: the texts of the names of the
# spent keys, and the digest of the ticket. The dumped bodies of `_successor` and `_remember` do
# not read them; Python's `_remember` writes both into columns that the model's record leaves out.
for _s in ("Endpoint.handOver", "Endpoint.takeOver"):
    OPAQUE[(_s, "['%s-%08x' % (self.session.hex(), name) for name in names]")] = (
        "(.const (.obj .other))", "the identifiers of the spent keys are a placeholder, which no"
        " dumped function reads")
    OPAQUE[(_s, "hashlib.sha256(ticket).digest()")] = (
        "(.const (.obj .other))", "hashlib.sha256(ticket).digest() is a placeholder, which no dumped"
        " function reads")
# What `_new_store` passes to `provision` of the store it rotates: the direction and the profile
# that `create` passed (`profile_sources`), and the staging name of the anchor path, which has no
# value here. `provision` reads the first two only in refusals, and of the anchor only whether it
# is `None`.
OPAQUE.update({
    ("Endpoint.newStore", "self.direction"): (
        '(.const (.str "alice-to-bob"))', "self.direction is 'alice-to-bob', as `create` passes it"),
    ("Endpoint.newStore", "self.profile"): (
        "(.const (.obj .other))", "self.profile is PILOT_6, which has no value here"),
    ("Endpoint.newStore", "staged(new_anchor)"): (
        "(.const (.obj .other))", "staged(new_anchor) is the placeholder of a path, not None")})
# Module constants that the dump reads from the source: `NAME = <integer or bytes>`, assigned once
# at the top level of the module of the function (`Dumper.constant`).
MODULE_CONSTANTS = {"provision": {"RECEIPT_ATTEMPTS"}, "Endpoint.takeOver": {
    "CONTROL_PREFIX", "CONTROL_VERSION", "PURPOSE_TICKET"}}
# Nested functions that are inlined at `return f(...)` (`Dumper.inline`): the statements of the body
# take the place of the call, as in the translation.
INLINED = {("Endpoint.takeOver", "refused")}
# A role written as a text that the translation keeps as a Bool: read by `issuerM` (`Python.Records`),
# `"issuer"` as true and `"taker"` as false.
ISSUER_LOCALS = {("Endpoint.remember", "role")}
# COV: the same fact in the other methods of the controller that pass the registry path on
# (the tables fix `self._registry is None` to false in all of them).
for _s in T.FUNCTIONS:
    if _s.cls == "Controller":
        OPAQUE.setdefault((_s.lean, "self._registry"), OPAQUE[("Controller.authorize", "self._registry")])

FIXED_TEXTS = {x[0] for x in T.FIXED}


def exception_classes():
    """The builtin subclasses of `Exception` (an `except Exception` does not catch the others, and
    the model has only exceptions that it catches), and the classes of the four controller modules
    that derive from one of them and whose body is only a docstring or `pass` (no `__init__` of
    their own): constructing one has no effect."""
    out = {k for k, v in vars(builtins).items() if isinstance(v, type) and issubclass(v, Exception)}
    defs = []
    for name in ("controller.py", "core.py", "oem_pilot.py", "site_ledger.py"):
        with open(os.path.join(REPO, "pilot", name), encoding="utf-8") as f:
            defs += [c for c in ast.parse(f.read()).body if isinstance(c, ast.ClassDef)]
    grown = True
    while grown:
        grown = False
        for c in defs:
            plain = all(isinstance(x, ast.Pass) or isinstance(x, ast.Expr) and isinstance(
                x.value, ast.Constant) and type(x.value.value) is str for x in c.body)
            if (c.name not in out and plain and not c.keywords and not c.decorator_list
                    and c.bases and all(isinstance(b, ast.Name) and b.id in out for b in c.bases)):
                out.add(c.name)
                grown = True
    return out


EXC_CLASSES = exception_classes()
# COV: the Python string that `Enc Word` writes for each word (`wordText` of Python/Enc.lean).
WORD_TEXT = dict(re.findall(r'\| \.(\w+) => "(\w+)"', re.search(
    r"def wordText.*?(?=\ninstance)", open(os.path.join(REPO, "proofs", "Python", "Enc.lean"),
                                           encoding="utf-8").read(), re.S).group(0)))
# Entries that represent a Python value by another one: named in the dump.
REPRESENTATIONS = {'RoundFrames(b"", _r)', "tuple(_x)"}
# COV: the same for the entries the other functions use: a fence is its position, a cursor its
# row count. A dict display is represented as its table entry says (named with its text).
REPRESENTATIONS |= {"Fence(_x)", "_f.position", "_x.rowcount"}
# Leaves of the dump alone, written as the entries of the leaf tables of `scripts/host_table.py`
# (Python pattern, Lean text, kind) and applied only in the function they are listed for, before
# the translator's tables; the translator does not use them. Each applied one is named in the
# notes (`Dumper.own_note`), and `regressions` checks what it accepts and refuses. None of them
# calls a translated function.
# * `issued.request` in `Controller.release` is the `LocalRequest(session, generation, names)` of
#   the batch `issued`, which `release` passes to `fetch_local`; the translation passes the batch
#   itself (`Core.fetchLocal {s} issued`). Its leaf is `requestOf issued` (`Python.Records`): the
#   batch with no identifiers and no keys, which represents the `LocalRequest` by the batch fields
#   it has (label, generation and names). `Core.fetchLocal` reads only these fields
#   (`fetchLocal_request`).
# * `Endpoint._new_store` passes the staging name of a store path, `Slot.staged` of its handle
#   (`Python.Records`), and two facts of the controller's stores, `_batch_only` and not `status`.
# * `provision` writes the option `locked`, the opening row and the anchor file from the Python
#   values `opening is not None`, `tuple(opening) + (RECEIPT_ATTEMPTS,)` and
#   `identity if stream else None`, where the translator's entries read `opening` and `identity`.
# * In `Endpoint.open_with_receipt`, the count that Python writes back after a wrong receipt is an
#   integer, and the leaf stores it as a natural number. SQLite stores the integer, which is -1 on
#   a row with no check left; the model stores 0. Both are at most 0, and the row is deleted
#   before the transaction ends.
# * In `Endpoint.take_over`, `_ticket` is the translation's `C.ticket` over the value of the call of
#   `_successor`; `xor_bytes` is `xorBytes`, as the translation writes it, where Python refuses two
#   lengths that differ; the dict of a refused ticket is an `Answer` with no document; and the
#   receipt is computed for the issuer Alice, as in the translation (`other` is not read).
# * `Controller._matches` gets `None` or a `LocalBatch`: the first test is `batch.isNone`, and the
#   tests of the types of its fields are `false`, since a batch here has fields of those types.
DUMP_LEAVES = {
    "Controller.release": [("issued.request", "requestOf issued", "p")],
    "Controller.matches": [
        ("type(batch) is not LocalBatch", "batch.isNone", "p"),
        ("type(batch.request) is not LocalRequest", "false", "p"),
        ("batch.request", "requestOf batch", "p"),
        ("type(request.session) is not bytes", "false", "p"),
        ("type(request.generation) is not int", "false", "p"),
        ("type(request.names) is not tuple", "false", "p"),
        ("any(type(n) is not int for n in request.names)", "false", "p"),
        ("request != LocalRequest(self._label, self._depth, names)",
         "(do let l ← self? Control.label; let d ← self? Control.depth; "
         "pure (!decide (request.label = l ∧ request.generation = d ∧ request.names = names)))", "m")],
    "Endpoint.openWithReceipt": [
        ('self.db.execute("UPDATE opening SET attempts_left=? WHERE id=1", (left,))',
         "Sql.setDev self fun d => {{d with opening := d.opening.map fun o => "
         "{{o with left := left.toNat}}}}", "m")],
    "Endpoint.newStore": [
        ("staged(new_store)", "Slot.staged new_store", "p"),
        ("self._batch_only", "true", "p"), ("self.status", "false", "p")],
    "provision": [
        ('db.executemany("INSERT INTO options VALUES (?, ?)", '
         '[("anchor", int(anchor is not None)), ("mark", 0), ("strict", int(bool(strict))), '
         '("status", int(bool(status))), ("closed", 0), ("locked", int(_o)), '
         '("abandoned", 0), ("control", CONTROL_VERSION), ("depth", depth), ("released", 0)])',
         "New.insert path fun s => {{s with mark := 0, dev := {{s.dev with closed := false, "
         "locked := {o}, abandoned := false, depth := depth, released := 0}}}}", "m"),
        ('db.execute("INSERT INTO opening VALUES (1, ?, ?, ?, ?)", _x)',
         "New.insert path fun s => {{s with dev := {{s.dev with opening := some {x}}}}}", "m"),
        ("write_durably(anchor, _anchor_text(_i, 0))", "New.anchor path {i}", "m")],
    "Endpoint.takeOver": [
        # The operands of the test of the ticket text, which is dumped as Python (`DUMP_PY`).
        ("text[head]", "byteAt text head", "m"), ("text[head + 1]", "byteAt text (head+1)", "m"),
        ("fields[0]", "byteAt fields 0", "m"), ("fields[1]", "byteAt fields 1", "m"),
        ("fields[18]", "byteAt fields 18", "m"),
        ("ROLLOVER_CODES[self.profile.name]", "6", "p"), ("ROLE_CODES[other]", "roleCode other", "p"),
        ("_x != self.session",
         "(do let old ← attr self Handle.label; pure (decide ({x} ≠ long old)))", "m"),
        ("_x != label", "decide ({x} ≠ long label)", "p"),
        ("any(self._sends(n) for n in names)",
         "(do let me ← attr self Handle.role; pure (names.any fun _ => decide (me = .alice)))", "m"),
        ("any(fields[19 + 4 * count:])",
         "(fields.drop (19+4*count)).any fun b => decide (b ≠ 0)", "p"),
        ("names != sorted(set(names))", "!decide (names.Pairwise (· < ·))", "p"),
        ('self._ticket(_x, [8, 9, 10], 11, chunk, issuer="alice")',
         "(do let k ← attr self Handle.dataKey; let old ← attr self Handle.label; "
         "pure (C.ticket .alice k old {x} [8,9,10] 11 chunk))", "m"),
        ("xor_bytes(_x, _y)", "xorBytes {x} {y}", "p"),
        ('{"state": "ticket_refused", "role": "taker", "reason": reason, "final": final}',
         "Answer.mk .refused []", "p"),
        ("receipt = receipt_tags(self.profile, key, masks, "
         "receipt_parts(self.profile, other, self.session, label, seed))",
         "let old ← attr self Handle.label\nlet receipt := C.receipt .alice key masks old label seed",
         "s")]}
REPRESENTATIONS |= {"issued.request", "batch.request"}
# What a leaf of the dump alone leaves out, for the notes of its function.
LEAF_NOTES = {
    ("Endpoint.openWithReceipt",
     'self.db.execute("UPDATE opening SET attempts_left=? WHERE id=1", (left,))'):
        "SQLite stores the integer, which is -1 on a row with no check left; the model stores 0. Both"
        " are at most 0, and the row is deleted before the transaction ends"}
# A local that a test has narrowed: after the statement `if T: return ...` whose first line is
# listed, the local is read with the type given here (a value of another type is outside the model; none
# passes the test). `Controller._matches` returns `False` for `None`.
NARROWED = {("Controller.matches",
             "if type(batch) is not LocalBatch or type(batch.request) is not LocalRequest:"): ("batch", "Batch")}
# Entries of the translator's tables that the dump does not apply in the function they are listed
# for: the Python is dumped instead, and the calls of dumped functions in it run as Python. The
# translator keeps them. Each removed entry is named in the notes of the function, and the dump
# stops if one of them is no longer in the tables (`Dumper.__init__`).
# * `a.offer_rotation(*left)["state"]`: the call of `Core.offer_rotation` runs as Python, and the
#   key of the dict it returns is read by a leaf over its value (`DICT_RESULTS`);
# * `b.take_rotation(ticket, *right)`: the call of `Core.take_rotation` runs as Python;
# * `x.activate(taken["document"], a.session)["state"]`: the call of `Core.activate` runs as
#   Python, and its value, the state of the dict it returns, is the value of the subscript
#   (`DICT_RESULTS`). In a world whose opening row has no check left, `open_with_receipt` differs
#   from the translation (`Endpoint_openWithReceipt_sem`); no reached world has one;
# * `Core(*left)`, `Core(*right)`: `with Core(...) as x` constructs the Core as Python and exits by
#   `coreBlock`, as in `provision_pair` (`Dumper.ctor`).
# `*left` and `*right` pass the pair of paths of `left = _files(...)`, `right = _files(...)`
# (`Dumper.files_local`).
# In `Controller.release`, `not self._agree(issued, fetched)`: the call of the static method
# `Controller._agree` runs as Python.
# In `Controller._matches`, the two statements that return `False`: their tests are dumped operand by
# operand, with the leaves of `DUMP_LEAVES`.
# In `Endpoint._new_store`, the call of `provision` runs as Python. In `provision`, the tests of
# `None` run as Python, and the three statements of `DUMP_LEAVES` replace their table entries.
# In `Endpoint.hand_over` and `Endpoint.take_over`, the statements that call translated functions run
# as Python, and `return refused(...)` is the body of the nested function (`INLINED`).
_LEAVE = ["new_store, new_anchor = self._paths(new_store, new_anchor)",
          "with self._step():\n    record = self._record()\n"
          "return self._result(record, self._finish(record))"]
DUMP_PY = {"Endpoint.handOver": _LEAVE + [
               "self._new_store(new_store, new_anchor, seed, label, opening=(key, masks, self.session))",
               'for name, _ in rows[:count + 1]: self._take_chunk(name, purpose="ticket")'],
           "Endpoint.takeOver": _LEAVE + [
               'expected = self._ticket(self._successor([]), [8, 9, 10], 11, chunk, issuer="alice")',
               "text = xor_bytes(cipher, chunk[:block])\n"
               "head = len(CONTROL_PREFIX)\nfields = text[head + 2:]\n"
               'names = [int.from_bytes(fields[19 + 4 * index:23 + 4 * index], "big") '
               "for index in range(count)]\n"
               'identifiers = ["%s-%08x" % (self.session.hex(), name) for name in names]\n'
               "label = self._successor(identifiers)",
               "text[:head] != CONTROL_PREFIX or text[head] != CONTROL_VERSION "
               "or text[head + 1] != PURPOSE_TICKET "
               "or fields[0] != ROLLOVER_CODES[self.profile.name] "
               "or fields[1] != ROLE_CODES[other] or fields[2:10] != self.session "
               "or fields[10:18] != label or fields[18] != count "
               "or any(fields[19 + 4 * count:]) "
               "or names != sorted(set(names)) or any(self._sends(n) for n in names)",
               "refused(_r)", "refused(_r, True)", "refused(_r, final=True)"],
           "Endpoint.newStore": [
               "provision(staged(new_store), self.role, seed, self.direction, self.profile, label, "
               "limits[0], limits[1], None if new_anchor is None else staged(new_anchor), "
               "self.strict, self.status, opening=opening, depth=self.depth + 1, "
               "whole_batches=self._batch_only, rotation_starts=self.rotation_starts, "
               "session_cap=self.session_cap, stream=self.stream, managed=self.managed)"],
           "provision": ["session_cap is not None", "rotation_starts is not None", "anchor is not None",
                         "opening is not None"],
           "Controller.matches": [
               "if type(batch) is not LocalBatch or type(batch.request) is not LocalRequest: return False",
               "type(request.session) is not bytes or type(request.generation) is not int "
               "or type(request.names) is not tuple or any(type(n) is not int for n in request.names) "
               "or request != LocalRequest(self._label, self._depth, names)"],
           "Controller.rotate": ['a.offer_rotation(*left)["state"]', "b.take_rotation(ticket, *right)",
                                 'x.activate(taken["document"], a.session)["state"]', "Core(*left)",
                                 "Core(*right)"],
           "Controller.release": ["not self._agree(issued, fetched)"]}
# The dicts that calls of dumped functions return, read by a constant key `call(...)[key]`: the
# Lean type of the value of the call and the keys it represents. A handoff result (`_result` of
# `Endpoint`) is an `Answer`, the tuple of its kept keys `state` and `document`; on `None` its
# subscript raises, as in CPython (`someM`). The dict that `open_with_receipt` returns, and
# so the value of `Core.activate`, is represented by its state (`Word`): its key `state` is the
# value itself.
DICT_RESULTS = {"Core.offerRotation": ("Answer", ("state", "document")),
                "Core.takeRotation": ("Answer", ("state", "document")),
                "Core.activate": ("Word", ("state",))}

# Locals that hold `None` or an object at a leaf whose Python subscripts them, reads an attribute of
# them or unpacks them: on `None` CPython raises there (`TypeError`, `AttributeError`), and the leaf
# reads the local with `someM` (`Python.Enc`), which raises on `None`. A leaf whose Python does no
# such operation on the local keeps `decM`, for which `None` is outside the model. Each use is named
# in the notes. That `None` arrives nowhere else is not assumed: a proof of `Python/Methods` fails
# where it does.
NONE_RAISES = {("Controller.rotate", "taken"), ("Endpoint.finish", "record"),
               ("Controller.agree", "fetched")}

# The call tree of `Controller.start` (section 3.30 of SOUNDNESS.md).
START_TREE = ["wireId", "children", "fromRaw", "Endpoint.kept", "Endpoint.live", "Endpoint.anchored",
          "Endpoint.writeAnchor", "Endpoint.step", "Endpoint.spendStart", "Endpoint.takeMask",
          "Endpoint.nextParent", "Endpoint.start", "Core.side", "Core.transition", "Core.status",
          "Core.start", "identities", "Controller.floor", "witness", "Controller.authorize",
          "Controller.start"]
# Every translated function; a call of one of these is dumped as a call. TREE is set by
# `order()` below: callees before callers where the call graph allows it.
CALLS_TO = {s.lean for s in T.FUNCTIONS}
TREE = [s.lean for s in T.FUNCTIONS]
CALL_TEXT = re.compile(r"\s*\(?\s*([A-Za-z][\w.]*)((?:\s+(?:\{\w+\}|[A-Za-z_]\w*))*)\s*\)?\s*")

PROP_LEAVES = []


def is_prop(text):
    """A Lean text that is a proposition at its top level: a connective or relation outside
    every parenthesis (Bool texts of the table use decide, !, &&, || and ==)."""
    t = text.strip()
    while t.startswith("(") and t.endswith(")"):
        depth, ok = 0, True
        for i, ch in enumerate(t):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0 and i < len(t) - 1:
                ok = False
                break
        if not ok:
            break
        t = t[1:-1].strip()
    depth, top = 0, []
    for ch in t:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0:
            top.append(ch)
    top = "".join(top)
    return bool(re.search(r"[≠∨∧¬≤≥↔→]| = | < | > ", top))


class Unsupported(Exception):
    pass


def qual(spec):
    mod = os.path.splitext(os.path.basename(spec.path))[0]
    return mod + "." + (spec.cls + "." if spec.cls else "") + spec.name


class Dumper:
    def __init__(self, spec, tree):
        self.spec = spec
        self.tr = H.Translator(spec)
        own = [(src, lean, kind, H.stmts(src) if kind == "s" else H.expr(src))
               for src, lean, kind in DUMP_LEAVES.get(spec.lean, [])]
        # Entries of `DUMP_PY` are not applied here (new lists: the tables of `host_table`, which
        # the translator uses, are not changed). Each one must still be in the tables.
        self.dump_py = list(DUMP_PY.get(spec.lean, []))
        if self.dump_py:
            found = {e[0] for t in self.tr.tables for e in t if e[0] in self.dump_py}
            if found != set(self.dump_py):
                raise SystemExit("DUMP_PY of %s: no table entry for %s" % (
                    spec.lean, ", ".join(sorted(set(self.dump_py) - found))))
            self.tr.tables = [[e for e in t if e[0] not in self.dump_py] for t in self.tr.tables]
        self.own = {e[0] for e in own}
        if own:
            # Before the translator's tables (a new list: the tables of `host_table` are not
            # changed).
            self.tr.tables = [own] + self.tr.tables
        self.locals = ({"self"} | {a.arg for a in tree.args.args}
                       | {a.arg for a in tree.args.kwonlyargs})
        self.calls = set()
        self.notes = set()
        self.types = ptypes(spec.lean)
        self.tree = tree
        for n in ast.walk(tree):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                self.locals.add(n.id)
            if isinstance(n, ast.arg):
                self.locals.add(n.arg)
            if isinstance(n, ast.ExceptHandler) and n.name:
                # The name of `except E as x` is a local of the function.
                self.locals.add(n.name)

    # Leaves --------------------------------------------------------------------------
    def pyname(self, lean):
        inv = {v: k for k, v in T.RENAME.items()}
        x = inv.get(lean, lean)
        return x if x in self.locals else None

    def analyze(self, text, exclude):
        """Python locals read before any binding in the text, and Python locals the text binds."""
        reads, writes, bound = [], [], set()
        ident = r"(?<![\w.'])([A-Za-z_]\w*)(?![\w'?!])(?!\s*:=)"
        for line in [x for x in text.split("\n") if x.strip()]:
            m = re.match(r"\s*let\s+\(?([A-Za-z_]\w*)(?:\s*,\s*([A-Za-z_]\w*))?\)?\s*(?::=|←)\s*(.*)$", line)
            rhs = m.group(3) if m else line
            inner = set(re.findall(r"\b(?:let|fun)\s+\(?([A-Za-z_]\w*)", rhs))
            # COV: every binder of `fun b1 b2 ... =>`, also after a typed `(_ : Unit)`; before,
            # `name` in `fun (_ : Unit) name =>` was taken for a read of the Python local.
            for mf in re.finditer(r"\bfun\s+(.*?)=>", rhs):
                inner |= set(re.findall(r"[A-Za-z_]\w*", re.sub(r":[^()]*", "", mf.group(1))))
            for x in re.findall(ident, rhs):
                if x in exclude or x in bound or x in inner or x in reads:
                    continue
                if self.pyname(x):
                    reads.append(x)
            if m:
                for x in (m.group(1), m.group(2)):
                    if x and self.pyname(x):
                        bound.add(x)
                        if x not in writes:
                            writes.append(x)
        return reads, writes

    def free(self, text, exclude):
        bound = set(re.findall(r"\b(?:let|fun)\s+\(?([A-Za-z_]\w*)", text))
        return sorted(x for x in set(re.findall(r"(?<![\w.'])([A-Za-z_]\w*)(?![\w'?!])(?!\s*:=)", text))
                      if x in self.locals and x not in exclude and x not in bound)

    def decode(self, p, hole=None):
        x = hole[1].id if hole is not None and isinstance(hole[1], ast.Name) else (
            self.pyname(p) or p if hole is None else None)
        if x is not None and (self.spec.lean, x) in OWNER_LOCALS:
            self.notes.add("`%s` is read as an `OwnerId`: `None` is the owner 0" % x)
            return "let %s ← OwnerId.n <$> (decM %s : M OwnerId); " % (p, p)
        if x is not None and (self.spec.lean, x) in ISSUER_LOCALS:
            self.notes.add("`%s` is read by `issuerM`: the text 'issuer' is true, 'taker' false" % x)
            return "let %s ← issuerM %s; " % (p, p)
        t = None
        if hole is not None:
            t = HINTS.get((self.spec.lean, hole[0], ast.unparse(hole[1]))) or HINTS.get((self.spec.lean, hole[0]))
            if t is None and isinstance(hole[1], ast.Name):
                t = self.cov_rebound_type(hole[1].id) or self.types.get(hole[1].id) or LOCAL_TYPES.get(
                    (self.spec.lean, hole[1].id))
        else:
            t = self.cov_rebound_type(self.pyname(p) or p) or self.types.get(p) or LOCAL_TYPES.get(
                (self.spec.lean, self.pyname(p) or p))
        read = "decM"
        if (self.spec.lean, x) in NONE_RAISES and self.takes_apart(x):
            read = "someM"
            self.notes.add("`%s` is read by `someM`: on `None` Python raises" % x)
        return "let %s ← (%s %s : M (%s)); " % (p, read, p, t) if t else "let %s ← %s %s; " % (
            p, read, p)

    def takes_apart(self, x):
        """The Python of the leaf being written subscripts the local `x`, reads an attribute of it
        or unpacks it."""
        for root in getattr(self, "leaf_nodes", []):
            for n in ast.walk(root):
                if isinstance(n, (ast.Subscript, ast.Attribute)) and isinstance(
                        n.value, ast.Name) and n.value.id == x:
                    return True
                if isinstance(n, ast.Assign) and isinstance(n.value, ast.Name) and (
                        n.value.id == x) and isinstance(n.targets[0], (ast.Tuple, ast.List)):
                    return True
        return False

    def cov_rebound_type(self, x):
        """COV: a parameter that a statement leaf has bound again holds the leaf's value, whose
        type is in COV_REBOUND (for example `pair` after `pair.need`), not the parameter's."""
        return COV_REBOUND.get((self.spec.lean, x)) if x in getattr(self, "cov_written", set()) else None

    def leaf(self, text, holes, kind, node=None):
        """A Lean function on values for the Lean text of a table entry."""
        names = list(holes)
        owner = node is not None and any(
            (f, ast.unparse(node)) in OWNER_RESULTS for f in (None, self.spec.lean))
        if owner:
            self.notes.add("`%s` is written as an `OwnerId`: the owner 0 is `None`" % ast.unparse(node))
        if kind == "p" and len(names) == 1 and text.strip() == "{%s}" % names[0]:
            return "(.leaf (fun vs => match vs with | [v] => pure v | _ => bad) [%s])" % self.ex(holes[names[0]])
        if kind == "p" and not names and text.strip() in self.locals:
            return "(.name %s)" % q(text.strip())
        free, _ = self.analyze(fill(text, names), set("h_" + k for k in names))
        args = [self.ex(holes[k]) for k in names] + ["(.name %s)" % q(self.pyname(x)) for x in free]
        self.leaf_nodes = [] if node is None else [node]  # `ex` above has written other leaves
        params = ["h_" + k for k in names] + free
        body = fill(text, names)
        pat = "[" + ", ".join(params) + "]"
        dec = "".join(self.decode("h_" + k, (k, holes[k])) for k in names) + "".join(
            self.decode(x) for x in free)
        if kind == "p" and is_prop(body):
            # The table writes a proposition (as the translation's `if` does); Python tests a
            # bool, so the leaf yields its decision.
            PROP_LEAVES.append(body)
            run = "pure (enc (decide (%s)))" % body
        elif kind == "p":
            run = ("pure (enc (OwnerId.of (%s)))" if owner else "pure (enc (%s))") % body
        else:
            run = ("let r ← (%s); pure (enc (OwnerId.of r))" if owner else
                   "let r ← (%s); pure (enc r)") % body
        fun = "(fun vs => match vs with | %s => do %s%s | _ => bad)" % (pat, dec, run)
        return "(.leaf %s [%s])" % (fun, ", ".join(args))

    def note_unused(self, entry, env, text):
        """An entry whose Lean text does not use a hole of its Python pattern: the leaf has the
        same meaning whatever that subexpression is, which the dump names."""
        if entry[2] in "sc":  # the operands of a `raise` inside the text have no effect either
            for n in ast.walk(ast.parse(text)):
                if isinstance(n, ast.Raise):
                    self.raise_operands(n)
        if entry[2] == "c":
            return  # a refusal; its message is not modelled, as no exception carries one
        unused = [(k[1], v) for k, v in env.items()
                  if "{%s}" % k[1] not in entry[1] and k[1] != "s" and isinstance(v, ast.AST)
                  and not (isinstance(v, ast.Constant) and isinstance(v.value, str))]
        if unused:
            self.notes.add("`%s` is `%s` whatever %s" % (
                text.split("\n")[0][:60], " ".join(entry[1].split())[:60],
                " and ".join("`%s`" % ast.unparse(v)[:40] for _, v in unused)
                + (" is" if len(unused) == 1 else " are")))

    def own_note(self, entry, text):
        """Name the use of a leaf of the dump alone (`DUMP_LEAVES`)."""
        if entry[0] in self.own and entry[0] not in REPRESENTATIONS:
            self.notes.add("`%s` is `%s`, a leaf of the dump alone" % (
                " ".join(text.split())[:80],
                " ".join(entry[1].replace("{{", "{").replace("}}", "}").split())[:120]))

    def rule(self, node, kind):
        entry, env = self.tr.rule(node, kind)
        if not entry:
            return None
        self.note_unused(entry, env, ast.unparse(node))
        holes = {k[1]: v for k, v in env.items() if "{%s}" % k[1] in entry[1]}
        return entry, holes

    # COV: unreachable parts --------------------------------------------------------
    def cov_const(self, n):
        """True or False when the dump of `n` is a constant: a leaf whose Lean text is `true`
        or `false` with no argument, a Python constant, or `not`/`and`/`or` of such. None
        otherwise. A Python local is never constant (its value is the caller's)."""
        if isinstance(n, ast.Name) and n.id in self.locals:
            return None
        saved = set(self.notes)
        called = self.callee(n)  # a call runs as Python, never as a constant leaf
        self.notes = saved
        if called:
            return None
        entry, env = self.tr.rule(n, "e")
        if entry:
            holes = [k for k in env if "{%s}" % k[1] in entry[1]]
            text = entry[1].strip()
            return text == "true" if not holes and entry[2] == "p" and text in ("true", "false") else None
        if isinstance(n, ast.Constant) and (n.value is True or n.value is False):
            return n.value
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            c = self.cov_const(n.operand)
            return None if c is None else not c
        if isinstance(n, ast.BoolOp):
            stop = not isinstance(n.op, ast.And)
            for v in n.values:
                c = self.cov_const(v)
                if c is None or c is stop:
                    return c
            return not stop
        return None

    def cov_ends(self, s):
        """Every run of the statement leaves the function by `return` or `raise`, in PySem for
        any methods and generators: only `return`, `raise` and `if` count (not `with`)."""
        if isinstance(s, (ast.Return, ast.Raise)):
            return True
        if isinstance(s, ast.If):
            c = self.cov_const(s.test)
            ends = lambda b: any(self.cov_ends(x) for x in b)  # noqa: E731
            return ends(s.body) if c is True else ends(s.orelse) if c is False else (
                ends(s.body) and ends(s.orelse))
        return False

    STATE = ("notes", "calls", "unset", "skipped", "dropped", "opaque", "cov_written", "leaf_unset")

    def cov_snap(self):
        snap = {k: getattr(self, k) for k in self.STATE if hasattr(self, k)}
        snap = {k: (set(v) if isinstance(v, set) else dict(v) if isinstance(v, dict) else list(v))
                for k, v in snap.items()}
        return snap, list(PROP_LEAVES)

    def cov_restore(self, snap):
        state, props = snap
        for k in self.STATE:
            if k in state:
                setattr(self, k, state[k])
            elif hasattr(self, k):
                delattr(self, k)
        PROP_LEAVES[:] = props

    def cov_dead(self, what, run, why, empty, text):
        """COV: an unreachable part is dumped if it can be; otherwise `bad`, the outcome of what
        the model does not have, is put in its place, which the notes name. The notes say "never
        run"; the theorems of `Python/Methods` check it, since they hold for no value of `bad`."""
        snap = self.cov_snap()
        try:
            return run()
        except Unsupported:
            self.cov_restore(snap)
            self.notes.add("%s: never run, as %s is constant; %s" % (what, why, text))
            return empty

    def note_string(self, s, lean):
        """COV: a Python string that the table writes as a Lean value: named when the encoding
        of that value is another Python value."""
        m = re.fullmatch(r"(?:Word\.|\.)?(\w+)", lean)
        if lean.startswith("Word.") and m and m.group(1) in WORD_TEXT:
            if WORD_TEXT[m.group(1)] != s:
                self.notes.add("the string `%r` is `%s`, which `Enc Word` writes as `%r`"
                               % (s, lean, WORD_TEXT[m.group(1)]))
        elif lean in ("Role.alice", "Role.bob"):
            if lean[5:] != s:
                self.notes.add("the string `%r` is represented by `%s`" % (s, lean))
        else:
            self.notes.add("the string `%r` is represented by `%s`" % (s, lean))

    def cov_text(self, n):
        return ast.unparse(n).split("\n")[0][:60]

    def cov_noop(self, body):
        """Statements that are each a leaf of kind f with an empty Lean text (closing a private
        connection: no effect in the model, never fails)."""
        for x in body:
            if not isinstance(x, ast.Expr):
                return False
            entry, _ = self.tr.rule(x.value, "f")
            if not entry or entry[1].strip():
                return False
        return True

    # Expressions -----------------------------------------------------------------
    def call_of(self, n, entry, holes):
        """A call of a translated function in PY_CALLS: the call runs as Python, and the method
        table names the callee by its Lean name."""
        lean = self.callee(n)
        if not lean:
            return None
        self.calls.add(lean)
        f = n.func
        if isinstance(f, ast.Attribute) and (
                (self.spec.cls, ast.unparse(f.value)) in RECEIVERS
                or (self.spec.lean, ast.unparse(f.value)) in RECEIVERS):
            cls = RECEIVERS.get((self.spec.cls, ast.unparse(f.value))) or RECEIVERS[
                (self.spec.lean, ast.unparse(f.value))]
            self.notes.add("`%s.%s(...)` calls `%s.%s`: `%s` is %s %s" % (
                ast.unparse(f.value), f.attr, cls, f.attr, ast.unparse(f.value),
                "an" if cls[0] in "AEIOU" else "a", cls))
        if isinstance(f, ast.Name) and (self.spec.lean, f.id) in IMPORTED:
            self.notes.add("`%s(...)` calls the imported function `%s`" % (f.id, lean))
        return "(.call %s [%s])" % (q(lean), ", ".join(self.bind(n, lean)))

    def callee(self, n):
        """The Lean name of the translated function that a call node calls, if it is in
        PY_CALLS: by the table entry of the call, else by the name of the function."""
        if not isinstance(n, ast.Call):
            return None
        r = self.rule(n, "e")
        if r:
            m = CALL_TEXT.fullmatch(r[0][1])
            if m and m.group(1) in CALLS_TO:
                return m.group(1)
        f = n.func
        for sp in T.FUNCTIONS:
            if sp.lean not in CALLS_TO:
                continue
            mod = os.path.splitext(os.path.basename(sp.path))[0]
            if isinstance(f, ast.Name) and f.id == sp.name and not sp.cls and sp.path == self.spec.path:
                return sp.lean
            if (isinstance(f, ast.Attribute) and f.attr == sp.name and isinstance(f.value, ast.Name)
                    and f.value.id == mod and not sp.cls):
                return sp.lean
            if (isinstance(f, ast.Attribute) and f.attr == sp.name and isinstance(f.value, ast.Name)
                    and f.value.id == "self" and sp.cls == self.spec.cls and sp.path == self.spec.path):
                return sp.lean
        if isinstance(f, ast.Attribute):
            cls = RECEIVERS.get((self.spec.cls, ast.unparse(f.value))) or RECEIVERS.get(
                (self.spec.lean, ast.unparse(f.value)))
            for sp in T.FUNCTIONS:
                if cls and sp.cls == cls and sp.name == f.attr and sp.lean in CALLS_TO:
                    return sp.lean
        if isinstance(f, ast.Name) and (self.spec.lean, f.id) in IMPORTED:
            return IMPORTED[(self.spec.lean, f.id)]
        return None

    def ctor(self, n):
        """`C(...)` for a class of CTORS: the constructor runs `__init__` as Python on the new
        object, a handle, and its value is that handle. None for another node."""
        if not (isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in CTORS):
            return None
        init = CTORS[n.func.id]
        if init == "Core.open":
            a = n.args[0] if n.args else None
            if not (isinstance(a, ast.Starred) and (isinstance(a.value, ast.Call)
                    and isinstance(a.value.func, ast.Name) and a.value.func.id == "_files"
                    or isinstance(a.value, ast.Name) and self.files_local(a.value.id))):
                return None
            obj = self.ex(a.value)
            self.notes.add("`%s` is the handle of its files, on which `Core.__init__` runs"
                           % self.cov_text(n))
        else:
            obj = "(.name \"self\")"
            self.notes.add("`%s` is the handle `self` of the Core, on which `Endpoint.__init__` runs"
                           " (the class `_Store` inherits it)" % self.cov_text(n))
        self.calls.add(init)
        return "(.leaf (fun vs => match vs with | [o, _] => pure o | _ => bad) [%s, (.call %s [%s])])" % (
            obj, q(init), ", ".join(self.bind(n, init, [obj])))

    def files_local(self, name):
        """A local of the function whose every binding is `name = _files(root, depth, role)`
        (one target, three positional arguments): it holds the pair of paths of the files of
        `role` at `depth`, which the dump writes as the handle of the files (`files`). A
        parameter, or a name also bound otherwise (another assignment, a loop, `as`, `del`, an
        unpacking), is not one."""
        if name in {a.arg for a in self.tree.args.args + self.tree.args.kwonlyargs}:
            return False
        stores = [n for n in ast.walk(self.tree) if isinstance(n, ast.Name) and n.id == name
                  and isinstance(n.ctx, (ast.Store, ast.Del))]
        good = [n for n in ast.walk(self.tree) if isinstance(n, ast.Assign) and len(n.targets) == 1
                and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name
                and isinstance(n.value, ast.Call) and isinstance(n.value.func, ast.Name)
                and n.value.func.id == "_files" and len(n.value.args) == 3 and not n.value.keywords]
        return bool(stores) and len(stores) == len(good)

    def files(self, n):
        """`_files(root, depth, role)` (a locked function): the handle of the files of `role` at
        `depth`, `Ref.mk role depth`. The root is evaluated and not read."""
        self.notes.add("`%s` is the handle `Ref.mk role depth` of its files" % self.cov_text(n))
        return ("(.leaf (fun vs => match vs with | [_, d, r] => do let d ← (decM d : M Nat); "
                "let r ← (decM r : M Role); pure (enc (Ref.mk r d)) | _ => bad) [%s])"
                % ", ".join(self.ex(a) for a in n.args))

    def bind(self, n, lean, recv=None):
        """The arguments of a call as CPython binds them: the receiver of a method, the
        positional arguments, the keyword arguments in parameter order, and the constant
        defaults. A class method gets its class from the method table; a default that is not
        a constant is left to the method table."""
        sp = next(x for x in T.FUNCTIONS if x.lean == lean)
        tree = ast.parse(open(os.path.join(REPO, sp.path), encoding="utf-8").read())
        scope = tree.body
        if sp.cls:
            scope = next(x for x in scope if isinstance(x, ast.ClassDef) and x.name == sp.cls).body
        fd = next(x for x in scope if isinstance(x, ast.FunctionDef) and x.name == sp.name)
        cm = any(isinstance(d, ast.Name) and d.id == "classmethod" for d in fd.decorator_list)
        # COV: a static method gets no receiver, as in CPython.
        sm = any(isinstance(d, ast.Name) and d.id == "staticmethod" for d in fd.decorator_list)
        names = [a.arg for a in fd.args.args][1 if cm else 0:]
        kwonly = [a.arg for a in fd.args.kwonlyargs]
        dflt = dict(zip([a.arg for a in fd.args.args][len(fd.args.args) - len(fd.args.defaults):],
                        fd.args.defaults))
        dflt.update({a.arg: d for a, d in zip(fd.args.kwonlyargs, fd.args.kw_defaults) if d})
        f = n.func
        if recv is None:
            recv = []
            if isinstance(f, ast.Attribute) and not cm and not sm and not (
                    isinstance(f.value, ast.Name) and f.value.id not in self.locals):
                recv = [self.ex(f.value)]
        args = []
        for a in n.args:
            if (isinstance(a, ast.Starred) and isinstance(a.value, ast.Call)
                    and isinstance(a.value.func, ast.Name) and a.value.func.id == "_files"):
                # `*_files(...)`: the pair (store path, anchor path). The store path is the
                # handle of its files; the anchor path has no value here.
                self.notes.add("`*%s` passes the store path, which is the handle of its files, and"
                               " the anchor path, the placeholder `.obj .other`"
                               % self.cov_text(a.value))
                args += [self.ex(a.value), "(.const (.obj .other))"]
            elif (isinstance(a, ast.Starred) and isinstance(a.value, ast.Name)
                  and self.files_local(a.value.id)):
                # `*left` where `left = _files(...)` is the only binding of `left`: the same pair.
                self.notes.add("`*%s` passes the store path, which is the handle of its files, and"
                               " the anchor path, the placeholder `.obj .other`: `%s` is bound only"
                               " to `_files(...)`" % (a.value.id, a.value.id))
                args += [self.ex(a.value), "(.const (.obj .other))"]
            elif isinstance(a, ast.Starred):
                raise Unsupported("a starred argument: " + ast.unparse(n))
            else:
                args.append(self.ex(a))
        pos = recv + args
        if len(pos) > len(names):
            raise Unsupported("positional arguments beyond the parameters: " + ast.unparse(n))
        bound = dict(zip(names, pos))
        order = names + kwonly
        given = [k.arg for k in n.keywords]
        if (any(k is None or k not in order or k in bound for k in given)
                or given != sorted(given, key=order.index)):
            # CPython evaluates arguments in source order; the call evaluates them in parameter
            # order, so the two must agree.
            raise Unsupported("keyword arguments out of parameter order: " + ast.unparse(n))
        for k in n.keywords:
            bound[k.arg] = self.ex(k.value)
        out = []
        for i, x in enumerate(order):
            if x in bound:
                out.append(bound[x])
            elif x in dflt and isinstance(dflt[x], (ast.Constant, ast.Tuple)) and all(
                    isinstance(c, (ast.Constant, ast.Tuple, ast.Load)) for c in ast.walk(dflt[x])):
                out.append(self.ex(dflt[x]))
            elif x in dflt:
                # The method table binds this default and the ones after it.
                if any(y in bound for y in order[i:]):
                    raise Unsupported("argument after a default that is not a constant: "
                                      + ast.unparse(n))
                break
            else:
                raise Unsupported("missing argument %s of %s" % (x, lean))
        return out

    def compare(self, n):
        ops = {ast.Lt: "lt", ast.LtE: "le", ast.Gt: "gt", ast.GtE: "ge", ast.Eq: "eq",
               ast.NotEq: "ne", ast.Is: "is_", ast.IsNot: "isNot"}
        if any(type(o) not in ops for o in n.ops):
            raise Unsupported("comparison operator outside the subset: `%s`" % ast.unparse(n)[:80])
        for x in [n.left] + n.comparators:
            # A caller's argument of an unexpected type is the placeholder `.obj .other`, for which
            # `is None` is false: it stands for a caller's `None` as well, so that test is refused.
            if (any(isinstance(o, (ast.Is, ast.IsNot)) for o in n.ops) and isinstance(x, ast.Name)
                    and "Loose" in self.types.get(x.id, "") and not self.cov_rebound_type(x.id)):
                raise Unsupported("`is` on the caller's argument `%s`, which may have any type: `%s`"
                                  % (x.id, ast.unparse(n)[:60]))
        return "(.cmp %s [%s] [%s])" % (self.ex(n.left), ", ".join("." + ops[type(o)] for o in n.ops),
                                        ", ".join(self.ex(c) for c in n.comparators))

    def is_call(self, n):
        return bool(self.callee(n))

    def is_status_sub(self, m):
        """`x.status()[key]` with a constant key, where `x.status()` is a call of `Core.status`."""
        if not (isinstance(m, ast.Subscript) and isinstance(m.slice, ast.Constant)
                and type(m.slice.value) is str and isinstance(m.value, ast.Call)):
            return False
        snap = self.cov_snap()
        try:
            return self.callee(m.value) == "Core.status"
        finally:
            self.cov_restore(snap)

    def has_status_sub(self, n):
        return any(self.is_status_sub(m) for m in ast.walk(n) if m is not n)

    def status_sub(self, n):
        """`x.status()[key]`: the call runs as Python, and the subscript reads the component of
        the key in the tuple that represents the status dict (`statusKey` of `Python.Enc`)."""
        key = n.slice.value
        if key not in T.RECORDS["Core.status"][1]:
            raise Unsupported("a key of the status dict that the translation does not keep: %r" % key)
        self.notes.add("`%s` reads the component %r of the tuple that represents the status dict"
                       % (self.cov_text(n), key))
        return "(.leaf (fun vs => match vs with | [v] => statusKey %s v | _ => bad) [%s])" % (
            q(key), self.call_of(n.value, None, None))

    def constant(self, name):
        """The value of a module constant of `MODULE_CONSTANTS`, read from the source."""
        tree = ast.parse(open(os.path.join(REPO, self.spec.path), encoding="utf-8").read())
        found = [st.value for st in tree.body if isinstance(st, ast.Assign) and any(
            isinstance(t, ast.Name) and t.id == name for t in st.targets)]
        for st in tree.body:  # `A, B = 1, 2`
            if isinstance(st, ast.Assign):
                for t in st.targets:
                    if isinstance(t, ast.Tuple) and any(
                            isinstance(x, ast.Name) and x.id == name for x in t.elts):
                        same = (isinstance(st.value, ast.Tuple) and len(st.value.elts) == len(t.elts)
                                and all(isinstance(x, ast.Name) for x in t.elts))
                        found += [v for x, v in zip(t.elts, st.value.elts) if x.id == name] if same else [None]
        if len(found) != 1 or not isinstance(found[0], ast.Constant) or type(
                found[0].value) not in (int, bytes):
            raise Unsupported("`%s` is not one constant of its module" % name)
        self.notes.add("`%s` is the constant `%r` of its module" % (name, found[0].value))
        return self.ex(found[0])

    def dict_key(self, n):
        """`call(...)[key]` with a constant key, where the call is of a function of
        `DICT_RESULTS`: the call runs as Python, and a leaf over its value reads the key, as
        `statusKey` reads the status dict. None for another node."""
        if not (isinstance(n, ast.Subscript) and isinstance(n.slice, ast.Constant)
                and type(n.slice.value) is str and isinstance(n.value, ast.Call)):
            return None
        snap = self.cov_snap()
        try:
            lean = self.callee(n.value)
        finally:
            self.cov_restore(snap)
        if lean not in DICT_RESULTS:
            return None
        ty, keys = DICT_RESULTS[lean]
        key = n.slice.value
        if key not in keys:
            raise Unsupported("a key of the dict of %s that the translation does not keep: %r"
                              % (lean, key))
        call = self.call_of(n.value, None, None)
        if ty == "Word":
            self.notes.add("`%s` is the value of the call: the dict that `%s` returns is"
                           " represented by its state (`Word`)" % (self.cov_text(n), lean))
            return "(.leaf (fun vs => match vs with | [v] => pure v | _ => bad) [%s])" % call
        self.notes.add("`%s` reads the key %r of the dict that `%s` returns, decoded as `%s` (the"
                       " tuple of its kept keys %s); on `None` it raises" % (
                           self.cov_text(n), key, lean, ty, " and ".join("`%s`" % k for k in keys)))
        return ("(.leaf (fun vs => match vs with | [h_r] => do let h_r ← (someM h_r : M (%s)); "
                "pure (enc (h_r.%s)) | _ => bad) [%s])" % (ty, key, call))

    def ex(self, n, entry=True):
        # `ep.start(name).routes`: the call runs as Python; RoundFrames(b"", routes) is
        # represented by its routes (table entry RoundFrames(b"", _r)), so the attribute is the
        # value itself, and on None it raises (AttributeError).
        if (isinstance(n, ast.Attribute) and n.attr == "routes" and isinstance(n.value, ast.Call)
                and isinstance(n.value.func, ast.Attribute) and n.value.func.attr == "start"
                and not n.value.keywords and "Endpoint.start" in CALLS_TO):
            self.calls.add("Endpoint.start")
            self.notes.add("`.routes` of the value of `ep.start(name)` is that value, which"
                           " represents RoundFrames(b\"\", routes), and raises on None")
            c = "(.call \"Endpoint.start\" [%s])" % ", ".join(
                self.bind(n.value, "Endpoint.start"))
            return ("(.leaf (fun vs => match vs with | [.none] => raise | [v] => pure v"
                    " | _ => bad) [%s])" % c)
        key = (self.spec.lean, ast.unparse(n))
        if key in OPAQUE:
            self.opaque = getattr(self, "opaque", []) + [OPAQUE[key][1]]
            return OPAQUE[key][0]
        if self.is_status_sub(n):
            return self.status_sub(n)
        dk = self.dict_key(n)
        if dk:
            return dk
        oc = OVER_CALL.get((self.spec.lean, ast.unparse(n)))
        if oc:
            parts, body = oc
            subs = {ast.unparse(m): m for m in ast.walk(n)}
            args = [self.ex(subs[ast.unparse(ast.parse(t, mode="eval").body)]) for _, t, _ in parts]
            dec = "".join("let %s ← (decM %s : M (%s)); " % (x, x, ty) for x, _, ty in parts)
            self.notes.add("`%s` is the leaf `%s` over the values of %s" % (
                self.cov_text(n), body, " and ".join("`%s`" % t for _, t, _ in parts)))
            return "(.leaf (fun vs => match vs with | [%s] => do %spure (enc (%s)) | _ => bad) [%s])" % (
                ", ".join(x for x, _, _ in parts), dec, body, ", ".join(args))
        c = self.ctor(n)
        if c:
            return c
        if (isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "Path"
                and len(n.args) == 1 and not n.keywords):
            self.notes.add("`%s` is represented by its argument" % self.cov_text(n))
            return self.ex(n.args[0])
        if entry and ((self.spec.lean, ast.unparse(n)) in STRUCT
                      or (self.spec.lean, ast.unparse(n)) in PY_VALUES):
            self.notes.add("`%s` is dumped as Python, not as its table entry" % self.cov_text(n))
            return self.ex(n, entry=False)
        if entry and self.has_status_sub(n) and self.tr.rule(n, "e")[0]:
            # A table entry whose Python reads the status dict: the expression is dumped as
            # Python (the call of `status()` runs as Python), unless that is outside the subset.
            snap = self.cov_snap()
            try:
                out = self.ex(n, entry=False)
                self.notes.add("`%s` is dumped as Python, not as its table entry" % self.cov_text(n))
                return out
            except Unsupported:
                self.cov_restore(snap)
        if isinstance(n, ast.Compare) and self.callee(n.left):
            return self.compare(n)
        if isinstance(n, ast.Call) and self.callee(n) and not self.rule(n, "e"):
            return self.call_of(n, None, None)
        # A local variable means its value; a table entry for the same text (written for a
        # Lean context such as truthiness) is not applied to it.
        if isinstance(n, ast.Name) and n.id in self.locals:
            return "(.name %s)" % q(n.id)
        r = self.rule(n, "e") if entry else None
        if r:
            entry, holes = r
            c = self.call_of(n, entry, holes)
            if c:
                return c
            self.own_note(entry, ast.unparse(n))
            if (self.spec.lean, entry[0]) in LEAF_NOTES and entry[0] in self.own:
                self.notes.add(LEAF_NOTES[self.spec.lean, entry[0]])
            if entry[0] in FIXED_TEXTS:
                self.notes.add("the profile fact `%s` is `%s`" % (entry[0], entry[1]))
            if entry[0] in REPRESENTATIONS:
                self.notes.add("`%s` is represented by `%s`" % (
                    entry[0], entry[1].replace("{", "").replace("}", "")))
            elif isinstance(entry[3], ast.Constant) and type(entry[3].value) is str:  # COV
                self.note_string(entry[3].value, entry[1].strip())
            elif isinstance(entry[3], ast.Dict):  # COV
                self.notes.add("the dict `%s` is represented by `%s`" % (
                    " ".join(entry[0].split())[:60], " ".join(entry[1].split())[:60]))
            # COV: `fill` in `leaf` unescapes the braces once; unescaping here as well lost one
            # of `}}}}` (a record update inside a record update).
            text = entry[1]
            return self.leaf(text, holes, entry[2], n)
        if (isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "_files"
                and len(n.args) == 3 and not n.keywords):
            return self.files(n)
        if (isinstance(n, ast.Subscript) and isinstance(n.slice, ast.Constant)
                and type(n.slice.value) is int and n.slice.value >= 0):
            # `x[i]` on a tuple or a list, with a constant index (`itemAt`).
            self.notes.add("`%s` is `itemAt %d`: the element of a tuple or a list" % (
                self.cov_text(n), n.slice.value))
            return "(.leaf (fun vs => match vs with | [v] => itemAt %d v | _ => bad) [%s])" % (
                n.slice.value, self.ex(n.value))
        if isinstance(n, ast.Name) and n.id in MODULE_CONSTANTS.get(self.spec.lean, ()) and (
                n.id not in self.locals):
            return self.constant(n.id)
        if isinstance(n, ast.Name):
            if n.id in T.RENAME and T.RENAME[n.id].isdigit():
                return "(.const (enc (%s : Nat)))" % T.RENAME[n.id]
            if n.id in T.RENAME and n.id not in self.locals:
                return "(.const (enc %s))" % T.RENAME[n.id]
            return "(.name %s)" % q(n.id)
        if isinstance(n, ast.Constant):
            v = n.value
            if v is None:
                return "(.const .none)"
            if v is True or v is False:
                return "(.const (.bool %s))" % str(v).lower()
            if type(v) is int and v >= 0:
                return "(.const (enc (%d : Nat)))" % v
            if type(v) is int:
                return "(.const (.int %d))" % v
            if type(v) is bytes:
                return "(.const (.bytes %s))" % ("[" + ", ".join(str(b) for b in v) + "]")
            if type(v) is str:
                return "(.const (.str %s))" % q(v)
        if isinstance(n, ast.BoolOp):
            k = "and_" if isinstance(n.op, ast.And) else "or_"
            # COV: operands after a constant that stops the evaluation are never evaluated.
            stop, parts, dead = not isinstance(n.op, ast.And), [], None
            for v in n.values:
                if dead is None:
                    parts.append(self.ex(v))
                    if self.cov_const(v) is stop:
                        dead = self.cov_text(v)
                else:
                    parts.append(self.cov_dead("the operand `%s`" % self.cov_text(v), lambda v=v: self.ex(v),
                                               "`%s`" % dead, "(.leaf (fun _ => bad) [])",
                                               "`bad` in its place"))
            return "(.%s [%s])" % (k, ", ".join(parts))
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            return "(.not_ %s)" % self.ex(n.operand)
        if isinstance(n, ast.Compare):
            return self.compare(n)
        if isinstance(n, ast.BinOp):
            ops = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}
            if type(n.op) not in ops:
                raise Unsupported("operator outside the subset: `%s`" % ast.unparse(n)[:80])
            return "(.bin .%s %s %s)" % (ops[type(n.op)], self.ex(n.left), self.ex(n.right))
        if isinstance(n, (ast.Tuple, ast.List)):
            k = "tuple" if isinstance(n, ast.Tuple) else "list"
            return "(.%s [%s])" % (k, ", ".join(self.ex(x) for x in n.elts))
        if isinstance(n, ast.Subscript) and isinstance(n.slice, ast.Slice) and n.slice.step is None:
            lo = "(.const .none)" if n.slice.lower is None else self.ex(n.slice.lower)
            hi = "(.const .none)" if n.slice.upper is None else self.ex(n.slice.upper)
            return "(.slice %s %s %s)" % (self.ex(n.value), lo, hi)
        if isinstance(n, (ast.ListComp, ast.GeneratorExp)) and len(n.generators) == 1 and not (
                n.generators[0].ifs or n.generators[0].is_async):
            g = n.generators[0]
            return "(.comp [%s] %s %s)" % (", ".join(q(x) for x in self.names(g.target)),
                                           self.ex(g.iter), self.ex(n.elt))
        if isinstance(n, ast.IfExp):
            return self.ifexp(n)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and isinstance(
                n.func.value, ast.Name) and n.func.value.id == "self" and not n.keywords:
            self.notes.add("`%s` calls a method that is not translated: it has no entry in the"
                           " program, and the call is outside the model there" % self.cov_text(n))
            return "(.call %s [%s])" % (q(self.method(n.func.attr)), ", ".join(
                ["(.name \"self\")"] + [self.ex(a) for a in n.args]))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            if hasattr(builtins, n.func.id) and n.func.id not in self.module_names():
                # COV: a builtin is not a function of the module: no call by that name.
                raise Unsupported("call of the builtin `%s`" % n.func.id)
            return "(.call %s [%s])" % (q(self.function(n.func.id)), ", ".join(self.ex(a) for a in n.args))
        raise Unsupported("no leaf and no construct of the subset for `%s` (%s)" % (ast.unparse(n)[:80], type(n).__name__))

    def ifexp(self, n):
        """Python's conditional expression. COV: the branch a constant test never takes is
        dumped if it can be, else `raise` is put in its place."""
        c, why = self.cov_const(n.test), "`%s`" % self.cov_text(n.test)

        def part(b, dead):
            if not dead:
                return self.ex(b)
            return self.cov_dead("the expression `%s`" % self.cov_text(b), lambda: self.ex(b), why,
                                 "(.leaf (fun _ => bad) [])", "`bad` in its place")
        return "(.ifexp %s %s %s)" % (self.ex(n.test), part(n.body, c is False), part(n.orelse, c is True))

    def module_names(self):
        tree = ast.parse(open(os.path.join(REPO, self.spec.path), encoding="utf-8").read())
        return {x.name for x in tree.body if isinstance(x, (ast.FunctionDef, ast.ClassDef))}

    def names(self, t):
        if isinstance(t, ast.Name):
            return [t.id]
        if isinstance(t, ast.Tuple) and all(isinstance(x, ast.Name) for x in t.elts):
            return [x.id for x in t.elts]
        raise Unsupported("unpacking target `%s`" % ast.unparse(t)[:80])

    def method(self, name):
        cls, mod = self.spec.cls, os.path.splitext(os.path.basename(self.spec.path))[0]
        return "%s.%s.%s" % (mod, cls, name)

    def function(self, name):
        return "%s.%s" % (os.path.splitext(os.path.basename(self.spec.path))[0], name)

    # Statements ------------------------------------------------------------------
    def block(self, body):
        return "[" + ",\n  ".join(self.items(body)) + "]"

    def items(self, body):  # COV: the loop of `block`, returning the list of statements.
        out = []
        i = 0
        while i < len(body):
            st = body[i]
            if isinstance(st, ast.Expr) and self.callee(st.value):
                # A call of a translated function as a statement: the call runs as Python.
                out += self.stmt(st)
                i += 1
                continue
            if isinstance(st, ast.Assign) and isinstance(st.value, ast.Call) and isinstance(
                    st.value.func, ast.Name) and st.value.func.id in CTORS:
                # A constructor of CTORS: `__init__` runs as Python.
                out += self.stmt(st)
                i += 1
                continue
            hit = None
            for table in self.tr.tables:
                for entry in table:
                    if entry[2] not in "sc":
                        continue
                    pat, env = entry[3], {}
                    if len(body) - i >= len(pat) and H.match(pat, body[i:i + len(pat)], env):
                        hit = (entry, env, len(pat))
                        break
                if hit:
                    break
            if hit and (self.spec.lean, hit[0][0].split("\n")[0]) in STRUCT_STMTS:
                self.notes.add("`%s` is dumped statement by statement, not as its table entry"
                               % " ".join(hit[0][0].split())[:60])
                hit = None
            if hit:
                entry, env, k = hit
                stmts = body[i:i + k]
                self.note_unused(entry, env, "\n".join(ast.unparse(x) for x in stmts))
                self.own_note(entry, "\n".join(ast.unparse(x) for x in stmts))
                if entry[2] == "c":
                    self.notes.add("`%s` is a refusal that the environment may choose"
                                   % ast.unparse(stmts[0]).split("\n")[0][:60])
                    out.append("(.leafS [] [] (fun _ => do mayRefuse; pure []))")
                elif not entry[1].strip():
                    # The translator drops these statements. The semantics runs those it can;
                    # the others (reads whose values feed only dropped keys) are skipped and named.
                    for st in stmts:
                        self.cov_dropped = getattr(self, "cov_dropped", 0) + 1  # COV: see cov_setattr
                        snap = self.cov_snap()
                        try:
                            out += self.stmt(st)
                        except Unsupported:
                            # Notes of the part dumped before the refusal are not kept.
                            self.cov_restore(snap)
                            self.skipped = getattr(self, "skipped", []) + [ast.unparse(st).split("\n")[0][:60]]
                        finally:
                            self.cov_dropped -= 1
                elif all(isinstance(st, ast.Assign) and all(isinstance(t, (ast.Name, ast.Tuple))
                         for t in st.targets) and isinstance(st.value, (ast.Constant, ast.Tuple))
                         and all(isinstance(c, ast.Constant) for c in ast.walk(st.value)
                                 if not isinstance(c, (ast.Tuple, ast.Load))) for st in stmts):
                    # Constants assigned to locals: the entry gives their Lean representation
                    # (for example 0 for None); the semantics assigns the Python values.
                    for st in stmts:
                        out += self.stmt(st)
                elif (len(stmts) == 1 and isinstance(stmts[0], ast.Assign)
                      and len(stmts[0].targets) == 1 and isinstance(stmts[0].targets[0], ast.Name)
                      and self.is_call(stmts[0].value)):
                    # `x = <call of a translated function>`: the call runs as Python.
                    out += self.stmt(stmts[0])
                else:
                    out.append(self.stmt_leaf(entry, env, stmts))
                i += k
                if H.ends(stmts):
                    break
                continue
            s = body[i]
            i += 1
            out += self.stmt(s)
            narrow = isinstance(s, ast.If) and NARROWED.get(
                (self.spec.lean, ast.unparse(s).split("\n")[0]))
            if narrow:
                if s.orelse or not H.ends(s.body):
                    raise Unsupported("a narrowing test that does not leave the function")
                self.notes.add("`%s` is read as a `%s` after `%s`, which returns for the other values"
                               % (narrow[0], narrow[1], self.cov_text(s)))
                self.cov_written = getattr(self, "cov_written", set()) | {narrow[0]}
            if H.ends([s]):
                break
            if self.cov_ends(s) and i < len(body):
                # COV: an `if` that a constant decides leaves the function; what follows is
                # never run. It is dumped if it can be, else left out (the block ends there).
                rest = body[i:]
                out += self.cov_dead("the statements after `%s`" % self.cov_text(s),
                                     lambda: self.items(rest), "`%s`" % self.cov_text(s.test),
                                     ["(.expr (.leaf (fun _ => bad) []))"], "`bad` in their place")
                break
        return out

    def stmt_leaf(self, entry, env, stmts):
        holes = {k[1]: v for k, v in env.items() if "{%s}" % k[1] in entry[1]}
        names = list(holes)
        text = fill(entry[1], names)
        free, writes = self.analyze(text, set("h_" + k for k in names))
        for st in stmts:
            inner = {id(n) for c in ast.walk(st) if isinstance(c, ast.comprehension)
                     for n in ast.walk(c.target)}  # the variables of a comprehension are its own
            for n in ast.walk(st):
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store) and id(n) not in inner:
                    lean = T.RENAME.get(n.id, n.id)
                    if lean not in writes and not re.search(r"\b%s\b" % re.escape(lean), text):
                        # Assigned in Python, not computed by the leaf: left unset, named.
                        self.unset = getattr(self, "unset", []) + [n.id]
        params = ["h_" + k for k in names] + free
        args = [self.ex(holes[k]) for k in names] + ["(.name %s)" % q(self.pyname(x)) for x in free]
        self.leaf_nodes = stmts
        dec = "".join(self.decode("h_" + k, (k, holes[k])) for k in names) + "".join(
            self.decode(x) for x in free)
        lines = [cov_line(x) for x in text.split("\n") if x]
        if any(re.search(r"\|\s*pure\b", x) for x in lines):
            # COV: `let p := e | pure v` returns from the translated function in one branch; a
            # statement leaf yields only the locals it writes, so it cannot return.
            raise Unsupported("statement leaf that returns in one branch: " + " ".join(lines)[:120])
        renamed = None
        if (len(stmts) == 1 and isinstance(stmts[0], ast.Assign) and len(stmts[0].targets) == 1
                and isinstance(stmts[0].targets[0], ast.Name) and not writes and not H.ends(stmts)):
            m = re.match(r"\s*let\s+([A-Za-z_]\w*)\s*(?::=|←)", lines[-1])
            x = stmts[0].targets[0].id
            if m and m.group(1) != "_" and not self.pyname(m.group(1)) and x in getattr(self, "unset", []):
                # COV: `x = e` whose leaf binds another name: the leaf's value is assigned to x.
                renamed = (x, m.group(1))
                self.unset = [y for y in self.unset if y != x]
                self.notes.add("`%s` assigns `%s` the value of `%s` of its leaf" % (
                    self.cov_text(stmts[0]), x, m.group(1)))
        self.cov_written = getattr(self, "cov_written", set()) | {self.pyname(w) or w for w in writes}  # COV
        if H.ends(stmts):
            # COV: the statements end the function, as in the translation the Lean text ends
            # with the function's result. The leaf computes that value, and the statement
            # returns it as a Python value by `enc` (a raise inside the text is a raise).
            self.notes.add("`%s` returns `enc` of the value of `%s`" % (
                " ".join(ast.unparse(stmts[0]).split())[:60], "; ".join(lines)[:100]))
            fun = "(fun vs => match vs with | [%s] => do %slet r ← (do %s); pure (enc r) | _ => bad)" % (
                ", ".join(params), dec, "; ".join(lines))
            return "(.ret (.leaf %s [%s]))" % (fun, ", ".join(args))
        body = "; ".join(lines)
        outs = [q(self.pyname(w) or w) for w in writes]
        if renamed:
            writes, outs = [renamed[1]], [q(renamed[0])]
        res = "[" + ", ".join("enc %s" % w for w in writes) + "]"
        fun = "(fun vs => match vs with | [%s] => do %s%s; pure %s | _ => bad)" % (
            ", ".join(params), dec, body, res)
        if not hasattr(self, "leaf_unset"):
            self.leaf_unset = {}
        for y in getattr(self, "unset", []):
            self.leaf_unset.setdefault(y, "; ".join(" ".join(ast.unparse(x).split()) for x in stmts)[:80])
        for level in self.__dict__.get("leaf_writes", []):
            level.update(o.strip('"') for o in outs)
        return "(.leafS [%s] [%s] %s)" % (", ".join(args), ", ".join(outs), fun)

    def cov_setattr(self, s, t):
        """COV: `obj.attr = v` as the translation writes it: the "a" entry of the target, with
        the value as hole `v` (and the object as hole `s` when the entry has one). CPython
        evaluates the value, then the object, then sets the attribute: the leaf's arguments
        are evaluated in that order and its Lean text is the setting. Inside a statement that
        the translation drops, the entry does not apply (the translator never reaches it)."""
        if getattr(self, "cov_dropped", 0):
            raise Unsupported("attribute assignment inside a dropped statement")
        entry, env = self.tr.rule(t, "a")
        if not entry:
            raise Unsupported("assignment to `%s` without an attribute entry" % ast.unparse(t)[:80])
        env = dict([("_v", s.value)] + list(env.items()))
        return self.stmt_leaf((entry[0], entry[1], "s", None), env, [s])

    def raise_operands(self, s):
        """`raise X(...)` and `raise X(...) from y` are `Stmt.raise_`: the model raises without
        evaluating the exception or its cause. CPython evaluates both first; that agrees when
        neither has an effect, and an evaluation that fails raises as well. The dump accepts
        operands built from names, constants, operators, subscripts and calls by name of an
        exception class (`EXC_CLASSES`) or of `str`, `repr` and `len`, with comparisons,
        `and`/`or`, tuples, lists and f-strings among the operators. Anything else (an
        attribute, which may be a property, a method call, `:=`, `lambda`, `await`, `yield`) is
        refused."""
        allowed = (ast.Name, ast.Constant, ast.expr_context, ast.BinOp, ast.UnaryOp, ast.BoolOp,
                   ast.Compare, ast.Subscript, ast.Slice, ast.Tuple, ast.List, ast.JoinedStr,
                   ast.FormattedValue, ast.Call, ast.keyword, ast.operator, ast.unaryop,
                   ast.boolop, ast.cmpop)
        for part in (s.exc, s.cause):
            if part is None:
                continue
            for n in ast.walk(part):
                if not isinstance(n, allowed):
                    raise Unsupported("an operand of `raise` that may have an effect (%s): `%s`"
                                      % (type(n).__name__, ast.unparse(part)[:60]))
                if isinstance(n, ast.Call) and not (
                        isinstance(n.func, ast.Name)
                        and (n.func.id in EXC_CLASSES or n.func.id in ("str", "repr", "len"))):
                    raise Unsupported("a call in an operand of `raise` that is not an exception"
                                      " class, `str`, `repr` or `len`: `%s`" % ast.unparse(n)[:60])

    def inline(self, n):
        """`return f(...)` for a nested function `f` of `INLINED`: the statements of its body, which
        must end with `return`. The arguments must be constants, and the parameters may be read
        only inside a returned dict, whose leaf says what it keeps."""
        name = n.func.id
        found = [f for f in ast.walk(self.tree) if isinstance(f, ast.FunctionDef) and f.name == name]
        if len(found) != 1 or found[0].decorator_list or not H.ends(found[0].body):
            raise Unsupported("the nested function `%s` cannot be inlined" % name)
        f = found[0]
        params = {a.arg for a in f.args.args + f.args.kwonlyargs}
        given = list(n.args) + [k.value for k in n.keywords]
        if not all(isinstance(a, ast.Constant) for a in given) or len(given) > len(params) or any(
                k.arg not in params for k in n.keywords):
            raise Unsupported("the arguments of the inlined `%s`" % ast.unparse(n)[:80])
        inside = {id(x) for d in ast.walk(f) if isinstance(d, ast.Dict) for x in ast.walk(d)}
        if any(isinstance(x, ast.Name) and (x.id in params and id(x) not in inside or isinstance(
                x.ctx, ast.Store)) for st in f.body for x in ast.walk(st)):
            raise Unsupported("a local of the inlined `%s` used outside its dict" % name)
        self.notes.add("`return %s(...)` is the body of the nested function `%s`: its arguments are"
                       " read only in the dict it returns" % (name, name))
        return self.items(f.body)

    def skipped_stmt(self, s):
        """A statement that `items` skips: its table entry has an empty text and it is outside
        the subset."""
        if not any(e[2] == "s" and not e[1].strip() and len(e[3]) == 1 and H.match(e[3], [s], {})
                   for t in self.tr.tables for e in t):
            return False
        snap = self.cov_snap()
        try:
            self.stmt(s)
            return False
        except Unsupported:
            return True
        finally:
            self.cov_restore(snap)

    def catching(self, s, h):
        """`try: body` / `except Exception [as x]: handler` whose handler need not re-raise
        (`Stmt.tryExcept`). Exceptions carry no type in the model, so `except Exception` catches
        every exception (`raised`); a lost process (`died`) passes through, as `BaseException`
        exceptions that are not `Exception` and the end of the process do. On an exception the
        handler runs on the locals from before the `try` (and the caller's outcome of a generator
        from before it), where CPython keeps what the body bound before it raised. The two agree
        when no name that the body binds is read outside the body, and when the `try` holds no
        `yield`; the dump refuses the other cases. `x` is bound to the placeholder `.obj .other`
        in the handler and deleted after it, as CPython deletes it."""
        here = [n for st in s.body + h.body for n in ast.walk(st)]
        if any(isinstance(n, (ast.Yield, ast.YieldFrom)) for n in here):
            raise Unsupported("`yield` inside a catching `try`")
        body = self.body_locals(s, [self.tree], "a catching")
        self.notes.add("`except Exception%s` catches every exception of the model, which carries"
                       " no exception type%s" % (
                           " as " + h.name if h.name else "",
                           "; `%s` is the placeholder `.obj .other`" % h.name if h.name else ""))
        return "(.tryExcept %s %s %s)" % (body, "(some %s)" % q(h.name) if h.name
                                          else "none", self.block(h.body))

    def body_locals(self, s, scope, what):
        """Dump the body of the `try` `s` and refuse it if a local that the body may bind is read
        in `scope` outside the body: the handler runs on the locals from before the `try`, where
        CPython keeps what the body bound before it raised. The locals the body may bind are the
        Python names it stores (targets, `as` names), the targets of augmented assignments, and
        the outputs of the statement leaves in its dump (for example `shares.append(x)`, a leaf
        that writes `shares`). A read is a `Name` load, or the target of an augmented
        assignment, which reads before it writes."""
        stack = self.__dict__.setdefault("leaf_writes", [])
        stack.append(set())
        try:
            text = self.block(s.body)
        finally:
            written = stack.pop()
        inside = [n for st in s.body for n in ast.walk(st)]
        bound = {n.id for n in inside if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        bound |= {n.name for n in inside if isinstance(n, ast.ExceptHandler) and n.name}
        bound |= written
        seen = {id(n) for n in inside}
        outside = [n for root in scope for n in ast.walk(root) if id(n) not in seen]
        read = {n.id for n in outside if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
        read |= {n.target.id for n in outside
                 if isinstance(n, ast.AugAssign) and isinstance(n.target, ast.Name)}
        clash = sorted(bound & read)
        if clash:
            raise Unsupported("%s `try` whose body binds %s, read outside the body (the handler"
                              " runs on the locals from before the `try`)"
                              % (what, ", ".join("`%s`" % x for x in clash)))
        return text

    def stmt(self, s):
        """One statement; a refusal names the innermost statement it comes from."""
        try:
            return self.stmt_(s)
        except Unsupported as e:
            if getattr(e, "located", False):
                raise
            f = Unsupported("%s, in `%s` (line %d)" % (e, " ".join(ast.unparse(s).split("\n")[0].split())[:70],
                                                      s.lineno))
            f.located = True
            raise f from None

    def stmt_(self, s):
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and type(s.value.value) is str:
            return []
        if isinstance(s, ast.Pass):
            return [".pass"]
        if isinstance(s, ast.Raise):
            self.raise_operands(s)
            return [".raise_"]
        if isinstance(s, ast.Return) and isinstance(s.value, ast.Dict) and self.spec.lean in T.RECORDS:
            # A status dict is a record of the listed keys; the other keys are not evaluated
            # (a model assumption, named in the dump).
            maker, fields = T.RECORDS[self.spec.lean]
            # Values are evaluated in dict order; the dict is represented by the tuple of the
            # kept keys in the order of the record. Nothing is decoded, so no key can fail.
            kept = [(k.value, v) for k, v in zip(s.value.keys, s.value.values) if k.value in fields]
            self.dropped = [k.value for k in s.value.keys if k.value not in fields]
            idx = {k: i for i, (k, _) in enumerate(kept)}
            ps = ["f%d" % i for i in range(len(kept))]
            tup = ", ".join(ps[idx[k]] for k in fields)
            fun = "(fun vs => match vs with | [%s] => pure (.tuple [%s]) | _ => bad)" % (
                ", ".join(ps), tup)
            def value(v):
                # A conditional value is dumped as Python's conditional expression: a table
                # entry for the whole of it gives the translation's representation instead
                # (for example a number where Python has None).
                if isinstance(v, ast.IfExp):
                    return self.ifexp(v)
                return self.ex(v)
            return ["(.ret (.leaf %s [%s]))" % (fun, ", ".join(value(v) for _, v in kept))]
        if (isinstance(s, ast.Return) and isinstance(s.value, ast.Call)
                and isinstance(s.value.func, ast.Name)
                and (self.spec.lean, s.value.func.id) in INLINED):
            return self.inline(s.value)
        if isinstance(s, ast.Return):
            return ["(.ret %s)" % ("(.const .none)" if s.value is None else self.ex(s.value))]
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Yield):
            return [".yield_"]
        if isinstance(s, ast.Expr):
            return ["(.expr %s)" % self.ex(s.value)]
        if isinstance(s, ast.Assign) and len(s.targets) == 1:
            t = s.targets[0]
            if isinstance(t, ast.Name):
                return ["(.assign [%s] %s)" % (q(t.id), self.ex(s.value))]
            if isinstance(t, ast.Tuple) and len(t.elts) == 1 and isinstance(t.elts[0], ast.Name):
                # `x, = e`: only for a leaf e, whose table text yields the element.
                value = self.ex(s.value)
                if not value.startswith("(.leaf"):
                    raise Unsupported("one-element unpacking of " + ast.unparse(s.value))
                self.notes.add("`%s` is the assignment of the element that the leaf yields"
                               % ast.unparse(s).split("\n")[0][:60])
                return ["(.assign [%s] %s)" % (q(t.elts[0].id), value)]
            if isinstance(t, ast.Tuple) and all(isinstance(x, ast.Name) for x in t.elts):
                return ["(.assign [%s] %s)" % (", ".join(q(x.id) for x in t.elts), self.ex(s.value))]
            if isinstance(t, ast.Attribute):
                return [self.cov_setattr(s, t)]
        if (isinstance(s, ast.Assign) and len(s.targets) == 2 and ast.unparse(s.targets[0]) == "self._ep"
                and isinstance(s.targets[1], ast.Name) and isinstance(s.value, ast.Call)
                and isinstance(s.value.func, ast.Name) and s.value.func.id == "_Store"):
            # The endpoint of a Core is the handle of the Core: `self._ep` is `self`, and only
            # the local is assigned.
            self.notes.add("`%s`: `self._ep` is the handle `self` of the Core, so only `%s` is"
                           " assigned" % (self.cov_text(s), s.targets[1].id))
            return ["(.assign [%s] %s)" % (q(s.targets[1].id), self.ctor(s.value))]
        if isinstance(s, ast.Assign) and len(s.targets) > 1 and isinstance(s.value, ast.Constant) and all(
                isinstance(t, ast.Name) for t in s.targets):
            # COV: `x = y = c` with a constant: CPython evaluates c once and binds the targets
            # left to right; the dump evaluates the constant once per target.
            self.notes.add("`%s` is %s" % (self.cov_text(s), "; ".join(
                "`%s = %s`" % (t.id, ast.unparse(s.value)) for t in s.targets)))
            return ["(.assign [%s] %s)" % (q(t.id), self.ex(s.value)) for t in s.targets]
        if isinstance(s, ast.AugAssign) and isinstance(s.op, ast.Sub) and isinstance(s.target, ast.Name):
            # COV: `x -= v` as the translation writes it, `x = x - v`. The same in CPython for the
            # values of the subset: none of them has an in-place `__isub__`.
            x = s.target.id
            self.notes.add("`%s` is `%s = %s - %s`" % (self.cov_text(s), x, x, ast.unparse(s.value)))
            return ["(.assign [%s] (.bin .sub (.name %s) %s))" % (q(x), q(x), self.ex(s.value))]
        if isinstance(s, ast.If):
            # COV: the branch a constant test never takes is dumped if it can be, else `raise`
            # is put in its place.
            c, why = self.cov_const(s.test), "`%s`" % self.cov_text(s.test)

            def part(b, dead):
                if not dead or not b:
                    return self.block(b)
                return self.cov_dead("the branch `%s`" % self.cov_text(b[0]), lambda: self.block(b), why,
                                     "[(.expr (.leaf (fun _ => bad) []))]", "`bad` in its place")
            return ["(.if_ %s %s %s)" % (self.ex(s.test), part(s.body, c is False), part(s.orelse, c is True))]
        if isinstance(s, ast.Try) and (s.orelse or s.finalbody) and self.cov_noop(s.orelse) and self.cov_noop(
                s.finalbody) and not (s.finalbody and s.handlers):
            # COV: `else`/`finally` of leaves without effect, as the translation drops them:
            # running nothing after the body or the handler changes nothing.
            for x in s.orelse + s.finalbody:
                self.notes.add("`%s` in `%s` is left out: a leaf of kind f without effect" % (
                    self.cov_text(x), "else" if x in s.orelse else "finally"))
            if not s.handlers:
                return self.items(s.body)
            return self.stmt(ast.Try(s.body, s.handlers, [], []))
        if isinstance(s, ast.Try) and not s.orelse and not s.finalbody and len(s.handlers) == 1:
            h = s.handlers[0]
            kind = T.HANDLERS.get(ast.dump(h.type)) if h.type is not None else None
            if kind and len(h.body) == 1 and isinstance(h.body[0], ast.Raise) and h.body[0].exc is not None:
                # `except X: raise Y`: an exception stays an exception; the model carries no type.
                self.raise_operands(h.body[0])
                return self.items(s.body)
            if kind == "all" and isinstance(h.body[-1], ast.Raise) and h.body[-1].exc is None:
                # Statements of the handler that the translation drops and the dump skips (an entry
                # with an empty text) are not run, so they read nothing.
                kept = [x for x in h.body if not self.skipped_stmt(x)]
                body = self.body_locals(s, kept, "a re-raising")
                return ["(.cleanup %s %s)" % (body, self.block(h.body[:-1]))]
            if kind == "ordinary":
                return [self.catching(s, h)]
            raise Unsupported("a handler of `%s` that does not re-raise (exceptions carry no type in the model; only `except Exception` catches): `except %s%s: %s`" % (ast.unparse(h.type) if h.type else "", ast.unparse(h.type) if h.type else "", " as " + h.name if h.name else "", " ".join(ast.unparse(h.body[0]).split())[:60]))
        if isinstance(s, ast.For) and not s.orelse:
            return ["(.for_ [%s] %s %s)" % (", ".join(q(x) for x in self.names(s.target)), self.ex(s.iter),
                                            self.block(s.body))]
        if isinstance(s, ast.With) and len(s.items) > 1:
            return self.stmt(ast.With([s.items[0]], [ast.With(s.items[1:], s.body)]))
        if isinstance(s, ast.With) and len(s.items) == 1 and isinstance(s.items[0].optional_vars, ast.Name):
            # The connection object of `as` has no meaning of its own: the leaves that use it
            # carry their meaning without it. It is bound to an opaque object.
            name = s.items[0].optional_vars.id
            c = self.ctor(s.items[0].context_expr)
            if c:
                # `with Core(...) as a`: the constructor runs as Python; `__enter__` returns the
                # handle and `__exit__` closes it (`coreBlock`).
                self.notes.add("`with %s as %s`: `__enter__` returns the handle and `__exit__` closes"
                               " it (`coreBlock`)" % (self.cov_text(s.items[0].context_expr), name))
                return ["(.assign [%s] %s)" % (q(name), c),
                        "(.withLeaf [(.name %s)] (fun vs m => match vs with | [r] => do let r ← "
                        "(decM r : M Ref); coreBlock r m | _ => bad) %s)" % (q(name), self.block(s.body))]
            inner = ast.With([ast.withitem(s.items[0].context_expr, None)], s.body)
            # COV: `with Core(...) as a`: the leaves of the body read the handle. `withCore r
            # body` runs `body r` (host_lifecycle AFTER["Core.open"]), so `a` is the Ref `r`.
            r = self.tr.rule(s.items[0].context_expr, "w")[0]
            m = r and re.fullmatch(r"withCore (⟨[^⟩]*⟩|\w+) fun (?:\{as\}|\w+) =>", r[1].strip())
            if m and m.group(1) in self.locals:
                self.notes.add("`%s` is bound to the handle `%s`: a Core and its endpoint are one handle"
                               % (name, m.group(1)))
                return ["(.assign [%s] (.name %s))" % (q(name), q(m.group(1)))] + self.stmt(inner)
            if m and m.group(1).startswith("⟨"):
                self.notes.add("`%s` is bound to the handle `%s`: a Core and its endpoint are one handle"
                               % (name, m.group(1)))
                return ["(.assign [%s] (.const (enc (%s : Ref))))" % (q(name), m.group(1))] + self.stmt(inner)
            self.notes.add("`%s` is bound to the placeholder `.obj .other`" % name)
            return ["(.assign [%s] (.const (.obj .other)))" % q(name)] + self.stmt(inner)
        if isinstance(s, ast.With) and len(s.items) == 1 and s.items[0].optional_vars is None:
            r = self.rule(s.items[0].context_expr, "w")
            if not r:
                raise Unsupported("`with %s` without a context entry" % ast.unparse(s.items[0].context_expr)[:80])
            entry, holes = r
            text = entry[1]
            if text.split()[0] in GENS:
                return ["(.withGen %s [%s] %s)" % (q(GENS[text.split()[0]]),
                        ", ".join(self.ex(holes[k]) for k in holes), self.block(s.body))]
            names = list(holes)
            # COV: the binder of `withCore r fun a =>` is unused here: the body is Python and
            # reads the name that `as` binds (see the case of `as` above).
            text = re.sub(r"^(withCore (?:⟨[^⟩]*⟩|\w+) fun )(?:\{as\}|\w+) =>$", r"\1_ =>",
                          fill(text, names).strip())
            # COV: Python locals that the Lean text reads (as `path` in `transaction (New.part
            # path)`) are arguments of the leaf, after the holes, as in a statement leaf.
            free, _ = self.analyze(text, set("h_" + k for k in names))
            dec = "".join(self.decode("h_" + k, (k, holes[k])) for k in names) + "".join(
                self.decode(x) for x in free)
            wrap = "(fun vs m => match vs with | [%s] => do %s%s m | _ => bad)" % (
                ", ".join(["h_" + k for k in names] + free), dec, text)
            return ["(.withLeaf [%s] %s %s)" % (", ".join([self.ex(holes[k]) for k in names] + [
                "(.name %s)" % q(self.pyname(x)) for x in free]), wrap, self.block(s.body))]
        raise Unsupported("statement outside the subset (%s)" % type(s).__name__)


def q(s):
    return '"%s"' % s.replace("\\", "\\\\").replace('"', '\\"')


def source(spec):
    tree = ast.parse(open(os.path.join(REPO, spec.path), encoding="utf-8").read())
    for node in ast.walk(tree):
        if isinstance(node, ast.ClassDef) and node.name == spec.cls or spec.cls is None and node is tree:
            for f in node.body:
                if isinstance(f, ast.FunctionDef) and f.name == spec.name:
                    return f
    raise KeyError(spec.name)


def one(name, spec):
    """The docstring and the definition of one function, or Unsupported."""
    f = source(spec)
    d = Dumper(spec, f)
    params = [a.arg for a in f.args.args]
    kwonly = [a.arg for a in f.args.kwonlyargs]
    del PROP_LEAVES[:]
    body = d.block(f.body)
    for t in d.dump_py:
        d.notes.add("`%s` is dumped as Python, not as its table entry" % " ".join(
            ast.unparse(ast.parse(textwrap.dedent(t).strip())).split("\n")[0].split())[:90])
    ident = name.replace(".", "_") + "Ast"
    note = ""
    if kwonly:
        note += " Keyword-only parameters: %s." % ", ".join(kwonly)
    if f.decorator_list:
        note += " Decorators, not part of this body: %s." % ", ".join(
            ast.unparse(x) for x in f.decorator_list)
    if PROP_LEAVES:
        note += " Leaves whose table text is a proposition yield its decision: %s." % "; ".join(
            "`%s`" % x for x in PROP_LEAVES)
        del PROP_LEAVES[:]
    if d.notes:
        note += " Notes: %s." % "; ".join(sorted(d.notes))
    if getattr(d, "opaque", None):
        note += " Model facts: %s." % "; ".join(sorted(set(d.opaque)))
    if getattr(d, "unset", None):
        # COV: a name that the dump reads somewhere keeps, after the leaf that does not
        # compute it, its value from before (a read of an unset local is outside the model, `lookupM`).
        read = [x for x in d.unset if '(.name %s)' % q(x) in body]
        rest = [x for x in d.unset if x not in read]
        if rest:
            note += " Assigned but not computed (read only by dropped keys): %s." % ", ".join(rest)
        if read:
            note += (" Assigned in Python but not by the leaf, and read by the dump, which sees the"
                     " value from before that statement (unset: the read is outside the model): %s." % "; ".join(
                         "`%s` in `%s`" % (x, d.leaf_unset.get(x, "?")) for x in dict.fromkeys(read)))
    if getattr(d, "skipped", None):
        note += " Skipped as in the translation: %s." % "; ".join(d.skipped)
    if getattr(d, "dropped", None):
        note += (" The returned dict is the tuple of its listed keys; not evaluated: %s."
                 % ", ".join(d.dropped))
    crypto = "C" if re.search(r"\bC\b", body) else "_C"
    doc = "/-- %s, as CPython parses it. Parameters: %s.%s -/" % (qual(spec), ", ".join(params), note)
    return doc, "def %s (%s : Crypto) : List Stmt :=\n  %s\n" % (ident, crypto, body), d.calls


def order(names):
    """Callees before callers where the call graph allows it (a cycle keeps the table order).
    The graph is the calls the dump writes; a function that is refused counts its calls found
    by `Dumper.callee` on its call nodes."""
    specs = {s.lean: s for s in T.FUNCTIONS}
    graph = {}
    for name in names:
        spec = specs[name]
        f = source(spec)
        d = Dumper(spec, f)
        out = set()
        for n in ast.walk(f):
            try:
                c = d.callee(n)
            except Exception:  # noqa: BLE001 - only for the order
                c = None
            if c and c != name:
                out.add(c)
        for n in ast.walk(f):
            if isinstance(n, ast.withitem):
                r = d.rule(n.context_expr, "w")
                if r and r[0][1].split() and r[0][1].split()[0] in GENS:
                    out.add(r[0][1].split()[0])
        graph[name] = out & set(names)
    done, seq = set(), []

    def visit(x, path):
        if x in done or x in path:
            return
        for y in sorted(graph[x], key=names.index):
            visit(y, path | {x})
        done.add(x)
        seq.append(x)
    for x in names:
        visit(x, set())
    return seq, graph


EXCLUDE = {}
# Functions whose dump the scratch Lean modules cannot type-check, with the reason (set after a
# build of proofs/Python/Ast.lean; each one is listed in the header of the file).


def compiled():
    """Compile the leaf tables once: `host_ast.compiled` rewrites them in place, and
    `check_rules.py` runs the translator's own check first."""
    if len(T.PURE[0]) == 3:
        H.compiled()


def dump():
    global TREE
    compiled()
    TREE, graph = order([s.lean for s in T.FUNCTIONS])
    specs = {s.lean: s for s in T.FUNCTIONS}
    defs, left = [], []
    for name in TREE:
        if name in EXCLUDE:
            left.append((name, "does not type-check: " + EXCLUDE[name]))
            continue
        try:
            doc, text, calls = one(name, specs[name])
        except Unsupported as e:
            del PROP_LEAVES[:]
            left.append((name, "Unsupported: " + " ".join(str(e).split())[:300]))
            continue
        defs.append((name, doc, text))
    head = ["import Python.Records", "set_option autoImplicit false", "",
            "/-! Generated by `scripts/python_dump.py` from the Python sources: do not edit.",
            "", "Dumped: %d of %d functions of `host_table.FUNCTIONS`." % (len(defs), len(TREE))]
    if left:
        head += ["", "Left out, with the reason:"]
        head += ["* `%s`: %s" % (n, r.replace("-/", "- /")) for n, r in left]
    head += ["-/", "", "namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host",
             "namespace Py", "variable [Stop]", ""]
    out = head[:]
    for name, doc, text in defs:
        out += [doc, text]
    out.append("end Py\nend Retry.Renewal.Onward.Lifetime.Transition.Stream.Host\n")
    return "\n".join(out), defs, left


def bodies(text):
    """Docstring and body of every `def <name>Ast` of a dump."""
    out = {}
    for m in re.finditer(r"(/-- (?:(?!-/).)*-/)\ndef (\w+)Ast \(\w+ : Crypto\) : List Stmt :=\n(.*?)\n\n",
                         text, re.S):
        out[m.group(2)] = (m.group(1), m.group(3))
    return out


def regressions():
    """The special case `ep.start(...).routes` against the signature of `Endpoint.start(self,
    name, random_bytes=...)`: it accepts `ep.start(name)` and refuses no and three positional
    arguments, as CPython does. Only acceptance and refusal are checked here; the bound
    arguments are those of `bind`, which every other call uses. Then the checks of
    `Dumper.catching` and `Dumper.raise_operands` on small functions: what they accept and
    refuse. Then the leaf `issued.request` of `DUMP_LEAVES`: accepted in `Controller.release`,
    refused for another text and in another function. Last, the calls of `Controller.rotate` that
    `DUMP_PY` dumps as Python, with `*left` of a `_files` local and a key of the returned dict; and
    `LEAF_CASES`, among them the reading of `None` and the parts that are never run. `verify` also
    checks that no leaf of the dump raises for a value it does not have (`fallbacks`)."""
    compiled()
    spec = next(x for x in T.FUNCTIONS if x.lean == "Core.start")
    d = Dumper(spec, source(spec))
    for form, accepted in (("ep.start(name).routes", True), ("ep.start().routes", False),
                           ("ep.start(name, name, name).routes", False)):
        try:
            d.ex(ast.parse(form, mode="eval").body)
            got = True
        except Unsupported:
            got = False
        if got != accepted:
            raise SystemExit("argument binding of %s: %s, expected %s" % (
                form, "accepted" if got else "refused", "accepted" if accepted else "refused"))
    # The catching `try` and the operands of `raise`: the forms of `Controller.revoke` are
    # accepted, a handler of a narrower type, a body binding a name read after the `try`, a
    # `yield` inside it, and operands of `raise` that may have an effect are refused.
    spec = next(x for x in T.FUNCTIONS if x.lean == "Controller.revoke")
    for form, accepted in (
            ("try:\n    x = 1\nexcept Exception as exc:\n    y = exc\nif y is not None:\n"
             "    raise RuntimeError('a, ' + str(y)) from y", True),
            ("try:\n    x = 1\nexcept Exception:\n    pass\nreturn x", False),
            ("try:\n    x = 1\nexcept Exception:\n    y = x", False),
            ("try:\n    yield\nexcept Exception:\n    pass", False),
            ("try:\n    x = 1\nexcept ValueError:\n    pass", False),
            ("try:\n    x = 1\nexcept (OSError, sqlite3.Error, PermissionError):\n    pass", False),
            ("raise PermissionError(self._pair)", False),
            ("raise PermissionError('x') from self.revoke()", False),
            ("raise PermissionError('%s' % names[0])", True),
            ("x = b''\ntry:\n    x = 1\nexcept Exception:\n    pass\nx -= 1", False),
            ("try:\n    x = 1\nexcept:\n    pass", False)):
        fdef = ast.parse("def f(self, names):\n" + "".join(
            "    " + line + "\n" for line in form.split("\n"))).body[0]
        d = Dumper(spec, fdef)
        try:
            d.block(fdef.body)
            got = True
        except Unsupported:
            got = False
        if got != accepted:
            raise SystemExit("catching try or raise operand %r: %s, expected %s" % (
                form, "accepted" if got else "refused", "accepted" if accepted else "refused"))
    # A `try` leaves the function only if its body and every handler do: a handler that falls
    # through continues after it (`host_ast.ends`, used by the dump and the translator).
    for form, leaves in (("try:\n    return 1\nexcept Exception:\n    y = 2", False),
                         ("try:\n    return 1\nexcept BaseException:\n    raise", True),
                         ("try:\n    x = 1\nfinally:\n    return 2", True)):
        if H.ends(ast.parse(form).body) != leaves:
            raise SystemExit("ends of %r: expected %s" % (form, leaves))
    # A statement leaf in the body of a catching `try` writes its local (`shares.append(x)` is a
    # leaf that writes `shares`): read after the `try`, it is refused like a Python binding.
    spec = next(x for x in T.FUNCTIONS if x.lean == "Endpoint.start")
    for form, accepted in (("shares = []\nshares.append(name)\nreturn shares", True),
                           ("shares = []\ntry:\n    shares.append(name)\nexcept Exception:\n"
                            "    pass\nreturn shares", False)):
        fdef = ast.parse("def f(self, name):\n" + "".join(
            "    " + line + "\n" for line in form.split("\n"))).body[0]
        try:
            Dumper(spec, fdef).block(fdef.body)
            got = True
        except Unsupported:
            got = False
        if got != accepted:
            raise SystemExit("statement leaf in a catching try %r: %s, expected %s" % (
                form, "accepted" if got else "refused", "accepted" if accepted else "refused"))
    # The leaf `issued.request` of `DUMP_LEAVES`: in `Controller.release` it is `requestOf issued`
    # and is named as a representation; another attribute of the same batch, the attribute of
    # another local, and the same text in another function (`Controller.agree`, whose parameter
    # is also `issued`) have no leaf and are refused.
    for lean, form, accepted in (("Controller.release", "issued.request", True),
                                 ("Controller.release", "fetched.request", False),
                                 ("Controller.release", "issued.identifiers", False),
                                 ("Controller.agree", "issued.request", False)):
        spec = next(x for x in T.FUNCTIONS if x.lean == lean)
        d = Dumper(spec, source(spec))
        try:
            out = d.ex(ast.parse(form, mode="eval").body)
            got = True
        except Unsupported:
            got = False
        if got != accepted:
            raise SystemExit("the leaf issued.request in %s, %r: %s, expected %s" % (
                lean, form, "accepted" if got else "refused", "accepted" if accepted else "refused"))
        if got and not ("pure (enc (requestOf issued))" in out and '[(.name "issued")]' in out
                        and "`issued.request` is represented by `requestOf issued`" in d.notes):
            raise SystemExit("the leaf issued.request in %s: unexpected dump %s" % (lean, out[:160]))
    # The calls of `Controller.rotate` that `DUMP_PY` dumps as Python: `*left` passes the pair of
    # paths of `left = _files(...)` (`files_local`), and a key of the dict of `offer_rotation` is a
    # leaf over the value of the call (`DICT_RESULTS`). A key the translation does not keep, a
    # starred parameter, and the same text in a function where `a` is no Core are refused.
    for lean, form, accepted in (("Controller.rotate", "a.offer_rotation(*left)['state']", True),
                                 ("Controller.rotate", "b.take_rotation(ticket, *right)", True),
                                 ("Controller.rotate", "x.activate(taken['document'], a.session)['state']",
                                  True),
                                 ("Controller.rotate", "x.activate(taken['document'], a.session)['attempts_left']",
                                  False),
                                 ("Controller.rotate", "a.offer_rotation(*left)['role']", False),
                                 ("Controller.rotate", "a.offer_rotation(*ticket)['state']", False),
                                 ("Controller.offer", "a.offer_rotation(*left)['state']", False)):
        spec = next(x for x in T.FUNCTIONS if x.lean == lean)
        d = Dumper(spec, source(spec))
        try:
            out = d.ex(ast.parse(form, mode="eval").body)
            got = True
        except Unsupported:
            got = False
        if got != accepted:
            raise SystemExit("the call %r in %s: %s, expected %s" % (
                form, lean, "accepted" if got else "refused", "accepted" if accepted else "refused"))
        if got and not (('(.const (.obj .other))' in out or 'Core.activate' in out)
                        and '(.call "Core.' in out):
            raise SystemExit("the call %r in %s: unexpected dump %s" % (form, lean, out[:160]))
    leaf_cases()


# The leaves of the dump alone and the substitutions of the functions that the translator writes
# with leaves only: function, Python text (an expression, or statements), and a part of the dump
# that it must give, or None when it must be refused.
LEAF_CASES = [
    ("Controller.matches", "type(batch) is not LocalBatch", "batch.isNone"),
    ("Controller.matches", "type(batch) is not LocalRequest", None),
    ("Controller.release", "type(batch) is not LocalBatch", None),
    ("Controller.matches", "type(batch.request) is not LocalRequest", "enc (false)"),
    ("Controller.matches", "type(batch.request) is not LocalBatch", None),
    ("Controller.matches", "batch.request", "requestOf batch"),
    ("Controller.matches", "names.request", None),
    ("Controller.matches", "type(request.session) is not bytes", "enc (false)"),
    ("Controller.matches", "type(request.session) is not str", None),
    ("Controller.matches", "type(request.generation) is not int", "enc (false)"),
    ("Controller.matches", "type(request.generation) is not bool", None),
    ("Controller.matches", "type(request.names) is not tuple", "enc (false)"),
    ("Controller.matches", "type(request.names) is not list", None),
    ("Controller.matches", "any(type(n) is not int for n in request.names)", "enc (false)"),
    ("Controller.matches", "any(type(n) is int for n in request.names)", None),
    ("Controller.matches", "request != LocalRequest(self._label, self._depth, names)",
     "!decide (request.label = l ∧ request.generation = d ∧ request.names = names)"),
    ("Controller.matches", "request != LocalRequest(self._label, names, self._depth)",
     '(.call "controller.LocalRequest" '),  # no such entry in the program: outside the model
    # `None` at a subscript, an attribute read or an unpacking raises (`NONE_RAISES`, `dict_key`); at
    # another use, or for a local that is not listed, it is outside the model (`decM`).
    ("Controller.rotate", 'taken["state"]', "(someM h_r : M (Answer))"),
    ("Controller.offer", 'record["state"]', "(decM h_r : M (Answer))"),
    ("Controller.rotate", 'a.offer_rotation(*left)["state"]', "(someM h_r : M (Answer))"),
    ("Endpoint.finish", 'record["role"] == "issuer"', "(someM record : M (Handover))"),
    ("Controller.agree", "fetched.identifiers == issued.identifiers",
     "let fetched ← (someM fetched : M (Batch)); let issued ← (decM issued : M (Batch))"),
    # `is None` on a caller's argument of any type is refused; on another local it is Python.
    ("Controller.rotate", "ticket is None", None),
    ("Controller.finish", "ack is not None", None),
    ("Endpoint.takeMask", "row is not None", '(.cmp (.name "row") [.isNot] [(.const .none)])'),
    # A part that a constant test never runs and that has no dump is `bad`, not an exception.
    ("Core.start", "if False: lambda: 0", "[(.expr (.leaf (fun _ => bad) []))]"),
    ("Core.start", "if True: pass\nelse: lambda: 0", "[(.expr (.leaf (fun _ => bad) []))]"),
    ("Core.start", "0 if True else (lambda: 0)", "(.leaf (fun _ => bad) [])"),
    ("Core.start", "True or (lambda: 0)", "(.leaf (fun _ => bad) [])"),
    ("Core.start", "if True: return 1\nx = lambda: 0", "(.expr (.leaf (fun _ => bad) []))"),
    ("Controller.matches", "if type(batch) is not LocalBatch or type(batch.request) is not LocalRequest:"
                           "\n    return False\nreturn batch.keys", "(decM batch : M (Batch))"),
    ("Controller.matches", "if type(batch) is not LocalBatch or type(batch.request) is not LocalRequest:"
                           "\n    names = names\nreturn batch.keys", None),
    ("Endpoint.handOver", "if new_store is None: raise ValueError('x')", "mayRefuse"),
    ("Endpoint.handOver", "if new_store is None: raise ValueError(new_store.unlink())", None),
    ("Endpoint.handOver", "raise SystemExit('x')", None),
    ("Endpoint.handOver", "hashlib.sha256(ticket).digest()", "(.const (.obj .other))"),
    ("Endpoint.handOver", "hashlib.sha256(seed).digest()", None),
    ("Endpoint.handOver", "['%s-%08x' % (self.session.hex(), name) for name in names]",
     "(.const (.obj .other))"),
    ("Endpoint.handOver", "['%s-%08x' % (self.session.hex(), name) for name in rows]", None),
    ("Endpoint.handOver", "new_store, new_anchor = self._paths(new_store, new_anchor)",
     '(.assign ["new_store", "new_anchor"] (.call "Endpoint.paths" '),
    ("Endpoint.handOver", "if again:\n    return self._again(record, state)",
     '[(.if_ (.name "again") [(.ret (.call "oem_pilot.Endpoint._again" '),
    ("Endpoint.handOver", "if self.again:\n    return None", None),
    ("Endpoint.handOver", 'for name, _ in rows[:count + 1]: self._take_chunk(name, purpose="ticket")',
     '(.for_ ["name", "_"] (.slice (.name "rows") (.const .none) '),
    ("Endpoint.handOver", 'for name, _ in rows[::2]: self._take_chunk(name, purpose="ticket")', None),
    ("Endpoint.handOver", "with self._step():\n    record = self._record()\n"
                          "return self._result(record, self._finish(record))",
     '(.call "Endpoint.finish" [(.name "self"), (.name "record")])'),
    ("Endpoint.handOver", "return refused('x')", '(.call "oem_pilot.refused" '),  # not nested there
    ("Endpoint.takeOver", "return refused('x', True)", "Sql.setIntent self none"),
    ("Endpoint.takeOver", "return refused('x', final=True)", "Answer.mk .refused []"),
    ("Endpoint.takeOver", "return refused(self.role)", None),
    ("Endpoint.takeOver", "return refused('x', done=True)", None),
    ("Endpoint.takeOver", "self._ticket(self._successor([]), [8, 9, 10], 11, chunk, issuer='alice')",
     '(.call "Endpoint.successor" [(.name "self"), (.list [])])'),
    ("Endpoint.takeOver", "self._ticket(self._successor([]), [8, 9, 10], 11, chunk, issuer='bob')", None),
    ("Endpoint.takeOver", "xor_bytes(cipher, chunk[:block])", "xorBytes h_x h_y"),
    ("Endpoint.takeOver", "xor_bytes(cipher)", '(.call "oem_pilot.xor_bytes" '),
    ("Endpoint.takeOver", "len(CONTROL_PREFIX)", "(.const (.bytes [73, 67, 45, 67, 84, 76]))"),
    ("Endpoint.takeOver", "len(CONTROL_SUFFIX)", '(.name "CONTROL_SUFFIX")'),  # unset: a read of it raises
    ("Endpoint.takeOver", "text[head + 1] != PURPOSE_TICKET", "(.const (enc (5 : Nat)))"),
    ("Endpoint.takeOver", "text[head + 1] != PURPOSE_RECEIPT", '(.name "PURPOSE_RECEIPT")'),
    ("Endpoint.takeOver", "text[head] != CONTROL_VERSION", "byteAt text head"),
    ("Endpoint.takeOver", "fields[1] != ROLE_CODES[other]", "roleCode other"),
    ("Endpoint.takeOver", "fields[1] != ROLE_CODES[self.role]", None),
    ("Endpoint.takeOver", "fields[2:10] != self.session", "long old"),
    ("Endpoint.takeOver", "fields[10:18] != label", "long label"),
    ("Endpoint.takeOver", "any(fields[19 + 4 * count:])", "decide (b ≠ 0)"),
    ("Endpoint.takeOver", "names != sorted(set(names))", "names.Pairwise (· < ·)"),
    ("Endpoint.takeOver", "names != sorted(names)", None),
    ("Endpoint.takeOver", "any(self._sends(n) for n in names)", "me = .alice"),
    ("Endpoint.takeOver", '{"state": "ticket_refused", "role": "issuer", "reason": reason, "final": final}',
     None),
    ("Endpoint.takeOver", "receipt = receipt_tags(self.profile, key, masks, receipt_parts("
                          "self.profile, other, self.session, label, seed))\nreturn receipt",
     "C.receipt .alice key masks old label seed"),
    ("Endpoint.takeOver", "receipt = receipt_tags(self.profile, key, masks, receipt_parts("
                          "self.profile, other, label, self.session, seed))\nreturn receipt", None),
    ("Endpoint.paths", "return new_store, new_anchor", '(.ret (.tuple [(.name "new_store"), '),
    ("Endpoint.openWithReceipt", 'self.db.execute("UPDATE opening SET attempts_left=? WHERE id=1", '
                                 "(left,))", "let left ← (decM left : M (Int))"),
    ("Endpoint.openWithReceipt", 'self.db.execute("UPDATE opening SET attempts_left=? WHERE id=2", '
                                 "(left,))", None),
    ("Endpoint.newStore", "staged(new_store)", "Slot.staged new_store"),
    ("Endpoint.newStore", "staged(seed)", '(.call "oem_pilot.staged" '),
    ("Endpoint.newStore", "staged(new_anchor)", "(.const (.obj .other))"),
    ("Endpoint.newStore", "self._batch_only", "enc (true)"),
    ("Endpoint.newStore", "self._only_batch", None),
    ("Endpoint.newStore", "self.status", "enc (false)"),
    ("Endpoint.finish", "self.status", None),
    ("Endpoint.newStore", "self.direction", '(.const (.str "alice-to-bob"))'),
    ("Endpoint.finish", "self.direction", None),
    ("Endpoint.newStore", "self.profile", "(.const (.obj .other))"),
    ("Endpoint.finish", "self.profile", None),
    ("provision", 'db.execute("INSERT INTO opening VALUES (1, ?, ?, ?, ?)", tuple(opening) + '
                  "(RECEIPT_ATTEMPTS,))", "(.bin .add (.leaf (fun vs => match vs with | [v] => pure v"
                  ' | _ => bad) [(.name "opening")]) (.tuple [(.const (enc (8 : Nat)))]))'),
    ("provision", 'db.execute("INSERT INTO opening VALUES (1, ?, ?, ?)", tuple(opening))', None),
    ("provision", "RECEIPT_ATTEMPTS", "(.const (enc (8 : Nat)))"),
    ("Endpoint.newStore", "RECEIPT_ATTEMPTS", '(.name "RECEIPT_ATTEMPTS")'),  # unset: a read of it raises
    ("provision", "write_durably(anchor, _anchor_text(identity if stream else None, 0))",
     '(.ifexp (.name "stream") (.name "identity") (.const .none))'),
    ("provision", "write_durably(anchor, _anchor_text(identity if stream else None, 1))",
     '(.call "oem_pilot.write_durably" '),
    ("provision", "opening is not None", '(.cmp (.name "opening") [.isNot] [(.const .none)])'),
]


def fallbacks(text):
    """No leaf of the dump answers with an exception for a value or a number of arguments that it does
    not have: the last case of every leaf is `bad`. The only `raise` in the case of a value is that
    of `None` in `ep.start(name).routes`."""
    if re.search(r"\|\s*_\s*=>\s*raise|fun\s+_\s*=>\s*raise", text):
        raise SystemExit("a leaf that raises for what it does not have")
    if len(re.findall(r"=>\s*raise\b", text)) != text.count("| [.none] => raise | [v] => pure v | _ => bad"):
        raise SystemExit("a leaf that raises for a value, other than `None.routes`")


def leaf_cases():
    """`LEAF_CASES`: what each leaf and substitution accepts, and a near variant it refuses."""
    for lean, form, part in LEAF_CASES:
        spec = next(x for x in T.FUNCTIONS if x.lean == lean)
        d = Dumper(spec, source(spec))
        body = ast.parse(form).body if form.startswith(("if ", "try", "with ", "for ", "return ", "raise ")) or (
            "\n" in form or " = self._paths" in form) else None
        try:
            out = d.block(body) if body else d.ex(ast.parse(form, mode="eval").body)
        except Unsupported:
            out = None
        if (out is None) != (part is None) or part is not None and part not in out:
            raise SystemExit("the leaf case %r in %s: %s, expected %s" % (
                form, lean, "refused" if out is None else out[:200], part or "a refusal"))


def profile_sources():
    """Three calls that create the controller's stores, for some of the facts of
    `host_table.FIXED`. It checks:
    * `create` is called by name only in `provision_pair`, with `stream=True`, `managed=True`
      and both caps passed through (`rotation_starts=starts`, `session_cap=sessions`);
    * `provision` is called by name in `core.py` only in `create`, with `PILOT_6`, strict
      counting and the options passed through; `controller.py` does not call it by name;
    * in the class `Endpoint`, `provision` is called by name only in `_new_store`, which passes
      the profile, strict counting, streaming, management and both caps of the store it rotates.
    Not checked: that the caps are not `None` (they are integers where the theorems give
    integers), the facts `mark is not None` and `anchor is not None`, calls through attributes,
    other modules, the module-level functions of `oem_pilot.py`, and what is on disk."""
    def tree(name):
        with open(os.path.join(REPO, "pilot", name), encoding="utf-8") as f:
            return ast.parse(f.read())

    def calls(node, callee):
        return [c for c in ast.walk(node) if isinstance(c, ast.Call)
                and isinstance(c.func, ast.Name) and c.func.id == callee]

    def owner(module, call):
        for d in ast.walk(module):
            if isinstance(d, ast.FunctionDef) and any(c is call for c in ast.walk(d)):
                return d.name
        return None

    def kw(call):
        return {k.arg: ast.unparse(k.value) for k in call.keywords if k.arg}

    def need(ok, what):
        if not ok:
            raise SystemExit("profile of the controller's stores: " + what)

    ctl, core, oem = tree("controller.py"), tree("core.py"), tree("oem_pilot.py")
    need(not calls(ctl, "provision"), "controller.py calls provision directly")
    made = calls(ctl, "create")
    need(len(made) == 1 and owner(ctl, made[0]) == "provision_pair", "create outside provision_pair")
    k = kw(made[0])
    need(k.get("stream") == "True" and k.get("managed") == "True", "provision_pair: stream, managed")
    need(k.get("rotation_starts") == "starts" and k.get("session_cap") == "sessions",
         "provision_pair: caps")
    made = calls(core, "provision")
    need(len(made) == 1 and owner(core, made[0]) == "create", "provision outside create in core.py")
    a, k = [ast.unparse(x) for x in made[0].args], kw(made[0])
    need(len(a) >= 11 and a[3] == "'alice-to-bob'" and a[4] == "PILOT_6" and a[9] == "True"
         and a[10] == "False" and k.get("whole_batches") == "True",
         "create: direction, profile, strict, status and whole_batches")
    need(all(k.get(x) == x for x in ("stream", "managed", "rotation_starts", "session_cap")),
         "create: options")
    endpoint = next(c for c in oem.body if isinstance(c, ast.ClassDef) and c.name == "Endpoint")
    made = calls(endpoint, "provision")
    need(len(made) == 1 and owner(endpoint, made[0]) == "_new_store",
         "Endpoint calls provision outside _new_store")
    a, k = [ast.unparse(x) for x in made[0].args], kw(made[0])
    need(len(a) >= 11 and a[3] == "self.direction" and a[4] == "self.profile"
         and a[9] == "self.strict" and a[10] == "self.status"
         and k.get("whole_batches") == "self._batch_only", "_new_store: profile")
    need(all(k.get(x) == "self." + x for x in ("stream", "managed", "rotation_starts", "session_cap")),
         "_new_store: options")


# SHA-256 of the source lines of `_guard` in `pilot/controller.py` (see `guard_source`).
GUARD_SHA256 = "a5fb56db1cf95f1ea34a71abc1bff34a12c828dc7e192259479298809fcdb4b4"
# The methods of `Controller` that carry `@_guard`, as `progTree` of `Python.Program` wraps them.
GUARDED = ("start", "receive", "finish", "recover_prefix", "offer")


def guard_source():
    """The decorator `_guard` of `pilot/controller.py` is not dumped: the Lean definition
    `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Py.guardAst` (`proofs/Python/Guard.lean`)
    renders the body of its wrapper `guarded` by hand, and `progTree` of `Python.Program` puts that
    wrapper around the methods that carry it. Two facts are checked:
    * the source lines of the module-level `_guard`, its docstring and decorators included, with
      trailing spaces removed and lines joined by `\n` (as `host_ast.text_of` does for
      `host_table.LOCKED`), have the SHA-256 `GUARD_SHA256`;
    * the methods of `Controller` decorated with `_guard` are exactly `GUARDED`.
    After a change of `_guard`, review `guardAst` and the theorems of `Python.Guard`, then update
    the hash. The hash only detects a change of the Python text; that `guardAst` renders it is
    checked by reading. The binding of `wraps`, the other decorators and a rebinding of `_guard`
    in the module or the class are covered by `host_ast.skeletons`. The list of wrapped methods in `progTree` is kept in step with `GUARDED` by
    hand."""
    path = os.path.join(REPO, "pilot", "controller.py")
    with open(path, encoding="utf-8") as f:
        source = f.read()
    module = ast.parse(source)
    found = [n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == "_guard"]
    if len(found) != 1:
        raise SystemExit("controller.py: expected one module-level _guard, found %d" % len(found))
    node = found[0]
    first = min([node.lineno] + [d.lineno for d in node.decorator_list])
    lines = source.replace("\r\n", "\n").split("\n")[first - 1:node.end_lineno]
    text = "\n".join(x.rstrip() for x in lines)
    if hashlib.sha256(text.encode("utf8")).hexdigest() != GUARD_SHA256:
        raise SystemExit("controller.py: the text of _guard changed; review Py.guardAst "
                         "(proofs/Python/Guard.lean), then update GUARD_SHA256")
    ctl = next((c for c in module.body if isinstance(c, ast.ClassDef) and c.name == "Controller"),
               None)
    if ctl is None:
        raise SystemExit("controller.py: no class Controller")
    marked = tuple(m.name for m in ctl.body if isinstance(m, ast.FunctionDef) and any(
        isinstance(d, ast.Name) and d.id == "_guard" for d in m.decorator_list))
    if marked != GUARDED:
        raise SystemExit("controller.py: the methods decorated with _guard are %s, expected %s"
                         % (", ".join(marked), ", ".join(GUARDED)))


def receipt_words():
    """`Word.waitingReceipt` stands for two Python strings: "waiting_receipt", a state of
    `status()`, and "waiting_for_receipt", a state that `open_with_receipt` returns; `Enc Word`
    writes the first. Two syntactic facts are checked: no comparison in the four sources has
    either string, or a literal tuple, list or set that contains one, as an operand; and in
    `controller.py` every `.activate(...)` is read only as `[...]["state"] != "opened"`. A
    branch through a name, a substring test, `match` or another call path is not detected."""
    words = {"waiting_receipt", "waiting_for_receipt"}
    for name in ("controller.py", "core.py", "oem_pilot.py", "site_ledger.py"):
        with open(os.path.join(REPO, "pilot", name), encoding="utf-8") as f:
            module = ast.parse(f.read())
        for c in ast.walk(module):
            if isinstance(c, ast.Compare) and any(
                    isinstance(x, ast.Constant) and x.value in words
                    or isinstance(x, (ast.Tuple, ast.List, ast.Set)) and any(
                        isinstance(y, ast.Constant) and y.value in words for y in x.elts)
                    for x in [c.left] + c.comparators):
                raise SystemExit("%s:%d compares a receipt state" % (name, c.lineno))
        if name != "controller.py":
            continue
        parents = {id(ch): node for node in ast.walk(module) for ch in ast.iter_child_nodes(node)}
        for c in ast.walk(module):
            if (isinstance(c, ast.Call) and isinstance(c.func, ast.Attribute)
                    and c.func.attr == "activate"):
                s, cmp = parents.get(id(c)), None
                if isinstance(s, ast.Subscript) and ast.unparse(s.slice) == "'state'":
                    cmp = parents.get(id(s))
                if not (isinstance(cmp, ast.Compare) and cmp.left is s and len(cmp.ops) == 1
                        and isinstance(cmp.ops[0], ast.NotEq)
                        and ast.unparse(cmp.comparators[0]) == "'opened'"):
                    raise SystemExit("controller.py:%d reads activate otherwise" % c.lineno)


def verify(root, write=False):
    regressions()
    profile_sources()
    guard_source()
    receipt_words()
    path = os.path.join(root, "proofs", "Python", "Ast.lean")
    text, defs, left = dump()
    fallbacks(text)
    if write:
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
    with open(path, encoding="utf-8") as f:
        if f.read().replace("\r\n", "\n") != text:
            raise SystemExit("proofs/Python/Ast.lean differs from the dump of the Python sources")
    print("Python dump matches the sources: %d functions, %d refused" % (len(defs), len(left)))


if __name__ == "__main__":
    verify(REPO, sys.argv[1:] == ["--write"])
