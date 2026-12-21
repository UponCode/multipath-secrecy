"""The explicit leaves of scripts/host_ast.py: Python text, Lean text, kind.

Kinds: p pure value, m storage or memory operation, w context manager,
s whole statements, c a validation that only raises, n a condition whose value
is left open (both branches are covered), f closing a private connection.
Names _a, _b, ... are holes. The Lean side is defined in proofs/HostStore.lean.
"""
from collections import namedtuple

import host_lifecycle

Spec = namedtuple("Spec", "path cls name lean python params result tables options manager decorators")
OEM, CORE, CTL, SITE = ("pilot/oem_pilot.py", "pilot/core.py", "pilot/controller.py",
                        "pilot/site_ledger.py")


def fn(path, cls, name, lean, python, params, result, tables, options=(), manager=False,
       decorators=()):
    return Spec(path, cls, name, lean, python, params, result, tables.split(), options, manager,
                decorators)


RENAME = {"PARENT_LIMIT": "parentLimit", "ID_LIMIT": "idLimit", "FIRST_ROOT": "8",
          "GRANT_NAMES": "250", "KEY_BYTES": "32", "WIDTH": "32", "prefix": "lead", "_": "_"}
HANDLERS = {"BaseException": "all", "Exception": "ordinary", "(OSError, sqlite3.Error, PermissionError)": "some",
            "sqlite3.IntegrityError": "some"}

# Functions a CHECK condition may call. None of them writes.
READS = ("type", "len", "any", "all", "isinstance", "set", "sorted", "tuple", "fetchone", "execute",
         "fetchall", "get", "exists", "samefile", "staged", "Path", "abspath", "str", "from_bytes",
         "wire_id", "_sends", "index", "int", "zip", "bytes", "startswith", "strip")

# Functions whose None is Lean's none and whose other results are wrapped.
WRAP = ("Endpoint.takeMask", "Endpoint.takeChunk", "Endpoint.start", "Endpoint.streamReceive",
        "Core.fetchLocal", "witness", "Endpoint.handOver")


def wrapped(name, value):
    return "pure none" if value == "none" and name in WRAP else (
        "pure (some %s)" % value if name in WRAP else "pure " + value)


TAIL = {"Controller.select": "names", "Controller.settle": "false"}

SQL = "SELECT value FROM options WHERE name='%s'"


def option(name, lean):
    """The three ways one option is read."""
    q = 'db.execute("%s").fetchone()' % (SQL % name)
    return [(p + q + t, "Sql.ask {s} Device.%s" % lean, "m")
            for p in ("_s.",) for t in ("[0]", "")]


PURE = [
    ('"alice"', "Role.alice", "p"), ('"bob"', "Role.bob", "p"),
    ("len(_x)", "{x}.length", "p"),
    ("tuple(_x)", "{x}", "p"),
    ("zip(_x, _y)", "List.zip {x} {y}", "p"),
    ("range(_x, _y)", "List.range' {x} ({y} - {x})", "p"),
    ("range(_x)", "List.range {x}", "p"),
    ("min(_x, _y)", "min {x} {y}", "p"), ("max(_x, _y)", "max {x} {y}", "p"),
    ('int.from_bytes(_x, "big")', "number {x}", "p"),
    ('_x.to_bytes(4, "big")', "word {x}", "p"),
    ("int(_x)", "Bool.toNat {x}", "p"),
    ("xor_bytes(_x, _y)", "xorB {x} {y}", "m"),
    ("hmac.compare_digest(_x, _y)", "decide ({x} = {y})", "p"),
    ("wire_id(_x)", "wireId {x}", "m"),
    ("parse_frame(_x, _y)", "parseFrame {x} {y}", "m"),
    ("children(_x)", "children {x}", "m"),
    ("answer_action(_x, _y)", "rule Dispatch.answerDecisionTree {x} {y} 0 0 0", "p"),
    ("answer_action(_x, _y, _z)", "rule Dispatch.answerDecisionTree {x} {y} {z} 0 0", "p"),
    ("receive_action(_x, _y, _z, _u, _v)",
     "rule Dispatch.receiveDecisionTree {x} {y} {z} {u} {v}", "p"),
    ("fence_floor(_x, _y)", "rule Dispatch.fenceDecisionTree {x} {y} 0 0 0", "p"),
    ("batch_ok(_x, _y, _z, _u)", "rule Dispatch.batchDecision {x} {y} {z} {u} 0", "p"),
    ("may_publish(_x, _y, _z, _u, _v)",
     "rule Dispatch.publishDecision {x} {y} {z} {u} {v}", "p"),
]

PROFILE = [(s + k, v, "p") for s in ("_s.profile.", "PILOT_6.", "profile.") for k, v in (
    ("raw", "1088"), ("block", "1024"), ("tag", "16"), ("share", "1104"), ("routes", "2"),
    ("fresh", "2192"), ("veiled", "true"))]

# Facts of every store made by provision for this profile: marker 4 with an anchor and
# recovery table, strict counting, no status frames, one direction.
FIXED = [("_s.stream", "true", "p"), ("_s.managed", "true", "p"), ("_s.strict", "true", "p"),
         ("_s.mark is not None", "true", "p"), ("_s.anchor is not None", "true", "p"),
         ("_s.rotation_starts is not None", "true", "p"),
         ("_s.session_cap is not None", "true", "p")]

STORE = PROFILE + FIXED + option("last_accepted", "floor") + option("stream_phase", "phase") + (
    option("outstanding", "outstanding") + option("starts", "starts")) + [
    ("_s._ep", "{s}", "p"), ("_s.db.total_changes", "Sql.row {s}", "m"),
    ("_s.db.total_changes != _b", "Sql.changed {s} {b}", "m"),
    ("_s.role", "attr {s} Handle.role", "m"), ("_s.session", "attr {s} Handle.label", "m"),
    ("_s.depth", "attr {s} Handle.depth", "m"), ("_s.mark", "attr {s} Handle.mark", "m"),
    ("_s.generation", "attr {s} Handle.generation", "m"),
    ("_s.closed", "attr {s} Handle.closed", "m"), ("_s.locked", "attr {s} Handle.locked", "m"),
    ("_s.abandoned", "attr {s} Handle.abandoned", "m"),
    ("_s.session_cap", "attr {s} Handle.sessionCap", "m"),
    ("_s.rotation_starts", "attr {s} Handle.startCap", "m"),
    ("_s.pending", "attr {s} fun h => !h.pending.isEmpty", "m"),
    ("_s.pending.get(_n)", "attr {s} fun h => dictGet h.pending {n}", "m"),
    ("_s.pending.pop(_n)", "setAttr {s} fun h => {{h with pending := dictPop h.pending {n}}}", "m"),
    ("_s.pending.clear()", "setAttr {s} fun h => {{h with pending := []}}", "m"),
    ("_s._anchored()", "Endpoint.anchored {s}", "m"),
    ("_s._write_anchor()", "Endpoint.writeAnchor {s}", "m"),
    ("_s._live()", "Endpoint.live {s}", "m"), ("_s._kept()", "Endpoint.kept {s}", "m"),
    ("_s._take_mask(_n)", "Endpoint.takeMask {s} {n}", "m"),
    ('_s._take_chunk(_n, purpose="local")', "Endpoint.takeChunk {s} {n} .local", "m"),
    ('_s._take_chunk(_n, purpose="ticket")', "Endpoint.takeChunk {s} {n} .ticket", "m"),
    ("_s._grant(_n, _m)", "Endpoint.grant {s} {n} {m}", "m"),
    ("_s._spend_start()", "Endpoint.spendStart {s}", "m"),
    ("_s._released(_n)", "Endpoint.released {s} {n}", "m"),
    ("_s._record()", "Sql.ask {s} Device.record", "m"),
    ("_s._sweep()", "Endpoint.sweep {s}", "m"),
    ("_s.round_hash.tag(_p, _v)", "Endpoint.roundTag C {s} {p} {v}", "m"),
    ("_s._step()", "Endpoint.step {s}", "w"),
    ("transaction(_s.db)", "transaction (.store {s})", "w"),
    ("_s.db.close()", "", "f"),
    ('_s.db.execute("SELECT generation FROM config WHERE id=1").fetchone()',
     "Sql.generation {s}", "m"),
    ("_s.db.execute(\"SELECT value FROM options WHERE name='mark'\").fetchone()", "Sql.mark {s}", "m"),
    ("_s.db.execute(\"UPDATE options SET value=? WHERE name='mark'\", (_x,))", "Sql.setMark {s} {x}", "m"),
    ('_s.db.execute("SELECT value FROM masks WHERE name=?", (_n,)).fetchone()',
     "Sql.mask {s} {n}", "m"),
    ('_s.db.execute("DELETE FROM masks WHERE name=?", (_n,))', "Sql.dropMask {s} {n}", "m"),
    ('_s.db.execute("SELECT value FROM chunks WHERE name=?", (_n,)).fetchone()',
     "Sql.chunk {s} {n}", "m"),
    ('_s.db.execute("DELETE FROM chunks WHERE name=?", (_n,))', "Sql.dropChunk {s} {n}", "m"),
    ('_s.db.executemany("INSERT INTO masks VALUES (?, ?)", _x)', "Sql.addMasks {s} {x}", "m"),
    ('_s.db.execute("INSERT INTO chunks VALUES (?, ?)", (_n, _x))', "Sql.addChunk {s} {n} {x}", "m"),
    ("_s.db.execute(\"UPDATE options SET value=? WHERE name='last_accepted'\", (_n,))",
     "Sql.setDev {s} fun d => {{d with floor := {n}}}", "m"),
    ("_s.db.execute(\"UPDATE options SET value=? WHERE name='outstanding' AND value=0\", (_n,))",
     "Sql.guarded {s} (fun d => decide (d.outstanding = 0)) fun d => {{d with outstanding := {n}}}", "m"),
    ("_s.db.execute(\"UPDATE options SET value=0 WHERE name='outstanding' AND value=?\", (_n,))",
     "Sql.guarded {s} (fun d => decide (d.outstanding = {n})) fun d => {{d with outstanding := 0}}", "m"),
    ("_s.db.execute(\"UPDATE options SET value=value+1 WHERE name='starts' AND value<?\", (_n,))",
     "Sql.guarded {s} (fun d => decide (d.starts < {n})) fun d => {{d with starts := d.starts + 1}}", "m"),
    ('_s.db.execute("SELECT max_checks-checks FROM limits WHERE id=1").fetchone()',
     "Sql.ask {s} fun d => d.checkCap - d.checks", "m"),
    ('_s.db.execute("SELECT max_answers-answers FROM limits WHERE id=1").fetchone()',
     "Sql.ask {s} fun d => d.answerCap - d.answers", "m"),
    ('_s.db.execute("UPDATE limits SET checks=checks+1 WHERE id=1")',
     "Sql.setDev {s} fun d => {{d with checks := d.checks + 1}}", "m"),
    ('_s.db.execute("UPDATE limits SET answers=answers+1 WHERE id=1")',
     "Sql.setDev {s} fun d => {{d with answers := d.answers + 1}}", "m"),
    ('_s.db.execute("INSERT INTO recovery VALUES (?,?,?)", (_n, _x, _y))',
     "Sql.addRecovery {s} {n} {x} {y}", "m"),
    ('_s.db.execute("DELETE FROM recovery WHERE name=?", (_n,))', "Sql.dropRecovery {s} {n}", "m"),
    ('_s.db.execute("SELECT min(name) FROM masks WHERE name < ?", (PARENT_LIMIT,)).fetchone()[0]',
     "Sql.firstMask {s}", "m"),
    ("_x.rowcount", "{x}", "p"),
    ("_m.chunk", "{m}.chunk", "p"), ("_m.ack", "{m}.ack", "p"),
    ("_m.first", "{m}.first", "p"), ("_m.second", "{m}.second", "p"),
]

# The Core methods, called on either handle.
CALLS = [
    ("_s.status()", "Core.status {s}", "m"),
    ('_s.status()["state"]', "(do let i ← Core.status {s}; pure i.state)", "m"),
    ('_s.status()["outstanding"]', "(do let i ← Core.status {s}; pure i.outstanding)", "m"),
    ("_s._transition()", "Core.transition {s}", "m"),
    ("_s._rotation_allowed()", "Core.rotationAllowed {s}", "m"),
    ("_s._stream(_r)", "Core.stream {s} {r}", "m"), ("_s._side(_r)", "Core.side {s} {r}", "m"),
    ("_s._active()", "Core.active {s}", "m"), ("_s._settled()", "Core.settled {s}", "m"),
    ("StreamPosition(_a, _b, _c)", "Spot.mk {a} {b} {c}", "p"),
    ("Fence(_x)", "{x}", "p"), ("_f.position", "{f}", "p"),
    ('_i["outstanding"]', "{i}.outstanding.isSome", "p"),
    ('_i["prefix_failed"]', "{i}.prefixFailed", "p"),
    ('_i["remaining_starts"]', "{i}.startsLeft", "p"),
    ('_i["remaining_answers"]', "{i}.answersLeft", "p"),
]

WORDS = [('"%s"' % k, "Word.%s" % v, "p") for k, v in (
    ("handed_out", "handedOut"), ("taken", "taken"), ("needs_new_provisioning", "needsNew"),
    ("opened", "opened"), ("waiting_for_receipt", "waitingReceipt"), ("retired", "retired"),
    ("closed", "closed"), ("waiting_receipt", "waitingReceipt"),
    ("waiting_activation", "waitingActivation"), ("frozen", "frozen"), ("pending", "pending"),
    ("open", "open"))]

TABLES = {"pure": PURE, "store": STORE, "calls": CALLS, "words": WORDS}

LOCAL = {
    "fromRaw": [("cls(_a, _b, _c, _d)", "Material.mk {a} {b} {c} {d}", "p")],
    "Endpoint.anchored": [("_read_mark(self.anchor, self.anchor_id)", "readMark self", "m")],
    "Endpoint.writeAnchor": [("_publish_mark(self.anchor, self.anchor_id, self.mark)",
                              "publishMark self", "m")],
    "Endpoint.step": [("self.mark += 1", "setAttr self fun h => {{h with mark := h.mark + 1}}", "s")],
    "Endpoint.kept": [("if self.loaded: raise SessionClosed(_m)", "mayRefuse", "c")],
    "Endpoint.takeChunk": [('purpose == "local"', "decide (purpose = .local)", "p"),
                           ('purpose == "ticket"', "decide (purpose = .ticket)", "p"),
                           ("row[0]", "row", "p")],
    "Endpoint.takeMask": [("row[0]", "row", "p")],
    "Endpoint.start": [
        ("random_bytes(_n)", "coin", "m"),
        ("Material.from_raw(_r, _b, _t)", "fromRaw {r} {b} {t}", "m"),
        ("prefix + share + part", "lead ++ share ++ part", "p"),
        ('RoundFrames(b"", _r)', "{r}", "p"),
        ("frames.routes[0]", "frames", "p"),
        ("shares.append(_x)", "let shares := shares ++ [{x}]", "s"),
        ("parts.append(_x)", "let parts := parts ++ [{x}]", "s"),
        ('self.db.execute("INSERT INTO recovery VALUES (?,?,?)", (name, *frames.routes))',
         "Sql.addRecoveryPair self name frames", "m"),
        ("self.pending[name] = material",
         "setAttr self fun h => {{h with pending := dictSet h.pending name material}}", "s")],
    "Endpoint.streamReceive": [
        ("valid = row is not None and hmac.compare_digest("
         "self.round_hash.tag(row[0], raw), claimed_tag)",
         "let valid ← Endpoint.verify C self row raw claimed_tag", "s"),
        ("row is not None", "row.isSome", "p"),
        ("routes[0][1]", "(routes.getD 0 (0,[])).2", "p"),
        ("routes[1][1]", "(routes.getD 1 (0,[])).2", "p"),
        ("Material.from_raw(_r, _b, _t)", "fromRaw {r} {b} {t}", "m"),
        ("wire_id(name) + material.ack", "(do let i ← wireId name; pure (i ++ material.ack))", "m")],
    "Endpoint.streamAnswer": [
        ("not answer_action(left, 0)",
         "decide (rule Dispatch.answerDecisionTree left 0 0 0 0 = 0)", "p"),
        ("match = material is not None and hmac.compare_digest(echo, material.ack)",
         "let same := material.any fun m => decide (echo = m.ack)", "s"),
        ("material is not None", "material.isSome", "p"), ("match", "same", "p"),
        ("self._grant(name, material)", "(do let m ← need material; Endpoint.grant self name m)", "m")],
    "Endpoint.receiveRound": [
        ("self.stream and self.db.execute(\"SELECT value FROM options WHERE name='stream_phase'\")"
         ".fetchone()[0]", "Sql.ask self fun d => decide (d.phase ≠ 0)", "m"),
        ("frames.routes", "frames", "p"),
        ("if frames.header: raise ValueError(_m)", "mayRefuse", "c"),
        ("routes[0][0]", "(routes.getD 0 (0,[])).1", "p"),
        ("bytes(self.profile.tag)", "List.replicate 16 (0 : UInt8)", "p"),
        ("any(route_name != name for route_name, _ in routes)",
         "routes.any fun x => decide (x.1 ≠ name)", "p"),
        ("self._stream_receive(_a, _b, _c)", "Endpoint.streamReceive C self {a} {b} {c}", "m")],
    "Endpoint.confirm": [
        ("self._stream_answer(_a, _b)", "Endpoint.streamAnswer self {a} {b}", "m")],
    "Endpoint.released": [
        ("if count:\n"
         "    row = self.db.execute(\"SELECT value FROM options WHERE name='released'\").fetchone()\n"
         "    self.db.execute(\"INSERT OR REPLACE INTO options VALUES ('released', ?)\",\n"
         "                    ((0 if row is None else row[0]) + count,))",
         "Sql.setDev self fun d => {{d with released := d.released + count}}", "s")],
}
E = "Endpoint"
FUNCTIONS = [
    fn(OEM, None, "wire_id", "wireId", "name", "(name : Nat)", "Bytes", "pure"),
    fn(OEM, None, "parse_frame", "parseFrame", "frame, payload_size",
       "(frame : Bytes) (payload_size : Nat)", "(Nat × Bytes)", "pure"),
    fn(OEM, None, "children", "children", "name", "(name : Nat)", "(Nat × Nat)", "pure"),
    fn(OEM, "Material", "from_raw", "fromRaw", "cls, raw, block=32, tag=8",
       "(raw : Bytes) (block tag : Nat)", "Material", "pure", decorators=("@classmethod",)),
    fn(OEM, E, "_anchored", "Endpoint.anchored", "self", "(self : Ref)", "Nat", "pure store"),
    fn(OEM, E, "_write_anchor", "Endpoint.writeAnchor", "self", "(self : Ref)", "Unit", "pure store"),
    fn(OEM, E, "_step", "Endpoint.step", "self", "{α : Type} (self : Ref) (body : M α)", "α",
       "pure store", manager=True, decorators=("@contextmanager",)),
    fn(OEM, E, "_kept", "Endpoint.kept", "self", "(self : Ref)", "Unit", "pure store"),
    fn(OEM, E, "_live", "Endpoint.live", "self", "(self : Ref)", "Unit", "pure store"),
    fn(OEM, E, "_take_mask", "Endpoint.takeMask", "self, name", "(self : Ref) (name : Nat)",
       "(Option Bytes)", "pure store"),
    fn(OEM, E, "_take_chunk", "Endpoint.takeChunk", 'self, name, *, purpose="data"',
       "(self : Ref) (name : Nat) (purpose : Purpose)", "(Option Bytes)", "pure store"),
    fn(OEM, E, "_grant", "Endpoint.grant", "self, name, material",
       "(self : Ref) (name : Nat) (material : Material)", "Unit", "pure store"),
    fn(OEM, E, "_spend_start", "Endpoint.spendStart", "self", "(self : Ref)", "Unit", "pure store"),
    fn(OEM, E, "_released", "Endpoint.released", "self, count", "(self : Ref) (count : Nat)",
       "Unit", "pure store"),
    fn(OEM, E, "next_parent", "Endpoint.nextParent", "self", "(self : Ref)", "(Option Nat)",
       "pure store"),
    fn(OEM, E, "start", "Endpoint.start", "self, name, random_bytes=secrets.token_bytes",
       "(C : Crypto) (self : Ref) (name : Nat)", "(Option (List Bytes))", "pure store"),
    fn(OEM, E, "_stream_receive", "Endpoint.streamReceive", "self, name, routes, claimed_tag",
       "(C : Crypto) (self : Ref) (name : Nat) (routes : List (Nat × Bytes)) (claimed_tag : Bytes)",
       "(Option Bytes)", "pure store"),
    fn(OEM, E, "receive_round", "Endpoint.receiveRound", "self, frames",
       "(C : Crypto) (self : Ref) (frames : List Bytes)", "(Option Bytes)", "pure store"),
    fn(OEM, E, "_stream_answer", "Endpoint.streamAnswer", "self, name, echo",
       "(self : Ref) (name : Nat) (echo : Bytes)", "Bool", "pure store"),
    fn(OEM, E, "confirm", "Endpoint.confirm", "self, frame", "(self : Ref) (frame : Bytes)", "Bool",
       "pure store"),
]

LOCAL.update({
    "Core.side": [("self._ep.role", "attr self Handle.role", "m")],
    "Core.settled": [('self._ep.stream and self.status()["outstanding"] is not None',
                      "(do let i ← Core.status self; pure i.outstanding.isSome)", "m")],
    "Core.active": [('self.status()["state"] != "open"', "(do let i ← Core.status self; pure (decide (i.state ≠ .open)))", "m")],
    "Core.status": [
        ("blocks = ep.inventory()", "let blocks ← Sql.ask ep fun d => d.chunks.length", "s"),
        ("pending, phase, application = None, 0, 0", "", "s"),
        ('options = dict(ep.db.execute("SELECT name, value FROM options"))',
         "let options ← Sql.ask ep id", "s"),
        ('options["stream_phase"]', "options.phase", "p"),
        ('if options["outstanding"]: pending = StreamPosition(ep.session, ep.depth, '
         'options["outstanding"])',
         "let label ← attr ep Handle.label\nlet depth ← attr ep Handle.depth\n"
         "let pending := if options.outstanding = 0 then none else "
         "some (Spot.mk label depth options.outstanding)", "s"),
        ('application, = ep.db.execute("SELECT count(*) FROM chunks WHERE name>=12").fetchone()',
         "let application ← Sql.ask ep fun d => ((Sql.names d.chunks).filter (12 ≤ ·)).length", "s"),
        ("starts_left = None\nmissing = False", "let starts_left := 0\nlet missing := false", "s"),
        ("width = 4 if (_a or _b) else 3", "let width := 4", "s"),
        ('reserved, = ep.db.execute("SELECT count(*) FROM chunks WHERE name BETWEEN 8 AND ?", '
         "(7 + width,)).fetchone()",
         "let reserved ← Sql.ask ep fun d => ((Sql.names d.chunks).filter fun i => "
         "8 ≤ i && i ≤ 7 + width).length", "s"),
        ("not pending", "!pending.isSome", "p"), ("pending", "pending.isSome", "p"),
        ('masks, = ep.db.execute("SELECT count(*) FROM masks WHERE name < ?", '
         "(PARENT_LIMIT,)).fetchone()", "", "s"),
        ('checks, answers = ep.db.execute("SELECT max_checks-checks, max_answers-answers '
         'FROM limits WHERE id=1").fetchone()',
         "let answers ← Sql.ask ep fun d => d.answerCap - d.answers", "s"),
        ("released, = ep.db.execute(\"SELECT value FROM options WHERE name='released'\").fetchone()",
         "", "s"),
        ('answers if ep.role == "alice" else None', "answers", "p"),
        ("phase == 2", "decide (phase = 2)", "p"), ("phase == 1", "decide (phase = 1)", "p"),
        ('available = ep.role == "alice" and state == "open" and not missing\n'
         "can_issue = available and not self._transition() and not ep.stream\n"
         "can_rotate = available and (ep.session_cap is None or self._transition())\n"
         "held = 3 if ep.rotation_starts is not None else 0", "", "s"),
    ],
    "Core.start": [
        ("info = self.status()", "let info ← Core.status self", "s"),
        ("ep.next_parent()", "Endpoint.nextParent ep", "m"),
        ("ep.start(name).routes", "(do let f ← Endpoint.start C ep name; need f)", "m")],
    "Core.receive": [
        ("if not isinstance(routes, (tuple, list)) or len(routes) != 2 or any("
         "not isinstance(f, bytes) for f in routes): raise ValueError(_m)",
         "let routes ← twoFrames routes", "s"),
        ('ep.receive_round(RoundFrames(b"", tuple(routes)))', "Endpoint.receiveRound C ep routes", "m")],
    "Core.finish": [
        ("if not isinstance(ack, bytes): raise TypeError(_m)", "let ack ← ack.need", "s"),
        ("ep.confirm(ack)", "Endpoint.confirm ep ack", "m")],
    "Core.fence": [
        ("type(attempt) is not StreamPosition", "false", "p"),
        ("type(attempt.session) is not bytes", "false", "p"),
        ("type(attempt.generation) is not int", "false", "p"),
        ("type(attempt.name) is not int", "false", "p"),
        ("attempt.session", "attempt.session", "p"), ("attempt.generation", "attempt.generation", "p"),
        ("attempt.name", "attempt.name", "p")],
    "Core.settle": [
        ("type(fence) is not Fence", "false", "p"),
        ("type(fence.position) is not StreamPosition", "false", "p"),
        ("type(pos.session) is not bytes", "false", "p"),
        ("type(pos.generation) is not int", "false", "p"), ("type(pos.name) is not int", "false", "p"),
        ('pos != self.status()["outstanding"]', "(do let i ← Core.status self; pure (decide (i.outstanding ≠ some pos)))", "m"),
        ("pos.name", "pos.name", "p")],
    "Core.issueLocal": [
        ("_count(blocks)", "(if 1 ≤ blocks ∧ blocks ≤ 250 then pure () else raise : M Unit)", "m"),
        ('names = tuple(row[0] for row in ep.db.execute('
         '"SELECT name FROM chunks WHERE name>=12 ORDER BY name LIMIT ?", (blocks,)))',
         "let names ← Sql.ask ep fun d => Sql.application d blocks", "s"),
        ("_local_batch(ep, names)", "localBatch ep names", "m")],
    "Core.fetchLocal": [
        ("type(request) is not LocalRequest", "false", "p"),
        ("type(request.session) is not bytes", "false", "p"),
        ("type(request.generation) is not int", "false", "p"),
        ("type(request.names) is not tuple", "false", "p"),
        ("request.session", "request.label", "p"), ("request.generation", "request.generation", "p"),
        ("any(type(n) is not int or not 12 <= n < PARENT_LIMIT for n in request.names)",
         "request.names.any fun n => !(decide (12 ≤ n) && decide (n < parentLimit))", "p"),
        ("tuple(sorted(set(request.names))) != request.names",
         "!decide (request.names.Pairwise (· < ·))", "p"),
        ("request.names", "request.names", "p"),
        ('any(not ep.db.execute("SELECT 1 FROM chunks WHERE name=?", (n,)).fetchone() '
         "for n in request.names)", "Sql.missing ep request.names", "m"),
        ("_local_batch(ep, request.names)", "localBatch ep request.names", "m")],
    "localBatch": [
        ("keys.extend(chunk[i:i+KEY_BYTES] for i in range(0, PILOT_6.block, KEY_BYTES))",
         "let keys := keys ++ pieces chunk", "s"),
        ("LocalBatch(LocalRequest(_a, _b, names), _ids(_c, names), tuple(keys))",
         "Batch.mk {a} {b} names (keyIds {c} names) keys", "p")],
    "Core.prepareRotation": [
        ("ep.db.execute(\"UPDATE options SET value=1 WHERE name='stream_phase' "
         "AND value IN (0,1)\")",
         "Sql.guarded ep (fun d => decide (d.phase ≤ 1)) fun d => {{d with phase := 1}}", "m")],
    "Core.resume": [
        ("type(session) is not bytes", "false", "p"), ("type(generation) is not int", "false", "p"),
        ("not generation", "decide (generation = 0)", "p"),
        ("ep.db.execute(\"UPDATE options SET value=0 WHERE name='stream_phase' AND value=2\")",
         "Sql.guarded ep (fun d => decide (d.phase = 2)) fun d => {{d with phase := 0}}", "m")],
})

C = "Core"
REF = "(self : Ref)"
FUNCTIONS += [
    fn(CORE, C, "_side", "Core.side", "self, role", "(self : Ref) (role : Role)", "Ref", "pure store"),
    fn(CORE, C, "_transition", "Core.transition", "self", REF, "Bool", "pure store"),
    fn(CORE, C, "_rotation_allowed", "Core.rotationAllowed", "self", REF, "Unit", "pure store calls"),
    fn(CORE, C, "_stream", "Core.stream", "self, role", "(self : Ref) (role : Role)", "Ref",
       "pure store calls"),
    fn(CORE, C, "status", "Core.status", "self", REF, "Status", "words pure store calls"),
    fn(CORE, C, "_active", "Core.active", "self", REF, "Unit", "pure store calls"),
    fn(CORE, C, "_settled", "Core.settled", "self", REF, "Unit", "pure store calls"),
    fn(CORE, C, "fence", "Core.fence", "self, attempt", "(self : Ref) (attempt : Spot)", "Spot",
       "pure store calls"),
    fn(CORE, C, "settle", "Core.settle", "self, fence", "(self : Ref) (fence : Spot)", "Unit",
       "pure store calls"),
    fn(CORE, None, "_local_batch", "localBatch", "ep, names", "(ep : Ref) (names : List Nat)",
       "Batch", "pure store"),
    fn(CORE, C, "issue_local", "Core.issueLocal", "self, blocks", "(self : Ref) (blocks : Nat)",
       "Batch", "pure store calls"),
    fn(CORE, C, "fetch_local", "Core.fetchLocal", "self, request", "(self : Ref) (request : Batch)",
       "(Option Batch)", "pure store calls"),
    fn(CORE, C, "prepare_rotation", "Core.prepareRotation", "self", REF, "Unit", "pure store calls"),
    fn(CORE, C, "resume", "Core.resume", "self, session, generation",
       "(self : Ref) (session generation : Nat)", "Unit", "pure store calls"),
    fn(CORE, C, "start", "Core.start", "self", "(C : Crypto) (self : Ref)", "(List Bytes)",
       "pure store calls", options=("name",)),
    fn(CORE, C, "receive", "Core.receive", "self, routes",
       "(C : Crypto) (self : Ref) (routes : Loose (List (Loose Bytes)))", "(Option Bytes)",
       "pure store calls"),
    fn(CORE, C, "finish", "Core.finish", "self, ack", "(self : Ref) (ack : Loose Bytes)", "Bool",
       "pure store calls"),
]
RECORDS = {"Core.status": ("Status", {
    "state": "state", "outstanding": "outstanding", "remaining_starts": "startsLeft",
    "remaining_answers": "answersLeft", "prefix_failed": "prefixFailed"})}

SOURCES = (OEM, CORE, CTL, SITE, "pilot/stream_rules.py")

# Functions whose Lean meaning is written by hand: the runtime, single queries, files and
# bytes. The build compares the hash of their text. After a change review the meaning named
# here, then update the hash.
LOCKED = {
    (OEM, "transaction"): (
        "b8e902ecd6b52b42fb32213bc547db96d008673f7b1bc2065bbfbeaba27c18d9",
        "transaction of HostRuntime.lean: BEGIN, body, COMMIT, ROLLBACK on every exception"),
    (CTL, "_guard"): (
        "a5fb56db1cf95f1ea34a71abc1bff34a12c828dc7e192259479298809fcdb4b4",
        "Controller.guard, emitted after Controller.publish"),
    (CORE, "_ids"): (
        "e74a47bdb1289be9d0f8836ade0ca3d3edb126ddc4e9c3c72903de741f18a4ea",
        "keyIds: the three fixed-width fields as one triple"),
    (CORE, "_count"): (
        "ba443f42a6168dce34139921625574328228fd2a02b850451c1cc31285d5fda0",
        "1 to 250 blocks"),
    (CTL, "_files"): (
        "d5732927b805e3ba060d24efea67dd0d42c715a42e35a98ee2cf31a61adf4064",
        "Ref.mk role depth"),
    (CTL, "Controller._row"): (
        "3b6e2b214c9366f5506d6554064ca9f828efef98f1f4be5fb383522c1080612a",
        "Policy.read"),
    (OEM, "Endpoint._record"): (
        "db447b0303ab77c1fc281758ed39663e81ec295eaf4d4c29d0ad7b3499d2d298",
        "the transition row, Device.record"),
    (OEM, "Endpoint._tables"): (
        "d7982b14649c6209cd9fdf172ef252aa3f126986998d4e5fb26f68c8be47bb6f",
        "names of existing tables"),
    (OEM, "Endpoint._whole"): (
        "5f66d4bdc71cc2e2f0bdc10eb0f6d84c9973ceda3f9b2e27a8ca29c05ef9c963",
        "Sql.whole: all blocks in name order"),
    (OEM, "Endpoint._held_secret"): (
        "d01cc8d3f37d0c61a154b9baec3d665654aca7b97b4f7888e0f478bae3cdd312",
        "Sql.heldSecret"),
    (OEM, "Endpoint._seed_keys"): (
        "5b11ec57316c61715327fdd92b540257540a187ab178b45d9f9ddf11d5ae2345",
        "three blocks, the sender only or the receiver only"),
    (OEM, "Endpoint._sends"): (
        "b16d121c82e6c6ec4b7c98afadd9fb29b89bc273e860008cb12f823818f8ded7",
        "true for the sender in this direction"),
    (OEM, "Endpoint._ticket"): (
        "73b2f066d9bb2603df7ff0cb4037e3f3ed58d1fb87d52b5aef164a48e2932acd",
        "Crypto.ticket"),
    (OEM, "Endpoint._result"): (
        "cfcdd059ed1d35ce9d43c9fe8aa5de8918c8ec161d599de29ec4f4e31c0f6b19",
        "Answer.mk state document"),
    (CORE, "_Store.inventory"): (
        "1dce0216ad035e24269f49b2dc331196c62745b41f4ceccee954a7ae2d657452",
        "number of blocks"),
    (OEM, "_anchor_text"): (
        "c4884ff15034a560cac8b6c412bb29a7cf5e943961c991f3154f8d34a38c7bf7",
        "identity and mark as one pair"),
    (OEM, "_anchor_id"): (
        "c514cf8ffdbbe1fa2cbc48a1077c23f0e648ee788c1673ee50b7c27a00c39961",
        "the stored identity"),
    (OEM, "_read_mark"): (
        "e7329c2a03ab058549fb54e9fea407c17fdb45385a093034420d391b26265b74",
        "readMark"),
    (OEM, "_publish_mark"): (
        "e4bcebd0328ab866da7883f406a517ed1ad9409d811f14f962a2abcda6cfc786",
        "publishMark: a flushed temporary file, then os.replace"),
    (OEM, "write_durably"): (
        "77c512187f9ae6612c5a318c523903617e13d8a825fc0756bc1b0ebdba64aab9",
        "New.anchor: a new file, possibly cut short"),
    (OEM, "move_once"): (
        "8be5fdf852dfb0060786b8424c82cc9ff143ec6260a318d9f308f057c0533b4d",
        "moveStaged"),
    (OEM, "staged"): (
        "0e3d9cee8e6b69ed40e3441a6042e69950b9dee759a49c741416d3739bafacf1",
        "the staging name of a place"),
    (OEM, "peek"): (
        "7f7d83aedffdb1538003584d2f7cabac0f56ef0b31fd447d1f4ef013c91d87f2",
        "label, role and abandoned flag of a store file"),
    (OEM, "xor_bytes"): (
        "3f8a4c5cc24ab1e3750ff6944732093ddf9256068bae9dcc1e0b4e9e091f6467",
        "xorB"),
    (OEM, "ToeplitzHash"): (
        "2667e0c2e900efeb3b43890d1d184de05bec9f39aba819f45ad93941502d7550",
        "Crypto.roundTag and the tags inside Crypto.ticket and Crypto.receipt"),
    (OEM, "control_block"): (
        "570f45108dcd7ba15b358539b75f511e5aa18e2ae77239cfe05f38a36a884026",
        "inside Crypto.ticket"),
    (OEM, "receipt_shape"): (
        "e88ee462ce89f82b0d9eeb97b3126c9247735832703c2b79760b2ac44a5a1b6e",
        "sizes inside Crypto"),
    (OEM, "receipt_cut"): (
        "221e74e55b818a919330051abe226a69f8b41352cfe39dd67e51adb0831073d8",
        "Crypto.secret, receiptKey and receiptMasks"),
    (OEM, "receipt_parts"): (
        "825266821c7f62e1dc40f178c9f1f38ddb5f687c6ece36e29c4abd38c57b1138",
        "inside Crypto.receipt"),
    (OEM, "receipt_tags"): (
        "7898c0f9c3caf3f48238238014dbb85beabfa017a728d8c9cba286aac1c8bcc9",
        "Crypto.receipt"),
        (OEM, "Profile"): (
        "708f099125f10a24946af115084fd2c6268779cd77ae48499486d9de28c5c0a6",
        "the widths of the table PROFILE: raw, share, seed, data_key, round_key"),
    (SITE, "_open"): (
        "b278cb7dbe0f66df118cf9d22ad7b3d8ca1d4dd5e84c967e14b6bbc556252cba",
        "connection"),
    (SITE, "location"): (
        "7c0c1ee223276e7c8e4518026fae0c01cc397cdf9ce633171c9eb785cd91af1b",
        "may refuse"),
    (CORE, "Core.__enter__"): (
        "e11a445075fd069ec109fdc8dc6c2a9d84abeace416080321d935fd1a1d3e401",
        "coreBlock and withCore: the block gets the handle"),
    (CORE, "Core.__exit__"): (
        "f023484bdfb858cab3e3880261f9ea36482d5fe28c32f4bef34e2213dcc07a23",
        "coreBlock and withCore: closes the handle, never suppresses an exception"),
    (CORE, "Core.close"): (
        "f42f56557237b4e664cb09c409f4cd7fbcc904d4b80f74bc32aad0095596e349",
        "coreBlock and withCore: closes the endpoint"),
    (CORE, "Core.session"): (
        "ce0141d08a59cb8f4c4b825b990d15e94d3d5edee99aa15f39a026d8df321267",
        "the label of the handle"),
    (OEM, "Endpoint.close"): (
        "0d86b88aed998ee069cf13c110abcccdd14b4e3682e1513c11093ade1bda4906",
        "coreBlock and withCore: drops the pending state and closes the database"),
}

# What the source files say outside the function bodies (`host_ast.skeleton`): imports,
# constants, base classes, decorators, fields, method names and signatures.
SKELETONS = {
    OEM: "0f3d64b375decd1f8bd72c655326d0fa075d5ced0b6c2a8141ff483a74b18914",
    CORE: "2ab9b44ae767f2aecd6f4f0d2ce257b6190dffdb847f7d7070865b6b0d6e79ea",
    CTL: "c247158563110f3053dfc6db960216348d978dae554934e3baecf71e7f62e07f",
    SITE: "51d2d799b8cac99dd74581331675d4a1cdce8b3965b90357f6c2db1cf2cf43e1",
    "pilot/stream_rules.py": "692c44c927bb9cb443b6b3afb6670f24623a7a1acba6ce1db56b2b8ec320d784",
}

# Called only in branches that the fixed profile removes, or checked elsewhere.
UNUSED = {
    "_again": "a second carrier is refused before, see Endpoint.handOver",
    "_spend": "stores without marker 4",
    "next_label": "stores without marker 4",
    "tag": "ToeplitzHash is locked as a class. MatrixHash belongs to profile 1",
    "receive_action": "rule_ast.py", "answer_action": "rule_ast.py", "fence_floor": "rule_ast.py",
    "at_least": "rule_ast.py", "batch_ok": "rule_ast.py", "may_publish": "rule_ast.py",
}

QUERY = {  # Site row columns, in the order of the SELECT.
    0: "epoch", 1: "serial", 2: "sender", 3: "receiver", 4: "revoked", 5: "owner", 6: "stamp",
    7: "low", 8: "high"}
LOCAL["witness"] = [("row[%d]" % k, "row." + v, "p") for k, v in QUERY.items()] + [
    ("path is None", "false", "p"),
    ("closing(_open(path))", "connection", "w"), ("transaction(db)", "transaction .site", "w"),
    ('db.execute("SELECT epoch,serial,sender,receiver,revoked,owner,stamp,low,high '
     'FROM ranges WHERE pair=?", (pair,)).fetchone()', "Site.read pair", "m"),
    ('db.execute("UPDATE ranges SET revoked=1 WHERE pair=?", (pair,))',
     "Site.edit pair fun s => {{s with revoked := true}}", "m"),
    ("row[6] not in expected", "!expected.contains row.stamp", "p"),
    ("not eligible", "decide (eligible = 0)", "p"), ("names", "!names.isEmpty", "p"),
    ("epoch == row[0]", "decide (epoch = row.epoch)", "p"),
    ("bool(row[4])", "row.revoked", "p"),
    ("marks[0]", "marks.1", "p"), ("marks[1]", "marks.2", "p"),
    ("not owner", "decide (owner = 0)", "p"), ("not successor", "decide (successor = 0)", "p"),
    ('db.execute("UPDATE ranges SET owner=? WHERE pair=?", (owner, pair))',
     "Site.edit pair fun s => {{s with owner := owner}}", "m"),
    ('type(label) is not bytes or len(label) != 8 or int.from_bytes(label, "big") != low + epoch '
     "or label > row[8]",
     "label ≠ some (low + epoch) ∨ low + epoch > row.high", "p"),
    ("int.from_bytes(row[7], \"big\")", "row.low", "p"),
    ('db.executemany("INSERT INTO spent VALUES (?,?,?)", ((pair, epoch, n) for n in names))',
     "Site.spend pair epoch names", "m"),
    ('db.execute("UPDATE ranges SET epoch=?, serial=?, sender=?, receiver=?, stamp=? WHERE pair=?",'
     " (epoch, serial, *marks, successor, pair))",
     "Site.edit pair fun s => {{s with epoch := epoch, serial := serial, sender := marks.1, "
     "receiver := marks.2, stamp := successor}}", "m"),
]

S = "site_ledger.witness(self._registry, "
SERIAL = ("serial", "serialOf req")
CONTROL = [
    ("self._a", "self? Control.a", "m"), ("self._b", "self? Control.b", "m"),
    ("self._pair", "self? Control.pair", "m"), ("self._depth", "self? Control.depth", "m"),
    ("self._label", "self? Control.label", "m"), ("self._owner", "self? Control.owner", "m"),
    ("self._stamp", "self? Control.stamp", "m"), ("self._disabled", "self? Control.disabled", "m"),
    ("self._registry is None", "false", "p"), ("registry is not None", "true", "p"),
    ("self._registry is not None", "true", "p"),
    ("self._row()", "Policy.read", "m"), ("self._floor()", "Controller.floor", "m"),
    ("self._history()", "Controller.history", "m"), ("self._stage()", "Controller.stage", "m"),
    ("self._publish(req.serial)", "Controller.publish (serialOf req) []", "m"),
    ("self._publish(req.serial, names)", "Controller.publish (serialOf req) names", "m"),
    ("self._publish(serial)", "Controller.publish serial []", "m"),
    ("self._commit(_a, _b, _c, _d)", "Controller.commit {a} {b} {c} {d} []", "m"),
    ("self._commit(_a, _b, _c, _d, _e)", "Controller.commit {a} {b} {c} {d} {e}", "m"),
    ("self._authorize(req)", "Controller.authorize req", "m"),
    ("self._fail(_r)", "(Controller.fail : M Unit)", "m"), ("self.revoke()", "Controller.revoke", "m"),
    ("_marks(_a, _b)", "marksOf {a} {b}", "m"), ("_identities(_a, _b, _c, _d)",
                                               "identities {a} {b} {c} {d}", "m"),
    ("transaction(self._policy)", "transaction .policy", "w"),
    ("req.serial", "serialOf req", "p"),
    ("_s.start()", "Core.start C {s}", "m"), ("_s.receive(frames)", "Core.receive C {s} frames", "m"),
    ("_s.finish(ack)", "Core.finish {s} ack", "m"),
    ("_s.fence(_x)", "Core.fence {s} {x}", "m"), ("_s.settle(_x)", "Core.settle {s} {x}", "m"),
    ("_s.prepare_rotation()", "Core.prepareRotation {s}", "m"),
    ('_files(self._root, _d, "alice")', "Ref.mk .alice {d}", "p"),
    ('_files(self._root, _d, "bob")', "Ref.mk .bob {d}", "p"),
]
TABLES["control"] = CONTROL
ROW = ["pair", "client", "purpose", "epoch", "serial", "revoked", "label", "left", "right"]


def row(names):
    lines = ["let p ← Policy.read"]
    lines += ["let %s := p.%s" % (n, f) for n, f in zip(names, ROW) if n != "_"]
    return (", ".join(names) + " = self._row()", "\n".join(lines), "s")


LOCAL.update({
    "identities": [('((a, "alice"), (b, "bob"))', "[(a,Role.alice),(b,Role.bob)]", "p"),
                   ("device._ep", "device", "p"), ("not ep.managed", "false", "p"),
                   ("not ep.anchor_id", "(do let i ← attr ep Handle.identity; pure (decide (i = 0)))", "m"),
                   ("_s._ep.anchor_id", "attr {s} Handle.identity", "m")],
    "marksOf": [("_s._ep.mark", "attr {s} Handle.mark", "m")],
    "Controller.close": [("for c in (self._a, self._b, self._policy):\n"
                          "    if c is not None:\n        c.close()", "clearControl", "s")],
    "Controller.floor": [
        ("if not self._policy.execute(\"SELECT 1 FROM sqlite_master WHERE type='table' "
         "AND name='checkpoint'\").fetchone(): raise PermissionError(_m)", "", "c"),
        ('self._policy.execute("SELECT sender,receiver FROM checkpoint WHERE id=1").fetchone()',
         "(do let p ← Policy.read; pure (p.sender,p.receiver))", "m"),
        ("if not marks or any(type(n) is not int or n < 1 for n in marks): raise PermissionError(_m)",
         "", "c")],
    "Controller.history": [
        ('self._policy.execute("SELECT prior,pending FROM history WHERE id=1").fetchone()',
         "(do let p ← Policy.read; pure [p.prior,p.pending])", "m"),
        ("if not row or not all(type(x) is str and x for x in row): raise PermissionError(_m)", "", "c")],
    "Controller.stage": [
        ("self._stamp not in self._history()",
         "(do let s ← self? Control.stamp; let h ← Controller.history; pure (!h.contains s))", "m"),
        ("secrets.token_hex(32)", "token", "m"),
        ('self._policy.execute("UPDATE history SET prior=?, pending=? WHERE id=1", (_a, _b))',
         "Policy.edit fun p => {{p with prior := {a}, pending := {b}}}", "m")],
    "Controller.commit": [
        (S + "self._pair, epoch, serial, marks, publish=True, owner=self._owner, "
         "expected=(self._stamp,), successor=pending, names=names, "
         "label=self._label if names else None)",
         "(do let p ← self? Control.pair; let o ← self? Control.owner; let s ← self? Control.stamp; "
         "let l ← self? Control.label; "
         "witness p epoch serial marks true false o false [s] pending names "
         "(if names.isEmpty then none else some l))", "m"),
        ("self._stamp", "setSelf fun c => {{c with stamp := {v}}}", "a")],
    "Controller.publish": [
        ("row = self._row()\n"
         "if (row[0] != self._pair or row[3:6] != (self._depth, serial, 0) "
         "or any(now < old for now, old in zip(marks, self._floor()))): raise PermissionError(_m)",
         "let row ← Policy.read\nlet p ← self? Control.pair\nlet d ← self? Control.depth\n"
         "let f ← Controller.floor\n"
         "if row.pair ≠ p ∨ row.epoch ≠ d ∨ row.serial ≠ serial ∨ row.revoked = true ∨ "
         "marks.1 < f.1 ∨ marks.2 < f.2 then raise", "s"),
        ('self._policy.execute("UPDATE checkpoint SET sender=?,receiver=? WHERE id=1", marks)',
         "Policy.edit fun p => {{p with sender := marks.1, receiver := marks.2}}", "m")],
    "Controller.revoke": [
        ("self._disabled", "setSelf fun c => {{c with disabled := {v}}}", "a"),
        ("local_error = site_error = None", "", "s"),
        ("local_error is not None", "local_error", "p"), ("site_error is not None", "site_error", "p"),
        ('status = ("no registry" if self._registry is None else "site update pending" '
         'if site_error is not None else "site revoked")', "", "s"),
        ('self._policy.execute("UPDATE binding SET revoked=1 WHERE id=1 AND pair=?", (_p,))',
         "Policy.guarded (fun p => decide (p.pair = {p})) fun p => {{p with revoked := true}}", "m"),
        (S + "self._pair, self._depth, 0, (0, 0), revoke=True)",
         "(do let p ← self? Control.pair; let d ← self? Control.depth; "
         "witness p d 0 (0,0) false true 0 false [] 0 [] none)", "m")],
    "Controller.authorize": [
        row(ROW),
        ("self._pair != pair", "(do let x ← self? Control.pair; pure (decide (x ≠ pair)))", "m"),
        ("self._depth != epoch", "(do let x ← self? Control.depth; pure (decide (x ≠ epoch)))", "m"),
        ("type(req) is not Request", "req.bad", "p"),
        ("type(req.epoch) is not int", "false", "p"), ("type(req.serial) is not int", "false", "p"),
        ("0 < req.serial < 2**63", "decide (serialOf req < 2^63)", "p"),
        ("any(type(x) is not str for x in (req.client, req.purpose, req.pair))", "false", "p"),
        ("req != Request(pair, client, purpose, epoch, serial + 1)",
         "!req.is ⟨.val pair,.val client,.val purpose,.val epoch,.val (serial+1 : Nat)⟩", "p"),
        ("_identities(self._a, self._b, label, epoch) != (left, right)",
         "(do let x ← self? Control.a; let y ← self? Control.b; "
         "let i ← identities x y label epoch; pure (decide (i ≠ (left,right))))", "m"),
        (S + "pair, epoch, serial, self._floor(), owner=self._owner, expected=(self._stamp,))",
         "(do let f ← Controller.floor; let o ← self? Control.owner; let s ← self? Control.stamp; "
         "witness pair epoch serial f false false o false [s] 0 [] none)", "m"),
        ('self._policy.execute("UPDATE binding SET serial=? WHERE id=1", (req.serial,))',
         "Policy.edit fun p => {{p with serial := serialOf req}}", "m")],
    "Controller.settle": [
        ("if (type(position) is not StreamPosition or type(position.name) is not int "
         "or type(position.session) is not bytes or type(position.generation) is not int "
         "or position != current): raise PermissionError(_m)",
         "let current ← samePosition position current", "s"),
        ("current.name", "current.name", "p"),
        ("retire_pair is not True", "!retire_pair.is true", "p"),
        ("retire_pair is not False", "!retire_pair.is false", "p"),
        ('"retired"', "true", "p")],
    "Controller.recoverPrefix": [
        ("pos.name not in self._a._ep.pending",
         "(do let a ← self? Control.a; let p ← attr a fun h => dictGet h.pending pos.name; "
         "pure p.isNone)", "m"),
        ("pos.name", "pos.name", "p"),
        ('_s._ep.db.execute("SELECT first FROM recovery WHERE name=?", (_n,)).fetchone()',
         "Sql.recovery {s} {n}", "m"),
        ("row[0]", "Recovered.ack row.1", "p"),
        ('not self._b._ep.db.execute("SELECT 1 FROM masks WHERE name=?", (_n,)).fetchone()',
         "(do let b ← self? Control.b; let m ← Sql.mask b {n}; pure m.isNone)", "m"),
        ('_s._ep.db.execute("SELECT first,second FROM recovery WHERE name=?", (_n,)).fetchone()',
         "Sql.recovery {s} {n}", "m"),
        ("if not frames: raise NotReady(_m)\nreturn frames",
         "let frames ← need frames\npure (Recovered.frames frames.1 frames.2)", "s")],
    "Controller.select": [
        ("if (type(names) is not tuple or not 1 <= len(names) <= GRANT_NAMES "
         "or any(type(n) is not int or not 12 <= n < PARENT_LIMIT for n in names)): "
         "raise ValueError(_m)", "let names ← blockNames names", "s"),
        ('eligible = tuple(r[0] for r in ep.db.execute('
         '"SELECT name FROM chunks WHERE name>=12 ORDER BY name LIMIT ?", (len(names),)))',
         "let eligible ← Sql.ask ep fun d => Sql.application d names.length", "s")],
    "Controller.matches": [
        ("if type(batch) is not LocalBatch or type(batch.request) is not LocalRequest: return False",
         "let some batch := batch | pure false", "s"),
        ("request = batch.request", "", "s"),
        ("type(request.session) is not bytes or type(request.generation) is not int "
         "or type(request.names) is not tuple or any(type(n) is not int for n in request.names) "
         "or request != LocalRequest(self._label, self._depth, names)",
         "(do let l ← self? Control.label; let d ← self? Control.depth; "
         "pure (!decide (batch.label = l ∧ batch.generation = d ∧ batch.names = names)))", "m"),
        ('tuple(f"{self._label.hex()}-{n:08x}-{offset:02x}" for n in names for offset in range(WIDTH))',
         "(do let l ← self? Control.label; pure (keyIds l names))", "m"),
        ("type(batch.identifiers) is tuple", "true", "p"), ("type(batch.keys) is tuple", "true", "p"),
        ("all(type(i) is str for i in batch.identifiers)", "true", "p"),
        ("all(type(k) is bytes and len(k) == KEY_BYTES for k in batch.keys)",
         "batch.keys.all fun k => decide (k.length = 32)", "p"),
        ("batch.identifiers", "batch.identifiers", "p"), ("batch.keys", "batch.keys", "p")],
    "Controller.agree": [
        ("_x.identifiers", "{x}.identifiers", "p"), ("_x.keys", "{x}.keys", "p"),
        ("all(len(k) == KEY_BYTES for k in fetched.keys)",
         "fetched.keys.all fun k => decide (k.length = 32)", "p"),
        ('b"".join(_x)', "{x}.flatten", "p"),
        ("fetched.identifiers == issued.identifiers",
         "decide (fetched.identifiers = issued.identifiers)", "p")],
    "Controller.release": [
        ("self._select(names)", "let names ← Controller.select names", "s"),
        ("_s.issue_local(_n)", "Core.issueLocal {s} {n}", "m"),
        ("_s.fetch_local(issued.request)", "Core.fetchLocal {s} issued", "m"),
        ("self._matches(issued, names)", "Controller.matches (some issued) names", "m"),
        ("self._matches(fetched, names)", "Controller.matches fetched names", "m"),
        ("not self._agree(issued, fetched)",
         "(do let f ← need fetched; let k ← Controller.agree issued f; pure (decide (k = 0)))", "m")],
})
LOCAL["Controller.select"].append(("names != eligible", "decide (names ≠ eligible)", "p"))

K = "Controller"
G = ("@_guard",)
REQ = "(req : Loose Request)"
CT = "control pure store calls"
FUNCTIONS += [
    fn(SITE, None, "witness", "witness",
       "path, pair, epoch, serial, marks, *, publish=False, revoke=False, owner=None, claim=False, "
       "expected=(), successor=None, names=(), label=None",
       "(pair epoch serial : Nat) (marks : Nat × Nat) (publish revoke : Bool) (owner : Nat) "
       "(claim : Bool) (expected : List Nat) (successor : Nat) (names : List Nat) (label : Option Nat)",
       "(Option Nat)", "pure"),
    fn(CTL, None, "_identities", "identities", "a, b, label, depth",
       "(a b : Ref) (label depth : Nat)", "(Nat × Nat)", "pure store"),
    fn(CTL, None, "_marks", "marksOf", "a, b", "(a b : Ref)", "(Nat × Nat)", "pure store"),
    fn(CTL, K, "close", "Controller.close", "self", "", "Unit", CT),
    fn(CTL, K, "_floor", "Controller.floor", "self", "", "(Nat × Nat)", CT),
    fn(CTL, K, "_history", "Controller.history", "self", "", "(List Nat)", CT),
    fn(CTL, K, "_stage", "Controller.stage", "self", "", "Nat", CT),
    fn(CTL, K, "_commit", "Controller.commit", "self, epoch, serial, marks, pending, names=()",
       "(epoch serial : Nat) (marks : Nat × Nat) (pending : Nat) (names : List Nat)", "Unit", CT),
    fn(CTL, K, "_publish", "Controller.publish", "self, serial, names=()",
       "(serial : Nat) (names : List Nat)", "Unit", CT),
    fn(CTL, K, "revoke", "Controller.revoke", "self", "", "Unit", CT),
    fn(CTL, K, "_fail", "Controller.fail", "self, reason", "{α : Type}", "α", CT),
    fn(CTL, K, "_authorize", "Controller.authorize", "self, req", REQ, "Unit", CT),
    fn(CTL, K, "start", "Controller.start", "self, req", "(C : Crypto) " + REQ, "(List Bytes)", CT,
       decorators=G),
    fn(CTL, K, "receive", "Controller.receive", "self, req, frames",
       "(C : Crypto) " + REQ + " (frames : Loose (List (Loose Bytes)))", "(Option Bytes)",
       CT + " words", decorators=G),
    fn(CTL, K, "finish", "Controller.finish", "self, req, ack", REQ + " (ack : Loose Bytes)", "Bool",
       CT, decorators=G),
    fn(CTL, K, "settle", "Controller.settle", "self, req, position, *, retire_pair=False",
       REQ + " (position : Loose Position) (retire_pair : Loose Bool)", "Bool", CT),
    fn(CTL, K, "recover_prefix", "Controller.recoverPrefix", "self, req", REQ, "Recovered", CT,
       options=("row", "frames"), decorators=G),
    fn(CTL, K, "_select", "Controller.select", "self, names", "(names : Loose (List (Loose Int)))",
       "(List Nat)", CT + " words"),
    fn(CTL, K, "_matches", "Controller.matches", "self, batch, names",
       "(batch : Option Batch) (names : List Nat)", "Bool", CT),
    fn(CTL, K, "_agree", "Controller.agree", "issued, fetched", "(issued fetched : Batch)", "Nat",
       "pure", decorators=("@staticmethod",)),
    fn(CTL, K, "release", "Controller.release", "self, req, names",
       REQ + " (names : Loose (List (Loose Int)))", "Batch", CT),
]

LOCAL.update(host_lifecycle.LOCAL)
FUNCTIONS += host_lifecycle.functions(fn, OEM, CORE, CTL, SITE)
AFTER = host_lifecycle.AFTER
