"""Leaves and interfaces for provisioning, opening and rotation. See host_table.py."""

E, C, K = "Endpoint", "Core", "Controller"
REF, REQ, PLACE = "(self : Ref)", "(req : Loose Request)", "(new_store : Ref)"
CT = "control pure store calls"
G = ("@_guard",)
S = "site_ledger.witness(self._registry, "
DROP_INTENT = ('self.db.execute("DELETE FROM intent")', "Sql.setIntent self none", "m")

AFTER = {"Controller.publish": """/-- controller._guard. Its Python text is compared literally by the build. -/
def Controller.guard {α : Type} (req : Loose Request) (operation : M α) : M α := do
  let result ← operation
  Controller.publish (serialOf req) []
  pure result"""}

ANSWER = [('_r["state"]', "{r}.state", "p"), ('_r["document"]', "{r}.document", "p")]


def leave(wrap):
    """Shared leaves of the two sides of a handoff."""
    return [
        ("self._same_place(record, new_store, new_anchor)", "Endpoint.samePlace record new_store", "m"),
        ("self._finish(_r)", "Endpoint.finish self {r}", "m"),
        ("self._result(_r, _s)", "Answer.mk {s} {r}.document", "p"),
        ("new_store, new_anchor = self._paths(new_store, new_anchor)",
         "let new_store ← Endpoint.paths self new_store", "s"),
        ("self._successor(_i)", "Endpoint.successor self", "m"),
        ("self._whole()", "Sql.ask self Sql.whole", "m"),
        ("self.closed", "setAttr self fun h => {{h with closed := {v}}}", "a"),
        ("with self._step():\n    record = self._record()\n"
         "return self._result(record, self._finish(record))",
         "let record ← Endpoint.step self (Sql.ask self Device.record)\nlet record ← need record\n"
         "let state ← Endpoint.finish self record\npure " + wrap, "s"),
        DROP_INTENT]


LOCAL = {
    "Endpoint.sweep": [
        ('if "intent" not in self._tables(): return', "", "s"),
        ('row = self.db.execute("SELECT new_store, new_anchor FROM intent WHERE id=1").fetchone()',
         "let row ← Sql.intent self", "s"),
        ("committed = self._record() is not None",
         "let record ← Sql.ask self Device.record\nlet committed := record.isSome", "s"),
        ("for path in row:\n    if path is not None and staged(path).exists():\n"
         "        staged(path).unlink()", "dropStaged row", "s"), DROP_INTENT],
    "Endpoint.sessionLimits": [
        ('self.db.execute("SELECT max_checks, max_answers FROM limits WHERE id=1").fetchone()',
         "Sql.ask self fun d => (d.checkCap,d.answerCap)", "m")],
    "Endpoint.open": [
        ('self.db = sqlite3.connect(Path(path).resolve().as_uri() + "?mode=rw", uri=True, '
         "isolation_level=None)", "mayRefuse", "s"),
        ("self.pending = {}", "setAttr self fun h => {{h with pending := []}}", "s"),
        ("self.anchor = None if anchor is None else Path(anchor)\nself.mark = None", "", "s"),
        ('self.db.execute("PRAGMA synchronous=FULL")\nself.db.execute("PRAGMA secure_delete=ON")',
         "mayRefuse", "s"),
        ('row = self.db.execute("SELECT profile, role, generation, round_key, data_key, direction, '
         'session FROM config WHERE id=1").fetchone()\n'
         "profile = None if row is None else PROFILES.get(row[0])", "let row ← Sql.row self", "s"),
        ('if (profile is None or row[1] not in ("alice", "bob") '
         "or len(row[3]) != profile.round_key or len(row[4]) != profile.data_key "
         'or row[5] not in ("parity", "alice-to-bob")): raise ValueError(_m)', "", "c"),
        ("self.profile = profile\nself.role = row[1]\nself.generation = row[2] + 1\n"
         "if profile.toeplitz:\n"
         "    self.round_hash = ToeplitzHash(row[3], profile.raw, profile.tag)\n"
         "    self.data_hash = ToeplitzHash(row[4], profile.block, profile.tag)\n"
         "else:\n"
         "    self.round_hash = MatrixHash(row[3], profile.raw)\n"
         "    self.data_hash = MatrixHash(row[4], profile.block)\n"
         "self.direction = row[5]\nself.session = row[6]",
         "setAttr self fun h => {{h with role := row.role, generation := row.generation + 1, "
         "roundKey := row.dev.roundKey, dataKey := row.dev.dataKey, label := row.dev.label}}", "s"),
        ("tables = {name for name, in self.db.execute("
         "\"SELECT name FROM sqlite_master WHERE type='table'\")}\n"
         'self.limited = "limits" in tables\n'
         'options = (dict(self.db.execute("SELECT name, value FROM options")) '
         'if "options" in tables else {})\n'
         'mode = options.get("whole_batches", 0)\n'
         'self.rotation_starts = options.get("max_starts")\n'
         'self.session_cap = options.get("session_cap")\n'
         "self.stream = mode == 4\n"
         'self.managed = self.stream and "recovery" in tables\n'
         "self.anchor_id = (_anchor_id(self.db) if self.stream and "
         '"stream_identity" in tables else None)',
         "let options ← Sql.row self\n"
         "setAttr self fun h => {{h with startCap := options.dev.startCap, "
         "sessionCap := options.dev.sessionCap, identity := options.identity}}", "s"),
        ("mode in (3, 4)", "true", "p"), ("mode in (2, 3, 4)", "true", "p"),
        ('if (type(self.session_cap) is not int or type(options.get("depth")) is not int '
         'or not 0 <= options["depth"] < self.session_cap < 2**63 '
         'or type(options.get("last_accepted")) is not int '
         'or not 0 <= options["last_accepted"] < PARENT_LIMIT): raise ValueError(_m)', "", "c"),
        ('phase, pending = options.get("stream_phase"), options.get("outstanding")\n'
         'label = int.from_bytes(self.session, "big")',
         "let pending := options.dev.outstanding", "s"),
        ("if (type(phase) is not int or phase not in (0, 1, 2) "
         'or (self.role == "alice" and phase != 0) or (phase == 2 and not options["depth"]) '
         "or type(pending) is not int or not (pending == 0 or "
         '(self.role == "alice" and FIRST_ROOT <= pending < PARENT_LIMIT)) '
         'or not options["depth"] < label '
         'or label + self.session_cap - options["depth"] > 2**64): raise ValueError(_m)', "", "c"),
        ("if (type(self.rotation_starts) is not int or not 4 <= self.rotation_starts < 2**63 "
         'or type(options.get("starts")) is not int '
         'or not 0 <= options["starts"] <= self.rotation_starts): raise ValueError(_m)', "", "c"),
        ("if mode not in ((1, 2, 3, 4) if self._batch_only else (0,)): raise ValueError(_m)", "", "c"),
        ('self.strict = bool(options.get("strict", 0))\n'
         'self.status = bool(options.get("status", 1))\n'
         'self.closed = bool(options.get("closed", 0))\n'
         'self.locked = bool(options.get("locked", 0))\n'
         'self.abandoned = bool(options.get("abandoned", 0))\n'
         'self.control = options.get("control", 0)\n'
         'self.depth = options.get("depth", 0)\n'
         'self.loaded, = self.db.execute("SELECT count(*) FROM chunks WHERE name >= ?", '
         "(PARENT_LIMIT,)).fetchone()",
         "setAttr self fun h => {{h with closed := options.dev.closed, locked := options.dev.locked, "
         "abandoned := options.dev.abandoned, depth := options.dev.depth}}", "s"),
        ('if options.get("anchor", 0) and self.anchor is None: raise RuntimeError(_m)', "", "c"),
        ('if self.anchor is not None and not options.get("anchor", 0): raise RuntimeError(_m)',
         "", "c"),
        ('self.db.execute("SELECT * FROM recovery")', "Sql.ask self Device.recovery", "m"),
        ("for i, first, second in _q:\n"
         "    if (i != pending or not 8 <= i <= 11 or self.pending "
         "or len(first) != 4 + profile.share or len(second) != len(first) "
         "or first[:4] != wire_id(i) or second[:4] != wire_id(i)): raise RuntimeError(_m)\n"
         "    raw = xor_bytes(first[4:4+profile.raw], second[4:4+profile.raw])\n"
         "    self.pending[i] = Material.from_raw(raw, profile.block, profile.tag)",
         "let () ← each (fun (_ : Unit) row => Endpoint.reload self pending row) () {q}", "s"),
        ('if (type(minimum) is not int or minimum < 0 or type(options["mark"]) is not int '
         'or not at_least(options["mark"], minimum)): raise PermissionError(_m)',
         "if rule Dispatch.progressDecisionTree options.mark minimum 0 0 0 = 0 then raise", "s"),
        ('options["mark"]', "options.mark", "p"),
        ("self.mark", "setAttr self fun h => {{h with mark := {v}}}", "a"),
        ('self.db.execute("UPDATE config SET generation=? WHERE id=1", (_g,))',
         "Sql.setGeneration self {g}", "m"),
        ("self.db.close()", "closeHandle self", "m")],
    "Core.open": [
        ("self._ep = ep = _Store(Path(store), Path(anchor), minimum=minimum)",
         "let ep := self\nEndpoint.open self minimum", "s"),
        ("if (ep.profile != PILOT_6 or not ep.strict or ep.status or ep.loaded "
         'or ep.direction != "alice-to-bob" or ep.control != CONTROL_VERSION '
         "or len(ep.session) != 8 or ep.session == bytes(8) or not ep.limited): raise ValueError(_m)",
         "", "c"),
        ("limits = ep.session_limits()", "let _ ← Endpoint.sessionLimits ep", "s"),
        ("if any(type(x) is not int or not 1 <= x <= MAX_COUNT for x in limits): "
         "raise ValueError(_m)", "", "c"),
        ("ep.close()", "closeHandle ep", "m")],
    "Controller.open": [
        ("self._root = Path(root).resolve()\n"
         'self._policy = sqlite3.connect((self._root / "policy.sqlite").as_uri() + "?mode=rw", '
         "uri=True, isolation_level=None)\nself._a = self._b = None", "mayRefuse", "s"),
        ('self._policy.execute("PRAGMA synchronous=FULL")\n'
         'self._policy.execute("PRAGMA secure_delete=ON")', "mayRefuse", "s"),
        ("saved, _, _, depth, serial, revoked, label, left, right = self._row()",
         "let p ← Policy.read\nlet saved := p.pair\nlet depth := p.epoch\nlet serial := p.serial\n"
         "let revoked := p.revoked\nlet label := p.label\nlet left := p.left\nlet right := p.right", "s"),
        ("if type(pair) is not str or pair != saved: raise PermissionError(_m)",
         "let pair ← pair.need\nif pair ≠ saved then raise", "s"),
        ('if pair.startswith("site-") != (registry is not None): raise PermissionError(_m)', "", "c"),
        ("self._registry = None if registry is None else site_ledger.location(self._root, registry)",
         "mayRefuse", "s"),
        (S + "pair, depth, serial, marks, revoke=True)",
         "witness pair depth serial marks false true 0 false [] 0 [] none", "m"),
        ("self._label", "setSelf fun c => {{c with label := {v}}}", "a"),
        ("self._owner", "setSelf fun c => {{c with owner := {v}}}", "a"),
        ("self._disabled", "setSelf fun c => {{c with disabled := {v}}}", "a"),
        ("self._stamp", "setSelf fun c => {{c with stamp := {v}}}", "a"),
        ("self._a", "setSelf fun c => {{c with a := {v}}}", "a"),
        ("self._b", "setSelf fun c => {{c with b := {v}}}", "a"),
        ("self._pair, self._depth = pair, depth",
         "setSelf fun c => {{c with pair := pair, depth := depth}}", "s"),
        ("secrets.token_hex(32)", "token", "m"),
        (S + "pair, depth, serial, marks, owner=self._owner, claim=True, expected=self._history())",
         "(do let o ← self? Control.owner; let h ← Controller.history; "
         "let s ← witness pair depth serial marks false false o true h 0 [] none; need s)", "m"),
        ('Core(*_files(self._root, depth, "alice"), minimum=marks[0])',
         "(do Core.open ⟨.alice,depth⟩ marks.1; pure (Ref.mk .alice depth))", "m"),
        ('Core(*_files(self._root, depth, "bob"), minimum=marks[1])',
         "(do Core.open ⟨.bob,depth⟩ marks.2; pure (Ref.mk .bob depth))", "m"),
        ("self.close()", "Controller.close", "m")],
    "provisionPair": [
        ("if any(type(s) is not str or not s.strip() for s in (client, purpose)): raise ValueError(_m)",
         "", "c"),
        ("root = Path(root).resolve()\nroot.mkdir(mode=0o700)", "mayRefuse", "s"),
        ("secrets.token_hex(16)", "token", "m"),
        ('pair = "site-" + pair\nregistry = site_ledger.location(root, registry)', "mayRefuse", "s"),
        ("site_ledger.reserve(registry, pair, label, sessions)", "reserve pair label sessions", "m"),
        ("secrets.token_bytes(PILOT_6.seed)", "coin", "m"),
        ("create(*_files(root, 0, role), role, secret, label, limit=limit, rotation_starts=starts, "
         "session_cap=sessions, stream=True, managed=True)",
         "create (Ref.mk role 0) role secret label limit starts sessions", "m"),
        ('("alice", "bob")', "[Role.alice,Role.bob]", "p"),
        ('Core(*_files(root, 0, "alice"))', "withCore ⟨.alice,0⟩ fun a =>", "w"),
        ('Core(*_files(root, 0, "bob"))', "withCore ⟨.bob,0⟩ fun b =>", "w"),
        ('db = sqlite3.connect(root / "policy.sqlite", isolation_level=None)', "mayRefuse", "s"),
        ('db.execute("PRAGMA synchronous=FULL")\ndb.execute("PRAGMA secure_delete=ON")', "mayRefuse",
         "s"),
        ('''
with transaction(db):
    db.execute("CREATE TABLE binding (id INTEGER PRIMARY KEY CHECK(id=1),"
               " pair TEXT, client TEXT, purpose TEXT, epoch INTEGER, serial INTEGER,"
               " revoked INTEGER, label BLOB, sender TEXT, receiver TEXT)")
    db.execute("INSERT INTO binding VALUES (1,?,?,?,0,0,0,?,?,?)",
               (pair, client, purpose, label, *pins))
    db.execute("CREATE TABLE checkpoint (id INTEGER PRIMARY KEY CHECK(id=1),"
               " sender INTEGER NOT NULL, receiver INTEGER NOT NULL)")
    db.execute("INSERT INTO checkpoint VALUES (1,?,?)", marks)
    db.execute("CREATE TABLE history (id INTEGER PRIMARY KEY CHECK(id=1),"
               " prior TEXT NOT NULL, pending TEXT NOT NULL)")
    initial = secrets.token_hex(32)
    db.execute("INSERT INTO history VALUES (1,?,?)", (pair, initial))
''', "let initial ← Policy.create pair client purpose label pins marks", "s"),
        ("site_ledger.witness(registry, pair, 0, 0, marks, publish=True, expected=(pair,), "
         "successor=initial)", "witness pair 0 0 marks true false 0 false [pair] initial [] none", "m"),
        ("db.close()", "", "f")],
    "reserve": [
        ("if (type(label) is not bytes or len(label) != 8 or label == bytes(8) "
         "or type(count) is not int or not 0 < count < 2**63): raise ValueError(_m)", "", "c"),
        ('int.from_bytes(label, "big")', "label", "p"), ("2**64", "18446744073709551616", "p"),
        ('high = last.to_bytes(8, "big")', "let high := last", "s"),
        ("closing(_open(path))", "connection", "w"), ("transaction(db)", "transaction .site", "w"),
        ('if db.execute("SELECT 1 FROM ranges WHERE low<=? AND high>=?", (high, label)).fetchone(): '
         "raise PermissionError(_m)", "", "c"),
        ('db.execute("INSERT INTO ranges VALUES (?,?,?,0,0,0,0,0,NULL,?)", (pair, label, high, pair))',
         "Site.addRange ⟨pair,label,high,0,0,0,0,false,0,pair,[]⟩", "m")],
    "Endpoint.remember": [
        ('self.db.execute("CREATE TABLE IF NOT EXISTS transition (id INTEGER PRIMARY KEY"\n'
         '                " CHECK(id=1), role TEXT NOT NULL, new_session BLOB NOT NULL,"\n'
         '                " identifiers TEXT NOT NULL, document BLOB NOT NULL,"\n'
         '                " digest BLOB NOT NULL, new_store TEXT NOT NULL, new_anchor TEXT)")',
         "", "s"),
        ('self.db.execute("DELETE FROM recovery")', "Sql.setDev self fun d => {{d with recovery := []}}",
         "m"),
        ('self.db.execute("INSERT INTO transition VALUES (1, ?, ?, ?, ?, ?, ?, ?)", '
         '(role, label, " ".join(identifiers), document, digest, str(new_store), '
         "None if new_anchor is None else str(new_anchor)))",
         "Sql.addRecord self ⟨role,label,document,new_store⟩", "m"),
        DROP_INTENT,
        ("self.db.execute(\"INSERT OR REPLACE INTO options VALUES ('closed', 1)\")",
         "Sql.setDev self fun d => {{d with closed := true}}", "m")],
    "create": [
        ("if type(limit) is not int or not 1 <= limit <= MAX_COUNT: raise ValueError(_m)", "", "c"),
        ("if type(session_cap) is int and session_cap > 1 and limit < 4: raise ValueError(_m)", "", "c"),
        ("if not isinstance(seed, bytes) or not isinstance(session, bytes): raise TypeError(_m)", "", "c"),
        ("if stream and (limit < 5 or (type(rotation_starts) is int and rotation_starts < 5)): "
         "raise ValueError(_m)", "", "c"),
        ('provision(store, role, seed, "alice-to-bob", PILOT_6, session, limit, limit, anchor, True, '
         "False, whole_batches=True, rotation_starts=rotation_starts, session_cap=session_cap, "
         "stream=stream, managed=managed)",
         "provision (.final store) role seed session limit limit none 0 rotation_starts session_cap",
         "m")],
    "provision": [
        # Every caller in this profile passes these values. See create and _new_store.
        ("stream", "true", "p"), ("managed", "true", "p"), ("whole_batches", "true", "p"),
        ("session_cap is not None", "true", "p"), ("rotation_starts is not None", "true", "p"),
        ("anchor is not None", "true", "p"), ("opening is not None", "opening.isSome", "p"),
        ('if (role not in ("alice", "bob") or len(seed) != profile.seed or len(session) != 8 '
         'or direction not in ("parity", "alice-to-bob") '
         "or any(limit is not None and (not isinstance(limit, int) or limit < 0) "
         "for limit in (max_checks, max_answers))): raise ValueError(_m)",
         "mayRefuse\nif seed.length ≠ 2272 then raise", "s"),
        ("if type(managed) is not bool or (managed and not stream): raise ValueError(_m)", "", "c"),
        ("if type(stream) is not bool or (stream and session_cap is None): raise ValueError(_m)", "", "c"),
        ("if session_cap is not None and (type(session_cap) is not int or rotation_starts is None "
         "or not 0 <= depth < session_cap < 2**63): raise ValueError(_m)", "", "c"),
        ("if rotation_starts is not None and (not whole_batches or type(rotation_starts) is not int "
         "or not 4 <= rotation_starts < 2**63): raise ValueError(_m)", "", "c"),
        ('if whole_batches and (profile != PILOT_6 or direction != "alice-to-bob" or not strict '
         "or status or anchor is None or max_checks is None or max_answers is None "
         "or len(session) != 8 or session == bytes(8)): raise ValueError(_m)", "", "c"),
        ('if stream and (int.from_bytes(session, "big") + session_cap - depth > 2**64 '
         'or int.from_bytes(session, "big") <= depth): raise ValueError(_m)', "", "c"),
        ('path = Path(path)\nwith path.open("xb"):\n    pass\ndb = None', "New.create path", "s"),
        ("db = sqlite3.connect(str(path), isolation_level=None)\n"
         'db.execute("PRAGMA synchronous=FULL")\ndb.execute("PRAGMA secure_delete=ON")', "mayRefuse", "s"),
        ("transaction(db)", "transaction (New.part path)", "w"),
        ('db.execute("CREATE TABLE config (id INTEGER PRIMARY KEY CHECK(id=1), profile TEXT,"\n'
         '           " role TEXT, direction TEXT, generation INTEGER,"\n'
         '           " round_key BLOB, data_key BLOB, session BLOB,"\n'
         '           " consumed INTEGER, published INTEGER, digest BLOB)")\n'
         'db.execute("CREATE TABLE masks (name INTEGER PRIMARY KEY, value BLOB NOT NULL)")\n'
         'db.execute("CREATE TABLE chunks (name INTEGER PRIMARY KEY, value BLOB NOT NULL)")\n'
         'db.execute("CREATE TABLE outbox (seq INTEGER PRIMARY KEY, last INTEGER NOT NULL,"\n'
         '           " frame BLOB NOT NULL)")\n'
         'db.execute("CREATE TABLE inbox (seq INTEGER PRIMARY KEY, last INTEGER NOT NULL,"\n'
         '           " body BLOB NOT NULL)")', "New.tables path", "s"),
        ("profile.data_key", "1040", "p"), ("profile.round_key", "1104", "p"),
        ('db.execute("INSERT INTO config VALUES (1, ?, ?, ?, 0, ?, ?, ?, 0, 0, NULL)", '
         "(profile.name, role, direction, seed[profile.data_key:masks], seed[:profile.data_key], session))",
         "New.insert path fun s => {{s with role := role, generation := 0, dev := {{s.dev with "
         "roundKey := slice seed 1040 masks, dataKey := slice seed 0 1040, label := session}}}}", "m"),
        ('db.execute("INSERT INTO masks VALUES (?, ?)", (8 + i, seed[offset:offset + profile.tag]))',
         "New.insert path fun s => {{s with dev := {{s.dev with "
         "masks := (8+i,slice seed offset (offset+16)) :: s.dev.masks}}}}", "m"),
        ('db.execute("CREATE TABLE limits (id INTEGER PRIMARY KEY CHECK(id=1),"\n'
         '           " max_checks INTEGER, max_answers INTEGER,"\n'
         '           " checks INTEGER NOT NULL, answers INTEGER NOT NULL)")', "", "s"),
        ('db.execute("INSERT INTO limits VALUES (1, ?, ?, 0, 0)", (max_checks, max_answers))',
         "New.insert path fun s => {{s with dev := {{s.dev with checkCap := max_checks, "
         "answerCap := max_answers, checks := 0, answers := 0}}}}", "m"),
        ('db.execute("CREATE TABLE options (name TEXT PRIMARY KEY, value INTEGER NOT NULL)")', "", "s"),
        ('db.executemany("INSERT INTO options VALUES (?, ?)", '
         '[("anchor", int(anchor is not None)), ("mark", 0), ("strict", int(bool(strict))), '
         '("status", int(bool(status))), ("closed", 0), ("locked", int(opening is not None)), '
         '("abandoned", 0), ("control", CONTROL_VERSION), ("depth", depth), ("released", 0)])',
         "New.insert path fun s => {{s with mark := 0, dev := {{s.dev with closed := false, "
         "locked := opening.isSome, abandoned := false, depth := depth, released := 0}}}}", "m"),
        ("db.execute(\"INSERT INTO options VALUES ('whole_batches', ?)\", (4 if stream else 3 "
         "if session_cap is not None else 1 if rotation_starts is None else 2,))", "", "s"),
        ('db.execute("CREATE TABLE recovery (name INTEGER PRIMARY KEY,"\n'
         '           " first BLOB NOT NULL, second BLOB NOT NULL)")', "", "s"),
        ("secrets.token_hex(16)", "token", "m"),
        ('db.execute("CREATE TABLE stream_identity (id INTEGER PRIMARY KEY CHECK(id=1),"\n'
         '           " identity TEXT NOT NULL)")', "", "s"),
        ('db.execute("INSERT INTO stream_identity VALUES (1, ?)", (identity,))',
         "New.insert path fun s => {{s with identity := identity}}", "m"),
        ('db.execute("CREATE TABLE stream_repairs (seq INTEGER PRIMARY KEY,"\n'
         '           " target INTEGER NOT NULL)")', "", "s"),
        ('phase = 2 if depth and role == "bob" else 0',
         "let phase := if depth ≠ 0 ∧ role = .bob then 2 else 0", "s"),
        ('db.executemany("INSERT INTO options VALUES (?, ?)", [("stream_phase", phase), ("outstanding", 0)])',
         "New.insert path fun s => {{s with dev := {{s.dev with phase := phase, outstanding := 0}}}}", "m"),
        ('db.executemany("INSERT INTO options VALUES (?, ?)", '
         '[("session_cap", session_cap), ("last_accepted", 0)])',
         "New.insert path fun s => {{s with dev := {{s.dev with sessionCap := session_cap, floor := 0}}}}",
         "m"),
        ('db.executemany("INSERT INTO options VALUES (?, ?)", '
         '[("max_starts", rotation_starts), ("starts", 0)])',
         "New.insert path fun s => {{s with dev := {{s.dev with startCap := rotation_starts, starts := 0}}}}",
         "m"),
        ('db.execute("CREATE TABLE opening (id INTEGER PRIMARY KEY CHECK(id=1),"\n'
         '           " key BLOB NOT NULL, masks BLOB NOT NULL,"\n'
         '           " old_session BLOB NOT NULL, attempts_left INTEGER NOT NULL)")', "", "s"),
        # The argument already carries RECEIPT_ATTEMPTS as its last field.
        ('db.execute("INSERT INTO opening VALUES (1, ?, ?, ?, ?)", tuple(opening) + (RECEIPT_ATTEMPTS,))',
         "New.insert path fun s => {{s with dev := {{s.dev with opening := opening}}}}", "m"),
        ('db.execute("CREATE TABLE supplied (name INTEGER NOT NULL, part INTEGER NOT NULL,"\n'
         '           " value BLOB NOT NULL, PRIMARY KEY (name, part))")\n'
         'db.execute("CREATE TABLE grants (name INTEGER PRIMARY KEY, frame BLOB NOT NULL)")', "", "s"),
        ("write_durably(anchor, _anchor_text(identity if stream else None, 0))",
         "New.anchor path identity", "m"),
        ("if db is not None: db.close()", "", "s"), ("path.unlink()", "New.remove path", "m"),
        ("db.close()", "", "f")],
    "Endpoint.paths": [
        ("if self.anchor is not None and new_anchor is None: raise ValueError(_m)", "", "c"),
        ("new_store = Path(os.path.abspath(str(new_store)))\n"
         "new_anchor = None if new_anchor is None else Path(os.path.abspath(str(new_anchor)))", "", "s"),
        ("if self.anchor is not None and new_anchor == Path(os.path.abspath(str(self.anchor))): "
         "raise ValueError(_m)", "", "c"),
        ("if new_anchor is not None and len({new_store, new_anchor, staged(new_store), "
         "staged(new_anchor)}) != 4: raise ValueError(_m)", "", "c"),
        ("for path in (new_store, new_anchor):\n"
         "    if path is not None and (path.exists() or staged(path).exists()):\n"
         "        raise FileExistsError(_m)", "mayRefuse", "s"),
        ('self.db.execute("CREATE TABLE IF NOT EXISTS intent (id INTEGER PRIMARY KEY'
         ' CHECK(id=1), new_store TEXT NOT NULL, new_anchor TEXT)")\n'
         'self.db.execute("INSERT OR REPLACE INTO intent VALUES (1, ?, ?)", '
         "(str(new_store), None if new_anchor is None else str(new_anchor)))",
         "Sql.setIntent self (some new_store)", "s"),
        ("new_store, new_anchor", "new_store", "p")],
    "Endpoint.newStore": [
        ('limits = self.db.execute("SELECT max_checks, max_answers FROM limits WHERE id=1").fetchone()',
         "let limits ← Sql.ask self fun d => (d.checkCap,d.answerCap)", "s"),
        ("provision(staged(new_store), self.role, seed, self.direction, self.profile, label, "
         "limits[0], limits[1], None if new_anchor is None else staged(new_anchor), "
         "self.strict, self.status, opening=opening, depth=self.depth + 1, "
         "whole_batches=self._batch_only, rotation_starts=self.rotation_starts, "
         "session_cap=self.session_cap, stream=self.stream, managed=self.managed)",
         "(do let role ← attr self Handle.role; let depth ← attr self Handle.depth; "
         "let starts ← attr self Handle.startCap; let cap ← attr self Handle.sessionCap; "
         "provision (.staged new_store) role seed label limits.1 limits.2 opening (depth+1) starts cap)",
         "m")],
    "Endpoint.finish": [
        ('store = Path(record["new_store"])\n'
         'anchor = None if record["new_anchor"] is None else Path(record["new_anchor"])\n'
         "for path in (anchor, store):\n"
         "    if path is not None and staged(path).exists():\n"
         "        if path.exists():\n"
         "            if not staged(path).samefile(path):\n"
         "                raise FileExistsError(_m)\n"
         "            staged(path).unlink()\n"
         "        else:\n"
         "            move_once(staged(path), path)",
         "let store := record.place\nmoveStaged store", "s"),
        ("not store.exists() or (anchor is not None and not anchor.exists())",
         "look fun w => (w.store store).isNone || (w.anchor store).isNone", "m"),
        ("peek(store)", "peek store", "m"),
        ('if (seen["session"] != record["new_session"].hex() or seen["role"] != self.role '
         'or seen["profile"] != self.profile.name): raise RuntimeError(_m)',
         "let role ← attr self Handle.role\n"
         "if seen.dev.label ≠ record.next ∨ seen.role ≠ role then raise", "s"),
        ('seen["session_state"] == "abandoned"', "seen.dev.abandoned", "p"),
        ('record["role"] == "issuer"', "record.issuer", "p")],
    "Endpoint.successor": [
        ('(int.from_bytes(self.session, "big") + 1).to_bytes(8, "big")', "nextLabel self", "m")],
    "Endpoint.samePlace": [
        ('for given, kept in ((new_store, record["new_store"]), (new_anchor, record["new_anchor"])):\n'
         "    if given is not None and os.path.abspath(str(given)) != kept:\n"
         "        raise ValueError(_m)", "if new_store ≠ record.place then raise", "s")],
    "Endpoint.handOver": [
        # The only call sites, Core.offer_rotation and the controller, keep the default.
        ("again", "false", "p"),
        ("self.db.execute(\"SELECT value FROM options WHERE name='outstanding'\").fetchone()[0]",
         "Sql.ask self fun d => decide (d.outstanding ≠ 0)", "m"),
        ('if record["role"] != "issuer": raise SessionClosed(_m)',
         "if record.issuer = false then raise", "s"),
        ("if new_store is None: raise ValueError(_m)", "", "c"),
        ("self._seed_keys(issuer=True)",
         "(do let r ← attr self Handle.role; if r = .alice then pure 3 else raise)", "m"),
        ("[name for name, _ in rows[:count]]", "(rows.take count).map (·.1)", "p"),
        ('seed, key, masks = receipt_cut(self.profile, b"".join('
         "value[:self.profile.block] for _, value in rows[:count]))",
         "let pads := ((rows.take count).map fun x => x.2.take 1024).flatten\n"
         "let seed := C.secret pads\nlet key := C.receiptKey pads\nlet masks := C.receiptMasks pads",
         "s"),
        ("carrier, carrier_key = rows[count]", "let (carrier,carrier_key) ← need rows[count]?", "s"),
        ('identifiers = ["%s-%08x" % (self.session.hex(), name) for name in names]', "", "s"),
        ("self._ticket(label, names, carrier, carrier_key)",
         "(do let r ← attr self Handle.role; let k ← attr self Handle.dataKey; "
         "let old ← attr self Handle.label; pure (C.ticket r k old label names carrier carrier_key))",
         "m"),
        ("self._new_store(new_store, new_anchor, seed, label, opening=(key, masks, self.session))",
         "(do let old ← attr self Handle.label; "
         "Endpoint.newStore self new_store seed label (some ⟨key,masks,old,8⟩))", "m"),
        ('for name, _ in rows[:count + 1]: self._take_chunk(name, purpose="ticket")',
         "let () ← each (fun (_ : Unit) name => do let _ ← Endpoint.takeChunk self name .ticket; pure ())"
         " () ((rows.take (count+1)).map (·.1))", "s"),
        ('self._remember("issuer", label, identifiers, ticket, hashlib.sha256(ticket).digest(), '
         "new_store, new_anchor)", "Endpoint.remember self true label ticket new_store", "m")] + leave(
             "(some (Answer.mk state record.document))"),
    "Endpoint.takeOver": [
        ("ticket = bytes(ticket)", "", "s"),
        ('if record["role"] != "taker": raise SessionClosed(_m)',
         "if record.issuer = true then raise", "s"),
        ("self.db.execute(\"SELECT value FROM options WHERE name='stream_phase'\").fetchone()[0] != 1",
         "Sql.ask self fun d => decide (d.phase ≠ 1)", "m"),
        ("self._seed_keys(issuer=False)",
         "(do let r ← attr self Handle.role; if r = .bob then pure 3 else raise)", "m"),
        ("if self._sends(carrier): raise ValueError(_m)", "", "c"),
        ('other = "bob" if self.role == "alice" else "alice"',
         "let other ← (do let r ← attr self Handle.role; pure r.other)", "s"),
        ('''
def refused(reason, final=False):
    self.db.execute("DELETE FROM intent")
    return {"state": "ticket_refused", "role": "taker", "reason": reason,
            "final": final}
''', "", "s"),
        ("refused(_r)", "(do Sql.setIntent self none; pure (Answer.mk .refused []))", "m"),
        ("refused(_r, True)", "(do Sql.setIntent self none; pure (Answer.mk .refused []))", "m"),
        ("refused(_r, final=True)", "(do Sql.setIntent self none; pure (Answer.mk .refused []))", "m"),
        ('expected = self._ticket(self._successor([]), [8, 9, 10], 11, chunk, issuer="alice")',
         "let after ← Endpoint.successor self\nlet k ← attr self Handle.dataKey\n"
         "let old ← attr self Handle.label\n"
         "let expected := C.ticket .alice k old after [8,9,10] 11 chunk", "s"),
        ("cipher, claimed = payload[:block], payload[block:]", "", "s"),
        ("text = xor_bytes(cipher, chunk[:block])\n"
         "head = len(CONTROL_PREFIX)\nfields = text[head + 2:]\n"
         'names = [int.from_bytes(fields[19 + 4 * index:23 + 4 * index], "big") '
         "for index in range(count)]\n"
         'identifiers = ["%s-%08x" % (self.session.hex(), name) for name in names]\n'
         "label = self._successor(identifiers)",
         "let text := xorBytes (payload.take 1024) (chunk.take 1024)\n"
         "let names := (List.range count).map fun i => number (slice text (27+4*i) (31+4*i))\n"
         "let label ← Endpoint.successor self", "s"),
        ("text[:head] != CONTROL_PREFIX or text[head] != CONTROL_VERSION "
         "or text[head + 1] != PURPOSE_TICKET "
         "or fields[0] != ROLLOVER_CODES[self.profile.name] "
         "or fields[1] != ROLE_CODES[other] or fields[2:10] != self.session "
         "or fields[10:18] != label or fields[18] != count "
         "or any(fields[19 + 4 * count:]) "
         "or names != sorted(set(names)) or any(self._sends(n) for n in names)",
         "(do let old ← attr self Handle.label; let me ← attr self Handle.role; "
         "ticketTest me other old label count names text)", "m"),
        ('chunks = [self.db.execute("SELECT value FROM chunks WHERE name=?", (name,)).fetchone() '
         "for name in names]", "let chunks ← mapEach (Sql.chunk self) names", "s"),
        ("any(row is None for row in chunks)", "chunks.any Option.isNone", "p"),
        ('seed, key, masks = receipt_cut(self.profile, b"".join(row[0][:block] for row in chunks))',
         "let pads := (chunks.map fun x => (x.getD []).take 1024).flatten\n"
         "let seed := C.secret pads\nlet key := C.receiptKey pads\nlet masks := C.receiptMasks pads",
         "s"),
        ("receipt = receipt_tags(self.profile, key, masks, "
         "receipt_parts(self.profile, other, self.session, label, seed))",
         "let receipt := C.receipt .alice key masks old label seed", "s"),
        ("self._new_store(new_store, new_anchor, seed, label)",
         "Endpoint.newStore self new_store seed label none", "m"),
        ('self._remember("taker", label, identifiers, receipt, hashlib.sha256(ticket).digest(), '
         "new_store, new_anchor)", "Endpoint.remember self false label receipt new_store", "m")] + leave(
             "(Answer.mk state record.document)"),
    "Endpoint.openWithReceipt": [
        ("tag, old_session = bytes(tag), bytes(old_session)", "", "s"),
        ('{"state": "needs_new_provisioning", "reason": "this session was abandoned"}',
         "Word.needsNew", "p"),
        ('tables = self._tables()\n'
         'columns = ({column for _, column, *_ in self.db.execute("PRAGMA table_info(opening)")} '
         'if "opening" in tables else set())', "mayRefuse", "s"),
        ('if "opening" in tables and ("key" not in columns or "digest" in columns): '
         "raise ValueError(_m)", "", "c"),
        ('row = (self.db.execute("SELECT key, masks, old_session, attempts_left'
         ' FROM opening WHERE id=1").fetchone() if "opening" in tables else None)',
         "let row ← Sql.ask self Device.opening", "s"),
        ('{"state": "opened", "attempts_left": None}', "Word.opened", "p"),
        ("key, masks, old, left = row",
         "let key := row.key\nlet masks := row.masks\nlet old := row.old\nlet left := row.left", "s"),
        ("self._held_secret()", "Sql.heldSecret self", "m"),
        ("expected = (None if secret is None else receipt_tags(self.profile, key, masks, "
         "receipt_parts(self.profile, self.role, old, self.session, secret)))",
         "let role ← attr self Handle.role\nlet session ← attr self Handle.label\n"
         "let expected := secret.map fun s => C.receipt role key masks old session s", "s"),
        ("expected is not None and hmac.compare_digest(expected, tag)",
         "decide (expected = some tag)", "p"),
        ('self.db.execute("DELETE FROM opening")', "Sql.setDev self fun d => {{d with opening := none}}",
         "m"),
        ("self.db.execute(\"INSERT OR REPLACE INTO options VALUES ('locked', 0)\")",
         "Sql.setDev self fun d => {{d with locked := false}}", "m"),
        ('state, left = "opened", None', "let state := Word.opened", "s"),
        ('self.db.execute("UPDATE opening SET attempts_left=? WHERE id=1", (left,))',
         "Sql.setDev self fun d => {{d with opening := d.opening.map fun o => {{o with left := left}}}}",
         "m"),
        ('self.db.executemany("INSERT OR REPLACE INTO options VALUES (?, 1)", '
         '[("abandoned",), ("closed",)])',
         "Sql.setDev self fun d => {{d with abandoned := true, closed := true}}", "m"),
        ("self.locked", "setAttr self fun h => {{h with locked := {v}}}", "a"),
        ("self.abandoned = self.closed = True",
         "setAttr self fun h => {{h with abandoned := true, closed := true}}", "s"),
        ('{"state": state, "attempts_left": left}', "state", "p")],
    "Core.offerRotation": [
        ("again", "false", "p"),
        ("ep.hand_over(store, anchor, again=again)", "Endpoint.handOver C ep store", "m")],
    "Core.takeRotation": [
        ("if type(ticket) is not bytes: raise TypeError(_m)", "", "s"),
        ('self.status()["state"] not in ("frozen", "closed")',
         "(do let i ← Core.status self; pure (decide (i.state ≠ .frozen ∧ i.state ≠ .closed)))", "m"),
        ("ep.take_over(ticket, store, anchor)", "Endpoint.takeOver C ep ticket store", "m")],
    "Core.activate": [
        ("_s.open_with_receipt(receipt, previous_session)",
         "Endpoint.openWithReceipt C {s} receipt previous_session", "m")],
    "Controller.offer": ANSWER + [
        ('self._a.offer_rotation(*_files(self._root, self._depth + 1, "alice"))',
         "(do let a ← self? Control.a; let d ← self? Control.depth; "
         "Core.offerRotation C a ⟨.alice,d+1⟩)", "m")],
    "Controller.rotate": [
        ("record = a._ep._record()", "let record ← Sql.ask a Device.record", "s"),
        ('record["role"] != "issuer"', "!record.issuer", "p"),
        ("type(ticket) is not bytes", "false", "p"),
        ('hmac.compare_digest(ticket, record["document"])', "ticket.is record.document", "p"),
        ('a.offer_rotation(*left)["state"]',
         "(do let r ← Core.offerRotation C a left; let r ← need r; pure r.state)", "m"),
        ("b.take_rotation(ticket, *right)",
         "(do let t ← ticket.need; Core.takeRotation C b t right)", "m"),
        ('(int.from_bytes(a.session, "big") + 1).to_bytes(8, "big")', "nextLabel a", "m"),
        ("Core(*left)", "withCore left fun {as} =>", "w"),
        ("Core(*right)", "withCore right fun {as} =>", "w"),
        ('x.activate(taken["document"], a.session)["state"]',
         "(do let old ← attr a Handle.label; Core.activate C x taken.document old)", "m"),
        ("y.resume(label, depth)", "Core.resume y label depth", "m"),
        ('updated = self._policy.execute("UPDATE binding SET epoch=?,label=?,sender=?,receiver=? '
         'WHERE id=1 AND epoch=? AND revoked=0 AND serial=?", '
         "(depth, label, *pins, self._depth, req.serial))",
         "let now ← self? Control.depth\n"
         "let updated ← Policy.guarded (fun p => decide (p.epoch = now ∧ p.revoked = false ∧ "
         "p.serial = serialOf req)) fun p => {{p with epoch := depth, label := label, "
         "left := pins.1, right := pins.2}}", "s"),
        ('self._policy.execute("UPDATE checkpoint SET sender=?,receiver=? WHERE id=1", marks)',
         "Policy.edit fun p => {{p with sender := marks.1, receiver := marks.2}}", "m")] + ANSWER,
}

AFTER["fromRaw"] = """/-- One row of the recovery table, as in Endpoint.__init__. -/
def Endpoint.reload (self : Ref) (pending : Nat) (row : Nat × Bytes × Bytes) : M Unit := do
  let busy ← attr self fun h => !h.pending.isEmpty
  if row.1 ≠ pending ∨ row.1 < 8 ∨ 11 < row.1 ∨ busy = true then raise
  let raw ← xorB (slice row.2.1 4 1092) (slice row.2.2 4 1092)
  let material ← fromRaw raw 1024 16
  setAttr self fun h => {h with pending := dictSet h.pending row.1 material}"""
AFTER["Core.open"] = """/-- A with block on Core(...). Leaving it closes the handle. -/
def withCore {α : Type} (r : Ref) (body : Ref → M α) : M α := do
  Core.open r 0
  let out ← cleanup (body r) (closeHandle r)
  closeHandle r
  pure out"""


def functions(fn, OEM, CORE, CTL, SITE):
    crypto = "(C : Crypto) "
    return [
        fn(SITE, None, "reserve", "reserve", "path, pair, label, count", "(pair label count : Nat)",
           "Unit", "pure"),
        fn(OEM, None, "provision", "provision",
           'path, role, seed, direction="parity", profile=PILOT_1, session=bytes(8), max_checks=None, '
           "max_answers=None, anchor=None, strict=False, status=True, opening=None, depth=0, *, "
           "whole_batches=False, rotation_starts=None, session_cap=None, stream=False, managed=False",
           "(path : Slot) (role : Role) (seed : Bytes) (session max_checks max_answers : Nat) "
           "(opening : Option Opening) (depth rotation_starts session_cap : Nat)", "Unit", "pure store"),
        fn(CORE, None, "create", "create",
           "store, anchor, role, seed, session, *, limit, rotation_starts=None, session_cap=None, "
           "stream=False, managed=False",
           "(store : Ref) (role : Role) (seed : Bytes) (session limit rotation_starts session_cap : Nat)",
           "Unit", "pure"),
        fn(OEM, E, "_remember", "Endpoint.remember",
           "self, role, label, identifiers, document, digest, new_store, new_anchor",
           "(self : Ref) (role : Bool) (label : Nat) (document : Bytes) (new_store : Ref)", "Unit",
           "pure store"),
        fn(OEM, E, "_sweep", "Endpoint.sweep", "self", REF, "Unit", "pure store", options=("row",)),
        fn(OEM, E, "session_limits", "Endpoint.sessionLimits", "self", REF, "(Nat × Nat)", "pure store"),
        fn(OEM, E, "__init__", "Endpoint.open", "self, path, anchor=None, *, minimum=0",
           "(self : Ref) (minimum : Nat)", "Unit", "pure store"),
        fn(CORE, C, "__init__", "Core.open", "self, store, anchor, *, minimum=0",
           "(self : Ref) (minimum : Nat)", "Unit", "pure store"),
        fn(CTL, K, "__init__", "Controller.open", "self, root, pair, *, registry=None",
           "(pair : Loose Nat)", "Unit", CT),
        fn(CTL, None, "provision_pair", "provisionPair",
           "root, client, purpose, label, *, limit, starts, sessions, registry=None",
           "(client purpose label limit starts sessions : Nat)", "Nat", CT),
        fn(OEM, E, "_paths", "Endpoint.paths", "self, new_store, new_anchor", REF + " " + PLACE,
           "Ref", "pure store"),
        fn(OEM, E, "_new_store", "Endpoint.newStore",
           "self, new_store, new_anchor, seed, label, opening=None",
           REF + " " + PLACE + " (seed : Bytes) (label : Nat) (opening : Option Opening)", "Unit",
           "pure store"),
        fn(OEM, E, "_finish", "Endpoint.finish", "self, record", REF + " (record : Handover)", "Word",
           "words pure store"),
        fn(OEM, E, "_successor", "Endpoint.successor", "self, identifiers", REF, "Nat", "pure store"),
        fn(OEM, E, "_same_place", "Endpoint.samePlace", "record, new_store, new_anchor",
           "(record : Handover) " + PLACE, "Unit", "pure", decorators=("@staticmethod",)),
        fn(OEM, E, "hand_over", "Endpoint.handOver", "self, new_store=None, new_anchor=None, again=False",
           crypto + REF + " " + PLACE, "(Option Answer)", "pure store words"),
        fn(OEM, E, "take_over", "Endpoint.takeOver", "self, ticket, new_store, new_anchor=None",
           crypto + REF + " (ticket : Bytes) " + PLACE, "Answer", "pure store words"),
        fn(OEM, E, "open_with_receipt", "Endpoint.openWithReceipt", "self, tag, old_session",
           crypto + REF + " (tag : Bytes) (old_session : Nat)", "Word", "words pure store"),
        fn(CORE, C, "offer_rotation", "Core.offerRotation", "self, store, anchor, *, again=False",
           crypto + REF + " (store : Ref)", "(Option Answer)", "pure store calls"),
        fn(CORE, C, "take_rotation", "Core.takeRotation", "self, ticket, store, anchor",
           crypto + REF + " (ticket : Bytes) (store : Ref)", "Answer", "pure store calls"),
        fn(CORE, C, "activate", "Core.activate", "self, receipt, previous_session",
           crypto + REF + " (receipt : Bytes) (previous_session : Nat)", "Word", "pure store calls"),
        fn(CTL, K, "offer", "Controller.offer", "self, req", crypto + REQ, "Bytes", CT + " words",
           options=("record",), decorators=G),
        fn(CTL, K, "rotate", "Controller.rotate", "self, req, ticket",
           crypto + REQ + " (ticket : Loose Bytes)", "Nat", "words " + CT, options=("record",)),
    ]
