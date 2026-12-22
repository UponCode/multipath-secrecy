import BCRun.Value

set_option autoImplicit false

/-!
The contract of every SQL statement of the program, by its literal text.

A statement is a function of its parameters and of the database, which is a part of `World`. The
answer is the rows and the number of changed rows, an SQLite error, or `odd`: these arguments have
no meaning here and the run is reported as `Wrong`. Rows of a table are lists, the newest first;
only `ORDER BY` and keys decide what a query returns.

What `World` does not record is a constant here, true for every store that `provision` writes for
this profile: the profile name, the direction, the marker `whole_batches`, the options `anchor`,
`strict`, `status` and `control`. A statement that would write another value is `odd`.
`World` does not tell a missing table from an empty one; tables that a store may lack
(`opening`, `intent`, `transition`) are listed as present and have no row.

Integers are stored with 64 bits: a larger parameter raises `OverflowError`.
-/
namespace BCRun
open PyBC
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Part Store Device Opening Handover Policy SiteRow dictGet dictSet dictPop number Bytes)

inductive Ans (σ : Type)
  /-- a query: every row is a tuple -/
  | rows (rs : List (List V))
  /-- a change of `n` rows -/
  | done (n : Nat) (next : σ)
  | fail (c : Cls)
  | odd

namespace Ans
variable {σ : Type}

/-- A nonnegative integer parameter. -/
def int (v : V) (k : Nat → Ans σ) : Ans σ :=
  match v with
  | .lit (.int n) => if n < 9223372036854775808 then k n else .fail .OverflowError
  | _ => .odd

def blob (v : V) (k : Bytes → Ans σ) : Ans σ :=
  match bytesOf v with
  | some b => k b
  | none => .odd

/-- An eight-byte session label. -/
def label (v : V) (k : Nat → Ans σ) : Ans σ :=
  match labelOf v with
  | some n => k n
  | none => .odd

/-- A string that `World` keeps by its number. -/
def named (v : V) (k : Nat → Ans σ) : Ans σ :=
  match v with
  | .obj (.named _ n) => k n
  | _ => .odd

def role (v : V) (k : Role → Ans σ) : Ans σ :=
  match roleOf v with
  | some r => k r
  | none => .odd

/-- The two paths of one new store: its database and its anchor. -/
def places (a b : V) (k : Ref → Ans σ) : Ans σ :=
  match a, b with
  | .obj (.pathStr (.store r false)), .obj (.pathStr (.anchor q false)) => if r = q then k r else .odd
  | _, _ => .odd

/-- One value in one row. -/
def one (v : V) : Ans σ := .rows [[v]]

/-- A query with at most one row. -/
def opt (r : Option (List V)) : Ans σ := .rows r.toList

end Ans
open Ans

abbrev Sql (σ : Type) := List V → σ → Ans σ
abbrev SqlMany (σ : Type) := List (List V) → σ → Ans σ

/-- An entry of a table of contracts: the text of the statement and its meaning. -/
@[reducible] def on {σ : Type} (q : Name) (f : Sql σ) : Name × Sql σ := (q, f)
@[reducible] def onMany {σ : Type} (q : Name) (f : SqlMany σ) : Name × SqlMany σ := (q, f)

def bit (b : Bool) : V := nat b.toNat

def pathV (p : Place) : V := .obj (.pathStr p)
def placeRow (r : Ref) : List V := [pathV (.store r false), pathV (.anchor r false)]

/-- `INSERT` of one row into a table with an integer primary key. -/
def insertKey {β : Type} (t : List (Nat × β)) (i : Nat) (x : β) : Option (List (Nat × β)) :=
  if i ∈ t.map (·.1) then none else some ((i, x) :: t)

def keys {β : Type} (t : List (Nat × β)) : List Nat := t.map (·.1)

def countOf (t : List Nat) (p : Nat → Bool) : V := nat (t.filter p).length

/-- Rows changed by a statement with a key in its `WHERE`. -/
def hits {β : Type} (t : List (Nat × β)) (i : Nat) : Nat := (t.filter (·.1 = i)).length

def profileName : V := strV n!"IC-PILOT-6"
def direction : V := strV n!"alice-to-bob"

/-- The rows of the table `options`. -/
def optionRows (s : Store) : List (List V) :=
  let d := s.dev
  [[strV n!"anchor", nat 1], [strV n!"mark", nat s.mark], [strV n!"strict", nat 1],
   [strV n!"status", nat 0], [strV n!"closed", bit d.closed], [strV n!"locked", bit d.locked],
   [strV n!"abandoned", bit d.abandoned], [strV n!"control", nat 2], [strV n!"depth", nat d.depth],
   [strV n!"released", nat d.released], [strV n!"whole_batches", nat 4],
   [strV n!"stream_phase", nat d.phase], [strV n!"outstanding", nat d.outstanding],
   [strV n!"session_cap", nat d.sessionCap], [strV n!"last_accepted", nat d.floor],
   [strV n!"max_starts", nat d.startCap], [strV n!"starts", nat d.starts]]

def tableNames : List V :=
  [strV n!"config", strV n!"masks", strV n!"chunks", strV n!"outbox", strV n!"inbox", strV n!"limits",
   strV n!"options", strV n!"recovery", strV n!"stream_identity", strV n!"stream_repairs",
   strV n!"opening", strV n!"supplied", strV n!"grants", strV n!"intent", strV n!"transition"]

/-- Queries and changes of a store that exists. -/
def storeTable : List (Name × Sql Store) := [
  -- config
  (on n!"SELECT generation FROM config WHERE id=1" fun
    | [], s => one (nat s.generation)
    | _, _ => .odd),
  (on n!"SELECT profile, role, generation, round_key, data_key, direction, session FROM config WHERE id=1" fun
    | [], s => .rows [[profileName, roleV s.role, nat s.generation, bytesV s.dev.roundKey,
        bytesV s.dev.dataKey, direction, labelV s.dev.label]]
    | _, _ => .odd),
  (on n!"UPDATE config SET generation=? WHERE id=1" fun
    | [v], s => int v fun n => .done 1 {s with generation := n}
    | _, _ => .odd),
  (on n!"SELECT name FROM sqlite_master WHERE type='table'" fun
    | [], _ => .rows (tableNames.map ([·]))
    | _, _ => .odd),
  -- options
  (on n!"SELECT name, value FROM options" fun
    | [], s => .rows (optionRows s)
    | _, _ => .odd),
  (on n!"SELECT value FROM options WHERE name='mark'" fun
    | [], s => one (nat s.mark)
    | _, _ => .odd),
  (on n!"UPDATE options SET value=? WHERE name='mark'" fun
    | [v], s => int v fun n => .done 1 {s with mark := n}
    | _, _ => .odd),
  (on n!"SELECT value FROM options WHERE name='released'" fun
    | [], s => one (nat s.dev.released)
    | _, _ => .odd),
  (on n!"INSERT OR REPLACE INTO options VALUES ('released', ?)" fun
    | [v], s => int v fun n => .done 1 {s with dev := {s.dev with released := n}}
    | _, _ => .odd),
  (on n!"SELECT value FROM options WHERE name='outstanding'" fun
    | [], s => one (nat s.dev.outstanding)
    | _, _ => .odd),
  (on n!"UPDATE options SET value=? WHERE name='outstanding' AND value=0" fun
    | [v], s => int v fun n =>
        if s.dev.outstanding = 0 then .done 1 {s with dev := {s.dev with outstanding := n}}
        else .done 0 s
    | _, _ => .odd),
  (on n!"UPDATE options SET value=0 WHERE name='outstanding' AND value=?" fun
    | [v], s => int v fun n =>
        if s.dev.outstanding = n then .done 1 {s with dev := {s.dev with outstanding := 0}}
        else .done 0 s
    | _, _ => .odd),
  (on n!"SELECT value FROM options WHERE name='last_accepted'" fun
    | [], s => one (nat s.dev.floor)
    | _, _ => .odd),
  (on n!"UPDATE options SET value=? WHERE name='last_accepted'" fun
    | [v], s => int v fun n => .done 1 {s with dev := {s.dev with floor := n}}
    | _, _ => .odd),
  (on n!"SELECT value FROM options WHERE name='stream_phase'" fun
    | [], s => one (nat s.dev.phase)
    | _, _ => .odd),
  (on n!"UPDATE options SET value=1 WHERE name='stream_phase' AND value IN (0,1)" fun
    | [], s =>
        if s.dev.phase ≤ 1 then .done 1 {s with dev := {s.dev with phase := 1}} else .done 0 s
    | _, _ => .odd),
  (on n!"UPDATE options SET value=0 WHERE name='stream_phase' AND value=2" fun
    | [], s =>
        if s.dev.phase = 2 then .done 1 {s with dev := {s.dev with phase := 0}} else .done 0 s
    | _, _ => .odd),
  (on n!"SELECT value FROM options WHERE name='starts'" fun
    | [], s => one (nat s.dev.starts)
    | _, _ => .odd),
  (on n!"UPDATE options SET value=value+1 WHERE name='starts' AND value<?" fun
    | [v], s => int v fun n =>
        if s.dev.starts < n then .done 1 {s with dev := {s.dev with starts := s.dev.starts + 1}}
        else .done 0 s
    | _, _ => .odd),
  (on n!"INSERT OR REPLACE INTO options VALUES ('closed', 1)" fun
    | [], s => .done 1 {s with dev := {s.dev with closed := true}}
    | _, _ => .odd),
  (on n!"INSERT OR REPLACE INTO options VALUES ('locked', 0)" fun
    | [], s => .done 1 {s with dev := {s.dev with locked := false}}
    | _, _ => .odd),
  (on n!"INSERT INTO options VALUES ('whole_batches', ?)" fun
    | [.lit (.int 4)], s => .done 1 s
    | _, _ => .odd),
  -- limits
  (on n!"SELECT max_checks, max_answers FROM limits WHERE id=1" fun
    | [], s => .rows [[nat s.dev.checkCap, nat s.dev.answerCap]]
    | _, _ => .odd),
  (on n!"SELECT max_checks-checks FROM limits WHERE id=1" fun
    | [], s => one (intV (s.dev.checkCap - s.dev.checks))
    | _, _ => .odd),
  (on n!"SELECT max_answers-answers FROM limits WHERE id=1" fun
    | [], s => one (intV (s.dev.answerCap - s.dev.answers))
    | _, _ => .odd),
  (on n!"SELECT max_checks-checks, max_answers-answers FROM limits WHERE id=1" fun
    | [], s => .rows [[intV (s.dev.checkCap - s.dev.checks), intV (s.dev.answerCap - s.dev.answers)]]
    | _, _ => .odd),
  (on n!"UPDATE limits SET checks=checks+1 WHERE id=1" fun
    | [], s => .done 1 {s with dev := {s.dev with checks := s.dev.checks + 1}}
    | _, _ => .odd),
  (on n!"UPDATE limits SET answers=answers+1 WHERE id=1" fun
    | [], s => .done 1 {s with dev := {s.dev with answers := s.dev.answers + 1}}
    | _, _ => .odd),
  (on n!"INSERT INTO limits VALUES (1, ?, ?, 0, 0)" fun
    | [a, b], s => int a fun a => int b fun b =>
        .done 1 {s with dev := {s.dev with checkCap := a, answerCap := b, checks := 0, answers := 0}}
    | _, _ => .odd),
  -- masks
  (on n!"SELECT value FROM masks WHERE name=?" fun
    | [v], s => int v fun i => opt ((dictGet s.dev.masks i).map fun b => [bytesV b])
    | _, _ => .odd),
  (on n!"SELECT 1 FROM masks WHERE name=?" fun
    | [v], s => int v fun i => opt ((dictGet s.dev.masks i).map fun _ => [nat 1])
    | _, _ => .odd),
  (on n!"DELETE FROM masks WHERE name=?" fun
    | [v], s => int v fun i =>
        .done (hits s.dev.masks i) {s with dev := {s.dev with masks := dictPop s.dev.masks i}}
    | _, _ => .odd),
  (on n!"INSERT INTO masks VALUES (?, ?)" fun
    | [v, x], s => int v fun i => blob x fun b =>
        match insertKey s.dev.masks i b with
        | some t => .done 1 {s with dev := {s.dev with masks := t}}
        | none => .fail .SqlIntegrity
    | _, _ => .odd),
  (on n!"SELECT min(name) FROM masks WHERE name < ?" fun
    | [v], s => int v fun n =>
        one (match ((keys s.dev.masks).filter (· < n)).min? with | some i => nat i | none => noneV)
    | _, _ => .odd),
  (on n!"SELECT count(*) FROM masks WHERE name < ?" fun
    | [v], s => int v fun n => one (countOf (keys s.dev.masks) (· < n))
    | _, _ => .odd),
  -- chunks
  (on n!"SELECT value FROM chunks WHERE name=?" fun
    | [v], s => int v fun i => opt ((dictGet s.dev.chunks i).map fun b => [bytesV b])
    | _, _ => .odd),
  (on n!"SELECT 1 FROM chunks WHERE name=?" fun
    | [v], s => int v fun i => opt ((dictGet s.dev.chunks i).map fun _ => [nat 1])
    | _, _ => .odd),
  (on n!"DELETE FROM chunks WHERE name=?" fun
    | [v], s => int v fun i =>
        .done (hits s.dev.chunks i) {s with dev := {s.dev with chunks := dictPop s.dev.chunks i}}
    | _, _ => .odd),
  (on n!"INSERT INTO chunks VALUES (?, ?)" fun
    | [v, x], s => int v fun i => blob x fun b =>
        match insertKey s.dev.chunks i b with
        | some t => .done 1 {s with dev := {s.dev with chunks := t}}
        | none => .fail .SqlIntegrity
    | _, _ => .odd),
  (on n!"SELECT count(*) FROM chunks WHERE name>=12" fun
    | [], s => one (countOf (keys s.dev.chunks) (12 ≤ ·))
    | _, _ => .odd),
  (on n!"SELECT count(*) FROM chunks WHERE name BETWEEN 8 AND ?" fun
    | [v], s => int v fun n => one (countOf (keys s.dev.chunks) fun i => 8 ≤ i && i ≤ n)
    | _, _ => .odd),
  (on n!"SELECT count(*) FROM chunks WHERE name >= ?" fun
    | [v], s => int v fun n => one (countOf (keys s.dev.chunks) (n ≤ ·))
    | _, _ => .odd),
  (on n!"SELECT name FROM chunks WHERE name>=12 ORDER BY name LIMIT ?" fun
    | [v], s => int v fun n =>
        .rows ((((keys s.dev.chunks).filter (12 ≤ ·)).mergeSort.take n).map fun i => [nat i])
    | _, _ => .odd),
  -- recovery
  (on n!"SELECT * FROM recovery" fun
    | [], s => .rows (s.dev.recovery.map fun r => [nat r.1, bytesV r.2.1, bytesV r.2.2])
    | _, _ => .odd),
  (on n!"SELECT first FROM recovery WHERE name=?" fun
    | [v], s => int v fun i => opt ((dictGet s.dev.recovery i).map fun r => [bytesV r.1])
    | _, _ => .odd),
  (on n!"SELECT first,second FROM recovery WHERE name=?" fun
    | [v], s => int v fun i => opt ((dictGet s.dev.recovery i).map fun r => [bytesV r.1, bytesV r.2])
    | _, _ => .odd),
  (on n!"INSERT INTO recovery VALUES (?,?,?)" fun
    | [v, x, y], s => int v fun i => blob x fun a => blob y fun b =>
        match insertKey s.dev.recovery i (a, b) with
        | some t => .done 1 {s with dev := {s.dev with recovery := t}}
        | none => .fail .SqlIntegrity
    | _, _ => .odd),
  (on n!"DELETE FROM recovery WHERE name=?" fun
    | [v], s => int v fun i =>
        .done (hits s.dev.recovery i) {s with dev := {s.dev with recovery := dictPop s.dev.recovery i}}
    | _, _ => .odd),
  (on n!"DELETE FROM recovery" fun
    | [], s => .done s.dev.recovery.length {s with dev := {s.dev with recovery := []}}
    | _, _ => .odd),
  -- intent and transition
  (on n!"CREATE TABLE IF NOT EXISTS intent (id INTEGER PRIMARY KEY CHECK(id=1), new_store TEXT NOT NULL, new_anchor TEXT)" fun
    | [], s => .done 0 s
    | _, _ => .odd),
  (on n!"INSERT OR REPLACE INTO intent VALUES (1, ?, ?)" fun
    | [a, b], s => places a b fun r => .done 1 {s with intent := some r}
    | _, _ => .odd),
  (on n!"SELECT new_store, new_anchor FROM intent WHERE id=1" fun
    | [], s => opt (s.intent.map placeRow)
    | _, _ => .odd),
  (on n!"DELETE FROM intent" fun
    | [], s => .done s.intent.toList.length {s with intent := none}
    | _, _ => .odd),
  (on n!"CREATE TABLE IF NOT EXISTS transition (id INTEGER PRIMARY KEY CHECK(id=1), role TEXT NOT NULL, new_session BLOB NOT NULL, identifiers TEXT NOT NULL, document BLOB NOT NULL, digest BLOB NOT NULL, new_store TEXT NOT NULL, new_anchor TEXT)" fun
    | [], s => .done 0 s
    | _, _ => .odd),
  (on n!"INSERT INTO transition VALUES (1, ?, ?, ?, ?, ?, ?, ?)" fun
    | [.lit (.str who), label, .lit (.str _), doc, .obj (.digest _ true), a, b], s =>
        Ans.label label fun n => blob doc fun d => places a b fun r =>
          let put (issuer : Bool) : Ans Store :=
            if s.dev.record = none then .done 1 {s with dev := {s.dev with record := some ⟨issuer, n, d, r⟩}}
            else .fail .SqlIntegrity
          if who = n!"issuer" then put true else if who = n!"taker" then put false else .odd
    | _, _ => .odd),
  -- opening
  (on n!"PRAGMA table_info(opening)" fun
    | [], _ => .rows
        [[nat 0, strV n!"id", strV n!"INTEGER", nat 0, noneV, nat 1],
         [nat 1, strV n!"key", strV n!"BLOB", nat 1, noneV, nat 0],
         [nat 2, strV n!"masks", strV n!"BLOB", nat 1, noneV, nat 0],
         [nat 3, strV n!"old_session", strV n!"BLOB", nat 1, noneV, nat 0],
         [nat 4, strV n!"attempts_left", strV n!"INTEGER", nat 1, noneV, nat 0]]
    | _, _ => .odd),
  (on n!"SELECT key, masks, old_session, attempts_left FROM opening WHERE id=1" fun
    | [], s => opt (s.dev.opening.map fun o => [bytesV o.key, bytesV o.masks, labelV o.old, nat o.left])
    | _, _ => .odd),
  (on n!"UPDATE opening SET attempts_left=? WHERE id=1" fun
    | [v], s => int v fun n => .done s.dev.opening.toList.length
        {s with dev := {s.dev with opening := s.dev.opening.map fun o => {o with left := n}}}
    | _, _ => .odd),
  (on n!"DELETE FROM opening" fun
    | [], s => .done s.dev.opening.toList.length {s with dev := {s.dev with opening := none}}
    | _, _ => .odd),
  (on n!"INSERT INTO opening VALUES (1, ?, ?, ?, ?)" fun
    | [k, m, old, n], s => blob k fun k => blob m fun m => Ans.label old fun old => int n fun n =>
        .done 1 {s with dev := {s.dev with opening := some ⟨k, m, old, n⟩}}
    | _, _ => .odd),
  -- a new store: `CREATE TABLE config` is in `runStore`
  (on n!"CREATE TABLE masks (name INTEGER PRIMARY KEY, value BLOB NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE chunks (name INTEGER PRIMARY KEY, value BLOB NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE outbox (seq INTEGER PRIMARY KEY, last INTEGER NOT NULL, frame BLOB NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE inbox (seq INTEGER PRIMARY KEY, last INTEGER NOT NULL, body BLOB NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE limits (id INTEGER PRIMARY KEY CHECK(id=1), max_checks INTEGER, max_answers INTEGER, checks INTEGER NOT NULL, answers INTEGER NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE options (name TEXT PRIMARY KEY, value INTEGER NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE recovery (name INTEGER PRIMARY KEY, first BLOB NOT NULL, second BLOB NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE stream_identity (id INTEGER PRIMARY KEY CHECK(id=1), identity TEXT NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE stream_repairs (seq INTEGER PRIMARY KEY, target INTEGER NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE opening (id INTEGER PRIMARY KEY CHECK(id=1), key BLOB NOT NULL, masks BLOB NOT NULL, old_session BLOB NOT NULL, attempts_left INTEGER NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE supplied (name INTEGER NOT NULL, part INTEGER NOT NULL, value BLOB NOT NULL, PRIMARY KEY (name, part))" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"CREATE TABLE grants (name INTEGER PRIMARY KEY, frame BLOB NOT NULL)" fun
    | [], s => .done 0 s | _, _ => .odd),
  (on n!"INSERT INTO config VALUES (1, ?, ?, ?, 0, ?, ?, ?, 0, 0, NULL)" fun
    | [.lit (.str p), who, .lit (.str d), round, data, session], s =>
        if p = n!"IC-PILOT-6" ∧ d = n!"alice-to-bob" then
          role who fun r => blob round fun round => blob data fun data => Ans.label session fun n =>
            .done 1 {s with
              role := r, generation := 0
              dev := {s.dev with roundKey := round, dataKey := data, label := n}}
        else .odd
    | _, _ => .odd),
  (on n!"INSERT INTO stream_identity VALUES (1, ?)" fun
    | [v], s => named v fun n => .done 1 {s with identity := n}
    | _, _ => .odd)]

/-- One row `(name, value)` of the table `options` of a new store. -/
def setOption (name : Name) (n : Nat) (s : Store) : Option Store :=
  let fixed (k : Nat) : Option Store := if n = k then some s else none
  let flag (f : Bool → Store) : Option Store := if n ≤ 1 then some (f (n = 1)) else none
  let d := s.dev
  if name = n!"anchor" then fixed 1
  else if name = n!"mark" then some {s with mark := n}
  else if name = n!"strict" then fixed 1
  else if name = n!"status" then fixed 0
  else if name = n!"closed" then flag fun b => {s with dev := {d with closed := b}}
  else if name = n!"locked" then flag fun b => {s with dev := {d with locked := b}}
  else if name = n!"abandoned" then flag fun b => {s with dev := {d with abandoned := b}}
  else if name = n!"control" then fixed 2
  else if name = n!"depth" then some {s with dev := {d with depth := n}}
  else if name = n!"released" then some {s with dev := {d with released := n}}
  else if name = n!"stream_phase" then some {s with dev := {d with phase := n}}
  else if name = n!"outstanding" then some {s with dev := {d with outstanding := n}}
  else if name = n!"session_cap" then some {s with dev := {d with sessionCap := n}}
  else if name = n!"last_accepted" then some {s with dev := {d with floor := n}}
  else if name = n!"max_starts" then some {s with dev := {d with startCap := n}}
  else if name = n!"starts" then some {s with dev := {d with starts := n}}
  else none

def setOptions : List (List V) → Store → Option Store
  | [], s => some s
  | [.lit (.str x), .lit (.int n)] :: rs, s => (setOption x n s).bind (setOptions rs)
  | _, _ => none

/-- The rows are inserted together, the first one becomes the newest. -/
def insertRows : List (List V) → List (Nat × Bytes) → Ans (List (Nat × Bytes))
  | [], t => .done 0 t
  | [v, x] :: rs, t => int v fun i => blob x fun b =>
      match insertRows rs t with
      | .done n t =>
        match insertKey t i b with
        | some t => .done (n + 1) t
        | none => .fail .SqlIntegrity
      | r => r
  | _, _ => .odd

/-- `executemany`. -/
def storeMany : List (Name × SqlMany Store) := [
  (onMany n!"INSERT INTO masks VALUES (?, ?)" fun rs s =>
    match insertRows rs s.dev.masks with
    | .done n t => .done n {s with dev := {s.dev with masks := t}}
    | .fail c => .fail c
    | _ => .odd),
  (onMany n!"INSERT INTO options VALUES (?, ?)" fun rs s =>
    match setOptions rs s with
    | some s => .done rs.length s
    | none => .odd),
  (onMany n!"INSERT OR REPLACE INTO options VALUES (?, 1)" fun
    | [[.lit (.str a)], [.lit (.str b)]], s =>
        if a = n!"abandoned" ∧ b = n!"closed" then
          .done 2 {s with dev := {s.dev with abandoned := true, closed := true}}
        else .odd
    | _, _ => .odd)]

/-- The policy database after its first `INSERT`. -/
def policyTable : List (Name × Sql Policy) := [
  (on n!"SELECT 1 FROM sqlite_master WHERE type='table' AND name='checkpoint'" fun
    | [], _ => one (nat 1)
    | _, _ => .odd),
  (on n!"SELECT sender,receiver FROM checkpoint WHERE id=1" fun
    | [], p => .rows [[nat p.sender, nat p.receiver]]
    | _, _ => .odd),
  (on n!"UPDATE checkpoint SET sender=?,receiver=? WHERE id=1" fun
    | [a, b], p => int a fun a => int b fun b => .done 1 {p with sender := a, receiver := b}
    | _, _ => .odd),
  (on n!"INSERT INTO checkpoint VALUES (1,?,?)" fun
    | [a, b], p => int a fun a => int b fun b => .done 1 {p with sender := a, receiver := b}
    | _, _ => .odd),
  (on n!"SELECT prior,pending FROM history WHERE id=1" fun
    | [], p => .rows [[namedV p.prior, namedV p.pending]]
    | _, _ => .odd),
  (on n!"UPDATE history SET prior=?, pending=? WHERE id=1" fun
    | [a, b], p => named a fun a => named b fun b => .done 1 {p with prior := a, pending := b}
    | _, _ => .odd),
  (on n!"INSERT INTO history VALUES (1,?,?)" fun
    | [a, b], p => named a fun a => named b fun b => .done 1 {p with prior := a, pending := b}
    | _, _ => .odd),
  (on n!"UPDATE binding SET revoked=1 WHERE id=1 AND pair=?" fun
    | [v], p => named v fun x => if p.pair = x then .done 1 {p with revoked := true} else .done 0 p
    | _, _ => .odd),
  (on n!"UPDATE binding SET serial=? WHERE id=1" fun
    | [v], p => int v fun n => .done 1 {p with serial := n}
    | _, _ => .odd),
  (on n!"UPDATE binding SET epoch=?,label=?,sender=?,receiver=? WHERE id=1 AND epoch=? AND revoked=0 AND serial=?" fun
    | [e, l, a, b, old, n], p => int e fun e => Ans.label l fun l => named a fun a => named b fun b =>
        int old fun old => int n fun n =>
          if p.epoch = old ∧ p.revoked = false ∧ p.serial = n then
            .done 1 {p with epoch := e, label := l, left := a, right := b}
          else .done 0 p
    | _, _ => .odd),
  (on n!"CREATE TABLE checkpoint (id INTEGER PRIMARY KEY CHECK(id=1), sender INTEGER NOT NULL, receiver INTEGER NOT NULL)" fun
    | [], p => .done 0 p | _, _ => .odd),
  (on n!"CREATE TABLE history (id INTEGER PRIMARY KEY CHECK(id=1), prior TEXT NOT NULL, pending TEXT NOT NULL)" fun
    | [], p => .done 0 p | _, _ => .odd)]

/-- The site registry: at most one pair is recorded. -/
def siteTable : List (Name × Sql (Option SiteRow)) := [
  (on n!"SELECT epoch,serial,sender,receiver,revoked,owner,stamp,low,high FROM ranges WHERE pair=?" fun
    | [v], w => named v fun x => opt ((w.filter (·.pair = x)).map fun s =>
        [nat s.epoch, nat s.serial, nat s.sender, nat s.receiver, bit s.revoked,
         if s.owner = 0 then noneV else namedV s.owner, namedV s.stamp, labelV s.low, labelV s.high])
    | _, _ => .odd),
  (on n!"UPDATE ranges SET revoked=1 WHERE pair=?" fun
    | [v], w => named v fun x => edit x w fun s => {s with revoked := true}
    | _, _ => .odd),
  (on n!"UPDATE ranges SET owner=? WHERE pair=?" fun
    | [o, v], w => named o fun o => named v fun x => edit x w fun s => {s with owner := o}
    | _, _ => .odd),
  (on n!"UPDATE ranges SET epoch=?, serial=?, sender=?, receiver=?, stamp=? WHERE pair=?" fun
    | [e, n, a, b, t, v], w => int e fun e => int n fun n => int a fun a => int b fun b =>
        named t fun t => named v fun x => edit x w fun s =>
          {s with epoch := e, serial := n, sender := a, receiver := b, stamp := t}
    | _, _ => .odd),
  (on n!"SELECT 1 FROM ranges WHERE low<=? AND high>=?" fun
    | [h, l], w => Ans.label h fun h => Ans.label l fun l =>
        opt ((w.filter fun s => decide (s.low ≤ h) && decide (l ≤ s.high)).map fun _ => [nat 1])
    | _, _ => .odd),
  (on n!"INSERT INTO ranges VALUES (?,?,?,0,0,0,0,0,NULL,?)" fun
    | [v, l, h, t], w => named v fun x => Ans.label l fun l => Ans.label h fun h => named t fun t =>
        match w with
        | none => .done 1 (some ⟨x, l, h, 0, 0, 0, 0, false, 0, t, []⟩)
        | some _ => .fail .SqlIntegrity
    | _, _ => .odd)]
where
  /-- `UPDATE ... WHERE pair=?`. -/
  edit (x : Nat) (w : Option SiteRow) (f : SiteRow → SiteRow) : Ans (Option SiteRow) :=
    .done (w.filter (·.pair = x)).toList.length (w.map fun s => if s.pair = x then f s else s)

/-- Rows `(pair, epoch, name)` for the table `spent`. -/
def spentRows (pair : Nat) : List (List V) → List (Nat × Nat) → Ans (List (Nat × Nat))
  | [], t => .done 0 t
  | [v, e, n] :: rs, t => named v fun x => int e fun e => int n fun n =>
      if x ≠ pair then .odd else
      match spentRows pair rs t with
      | .done k t => if (e, n) ∈ t then .fail .SqlIntegrity else .done (k + 1) ((e, n) :: t)
      | r => r
  | _, _ => .odd

def siteMany : List (Name × SqlMany (Option SiteRow)) := [
  (onMany n!"INSERT INTO spent VALUES (?,?,?)" fun rs w =>
    match w with
    | none => .odd
    | some s =>
      match spentRows s.pair rs s.spent with
      | .done n t => .done n (some {s with spent := t})
      | .fail c => .fail c
      | _ => .odd)]

/-! ### One statement on one database -/

/-- The statements that need no table. -/
def isPragma (q : Name) : Bool := q = n!"PRAGMA synchronous=FULL" || q = n!"PRAGMA secure_delete=ON"

def createConfig : Name :=
  n!"CREATE TABLE config (id INTEGER PRIMARY KEY CHECK(id=1), profile TEXT, role TEXT, direction TEXT, generation INTEGER, round_key BLOB, data_key BLOB, session BLOB, consumed INTEGER, published INTEGER, digest BLOB)"
def createBinding : Name :=
  n!"CREATE TABLE binding (id INTEGER PRIMARY KEY CHECK(id=1), pair TEXT, client TEXT, purpose TEXT, epoch INTEGER, serial INTEGER, revoked INTEGER, label BLOB, sender TEXT, receiver TEXT)"
def insertBinding : Name := n!"INSERT INTO binding VALUES (1,?,?,?,0,0,0,?,?,?)"

/-- A store with empty tables. -/
def blankStore : Store := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.New.blank

/-- The contents of a database file. A store file without a committed transaction is `none`. -/
def storeIn (w : World) : Part → Option Store
  | .store r => w.store r
  | .staged r => (w.staged r).getD none
  | _ => none

def putStore (w : World) (p : Part) (s : Store) : World :=
  match p with
  | .store r => {w with store := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put w.store r (some s)}
  | .staged r =>
    {w with staged := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put w.staged r (some (some s))}
  | _ => w

/-- What a statement did: rows, change count and the new `World`. -/
inductive Did
  | rows (rs : List V)
  | done (n : Nat) (w : World)
  | fail (c : Cls)
  | odd

def Ans.did {σ : Type} (f : σ → World) : Ans σ → Did
  | .rows rs => .rows (rs.map .tup)
  | .done n x => .done n (f x)
  | .fail c => .fail c
  | .odd => .odd

/-- One `execute`. `CREATE TABLE config` and `INSERT INTO binding` begin the contents of a store and
of the policy; before them the other statements find no table. -/
def runSql (p : Part) (q : Name) (ps : List V) (w : World) : Did :=
  if isPragma q then (if ps.isEmpty then .rows [] else .odd) else
  match p with
  | .store _ | .staged _ =>
    match storeIn w p with
    | none =>
      if q = createConfig then (if ps.isEmpty then .done 0 (putStore w p blankStore) else .odd)
      else .fail .SqlOperational
    | some s =>
      match storeTable.lookup q with
      | some f => (f ps s).did (putStore w p)
      | none => if q = createConfig then .fail .SqlOperational else .odd
  | .policy =>
    match w.policy with
    | none =>
      if q = createBinding then (if ps.isEmpty then .done 0 w else .odd)
      else if q = insertBinding then
        match ps with
        | [a, b, c, l, x, y] =>
          (named a fun a => named b fun b => named c fun c => Ans.label l fun l => named x fun x =>
            named y fun y => .done 1 (⟨a, b, c, 0, 0, false, l, x, y, 0, 0, 0, 0⟩ : Policy)).did
              fun p => {w with policy := some p}
        | _ => .odd
      else .fail .SqlOperational
    | some x =>
      match policyTable.lookup q with
      | some f => (f ps x).did fun y => {w with policy := some y}
      | none => if q = createBinding then .fail .SqlOperational else .odd
  | .site =>
    match siteTable.lookup q with
    | some f => (f ps w.site).did fun y => {w with site := y}
    | none => .odd

/-- One `executemany`. -/
def runMany (p : Part) (q : Name) (rs : List (List V)) (w : World) : Did :=
  match p with
  | .store _ | .staged _ =>
    match storeIn w p with
    | none => .fail .SqlOperational
    | some s =>
      match storeMany.lookup q with
      | some f => (f rs s).did (putStore w p)
      | none => .odd
  | .policy => .odd
  | .site =>
    match siteMany.lookup q with
    | some f => (f rs w.site).did fun y => {w with site := y}
    | none => .odd

end BCRun
