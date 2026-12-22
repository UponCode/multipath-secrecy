import BCRun.Call
import HostHistory

set_option autoImplicit false

/-!
One command of the controller on the captured bytecode. Histories are in `BCRun.History`.

The dispatcher turns a command into a call of one captured function of `pilot/controller.py` with
real Python values, runs it and reads the result. No function of the translated program
(`HostSource`, `Python.*`) is used. Shared with the runtime of the translation are the types of
commands, results, boot records and peers, the disk (`World`, `Store`) with its empty store and empty
handle, the decisions of the surroundings (`Env.fault`), what a rolled back transaction restores
(`Part.restore`), and six functions on bytes and tables: there the two sides agree by definition.
`BCRun.Pure` checks this, and its build prints the list.

A process that closes, that fails to construct a controller or that is lost leaves only the files:
the next one starts with an empty heap. `close` itself runs no code here, as in the accepted model.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Bytes Crypto Loose Request Position Batch KeyId Recovered Shown Command)

/-! ### Arguments -/

def foreignV : V := .obj .foreign

def looseV {A : Type} (f : A → V) : Loose A → V
  | .val a => f a
  | .other => foreignV

def requestV : Loose Request → V := looseV fun r =>
  .obj (.inst .Request [looseV siteV r.pair, looseV namedV r.client, looseV namedV r.purpose,
    looseV intV r.epoch, looseV intV r.serial])

def framesV : Loose (List (Loose Bytes)) → V := looseV fun xs => .tup (xs.map (looseV bytesV))
def namesV : Loose (List (Loose Int)) → V := looseV fun xs => .tup (xs.map (looseV intV))
def positionV : Loose Position → V := looseV fun p =>
  .obj (.inst .StreamPosition [looseV labelV p.session, looseV intV p.generation, looseV intV p.name])

def rootV : V := .obj (.path .root)
def registryV : V := .obj (.path .site)

/-! ### Results -/

def digitOf (x : UInt8) : Option Nat :=
  let n := x.toNat
  if 48 ≤ n ∧ n < 58 then some (n - 48) else if 97 ≤ n ∧ n < 103 then some (n - 87) else none

def hexOf (b : Bytes) : Option Nat :=
  b.foldl (fun n x => match n, digitOf x with | some n, some d => some (16 * n + d) | _, _ => none) (some 0)

/-- The identifier with the text `"%016x-%08x-%02x"`. -/
def keyIdOf (v : V) : Option KeyId := do
  let b ← textOf v
  if b.length = 28 ∧ cut b 16 17 = dash ∧ cut b 25 26 = dash then
    let l ← hexOf (cut b 0 16)
    let n ← hexOf (cut b 17 25)
    let j ← hexOf (cut b 26 28)
    some (l, n, j)
  else none

def allOf {A : Type} (f : V → Option A) : V → Option (List A)
  | .tup vs => vs.mapM f
  | _ => none

def natOf : V → Option Nat
  | .lit (.int n) => some n
  | _ => none

/-- `LocalBatch(LocalRequest(session, generation, names), identifiers, keys)`. -/
def batchOf : V → Option Batch
  | .obj (.inst .LocalBatch [.obj (.inst .LocalRequest [session, .lit (.int g), names]), ids, ks]) => do
    let l ← labelOf session
    let ns ← allOf natOf names
    let ids ← allOf keyIdOf ids
    let ks ← allOf bytesOf ks
    some ⟨l, g, ns, ids, ks⟩
  | _ => none

/-- What the returned value of a command shows. `none` at the outside: the value has another type
than every result of this command. -/
def shownOf : Command → V → Option (Option Shown)
  | .construct _, _ | .close, _ => some none
  | .revoke, v => match v with
    | .lit .none => some none
    | _ => none
  | .start _, v => (allOf bytesOf v).map fun xs => some (.frames xs)
  | .receive _ _, v => match v with
    | .lit .none => some (some (.reply none))
    | v => (bytesOf v).map fun b => some (.reply (some b))
  | .finish _ _, v => match v with
    | .lit (.bool b) => some (some (.verdict b))
    | _ => none
  | .settle _ _ _, v => match v with
    | .lit .none => some (some (.settled false))
    | .lit (.str x) => if x = n!"retired" then some (some (.settled true)) else none
    | _ => none
  | .recoverPrefix _, v => match v with
    | .tup [a, b] => (bytesOf a).bind fun a => (bytesOf b).map fun b => some (.recovered (.frames a b))
    | v => (bytesOf v).map fun b => some (.recovered (.ack b))
  | .release _ _, v => (batchOf v).map fun b => some (.batch b)
  | .offer _, v => (bytesOf v).map fun b => some (.document b)
  | .rotate _ _, v => (natOf v).map fun n => some (.epoch n)

/-! ### Processes -/

/-- Files, memory, and the controller object of a running process. -/
structure Proc where
  st : St
  /-- the controller object, if the process has one -/
  ctl : Option V

/-- Is the controller there? -/
def Proc.live (m : Proc) : Bool := m.ctl.isSome
def Proc.world (m : Proc) : World := m.st.world
def Proc.wrong (m : Proc) : Option Wrong := m.st.wrong

/-- No files at all; the registry database exists and holds no pair. -/
def noFiles : World where
  store := fun _ => none
  anchor := fun _ => none
  staged := fun _ => none
  stagedAnchor := fun _ => none
  handle := fun _ => .blank
  policy := none
  site := none
  ctl := ⟨0, 0, 0, 0, 0, false, ⟨.alice, 0⟩, ⟨.bob, 0⟩⟩

/-- A state with these files and no memory. -/
def fresh (w : World) (m : Mode) : St :=
  {env := ⟨[], [], [], []⟩, world := w, heap := .nil, next := 0, txns := [], out := [], mode := m, saves := []}

/-- The process has ended. A run without a meaning stays one. -/
def ended (s : St) : Proc :=
  ⟨fresh s.world (match s.mode with | .wrong w => .wrong w | _ => .live), none⟩

section
variable (C : Crypto) (run : Runner) (root registry : V)

/-- The captured function of a command, the arguments after `self`, and the keyword arguments. -/
def target : Command → Option (Fn × List V × List (Name × V))
  | .construct _ | .close => none
  | .start r => some (.Controller_start, [requestV r], [])
  | .receive r f => some (.Controller_receive, [requestV r, framesV f], [])
  | .finish r a => some (.Controller_finish, [requestV r, looseV bytesV a], [])
  | .settle r p q =>
    some (.Controller_settle, [requestV r, positionV p], [(n!"retire_pair", looseV boolV q)])
  | .recoverPrefix r => some (.Controller_recoverPrefix, [requestV r], [])
  | .release r ns => some (.Controller_release, [requestV r, namesV ns], [])
  | .offer r => some (.Controller_offer, [requestV r], [])
  | .rotate r t => some (.Controller_rotate, [requestV r, looseV bytesV t], [])
  | .revoke => some (.Controller_revoke, [], [])

/-- After a call in a process with the controller `ctl`: the result, or why there is none. -/
def finished (ctl : V) (c : Command) : Res St → Proc × Option Shown
  | (r, s) =>
    match s.mode with
    | .live =>
      match r with
      | .ok v =>
        match shownOf c v with
        | some x => (⟨s, some ctl⟩, x)
        | none => (⟨s.setMode (.wrong (.noMeaning "result" 0)), some ctl⟩, none)
      | .error _ => (⟨s, some ctl⟩, none)
    | _ => (ended s, none)

/-- One command in its surroundings `e`. -/
def step (m : Proc) (e : HEnv) (c : Command) : Proc × Option Shown :=
  match m.st.mode with
  | .live =>
    match c with
    | .close => (ended m.st, none)
    | .construct p =>
      match callV C run (clsV .Controller) [root, looseV siteV p] [(n!"registry", registry)]
          ((fresh m.st.world .live).setEnv e) with
      | (.ok v, s) =>
        match s.mode with
        | .live => (⟨s, some v⟩, none)
        | _ => (ended s, none)
      | (.error _, s) => (ended s, none)
    | c =>
      match m.ctl, target c with
      | some v, some (f, args, kw) =>
        finished v c (callFn run f (v :: args) kw {(m.st.setEnv e) with saves := [], out := []})
      | _, _ => (m, none)
  | _ => (m, none)

/-- Provisioning of a pair from empty files. Its process ends in any case. -/
def provisioned (client purpose label limit starts sessions : Nat) (e : HEnv) : Proc :=
  ended (callV C run (.obj (.fn .provisionPair))
    [root, namedV client, namedV purpose, labelV label]
    [(n!"limit", nat limit), (n!"starts", nat starts), (n!"sessions", nat sessions),
      (n!"registry", registry)]
    ((fresh noFiles .live).setEnv e)).2

end

end BCRun
