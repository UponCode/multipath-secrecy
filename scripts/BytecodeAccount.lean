import Lean
import BCRun.Final.Histories
import BCRun.Constants

set_option autoImplicit false

/-!
Facts for `scripts/bytecode_account.py`, one per line, fields separated by tabs. They are read from the built
modules: the constructors of the types of primitives, the tables of names, the texts of the statements, the
theorems about code objects, and which of them the theorems about histories depend on. Nothing here is part of a
proof.
-/
open Lean BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream (Host.World)

namespace Account

def text (x : Nat) : String := String.ofList ((decB x).map fun b => Char.ofNat b.toNat)
def last (s : String) : String := (s.splitOn ".").getLastD s
def short {A : Type} [Repr A] (a : A) : String := last (reprStr a)

/-- A value of a table. -/
def showV : V → String
  | .lit .none => "none"
  | .lit (.bool b) => s!"bool {b}"
  | .lit (.int n) => s!"int {n}"
  | .lit (.str n) => s!"str {text n}"
  | .lit (.bytes n) => s!"bytes {text n}"
  | .obj (.cls c) => s!"cls {short c}"
  | .obj (.mod x) => s!"mod {text x}"
  | .obj (.hlp h) => s!"hlp {short h}"
  | .obj (.mth m) => s!"mth {short m}"
  | .obj (.fn f) => s!"fn {short f}"
  | .obj .pilot6 => "pilot6"
  | .obj .profile => "profile"
  | _ => "other"

def row (xs : List String) : CoreM Unit := IO.println ("\t".intercalate xs)

def ctors (label : String) (n : Lean.Name) : CoreM Unit := do
  let .inductInfo i ← getConstInfo n | throwError "{n}"
  for c in i.ctors do row ["CTOR", label, c.getString!]

/-- All constants that a constant needs, at any distance. -/
partial def reach (env : Environment) (todo : List Lean.Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then reach env rest seen else
    match env.find? n with
    | none => reach env rest seen
    | some c => reach env (c.getUsedConstantsAsSet.toList ++ rest) (seen.insert n)

def classes : List Cls :=
  [.other, .NoneType, .type, .int, .bool, .str, .bytes, .tuple, .list, .set, .dict, .function,
   .BaseException, .Exception, .GeneratorExit, .ValueError, .TypeError, .RuntimeError, .LookupError, .IndexError,
   .KeyError, .AttributeError, .OverflowError, .NameError, .OSError, .PermissionError, .FileExistsError,
   .FileNotFoundError, .SqlError, .SqlOperational, .SqlIntegrity, .SqlProgramming, .SessionLimit, .SessionClosed,
   .NotReady, .Profile, .Material, .RoundFrames, .StreamPosition, .Fence, .LocalRequest, .LocalBatch, .Request,
   .Core, .Store, .Controller, .ToeplitzHash, .MatrixHash, .Path]

theorem classes_all (c : Cls) : c ∈ classes := by cases c <;> decide

def tables : CoreM Unit := do
  ctors "Hlp" ``Hlp; ctors "Mth" ``Mth; ctors "Cls" ``Cls; ctors "Op" ``PyBC.Op; ctors "Test" ``PyBC.Test
  ctors "BinOp" ``PyBC.BinOp; ctors "CmpOp" ``PyBC.CmpOp; ctors "Obj" ``Obj; ctors "Cell" ``Cell
  ctors "Mode" ``Mode; ctors "Wrong" ``Wrong; ctors "Deco" ``PyBC.Gen.Deco; ctors "Fn" ``PyBC.Gen.Fn
  ctors "Fault" ``Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fault
  ctors "Command" ``Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Command
  ctors "Ops" ``PyBC.Ops
  for f in getStructureFields (← getEnv) ``PyBC.Ops do row ["OPS", f.getString!]
  for x in ["World", "Store", "Device", "Opening", "Handover", "Policy", "SiteRow"] do
    for f in getStructureFields (← getEnv) (``Host.World |>.getPrefix.str x) do row ["FIELD", x, f.getString!]
  for (x, v) in globals do row ["GLOBAL", text x, showV v]
  for ((m, a), v) in moduleAttrs do row ["MODATTR", text m, text a, showV v]
  for (a, m) in builtinMethods do row ["BUILTIN", text a, short m]
  for (a, v) in pilot6Attrs do row ["PILOT6", text a, showV v]
  for (d, xs) in constDicts do for (k, v) in xs do row ["DICT", text d, text k, showV v]
  for c in classes do
    for (a, o) in classMethods c do row ["METHOD", short c, text a, showV (.obj o)]
    if fieldNames c ≠ [] then row ("FIELDS" :: short c :: (fieldNames c).map text)
    for d in classes do if c.under d then row ["UNDER", short c, short d]
  for (q, _) in storeTable do row ["SQL", "store", "execute", text q]
  for (q, _) in storeMany do row ["SQL", "store", "executemany", text q]
  for (q, _) in policyTable do row ["SQL", "policy", "execute", text q]
  for (q, _) in siteTable do row ["SQL", "site", "execute", text q]
  for (q, _) in siteMany do row ["SQL", "site", "executemany", text q]
  row ["SQL", "store", "execute", text createConfig]
  row ["SQL", "policy", "execute", text createBinding]
  row ["SQL", "policy", "execute", text insertBinding]
  for q in [n!"PRAGMA synchronous=FULL", n!"PRAGMA secure_delete=ON"] do
    unless isPragma q do throwError "pragma"
    row ["SQL", "any", "execute", text q]
  for (f, name) in PyBC.Gen.Fn.all do
    row ["DECO", name, short f, last (reprStr (match f.info.deco with
      | .plain => 0 | .guard => 1 | .manager => 2 | .classmethod => 3 | .staticmethod => 4 | .init => 5 | .star => 6 : Nat)),
      toString f.info.nested.length]

/-- The code objects that an expression runs: a captured function followed by `none`, by `some i`, or by its
arguments. -/
partial def runs (e : Expr) (acc : List String) : List String :=
  let args := e.getAppArgs.toList
  let rec here : List Expr → List String → List String
    | .const n _ :: rest, acc =>
      if n.getPrefix == ``PyBC.Gen.Fn then
        let i := match rest with
          | b :: _ => if b.isAppOf ``Option.some then (b.appArg!.nat?.orElse fun _ => b.appArg!.rawNatLit?) else none
          | _ => none
        let x := match i with | some i => s!"{n.getString!}_{i}" | none => n.getString!
        here rest (if acc.contains x then acc else acc ++ [x])
      else here rest acc
    | a :: rest, acc => here rest (runs a acc)
    | [], acc => acc
  match e with
  | .app .. => here args (if e.getAppFn.isConst then acc else runs e.getAppFn acc)
  | .lam _ t b _ | .forallE _ t b _ => runs b (runs t acc)
  | .letE _ t v b _ => runs b (runs v (runs t acc))
  | .mdata _ b | .proj _ _ b => runs b acc
  | _ => acc

def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | .mdata _ b => conclusion b
  | e => e

/-- The declaration that the user has written. -/
partial def owner (n : Lean.Name) : Lean.Name := if n.isInternalDetail then owner n.getPrefix else n

def theorems : CoreM Unit := do
  let env ← getEnv
  let roots := [``BCRun.Final.all_histories, ``BCRun.Final.never_wrong]
  let seen := reach env roots {}
  for r in roots do
    row ["ROOT", toString r, " ".intercalate ((← collectAxioms r).toList.map toString)]
  for n in [``guarded_run, ``guard_call, ``globals_held, ``pilot6_held, ``pilot6_plain, ``dicts_held, ``dicts_named] do
    row ["THEOREM", n.getString!, toString (seen.contains n), " ".intercalate ((← collectAxioms n).toList.map toString)]
  let isThm (n : Lean.Name) : Bool := match env.find? n with | some (.thmInfo _) => true | _ => false
  let mut same : NameSet := {}
  for (n, c) in env.constants.map₁.toList do
    if let .thmInfo t := c then
      if t.type.isAppOfArity ``PyBC.SameRuns 3 then
        let a := t.type.getAppArgs
        if a[0]!.isConst && a[2]!.isConst then
          same := same.insert n
          row ["SAME", n.getString!, a[0]!.constName!.getString!, a[2]!.constName!.getString!, toString (seen.contains n)]
  -- every declaration of `BCRun` with the constants of its text
  let mut uses : Array (Lean.Name × NameSet) := #[]
  for (n, c) in env.constants.map₁.toList do
    let some m := env.getModuleIdxFor? n | continue
    if (env.header.moduleNames[m.toNat]!).getRoot == `BCRun then uses := uses.push (owner n, c.getUsedConstantsAsSet)
    if let .thmInfo t := c then
      if !n.isInternalDetail && n.getString!.startsWith "raw_" then
        row (["RAW", n.getString!, toString env.header.moduleNames[m.toNat]!, toString (seen.contains n)] ++
          runs (conclusion t.type) [])
  let users (u : Lean.Name) : List Lean.Name :=
    (uses.foldl (fun (s : NameSet) (n, us) => if us.contains u && n != u then s.insert n else s) {}).toList
  for u in same.toList do
    let direct := users u
    let through := (direct.filter fun n => !isThm n).flatMap users
    for (kind, ns) in [("direct", direct), ("through", through)] do
      for n in ns.eraseDups do
        row ["USER", u.getString!, kind, n.replacePrefix `BCRun .anonymous |>.toString,
          if isThm n then "theorem" else "definition", toString (seen.contains n)]

/-- What the run of the bytecode takes from the model of the translation: definitions and types of modules other
than `BCRun` and `PyBC`. -/
def shared : CoreM Unit := do
  let env ← getEnv
  for x in (reach env [``call, ``callF, ``step, ``boot, ``history] {}).toList do
    let m := ((env.getModuleIdxFor? x).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
    if [`Init, `Std, `Lean, `BCRun, `PyBC].contains m.getRoot || x.isInternalDetail || env.isProjectionFn x then continue
    match env.find? x with
    | some (.defnInfo _) => row ["SHARED", "function", toString m, toString x]
    | some (.inductInfo _) => row ["SHARED", "type", toString m, toString x]
    | some (.opaqueInfo _) | some (.axiomInfo _) => row ["SHARED", "opaque", toString m, toString x]
    | _ => pure ()

end Account

#eval Account.tables
#eval Account.theorems
#eval Account.shared
