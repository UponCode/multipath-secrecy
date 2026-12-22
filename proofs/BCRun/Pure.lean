import Lean
import BCRun.End

set_option autoImplicit false

/-!
What the run of the bytecode is made of. The build of this module fails if a definition that `call`,
`step`, `boot`, `history` or `score` depends on, at any distance, comes from the translated
controller (`HostSource`), from the semantics of the parsed trees (`Python.*`), or from the raw trees
of the captured functions. So the run cannot take the answer of a function of the program from any of
them. Values of theorems are not followed: a definition does not compute with a proof.

The run does share definitions with the runtime of the translation: the types of the disk and of the
results, and the ten functions in `sharedFunctions`. What they say is the same on both sides by
definition, so no theorem about the two sides would notice an error in them: what the disk is
(`World`), how a failure is taken from the surroundings (`Env.fault`), what a rolled back transaction
restores (`Part.restore`), the empty store and the empty handle, and six functions on bytes and tables.
The build prints both lists and fails if the second one is not the list below.
-/
namespace BCRun.Pure
open Lean Elab Command Meta
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The constants in the types and values of the definitions that `roots` depend on. -/
def closure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let x := todo.headD .anonymous
    todo := todo.drop 1
    if seen.contains x then continue
    seen := seen.insert x
    if let some info := env.find? x then
      let used := match info with
        | .thmInfo t => t.type.getUsedConstants
        | i => i.type.getUsedConstants ++ (i.value?.map (·.getUsedConstants)).getD #[]
      let used := match info with
        | .inductInfo i => used ++ i.ctors.toArray
        | _ => used
      todo := used.toList.filter (!seen.contains ·) ++ todo
  return seen

/-- Modules whose definitions must not occur. -/
def forbiddenModule (m : Name) : Bool :=
  m == `HostSource || m.getRoot == `Python

/-- Definitions that must not occur, wherever they are: the evaluator and the captured trees. -/
def forbiddenName (x : Name) : Bool :=
  x == ``PyBC.Src.run || x == ``PyBC.Src.eval || x == ``PyBC.evalE || x == ``PyBC.evalSs ||
    (x.getPrefix == `PyBC.Gen &&
      ["_src", "_body", "_elt", "_gens"].any fun t => x.getString!.endsWith t)

/-- The machine and its histories, for any functions `Crypto` and any peer. -/
def machine : List Name :=
  [``BCRun.callF, ``BCRun.call, ``BCRun.step, ``BCRun.provisioned, ``BCRun.boot, ``BCRun.history,
   ``BCRun.drive, ``BCRun.stepEnd, ``BCRun.bootEnd, ``BCRun.commandEnds, ``BCRun.driveEnds]

/-- The runs with the functions of profile 6, and the score of the client in the experiment. -/
def experiments : List Name := [``BCRun.online, ``BCRun.onlineEnds, ``BCRun.network, ``BCRun.score]

def roots : List Name := machine ++ experiments

/-- The functions that the machine and its histories share with the runtime of the translation. -/
def sharedFunctions : List Name :=
  [``Host.Env.fault, ``Host.Part.restore, ``Host.New.blank, ``Host.Handle.blank, ``Host.put, ``Host.dictGet,
   ``Host.dictPop, ``Host.long, ``Host.number, ``Host.xorBytes]

def moduleOf (env : Environment) (x : Name) : Name :=
  ((env.getModuleIdxFor? x).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous

def isInstance (env : Environment) (x : Name) : Bool := (instanceExtension.getState env).instanceNames.contains x

/-- The types and the functions that `roots` depend on and that are defined neither for the bytecode nor in the library of Lean.
Instances, fields and what Lean makes for a type (recursors, ..) are left out. -/
def shared (roots : List Name) : MetaM (List Name × List Name) := do
  let env ← getEnv
  let mut types := []
  let mut functions := []
  for x in (closure env roots).toList do
    if [`BCRun, `PyBC, `Init, `Std, `Lean].contains (moduleOf env x).getRoot then continue
    if x.isInternalDetail || isAuxRecursor env x || env.isProjectionFn x || x.getString! == "ctorIdx" then continue
    if isInstance env x || isInstance env x.getPrefix then continue
    match env.find? x with
    | some (.inductInfo _) => types := x :: types
    | some (.defnInfo i) =>
      if ← forallTelescopeReducing i.type fun _ r => return r.isSort then types := x :: types else functions := x :: functions
    | some (.opaqueInfo _) | some (.axiomInfo _) => functions := x :: functions
    | _ => pure ()
  return (types.mergeSort (·.toString ≤ ·.toString), functions.mergeSort (·.toString ≤ ·.toString))

/-- Names without the long prefix of the project. -/
def show_ (xs : List Name) : String :=
  ", ".intercalate (xs.map fun x => (x.replacePrefix `Retry.Renewal.Onward.Lifetime.Transition.Stream .anonymous).toString)

elab "#check_pure" : command => do
  let env ← getEnv
  for r in roots do
    let used := (closure env [r]).toList
    let bad := used.filter fun x => forbiddenModule (moduleOf env x) || forbiddenName x
    unless bad.isEmpty do throwError "{r} depends on {bad.take 5}"
  let codes := (closure env roots).toList.filter fun x =>
    x.getPrefix == `PyBC.Gen && x.getString!.endsWith "_code"
  unless codes.length = 110 do throwError "{codes.length} captured code objects instead of 110"
  let (types, functions) ← liftTermElabM (shared machine)
  let known := sharedFunctions.mergeSort (·.toString ≤ ·.toString)
  unless functions = known do throwError "the run shares these functions with the translation: {functions}\nin the list: {known}"
  let (_, more) ← liftTermElabM (shared roots)
  let more := more.filter fun x => !functions.contains x
  logInfo m!"The run of the bytecode uses 110 captured code objects, no function of `HostSource` or `Python.*`, and no tree.\n{
    ""}With the runtime of the translation the machine and its histories share {functions.length} functions: {show_ functions}.\n{
    ""}And these {types.length} types: {show_ types}.\n{
    ""}`online`, `network` and `score` also use {more.length} functions of the experiment: the functions of profile 6, the fixed client{
    ""} and the network log."

#check_pure

end BCRun.Pure
