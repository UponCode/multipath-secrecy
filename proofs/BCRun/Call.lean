import BCRun.Prim

set_option autoImplicit false

/-!
Calls: the primitives as an instance of `PyBC.Ops`, and the run of captured code objects by depth.

`prims C run f y` are the primitives inside a frame of the captured function `f`. `run` runs the
code object of any captured function or nested function, with a given meaning of `yield`; `y` is the
meaning of `yield` in this frame. Nothing here knows what a captured function should compute.

* `callF C fuel d` runs the machine for `fuel` instructions in every frame and allows calls nested
  `d` deep. It is computable.
* `call C d` takes the outcome of the machine, however many instructions it needs. `callF_call`
  (`BCRun.Keep`) says that a finished `callF` gives the value of `call`.

Generators. A generator expression runs when a function takes its values: its code object runs with a
`yield` that hands the value over. A function with `@contextmanager` (only `Endpoint._step`) runs to
its `yield` when the `with` block is entered. At the end of the block its code runs again from the
same state, and this time the `yield` gives the state after the block, with `None` or with the
exception of the block. All primitives are functions of the state, so the part before the `yield` is
repeated exactly; the pair of runs is the run of one generator that waits at its `yield`.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Role)

/-- The meaning of `yield v` in a frame. -/
abbrev Yield := V → St → Res St

/-- Run the code object of `f`, or of its nested function `i`: meaning of `yield`, parameters,
closure cells, state. -/
abbrev Runner := Fn → Option Nat → Yield → List V → List V → St → Res St

/-- `yield` in a frame that is no generator. -/
def noYield : Yield := fun _ s => odd "yield" s

section
variable (C : Crypto) (run : Runner)

/-! ### Arguments -/

def dflt : Dflt → V
  | .const c => constVal c
  | .glob x => if x = n!"PILOT_1" then .obj .profile else .obj (.hlp .tokenBytes)

/-- The value of parameter number `i`: positional, by keyword, or the default. -/
def argOf (npos : Nat) (args : List V) (kw : List (Name × V)) (ds : List (Name × Dflt)) (i : Nat)
    (x : Name) : Option V :=
  match (if i < npos then args[i]? else none), kw.lookup x with
  | some v, none => some v
  | none, some v => some v
  | none, none => (ds.lookup x).map dflt
  | some _, some _ => none

/-- Argument binding of a captured function; `none` is a `TypeError`. The name of a keyword is matched out of its pair, so that it
stands without its value: the checker nanoda compares two names at once only in a term without variables (`bindArgs_def`). -/
def bindArgs (m : Meta) (args : List V) (kw : List (Name × V)) : Option (List V) :=
  if args.length ≤ m.npos ∧ kw.all (fun (x, _) => m.params.contains x) then
    (m.params.zipIdx).mapM fun p => argOf m.npos args kw m.defaults p.2 p.1
  else none

/-- `bindArgs` in the usual notation. -/
theorem bindArgs_def (m : Meta) (args : List V) (kw : List (Name × V)) : bindArgs m args kw =
    if args.length ≤ m.npos ∧ kw.all (fun e => m.params.contains e.1) then
      (m.params.zipIdx).mapM fun p => argOf m.npos args kw m.defaults p.2 p.1
    else none := rfl

/-- A call of the function `f` itself, whatever `_guard` has made of its name. `@contextmanager` runs nothing yet. -/
def callRaw (f : Fn) (args : List V) (kw : List (Name × V)) (s : St) : Res St :=
  match bindArgs f.info args kw with
  | none => throwC .TypeError s
  | some vs =>
    match f.info.deco with
    | .manager => (.ok (.obj (.manager f vs)), s)
    | _ => run f none noYield vs [] s

/-- Argument binding of a function with the parameters `ps`, `*args` and `**kwargs`: the values of `ps`, the other positional
arguments, the other keyword arguments. `none` is a `TypeError`: a value of `ps` is missing or given twice. The names are matched as
in `bindArgs` (`bindStar_def`). -/
def bindStar (ps : List Name) (args : List V) (kw : List (Name × V)) : Option (List V × List V × List (Name × V)) :=
  (ps.zipIdx.mapM fun p => argOf ps.length args kw [] p.2 p.1).map fun vs =>
    (vs, args.drop ps.length, kw.filter fun (x, _) => !ps.contains x)

/-- `bindStar` in the usual notation. -/
theorem bindStar_def (ps : List Name) (args : List V) (kw : List (Name × V)) : bindStar ps args kw =
    (ps.zipIdx.mapM fun p => argOf ps.length args kw [] p.2 p.1).map fun vs =>
      (vs, args.drop ps.length, kw.filter fun e => !ps.contains e.1) := rfl

/-- A call of a function with `@_guard`: its name denotes the function `guarded(self, req, *args, **kwargs)` of `_guard`, and the
captured code of `guarded` runs. Its closure cell `operation` holds the function itself. -/
def callGuarded (f : Fn) (args : List V) (kw : List (Name × V)) (s : St) : Res St :=
  match bindStar Fn.guarded.info.params args kw with
  | none => throwC .TypeError s
  | some (vs, rest, more) =>
    run .guarded none noYield (vs ++ [.tup rest, .obj (.ref s.next)]) [.obj (.fixed (.obj (.raw f)))]
      (s.alloc (.dict (more.map fun e => (strV e.1, e.2))))

/-- A call of a captured function by its name in the module or class. -/
def callFn (f : Fn) (args : List V) (kw : List (Name × V)) (s : St) : Res St :=
  match f.info.deco with
  | .guard => callGuarded run f args kw s
  | .star => odd "guarded" s
  | _ => callRaw run f args kw s

/-! ### Values of generators -/

/-- All values that an iteration gives, in order; a generator is run to its end. -/
def collect (v : V) (s : St) : Except V (List V) × St :=
  match v with
  | .obj (.gen f i cells it) =>
    let old := s.out
    match run f (some i) (fun v s => (.ok noneV, s.setOut (v :: s.out))) [it] cells (s.setOut []) with
    | (.ok _, s) => (.ok s.out.reverse, s.setOut old)
    | (.error e, s) => (.error e, s.setOut old)
  | v =>
    match drain s v with
    | some (vs, s) => (.ok vs, s)
    | none => odd "iterate" s

/-- `any` (`stop = true`) and `all` (`stop = false`): the first value with the truth value `stop`
ends the iteration. A generator is then left at its `yield`. -/
def search (stop : Bool) (v : V) (s : St) : Res St :=
  match v with
  | .obj (.gen f i cells it) =>
    let y : Yield := fun v s =>
      match truthV s v with
      | some b => if b = stop then (.error haltV, s.setMode .idle) else (.ok noneV, s)
      | none => odd "truth" s
    match run f (some i) y [it] cells s with
    | (r, s) =>
      match s.mode with
      | .idle => (.ok (boolV stop), s.setMode .live)
      | _ =>
        match r with
        | .ok _ => (.ok (boolV !stop), s)
        | .error e => (.error e, s)
  | v =>
    match drain s v with
    | some (vs, s) =>
      match vs.mapM (truthV s) with
      | some bs => (.ok (boolV (if stop then bs.any id else bs.all id)), s)
      | none => odd "truth" s
    | none => odd "iterate" s

/-! ### Context managers -/

/-- Run a generator with `@contextmanager` to its `yield`. -/
def enterManager (f : Fn) (args : List V) (s : St) : Except V (V × V) × St :=
  let y : Yield := fun v s => (.error haltV, (s.setOut [v]).setMode .idle)
  match run f none y args [] s with
  | (r, t) =>
    match t.mode with
    | .idle =>
      (.ok (.obj (.exitManager f args s.saves.length t.saves.length), t.out.headD noneV),
        {(t.setMode .live).setOut s.out with saves := s.toSnap :: t.saves})
    | _ =>
      match r with
      | .ok _ => throwC .RuntimeError t
      | .error e => (.error e, t)

/-- The state in which the generator was entered: `j` snapshots were there at its `yield`, `k` when
it was entered. -/
def entered (k j : Nat) (s : St) : Option St :=
  match s.saves.drop (s.saves.length - (j + 1)) with
  | x :: rest => some {toSnap := x, saves := rest.drop (rest.length - k)}
  | [] => none

/-- The end of a `with` block over a generator: `how` is the exception of the block, if there is
one. The generator runs again from the state in which it was entered; its `yield` gives the present
state. An exception that leaves it leaves the block. -/
def exitManager (f : Fn) (args : List V) (k j : Nat) (how : Option V) (s : St) : Res St :=
  match entered k j s with
  | none => odd "with" s
  | some s0 =>
    let y : Yield := fun _ t =>
      if t.saves.length = j then
        (match how with | none => .ok noneV | some e => .error e, s)
      else odd "second yield" t
    match gate (run f none y args []) s0 with
    | (.ok _, t) => (.ok (boolV how.isSome), t)
    | r => r

/-- `m.__enter__()`: the bound `__exit__` and the value for `as`. -/
def enterV (m : V) (s : St) : Except V (V × V) × St :=
  match m with
  | .obj (.manager f args) => enterManager run f args s
  | .obj (.txn i) =>
    match beginTxn i s with
    | (.ok _, s) => (.ok (.obj (.exitTxn i), noneV), s)
    | (.error e, s) => (.error e, s)
  | .obj (.closing x) => (.ok (.obj (.exitClosing x), x), s)
  | .obj .newFile => (.ok (.obj .exitFile, m), s)
  | .obj (.ref i) =>
    match s.cell i with
    | some (.inst .Core _) => (.ok (.obj (.exitCore m), m), s)
    | _ => odd "enter" s
  | _ => odd "enter" s

/-- `Core.close`. -/
def closeCoreV (v : V) (s : St) : Res St :=
  match field s v n!"_ep" with
  | some ep => helper C .closeEndpoint [ep] s
  | none => throwC .AttributeError s

/-- A bound `__exit__`, after a normal end (`none`) or with the exception. -/
def exitV (x : Obj) (how : Option V) (s : St) : Res St :=
  let after : Res St → Res St
    | (.ok _, s) => (.ok (boolV false), s)
    | r => r
  match x with
  | .exitManager f args k j => exitManager run f args k j how s
  | .exitTxn i =>
    match how with
    | none => after (commitTxn i s)
    | some _ => (.ok (boolV false), rollback i s)
  | .exitClosing v => after (closeConn v s)
  | .exitCore v => after (closeCoreV C v s)
  | .exitFile => (.ok (boolV false), s)
  | _ => odd "exit" s

/-! ### Calls -/

/-- Join text or bytes. -/
def joinV (isText : Bool) (sep : Nat) (vs : List V) : Option V :=
  let parts := vs.mapM fun v => if isText then textOf v else bytesOf v
  parts.map fun ps => (if isText then textV else bytesV) ((ps.intersperse (decB sep)).flatten)

/-- `C(...)` for a class `C`. -/
def construct (c : Cls) (args : List V) (kw : List (Name × V)) (s : St) : Res St :=
  let object (init : Fn) : Res St :=
    let self : V := .obj (.ref s.next)
    match callFn run init (self :: args) kw (s.alloc (.inst c [])) with
    | (.ok _, s) => (.ok self, s)
    | r => r
  let convert (k : List V → St → Res St) : Res St :=
    match args with
    | [] => k [] s
    | [v] =>
      match collect run v s with
      | (.ok vs, s) => k vs s
      | (.error e, s) => (.error e, s)
    | _ => throwC .TypeError s
  match c with
  | .Core => object .Core_open
  | .Store => object .Endpoint_open
  | .Controller => object .Controller_open
  | c =>
    if !kw.isEmpty then odd "keyword" s else
    if c.under .BaseException then (.ok (.obj (.exc c args)), s) else
    match c, args with
    | .tuple, _ => convert fun vs s => (.ok (.tup vs), s)
    | .list, _ => convert fun vs s => new (.list vs) s
    | .set, _ => convert fun vs s =>
      match distinct [] vs with
      | some vs => new (.set vs) s
      | none => odd "set" s
    | .dict, _ => convert fun vs s =>
      match (rowsOf vs).bind fun rs => (pairUp rs.flatten).bind (dictMake []) with
      | some kvs => new (.dict kvs) s
      | none => odd "dict" s
    | .type, [v] => (.ok (clsV (clsOf s v)), s)
    | .bool, [v] =>
      match truthV s v with
      | some b => (.ok (boolV b), s)
      | none => odd "bool" s
    | .int, [v] =>
      match intOf v with
      | some n => (.ok (intV n), s)
      | none => odd "int" s
    | .bytes, [.lit (.int n)] => (.ok (bytesV (List.replicate n 0)), s)
    | .bytes, [.lit (.bytes n)] => (.ok (.lit (.bytes n)), s)
    | .str, [.obj (.path p)] => (.ok (pathV p), s)
    | .str, [.obj (.exc _ _)] => (.ok (.obj .message), s)
    | .Path, [v] =>
      match placeOf v with
      | some p => (.ok (.obj (.path p)), s)
      | none => odd "Path" s
    | .ToeplitzHash, [.lit (.bytes k), .lit (.int size), .lit (.int width)] =>
      if (decB k).length = size + width then (.ok (.obj (.hash (decB k) size width)), s)
      else throwC .ValueError s
    | c, args =>
      if fieldNames c ≠ [] ∧ args.length = (fieldNames c).length then (.ok (.obj (.inst c args)), s)
      else odd "class" s

/-- A call `f(*args, **kw)`. -/
def callV (f : V) (args : List V) (kw : List (Name × V)) (s : St) : Res St :=
  match f with
  | .obj (.fn f) => callFn run f args kw s
  | .obj (.raw f) => callRaw run f args kw s
  | .obj (.bound f v) => callFn run f (v :: args) kw s
  | .obj (.cls c) => construct run c args kw s
  | .obj (.inner f i cells defaults) =>
    -- a nested function; its missing last arguments have defaults
    match f.info.nested[i]? with
    | some c =>
      let given := args ++ defaults.drop (args.length + defaults.length - c.nargs)
      match kw with
      | [] => if given.length = c.nargs then run f (some i) noYield given cells s else throwC .TypeError s
      | [(x, v)] =>
        -- one keyword for the last parameter
        if c.slots[c.nargs - 1]? = some x ∧ args.length + 1 = c.nargs then
          run f (some i) noYield (args ++ [v]) cells s
        else odd "keyword" s x
      | _ => odd "keyword" s
    | none => odd "nested" s
  | .obj (.hlp .any) =>
    match args, kw with
    | [v], [] => search run true v s
    | _, _ => odd "any" s
  | .obj (.hlp .all) =>
    match args, kw with
    | [v], [] => search run false v s
    | _, _ => odd "all" s
  | .obj (.hlp .connect) =>
    -- `isolation_level=None` always; `uri=True` with a URI only
    match args, kw with
    | [.obj (.uri p b)], [(u, .lit (.bool true)), (x, .lit .none)] =>
      if u = n!"uri" ∧ x = n!"isolation_level" then connectV (.obj (.uri p b)) s else odd "connect" s
    | [.obj (.path p)], [(x, .lit .none)] =>
      if x = n!"isolation_level" then connectV (.obj (.path p)) s else odd "connect" s
    | [.obj (.pathStr p)], [(x, .lit .none)] =>
      if x = n!"isolation_level" then connectV (.obj (.pathStr p)) s else odd "connect" s
    | _, _ => odd "connect" s
  | .obj (.hlp .seedKeys) =>
    match args, kw with
    | [self], [(x, .lit (.bool b))] => if x = n!"issuer" then seedKeysV self b s else odd "_seed_keys" s
    | _, _ => odd "_seed_keys" s
  | .obj (.hlp .ticket) =>
    match args, kw with
    | [self, l, ns, c, k], [] => ticketV C self l ns c k noneV s
    | [self, l, ns, c, k], [(x, who)] => if x = n!"issuer" then ticketV C self l ns c k who s else odd "_ticket" s
    | _, _ => odd "_ticket" s
  | .obj (.hlp .closeCore) =>
    match args, kw with
    | [self], [] => closeCoreV C self s
    | _, _ => odd "close" s
  | .obj (.hlp h) => if kw.isEmpty then helper C h args s else odd "keyword" s
  | .obj (.mth m) =>
    match m, args with
    | .join, [.lit (.str sep), v] =>
      match collect run v s with
      | (.ok vs, s) =>
        match joinV true sep vs with
        | some x => (.ok x, s)
        | none => odd "join" s
      | (.error e, s) => (.error e, s)
    | .join, [.lit (.bytes sep), v] =>
      match collect run v s with
      | (.ok vs, s) =>
        match joinV false sep vs with
        | some x => (.ok x, s)
        | none => odd "join" s
      | (.error e, s) => (.error e, s)
    | .extend, [.obj (.ref i), v] =>
      match collect run v s with
      | (.ok vs, s) =>
        match s.cell i with
        | some (.list xs) => (.ok noneV, s.setCell i (.list (xs ++ vs)))
        | _ => odd "extend" s
      | (.error e, s) => (.error e, s)
    | .executemany, [.obj (.ref i), .lit (.str q), v] =>
      match collect run v s with
      | (.ok vs, s) =>
        match rowsOf vs with
        | some rs => gate (onConn i q (fun p => runMany p q rs)) s
        | none => odd "executemany" s q
      | (.error e, s) => (.error e, s)
    | .mkdir, [.obj (.path .root)] => durably (fun w => .ok w) s
    | m, v :: rest => if kw.isEmpty then methodCall C m v rest s else odd "keyword" s
    | _, [] => odd "method call" s
  | .obj o =>
    -- `__exit__(None, None, None)`
    match args with
    | [.lit .none, .lit .none, .lit .none] => exitV C run o none s
    | _ => odd "call" s
  | _ => odd "call" s

/-! ### The primitives -/

/-- Split the arguments of a call with keywords: the last value is the tuple of their names. -/
def splitKw (vs : List V) : Option (List V × List (Name × V)) :=
  match vs.getLast? with
  | some (.tup ks) =>
    match ks.mapM (fun k => match k with | .lit (.str x) => some x | _ => none) with
    | some xs =>
      let n := vs.length - 1 - xs.length
      some (vs.take n, xs.zip ((vs.drop n).take xs.length))
    | none => none
  | _ => none

/-- Keyword arguments from a dictionary. -/
def kwOf (s : St) (d : V) : Option (List (Name × V)) :=
  match d with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.dict kvs) => kvs.mapM fun e => match e.1 with | .lit (.str x) => some (x, e.2) | _ => none
    | _ => none
  | _ => none

/-- Change the list, set or dictionary in cell `i`. -/
def onList (v : V) (k : Nat → List V → Res St) (s : St) : Res St :=
  match v with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.list vs) => k i vs
    | _ => odd "list" s
  | _ => odd "list" s

variable (f : Fn) (y : Yield)

/-- The primitive `o` of a live process. -/
def opM (o : Op) (vs : List V) (s : St) : Res St :=
  match o, vs with
  | .global x, [] =>
    match globals.lookup x with
    | some v => (.ok v, s)
    | none => odd "global" s x
  | .attr a, [v] => attrV a v s
  | .storeAttr a, [v, o] => storeAttrV a v o s
  | .subscr, [c, k] => subscrV c k s
  | .slice, [v, a, b] => sliceV v a b s
  | .storeSubscr, [v, c, k] => storeSubscrV v c k s
  | .binary o _, [a, b] => binaryV o a b s
  | .compare o, [a, b] => compareV o a b s
  | .iter, [v] =>
    match v with
    | .obj (.gen _ _ _ _) => odd "iter" s
    | v => iterV v s
  | .list, vs => new (.list vs) s
  | .listExtend, [l, v] => onList l (fun i xs =>
      match collect run v s with
      | (.ok ys, s) => (.ok noneV, s.setCell i (.list (xs ++ ys)))
      | (.error e, s) => (.error e, s)) s
  | .listAppend, [l, v] => onList l (fun i xs => (.ok noneV, s.setCell i (.list (xs ++ [v])))) s
  | .listToTuple, [l] => onList l (fun _ xs => (.ok (.tup xs), s)) s
  | .set, vs =>
    match distinct [] vs with
    | some vs => new (.set vs) s
    | none => odd "set" s
  | .setAdd, [.obj (.ref i), v] =>
    match s.cell i with
    | some (.set vs) =>
      match distinct vs [v] with
      | some vs => (.ok noneV, s.setCell i (.set vs))
      | none => odd "set" s
    | _ => odd "set" s
  | .dict, vs =>
    match (pairUp vs).bind (dictMake []) with
    | some kvs => new (.dict kvs) s
    | none => odd "dict" s
  | .mapAdd, [d, k, v] => storeSubscrV v d k s
  | .dictUpdate, [.obj (.ref i), .obj (.ref j)] =>
    match s.cell i, s.cell j with
    | some (.dict a), some (.dict b) =>
      match dictMake a b with
      | some kvs => (.ok noneV, s.setCell i (.dict kvs))
      | none => odd "dict" s
    | _, _ => odd "dict" s
  | .dictMerge, [.obj (.ref i), .obj (.ref j)] =>
    -- `f(.., **d)` without other keywords; CPython raises `TypeError` for a key that is there twice
    match s.cell i, s.cell j with
    | some (.dict []), some (.dict b) => (.ok noneV, s.setCell i (.dict b))
    | _, _ => odd "dict" s
  | .format, [v] =>
    match v with
    | .lit (.str _) => (.ok v, s)
    | _ => odd "format" s
  | .formatSpec, [.lit (.int n), .lit (.str t)] =>
    if t = n!"08x" then (.ok (textV (hexPad 8 n)), s)
    else if t = n!"02x" then (.ok (textV (hexPad 2 n)), s)
    else odd "format" s t
  | .joinStr, vs =>
    match joinV true n!"" vs with
    | some v => (.ok v, s)
    | none => odd "format" s
  | .call, g :: args =>
    match g, args with
    | .obj (.inner g i cells []), [it] =>
      -- a generator expression is called with its first iterator and does not start yet
      if (g.info.nested[i]?.map fun c => c.slots[0]? == some dot0).getD false then
        (.ok (.obj (.gen g i cells it)), s)
      else callV C run (.obj (.inner g i cells [])) [it] [] s
    | g, args => callV C run g args [] s
  | .callKw, g :: vs =>
    match splitKw vs with
    | some (args, kw) => callV C run g args kw s
    | none => odd "keyword" s
  | .callEx, [g, a] =>
    match drain s a with
    | some (args, s) => callV C run g args [] s
    | none => odd "call" s
  | .callEx, [g, a, d] =>
    match kwOf s d, drain s a with
    | some kw, some (args, s) => callV C run g args kw s
    | _, _ => odd "call" s
  | .exitExc, [.obj x, e] => exitV C run x (some e) s
  | .mkFun, [.lit (.code i)] => (.ok (.obj (.inner f i [] [])), s)
  | .setFunAttr k, [.tup vs, .obj (.inner g i cells ds)] =>
    if k = 8 then (.ok (.obj (.inner g i vs ds)), s)
    else if k = 1 then (.ok (.obj (.inner g i cells vs)), s)
    else odd "function" s
  | .raise, [] => throwC .RuntimeError s
  | .raise, e :: _ =>
    match e with
    | .obj (.exc _ _) => (.ok e, s)
    | .obj (.cls c) => if c.under .BaseException then (.ok (excV c), s) else throwC .TypeError s
    | _ => odd "raise" s
  | .unbound _, [] => (.ok (excV .NameError), s)
  | .stopIter, [e] => (.ok e, s)
  | .yield, [v] => y v s
  | _, _ => odd "operation" s

def testM (t : Test) (vs : List V) (s : St) : Except V Bool × St :=
  match t, vs with
  | .truth, [v] =>
    match truthV s v with
    | some b => (.ok b, s)
    | none => odd "truth" s
  | .contains, [x, c] => containsV x c s
  | .excMatch, [e, t] => excMatchV e t s
  | _, _ => odd "test" s

/-- Unpacking of anything but a tuple of the right length. -/
def unpackM (before : Nat) (after : Option Nat) (v : V) (s : St) : Except V (Nat → V) × St :=
  match elems s v with
  | none => match v with
    | .lit .none => throwC .TypeError s
    | _ => odd "unpack" s
  | some vs =>
    match after with
    | none => if vs.length = before then (.ok fun i => (vs[i]?).getD noneV, s) else throwC .ValueError s
    | some k =>
      if vs.length < before + k then throwC .ValueError s
      else
        let mid := (vs.drop before).take (vs.length - before - k)
        (.ok fun i => if i < before then (vs[i]?).getD noneV
          else if i = before then .obj (.ref s.next)
          else (vs[vs.length - k + (i - before - 1)]?).getD noneV, s.alloc (.list mid))

/-- The primitives of a frame of the captured function `f` with the meaning `y` of its `yield`. -/
def prims : Ops Obj St where
  op o vs _ s := gate (opM C run f y o vs) s
  test t vs _ s := gate (testM t vs) s
  next v _ s := gate (nextV v) s
  method a v _ s := gate (methodV a v) s
  enter v _ s := gate (enterV run v) s
  unpack n a v _ s := gate (unpackM n a v) s
  same := sameV
  newCell v s := if s.mode.isLive then (.obj (.ref s.next), s.alloc (.var v)) else (haltV, s)
  cellGet c s := match c with
    | .obj (.ref i) => match s.cell i with
      | some (.var v) => v
      | _ => none
    | .obj (.fixed v) => some v
    | _ => none
  cellSet c v s := match c with
    | .obj (.ref i) => if s.mode.isLive then s.setCell i (.var v) else s
    | _ => s
end

/-! ### The run of code objects -/

/-- The captured code objects. -/
def codeOf (f : Fn) : Option Nat → Option Code
  | none => some f.info.code
  | some i => f.info.nested[i]?

def give : Outcome Obj → St → Res St
  | .ret v, s => (.ok v, s)
  | .exc e, s => (.error e, s)

/-- No outcome: the run has no meaning from here on. -/
def lostRun (w : Wrong) (s : St) : Res St :=
  match s.mode with
  | .live => (.error haltV, s.setMode (.wrong w))
  | _ => (.error haltV, s)

/-- At most `n` instructions; the run stops at its outcome. -/
def runTo (O : Ops Obj St) (c : Code) : Nat → Cfg Nat Obj St → Cfg Nat Obj St
  | 0, r => r
  | n + 1, .run pc d => runTo O c n (c.step O (.run pc d))
  | _ + 1, r => r

/-- Run a code object with `fuel` instructions for every frame and calls nested at most `d` deep. -/
def callF (C : Crypto) (fuel : Nat) : Nat → Runner
  | 0 => fun _ _ _ _ _ s => lostRun .depth s
  | d + 1 => fun f i y args cells s =>
    match codeOf f i with
    | none => lostRun (.noMeaning "code" 0) s
    | some c =>
      match runTo (prims C (callF C fuel d) f y) c fuel (c.start args cells s) with
      | .done o t => give o t
      | _ => lostRun .diverges s

open Classical in
/-- Run a code object to its end, with calls nested at most `d` deep. The outcome of the machine is
unique (`call_done` in `BCRun.Facts`); if there is none, the run is reported as `diverges`. -/
noncomputable def call (C : Crypto) : Nat → Runner
  | 0 => fun _ _ _ _ _ s => lostRun .depth s
  | d + 1 => fun f i y args cells s =>
    match codeOf f i with
    | none => lostRun (.noMeaning "code" 0) s
    | some c =>
      if h : ∃ r : Outcome Obj × St, ∃ n, c.run (prims C (call C d) f y) args cells s n = .done r.1 r.2 then
        give h.choose.1 h.choose.2
      else lostRun .diverges s

end BCRun
