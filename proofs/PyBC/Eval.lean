/-
Source semantics: an evaluator of the raw tree over uninterpreted primitive operations.

What is fixed and what is open.

* `Ops X S` is a parameter. `X` is any type of objects, `S` any type of external states (heap,
  globals, database, files, clock, other generators ...). Every primitive is a total function of
  its arguments, of the exception being handled in this frame (`cur`, what `sys.exception()` and
  implicit `__context__` see) and of the external state; it returns a value or raises, and returns
  the new external state. So primitives are deterministic in the external state; an oracle for
  anything that varies can be a part of the state.
* Fixed facts about values (`Val`): `None`, `True`, `False` are known values, truth testing them
  and `is None` are pure; `+`, `*`, `**` on two integer literals (also when they come through
  variables) give the exact integer as a literal, without an effect: CPython folds such literal
  expressions, and at run time `+`, `*`, `**` of two non-negative ints are exact and have no side
  effect; a tuple made by a tuple display or a constant tuple is known by its elements,
  making it and unpacking it to the right number of targets have no effect. All other behaviour is
  open, `is` between other values included; since a tuple is known only by its elements, `is`
  cannot tell two equal tuples apart.
* Reading, writing and deleting a plain local variable does not touch the external state. In
  particular dropping the last reference to an object has no effect (no finalizer runs then).
  A variable captured by a nested function lives in a cell, which is read and written by
  primitives, because the nested function can be run by any later primitive.
* No asynchronous exception occurs (signals, `KeyboardInterrupt`, memory or recursion limits of
  this frame), and tracebacks and line numbers are not modelled.
* A `yield` is a primitive: the outside world gets the value, runs, and either sends a value or
  throws an exception (`GeneratorExit` for `close`). A generator that is never resumed nor closed
  is not modelled.

`none` is not a Python outcome. It means that the evaluator ran out of its loop budget `n`
(each `for` gets `n` rounds) or that the tree has a form without a meaning here: a malformed
tree, a `return` that leaves an `except` body or a `try` with `finally`, a store to a global
name, a starred argument in a set display, a comprehension without a named target. The final
theorem says that a run that gives `none` for every `n` corresponds to a machine run that never
ends, so `none` never counts as an outcome.

Where the language reference leaves open which primitive operations happen, or CPython departs from
its plain reading, the evaluator follows CPython 3.13.14:

* In a condition the operands of `not`, `and`, `or`, chained comparisons and `if`-expressions are
  tested once; the truth value of the whole is not asked again. As a value, `a and b` tests `a`.
* `v.a(...)` looks up a method (`Ops.method`), unless `v` is a name that the module imports; then,
  and wherever `v.a` is not called at once, it is the attribute primitive.
* Every iterable of a comprehension or generator expression goes through `iter` twice.
* A list display of three or more literals extends an empty list by a tuple. Displays and calls
  with stars build a list step by step and turn it into a tuple; a single starred argument is
  passed as it is. Keywords of a call with stars are first put into a dictionary. A dictionary
  display with more than 16 entries is built step by step.
* Entering a context manager, with the look-up of both methods, is one primitive.
* Variables captured by nested functions move to new cells when the function starts, parameters
  first; the closure of a nested function lists its cells in alphabetical order of the names.
* A function object is made by the primitives `mkFun` and `setFunAttr`; its code object is known by
  its number, and the runs of that code object are the subject of its own theorem.
* Reading or deleting an unbound variable raises what the primitive `unbound` gives.
-/
import PyBC.Syntax
set_option autoImplicit false
namespace PyBC

/-- Values: a literal, a tuple known by its elements, or an opaque object. -/
inductive Val (X : Type)
  | lit (c : Const)
  | tup (vs : List (Val X))
  | obj (x : X)

mutual
def constVal {X : Type} : Const → Val X
  | .tuple cs => .tup (constVals cs)
  | .none => .lit .none
  | .bool b => .lit (.bool b)
  | .int n => .lit (.int n)
  | .str n => .lit (.str n)
  | .bytes n => .lit (.bytes n)
  | .code i => .lit (.code i)
def constVals {X : Type} : Consts → List (Val X)
  | .nil => []
  | .cons c cs => constVal c :: constVals cs
end

/-- Primitive operations that return a value. The arguments are listed in evaluation order. -/
inductive Op
  /-- read a global or built-in name; no arguments -/
  | global (x : Name)
  | attr (a : Name)
  /-- value, owner; the result is dropped -/
  | storeAttr (a : Name)
  /-- container, index -/
  | subscr
  /-- container, start, stop -/
  | slice
  /-- value, container, index; the result is dropped -/
  | storeSubscr
  | binary (o : BinOp) (inplace : Bool)
  /-- rich comparisons only -/
  | compare (o : CmpOp)
  | iter
  | list
  /-- list, iterable; the result is dropped, as for the next ones that change a container -/
  | listExtend
  | listAppend
  | listToTuple
  | set
  | setAdd
  /-- key, value, key, value, ... -/
  | dict
  | mapAdd
  | dictUpdate
  /-- dictionary, mapping: the keyword arguments `**m` of a call. The evaluator never asks it; the machine does. -/
  | dictMerge
  | format
  | formatSpec
  | joinStr
  /-- callable, arguments -/
  | call
  /-- callable, positional arguments, keyword values, tuple of keyword names -/
  | callKw
  /-- callable, argument tuple or iterable, keyword dictionary if there is one -/
  | callEx
  /-- the `__exit__` method and the exception it is called with -/
  | exitExc
  /-- make a function from a code object -/
  | mkFun
  /-- attach defaults (1) or closure (8): attribute value, function -/
  | setFunAttr (k : Nat)
  /-- the exception object that `raise e` or `raise e from c` raises -/
  | raise
  /-- the exception object for reading or deleting an unbound variable -/
  | unbound (x : Name)
  /-- what an exception that leaves a generator body becomes (PEP 479) -/
  | stopIter
  | yield

/-- Primitive operations that return a truth value. -/
inductive Test
  /-- `bool(x)` -/
  | truth
  /-- `item in container`: item, container -/
  | contains
  /-- does this exception match this `except` expression: exception, expression -/
  | excMatch

structure Ops (X S : Type) where
  op : Op → List (Val X) → Option (Val X) → S → Except (Val X) (Val X) × S
  test : Test → List (Val X) → Option (Val X) → S → Except (Val X) Bool × S
  /-- next element of an iterator; `none` when it is exhausted -/
  next : Val X → Option (Val X) → S → Except (Val X) (Option (Val X)) × S
  /-- attribute lookup for a method call: the callable, and `self` if it is still to be passed.
      (Taking `(getattr(v, a), none)` for every `v` gives the plain reading of `v.a(...)`.) -/
  method : Name → Val X → Option (Val X) → S → Except (Val X) (Val X × Option (Val X)) × S
  /-- enter a context manager: its bound `__exit__` and the result of `__enter__` -/
  enter : Val X → Option (Val X) → S → Except (Val X) (Val X × Val X) × S
  /-- unpack an iterable to `before` targets, or to `before`, a list, and `after` targets;
      the function gives the value of each target -/
  unpack : Nat → Option Nat → Val X → Option (Val X) → S → Except (Val X) (Nat → Val X) × S
  /-- object identity, except when one side is `None` -/
  same : Val X → Val X → Bool
  newCell : Option (Val X) → S → Val X × S
  cellGet : Val X → S → Option (Val X)
  cellSet : Val X → Option (Val X) → S → S

variable {X S : Type}

abbrev Env (X : Type) := Name → Option (Val X)

def Env.set (L : Env X) (x : Name) (v : Option (Val X)) : Env X :=
  fun y => if y = x then v else L y

/-- Expression level computations: they do not change local variables. -/
def EM (X S A : Type) := S → Option (Except (Val X) A × S)

instance : Monad (EM X S) where
  pure a := fun s => some (.ok a, s)
  bind m f := fun s =>
    match m s with
    | none => none
    | some (.error e, s) => some (.error e, s)
    | some (.ok a, s) => f a s

def EM.throw {A : Type} (e : Val X) : EM X S A := fun s => some (.error e, s)
def EM.stop {A : Type} : EM X S A := fun _ => none
/-- A primitive as a computation. -/
def prim {A : Type} (f : S → Except (Val X) A × S) : EM X S A := fun s => some (f s)

/-- Statement level computations: they thread the local variables. -/
def SM (X S A : Type) := Env X → S → Option (Except (Val X) A × Env X × S)

instance : Monad (SM X S) where
  pure a := fun L s => some (.ok a, L, s)
  bind m f := fun L s =>
    match m L s with
    | none => none
    | some (.error e, L, s) => some (.error e, L, s)
    | some (.ok a, L, s) => f a L s

def SM.throw {A : Type} (e : Val X) : SM X S A := fun L s => some (.error e, L, s)
def SM.stop {A : Type} : SM X S A := fun _ _ => none

/-- An expression level computation that reads the local variables. -/
def lift {A : Type} (m : Env X → EM X S A) : SM X S A := fun L s =>
  match m L s with
  | none => none
  | some (r, s) => some (r, L, s)

/-- How a statement ends, if not by an exception. -/
inductive Flow (X : Type)
  | go
  | ret (v : Val X)

namespace Ops
variable (O : Ops X S)

def intLits : List (Val X) → Option (Nat × Nat)
  | [.lit (.int a), .lit (.int b)] => some (a, b)
  | _ => none

/-- `O.op`, except for exact arithmetic on two integer literals. -/
def opc (o : Op) (args : List (Val X)) (cur : Option (Val X)) (s : S) :
    Except (Val X) (Val X) × S :=
  match o, intLits args with
  | .binary b false, some (x, y) =>
    match foldInt b x y with
    | some z => (.ok (.lit (.int z)), s)
    | none => O.op o args cur s
  | _, _ => O.op o args cur s

def call (o : Op) (args : List (Val X)) (cur : Option (Val X)) : EM X S (Val X) :=
  prim (O.opc o args cur)

/-- Truth value; pure for `None`, `True`, `False`. -/
def truthOf (v : Val X) (cur : Option (Val X)) (s : S) : Except (Val X) Bool × S :=
  match v with
  | .lit .none => (.ok false, s)
  | .lit (.bool b) => (.ok b, s)
  | v => O.test .truth [v] cur s

def truth (v : Val X) (cur : Option (Val X)) : EM X S Bool := prim (O.truthOf v cur)

def isNone : Val X → Bool
  | .lit .none => true
  | _ => false

/-- Object identity. -/
def is_ (a b : Val X) : Bool :=
  if isNone a then isNone b else if isNone b then false else O.same a b

/-- Unpacking; pure for a tuple of known elements that has the right length. -/
def unpackOf (before : Nat) (after : Option Nat) (v : Val X) (cur : Option (Val X)) (s : S) :
    Except (Val X) (Nat → Val X) × S :=
  match v, after with
  | .tup vs, none =>
    if vs.length = before then (.ok fun i => vs[i]?.getD (.lit .none), s)
    else O.unpack before after v cur s
  | v, after => O.unpack before after v cur s

/-- Raising: the primitive makes the exception object, or fails with another exception. -/
def raise {A : Type} (o : Op) (args : List (Val X)) (cur : Option (Val X)) : EM X S A := fun s =>
  match O.opc o args cur s with
  | (.ok e, s) => some (.error e, s)
  | (.error e, s) => some (.error e, s)

def loadName (sc : Scope) (x : Name) (L : Env X) (cur : Option (Val X)) : EM X S (Val X) :=
  match sc.kind x with
  | .fast => match L x with
    | some v => pure v
    | none => O.raise (.unbound x) [] cur
  | .cell => match L x with
    | some c => fun s => match O.cellGet c s with
      | some v => some (.ok v, s)
      | none => O.raise (.unbound x) [] cur s
    | none => O.raise (.unbound x) [] cur
  | .global => O.call (.global x) [] cur

/-- Binding (`some v`) or unbinding (`none`) a name; no Python code runs. -/
def bindName (sc : Scope) (x : Name) (v : Option (Val X)) (cur : Option (Val X)) :
    SM X S Unit := fun L s =>
  match sc.kind x with
  | .fast => some (.ok (), L.set x v, s)
  | .cell => match L x with
    | some c => some (.ok (), L, O.cellSet c v s)
    | none => lift (fun _ => O.raise (.unbound x) [] cur) L s
  | .global => none

/-- One comparison. -/
def cmp (o : CmpOp) (l r : Val X) (cur : Option (Val X)) : EM X S (Val X) :=
  match o with
  | .is => pure (.lit (.bool (O.is_ l r)))
  | .isNot => pure (.lit (.bool (!O.is_ l r)))
  | .isIn => do
    let b ← prim (O.test .contains [l, r] cur)
    pure (.lit (.bool b))
  | .notIn => do
    let b ← prim (O.test .contains [l, r] cur)
    pure (.lit (.bool (!b)))
  | o => O.call (.compare o) [l, r] cur

/-- `for`: ask the iterator, run the body, repeat, at most `n` rounds. -/
def loop (cur : Option (Val X)) (it : Val X) (body : Val X → SM X S (Flow X)) :
    Nat → SM X S (Flow X)
  | 0 => SM.stop
  | n + 1 => do
    match ← lift fun _ => prim (O.next it cur) with
    | none => pure .go
    | some v =>
      match ← body v with
      | .ret r => pure (.ret r)
      | .go => loop cur it body n

/-- The end of a `with` block. `x` is the bound `__exit__`. After a normal end or a `return` it
    is called with three `None`. After an exception it is called with the exception, while that
    exception is being handled; a true result swallows the exception. -/
def withExit (cur : Option (Val X)) (x : Val X) (m : SM X S (Flow X)) : SM X S (Flow X) :=
  fun L s =>
    match m L s with
    | none => none
    | some (.ok fl, L, s) =>
      (do let _ ← lift fun _ => O.call .call [x, .lit .none, .lit .none, .lit .none] cur
          pure fl : SM X S (Flow X)) L s
    | some (.error e, L, s) =>
      (do let r ← lift fun _ => O.call .exitExc [x, e] (some e)
          if ← lift fun _ => O.truth r (some e) then pure .go else SM.throw e :
        SM X S (Flow X)) L s

/-- `except E as x: body`: `x` is unbound when the body ends in any way. If `x` is not a plain
    local variable, the clause is refused. -/
def bindFor (sc : Scope) (x : Name) (e : Val X) (m : SM X S (Flow X)) :
    SM X S (Flow X) :=
  match sc.kind x with
  | .fast => do
    O.bindName sc x (some e) (some e)
    fun L s =>
      match m L s with
      | none => none
      | some (r, L, s) => some (r, L.set x none, s)
  | _ => SM.stop

end Ops

/-- `try m except: h, else: els`. The `else` part is not protected. -/
def tryExcept (m : SM X S (Flow X)) (h : Val X → SM X S (Flow X)) (els : SM X S (Flow X)) :
    SM X S (Flow X) := fun L s =>
  match m L s with
  | none => none
  | some (.error e, L, s) => h e L s
  | some (.ok .go, L, s) => els L s
  | some (.ok (.ret v), L, s) => some (.ok (.ret v), L, s)

/-- A `return` that would leave this block has no meaning here. -/
def noRet (m : SM X S (Flow X)) : SM X S (Flow X) := do
  match ← m with
  | .go => pure .go
  | .ret _ => SM.stop

/-- `try m finally fin`. `fin` runs with the exception being handled, if there is one. -/
def tryFinally (cur : Option (Val X)) (m : SM X S (Flow X))
    (fin : Option (Val X) → SM X S (Flow X)) : SM X S (Flow X) := fun L s =>
  match noRet m L s with
  | none => none
  | some (.ok _, L, s) => noRet (fin cur) L s
  | some (.error e, L, s) => (do let _ ← noRet (fin (some e)); SM.throw e) L s

/-- key, value, key, value, ... -/
def interleave : List (Val X) → List (Val X) → List (Val X)
  | k :: ks, v :: vs => k :: v :: interleave ks vs
  | _, _ => []

def strs (xs : List Name) : List (Val X) := xs.map fun x => .lit (.str x)

/-- The cells that become the closure of a new function. -/
def Ops.cells (O : Ops X S) (xs : List Name) (L : Env X) (cur : Option (Val X)) :
    EM X S (List (Val X)) :=
  match xs with
  | [] => pure []
  | x :: xs => do
    let c ← (match L x with
      | some c => pure c
      | none => O.raise (.unbound x) [] cur : EM X S (Val X))
    let cs ← O.cells xs L cur
    pure (c :: cs)

/-- Make a function from nested code object `id`; `xs` are the names of its closure. -/
def Ops.makeFun (O : Ops X S) (id : Nat) (xs : List Name) (L : Env X) (cur : Option (Val X)) :
    EM X S (Val X) :=
  if xs.isEmpty then O.call .mkFun [.lit (.code id)] cur
  else do
    let cs ← O.cells xs L cur
    let f ← O.call .mkFun [.lit (.code id)] cur
    O.call (.setFunAttr 8) [.tup cs, f] cur

/-- Dictionary displays with more than 16 entries: the first 17 are inserted one by one, the rest
    is a dictionary of its own that is merged into the first. Displays with 17,
    18 or more than 33 entries, and those with a key after the first 17 that is not a literal, are
    refused. -/
def bigDict : Nat := 16

/-- The meaning of an expression in given local variables and with a given handled exception. -/
structure EvE (X S : Type) where
  val : Env X → Option (Val X) → EM X S (Val X)
  cond : Env X → Option (Val X) → EM X S Bool
  callee : Env X → Option (Val X) → EM X S (Val X × Option (Val X))

def EvE.of (O : Ops X S) (m : Env X → Option (Val X) → EM X S (Val X)) : EvE X S :=
  ⟨m, fun L cur => do let v ← m L cur; O.truth v cur, fun L cur => do let v ← m L cur; pure (v, none)⟩

def CompKind.new : CompKind → Op
  | .list => .list
  | .set => .set
def CompKind.add : CompKind → Op
  | .list => .listAppend
  | .set => .setAdd

/-- Run the loops of a comprehension with its targets `xs` as fresh unbound variables, and forget
    the local variables afterwards. -/
def ownScope (xs : List Name) (L : Env X) (m : SM X S (Flow X)) : EM X S Unit := fun s =>
  match m (fun x => if xs.contains x then none else L x) s with
  | none => none
  | some (.error e, _, s) => some (.error e, s)
  | some (.ok .go, _, s) => some (.ok (), s)
  | some (.ok (.ret _), _, _) => none

section
variable (O : Ops X S) (n : Nat)

mutual
/-- The meaning of an expression: its value, and its truth value where only that is needed (`if`,
    `if`-expression, comprehension condition). By default the latter is the truth value of the
    value (`EvE.of`). For `not`, `and`, `or`, chained comparisons and `if`-expressions the parts
    are tested, once, and not again as a whole. The third component is the meaning as the callable
    of a call: `v.a(...)` looks the method up, except for an imported module `v`; any other
    expression is just evaluated (`not`,
    `and`, `or`, comparisons and `if`-expressions as callables are refused). `n` is the loop
    budget. -/
def evalE : Scope → Expr → EvE X S
  | _, .const c => .of O fun _ _ => pure (constVal c)
  | sc, .name x => .of O fun L cur => O.loadName sc x L cur
  | sc, .attr e a =>
    { EvE.of O fun L cur => do
        let v ← (evalE sc e).val L cur
        O.call (.attr a) [v] cur with
      callee := fun L cur => do
        let v ← (evalE sc e).val L cur
        if sc.isImport e then do
          let g ← O.call (.attr a) [v] cur
          pure (g, none)
        else prim (O.method a v cur) }
  | sc, .subscript e (.slice lo hi) => .of O fun L cur => do
    let v ← (evalE sc e).val L cur
    let a ← (evalE sc lo).val L cur
    let b ← (evalE sc hi).val L cur
    O.call .slice [v, a, b] cur
  | sc, .subscript e i => .of O fun L cur => do
    let v ← (evalE sc e).val L cur
    let j ← (evalE sc i).val L cur
    O.call .subscr [v, j] cur
  | _, .slice _ _ => .of O fun _ _ => EM.stop
  | sc, .binop o l r => .of O fun L cur => do
    let a ← (evalE sc l).val L cur
    let b ← (evalE sc r).val L cur
    O.call (.binary o false) [a, b] cur
  | sc, .not e =>
    { val := fun L cur => do
        let v ← (evalE sc e).val L cur
        let b ← O.truth v cur
        pure (.lit (.bool !b))
      cond := fun L cur => do
        let b ← (evalE sc e).cond L cur
        pure (!b)
      callee := fun _ _ => EM.stop }
  | sc, .boolop isOr es =>
    { val := fun L cur => evalBool sc isOr es L cur
      cond := fun L cur => evalBoolC sc isOr es L cur
      callee := fun _ _ => EM.stop }
  | sc, .compare l ops rs =>
    { val := fun L cur =>
        if ops.length ≠ rs.count then EM.stop else do
        let a ← (evalE sc l).val L cur
        evalCmp sc a ops rs L cur
      cond := fun L cur =>
        if ops.length ≠ rs.count then EM.stop else do
        let a ← (evalE sc l).val L cur
        evalCmpC sc a ops rs L cur
      callee := fun _ _ => EM.stop }
  | sc, .call f args kws kvs => .of O fun L cur =>
    if kws.length ≠ kvs.count then EM.stop
    else if args.hasStar then do
      let g ← (evalE sc f).val L cur
      -- a single starred argument is passed on as it is, else a tuple is built
      let a ← (match args with
        | .cons (.starred e) .nil => (evalE sc e).val L cur
        | args => do
          let l ← evalStar sc args [] L cur
          O.call .listToTuple [l] cur : EM X S (Val X))
      if kws.isEmpty then O.call .callEx [g, a] cur
      else do
        let vs ← evalEs sc kvs L cur
        let d ← O.call .dict (interleave (strs kws) vs) cur
        O.call .callEx [g, a, d] cur
    else do
      let (g, self) ← (evalE sc f).callee L cur
      let vs ← evalEs sc args L cur
      if kws.isEmpty then O.call .call (g :: self.toList ++ vs) cur
      else do
        let ks ← evalEs sc kvs L cur
        O.call .callKw (g :: self.toList ++ vs ++ ks ++ [.tup (strs kws)]) cur
  | sc, .ifExp c a b =>
    { val := fun L cur => do
        if ← (evalE sc c).cond L cur then (evalE sc a).val L cur else (evalE sc b).val L cur
      cond := fun L cur => do
        if ← (evalE sc c).cond L cur then (evalE sc a).cond L cur else (evalE sc b).cond L cur
      callee := fun _ _ => EM.stop }
  | sc, .tuple es => .of O fun L cur =>
    if es.hasStar then do
      let l ← evalStar sc es [] L cur
      O.call .listToTuple [l] cur
    else do
      let vs ← evalEs sc es L cur
      pure (.tup vs)
  | sc, .list es => .of O fun L cur =>
    if es.hasStar then evalStar sc es [] L cur
    else match constsOf es, decide (2 < es.count) with
      | some cs, true => do
        -- a list display of three or more literals extends an empty list by their tuple
        let l ← O.call .list [] cur
        let _ ← O.call .listExtend [l, .tup (constVals cs)] cur
        pure l
      | _, _ => do
        let vs ← evalEs sc es L cur
        O.call .list vs cur
  | sc, .set es => .of O fun L cur =>
    if es.hasStar then EM.stop
    else do
      let vs ← evalEs sc es L cur
      O.call .set vs cur
  | sc, .dict kvs => .of O fun L cur =>
    if kvs.count ≤ 2 * bigDict then do
      let vs ← evalEs sc kvs L cur
      O.call .dict vs cur
    else if kvs.count < 2 * (bigDict + 3) || 2 * (2 * bigDict + 1) < kvs.count then EM.stop
    else do
      let d ← O.call .dict [] cur
      evalAdd sc (bigDict + 1) d [] kvs L cur
  | _, .starred _ => .of O fun _ _ => EM.stop
  | sc, .joined (.cons e .nil) => .of O fun L cur => (evalE sc e).val L cur
  | sc, .joined es => .of O fun L cur => do
    let vs ← evalEs sc es L cur
    O.call .joinStr vs cur
  | sc, .formatted e .absent => .of O fun L cur => do
    let v ← (evalE sc e).val L cur
    O.call .format [v] cur
  | sc, .formatted e spec => .of O fun L cur => do
    let v ← (evalE sc e).val L cur
    let f ← (evalE sc spec).val L cur
    O.call .formatSpec [v, f] cur
  | sc, .comp k elt gens => .of O fun L cur =>
    -- the targets are fresh variables; the outer variables are untouched
    if gens.targets.isEmpty then EM.stop else do
    let i0 ← evalFirst sc gens L cur
    let acc ← O.call k.new [] cur
    ownScope gens.targets L (evalGens (sc.within gens.targets) gens (some i0) (do
      let v ← lift fun L => (evalE (sc.within gens.targets) elt).val L cur
      let _ ← lift fun _ => O.call k.add [acc, v] cur
      pure .go) cur)
    pure acc
  | sc, .genexp id elt gens => .of O fun L cur => do
    let f ← O.makeFun id ((Src.genexp elt gens).closure sc.all) L cur
    let i ← evalFirst sc gens L cur
    O.call .call [f, i] cur
  | sc, .yield e => .of O fun L cur => do
    let v ← (evalE sc e).val L cur
    O.call .yield [v] cur
  | _, .absent => .of O fun _ _ => pure (.lit .none)

/-- `and` (`isOr = false`) and `or`: the first operand that decides, or the last one. -/
def evalBool : Scope → Bool → Exprs → Env X → Option (Val X) → EM X S (Val X)
  | _, _, .nil, _, _ => EM.stop
  | sc, _, .cons e .nil, L, cur => (evalE sc e).val L cur
  | sc, isOr, .cons e es, L, cur => do
    let v ← (evalE sc e).val L cur
    let b ← O.truth v cur
    if b = isOr then pure v else evalBool sc isOr es L cur

def evalBoolC : Scope → Bool → Exprs → Env X → Option (Val X) → EM X S Bool
  | _, _, .nil, _, _ => EM.stop
  | sc, _, .cons e .nil, L, cur => (evalE sc e).cond L cur
  | sc, isOr, .cons e es, L, cur => do
    let b ← (evalE sc e).cond L cur
    if b = isOr then pure b else evalBoolC sc isOr es L cur

/-- `a op b op c ...` with `a` evaluated: every operand is evaluated at most once, and the first
    comparison that is false ends the chain. -/
def evalCmp : Scope → Val X → List CmpOp → Exprs → Env X → Option (Val X) → EM X S (Val X)
  | sc, a, [o], .cons r .nil, L, cur => do
    let b ← (evalE sc r).val L cur
    O.cmp o a b cur
  | sc, a, o :: ops, .cons r rs, L, cur => do
    let b ← (evalE sc r).val L cur
    let c ← O.cmp o a b cur
    if ← O.truth c cur then evalCmp sc b ops rs L cur else pure c
  | _, _, _, _, _, _ => EM.stop

def evalCmpC : Scope → Val X → List CmpOp → Exprs → Env X → Option (Val X) → EM X S Bool
  | sc, a, [o], .cons r .nil, L, cur => do
    let b ← (evalE sc r).val L cur
    let c ← O.cmp o a b cur
    O.truth c cur
  | sc, a, o :: ops, .cons r rs, L, cur => do
    let b ← (evalE sc r).val L cur
    let c ← O.cmp o a b cur
    if ← O.truth c cur then evalCmpC sc b ops rs L cur else pure false
  | _, _, _, _, _, _ => EM.stop

/-- Left to right. -/
def evalEs : Scope → Exprs → Env X → Option (Val X) → EM X S (List (Val X))
  | _, .nil, _, _ => pure []
  | sc, .cons e es, L, cur => do
    let v ← (evalE sc e).val L cur
    let vs ← evalEs sc es L cur
    pure (v :: vs)

/-- A display with starred elements: a list of the elements before the first star, then every
    element is added to it as soon as it is evaluated. -/
def evalStar : Scope → Exprs → List (Val X) → Env X → Option (Val X) → EM X S (Val X)
  | _, .nil, acc, _, cur => O.call .list acc cur
  | sc, .cons (.starred e) es, acc, L, cur => do
    let l ← O.call .list acc cur
    let v ← (evalE sc e).val L cur
    let _ ← O.call .listExtend [l, v] cur
    evalMore sc es l L cur
  | sc, .cons e es, acc, L, cur => do
    let v ← (evalE sc e).val L cur
    evalStar sc es (acc ++ [v]) L cur

def evalMore : Scope → Exprs → Val X → Env X → Option (Val X) → EM X S (Val X)
  | _, .nil, l, _, _ => pure l
  | sc, .cons (.starred e) es, l, L, cur => do
    let v ← (evalE sc e).val L cur
    let _ ← O.call .listExtend [l, v] cur
    evalMore sc es l L cur
  | sc, .cons e es, l, L, cur => do
    let v ← (evalE sc e).val L cur
    let _ ← O.call .listAppend [l, v] cur
    evalMore sc es l L cur

/-- Insert the first `m` entries into the dictionary `d` one by one; the rest is evaluated to
    `acc`, made a dictionary of its own and merged into `d`. -/
def evalAdd : Scope → Nat → Val X → List (Val X) → Exprs → Env X → Option (Val X) →
    EM X S (Val X)
  | sc, m + 1, d, acc, .cons k (.cons v kvs), L, cur => do
    let a ← (evalE sc k).val L cur
    let b ← (evalE sc v).val L cur
    let _ ← O.call .mapAdd [d, a, b] cur
    evalAdd sc m d acc kvs L cur
  | sc, 0, d, acc, .cons (.const c) (.cons v kvs), L, cur => do
    let b ← (evalE sc v).val L cur
    evalAdd sc 0 d (acc ++ [constVal c, b]) kvs L cur
  | _, 0, d, acc, .nil, _, cur => do
    let r ← O.call .dict acc cur
    let _ ← O.call .dictUpdate [d, r] cur
    pure d
  | _, _, _, _, _, _, _ => EM.stop

/-- The iterator over the outermost iterable, made in the enclosing scope. -/
def evalFirst : Scope → Gens → Env X → Option (Val X) → EM X S (Val X)
  | _, .nil, _, _ => EM.stop
  | sc, .cons _ it _ _, L, cur => do
    let v ← (evalE sc it).val L cur
    O.call .iter [v] cur

/-- Nested `for` loops with their conditions. `i0` is the iterator of the outermost one, which was
    made in the enclosing scope. CPython 3.13.14 calls `iter` twice for every iterable of a
    comprehension: where the iterable is evaluated, and when its loop starts. -/
def evalGens : Scope → Gens → Option (Val X) → SM X S (Flow X) → Option (Val X) →
    SM X S (Flow X)
  | _, .nil, _, body, _ => body
  | sc, .cons t it ifs rest, i0, body, cur => do
    let v ← (match i0 with
      | some v => pure v
      | none => do
        let v ← lift fun L => (evalE sc it).val L cur
        lift fun _ => O.call .iter [v] cur : SM X S (Val X))
    let i ← lift fun _ => O.call .iter [v] cur
    O.loop cur i (fun x => do
      store sc t x cur
      if ← lift fun L => evalIfs sc ifs L cur then evalGens sc rest none body cur
      else pure .go) n

def evalIfs : Scope → Exprs → Env X → Option (Val X) → EM X S Bool
  | _, .nil, _, _ => pure true
  | sc, .cons c cs, L, cur => do
    if ← (evalE sc c).cond L cur then evalIfs sc cs L cur else pure false

/-- Assignment of the value `v` to a target. -/
def store : Scope → Expr → Val X → Option (Val X) → SM X S Unit
  | sc, .name x, v, cur => O.bindName sc x (some v) cur
  | sc, .attr e a, v, cur => do
    let o ← lift fun L => (evalE sc e).val L cur
    let _ ← lift fun _ => O.call (.storeAttr a) [v, o] cur
    pure ()
  | _, .subscript _ (.slice _ _), _, _ => SM.stop
  | sc, .subscript e i, v, cur => do
    let c ← lift fun L => (evalE sc e).val L cur
    let j ← lift fun L => (evalE sc i).val L cur
    let _ ← lift fun _ => O.call .storeSubscr [v, c, j] cur
    pure ()
  | sc, .tuple es, v, cur => do
    let (before, after) := match es.starPos with
      | none => (es.count, none)
      | some i => (i, some (es.count - i - 1))
    let f ← lift fun _ => prim (O.unpackOf before after v cur)
    storeAll sc es f 0 cur
  | sc, .starred e, v, cur => store sc e v cur
  | _, _, _, _ => SM.stop

/-- Targets of an unpacking, left to right. -/
def storeAll : Scope → Exprs → (Nat → Val X) → Nat → Option (Val X) → SM X S Unit
  | _, .nil, _, _, _ => pure ()
  | sc, .cons t ts, f, i, cur => do
    store sc t (f i) cur
    storeAll sc ts f (i + 1) cur
end

/-- `t1 = t2 = ... = v`: targets from left to right. -/
def storeEach (sc : Scope) (v : Val X) (cur : Option (Val X)) : Exprs → SM X S Unit
  | .nil => pure ()
  | .cons t ts => do
    store O n sc t v cur
    storeEach sc v cur ts

mutual
/-- One statement. -/
def evalS : Scope → Stmt → Option (Val X) → SM X S (Flow X)
  | sc, .expr e, cur => do
    let _ ← lift fun L => (evalE O n sc e).val L cur
    pure .go
  | sc, .assign ts e, cur => do
    let v ← lift fun L => (evalE O n sc e).val L cur
    storeEach O n sc v cur ts
    pure .go
  | sc, .aug (.name x) o e, cur => do
    let a ← lift fun L => O.loadName sc x L cur
    let b ← lift fun L => (evalE O n sc e).val L cur
    let r ← lift fun _ => O.call (.binary o true) [a, b] cur
    O.bindName sc x (some r) cur
    pure .go
  | sc, .aug (.attr t a) o e, cur => do
    let w ← lift fun L => (evalE O n sc t).val L cur
    let v ← lift fun _ => O.call (.attr a) [w] cur
    let b ← lift fun L => (evalE O n sc e).val L cur
    let r ← lift fun _ => O.call (.binary o true) [v, b] cur
    let _ ← lift fun _ => O.call (.storeAttr a) [r, w] cur
    pure .go
  | _, .aug _ _ _, _ => SM.stop
  | sc, .ite c a b, cur => do
    if ← lift fun L => (evalE O n sc c).cond L cur then evalSs sc a cur else evalSs sc b cur
  | sc, .forIn t it body, cur => do
    let v ← lift fun L => (evalE O n sc it).val L cur
    let i ← lift fun _ => O.call .iter [v] cur
    O.loop cur i (fun x => do
      store O n sc t x cur
      evalSs sc body cur) n
  | sc, .with_ items body, cur => evalWith sc items (evalSs sc body cur) cur
  | sc, .try_ body hs orelse fin, cur =>
    let inner := match hs with
      | .nil => evalSs sc body cur
      | hs => tryExcept (evalSs sc body cur) (fun e => evalHs sc hs e) (evalSs sc orelse cur)
    match fin with
    | .nil => inner
    | fin => tryFinally cur inner (fun c => evalSs sc fin c)
  | _, .raise .absent _, cur =>
    match cur with
    | some e => SM.throw e
    | none => lift fun _ => O.raise .raise [] cur
  | sc, .raise e .absent, cur => do
    let v ← lift fun L => (evalE O n sc e).val L cur
    lift fun _ => O.raise .raise [v] cur
  | sc, .raise e c, cur => do
    let v ← lift fun L => (evalE O n sc e).val L cur
    let w ← lift fun L => (evalE O n sc c).val L cur
    lift fun _ => O.raise .raise [v, w] cur
  | sc, .ret e, cur => do
    let v ← lift fun L => (evalE O n sc e).val L cur
    pure (.ret v)
  | _, .pass, _ => pure .go
  | sc, .def_ id x ps ds body, cur => do
    let f ← (match ds with
      | .nil => lift fun L => O.makeFun id ((Src.fn ps body).closure sc.all) L cur
      | ds => do
        let d ← lift fun L => (evalE O n sc (.tuple ds)).val L cur
        let f ← lift fun L => O.makeFun id ((Src.fn ps body).closure sc.all) L cur
        lift fun _ => O.call (.setFunAttr 1) [d, f] cur : SM X S (Val X))
    O.bindName sc x (some f) cur
    pure .go

/-- A block. -/
def evalSs : Scope → Stmts → Option (Val X) → SM X S (Flow X)
  | _, .nil, _ => pure .go
  | sc, .cons s ss, cur => do
    match ← evalS sc s cur with
    | .ret v => pure (.ret v)
    | .go => evalSs sc ss cur

/-- `with a as x, b as y: body`; the assignment to the target is inside the protected part. -/
def evalWith : Scope → Items → SM X S (Flow X) → Option (Val X) → SM X S (Flow X)
  | _, .nil, body, _ => body
  | sc, .cons c t rest, body, cur => do
    let m ← lift fun L => (evalE O n sc c).val L cur
    let (x, v) ← lift fun _ => prim (O.enter m cur)
    O.withExit cur x (do
      let _ ← (match t with
        | .absent => pure ()
        | t => store O n sc t v cur : SM X S Unit)
      evalWith sc rest body cur)

/-- `except` clauses for the exception `e`. The matching expressions and the bodies run while `e`
    is being handled. If no clause matches, `e` goes on. -/
def evalHs : Scope → Handlers → Val X → SM X S (Flow X)
  | _, .nil, e => SM.throw e
  | sc, .cons t x body rest, e => do
    let hit ← (match t with
      | .absent => pure true
      | t => do
        let c ← lift fun L => (evalE O n sc t).val L (some e)
        lift fun _ => prim (O.test .excMatch [e, c] (some e)) : SM X S Bool)
    if hit then
      match x with
      | none => noRet (evalSs sc body (some e))
      | some x => O.bindFor sc x e (noRet (evalSs sc body (some e)))
    else evalHs sc rest e
end

end

/-- How a run ends: `return v`, or the exception `e` leaves the function. -/
inductive Outcome (X : Type)
  | ret (v : Val X)
  | exc (e : Val X)

/-- Names with given values; a name without a value is unbound. -/
def bindAll : List Name → List (Val X) → Env X
  | x :: xs, v :: vs => (bindAll xs vs).set x (some v)
  | _, _ => fun _ => none

/-- Every captured local moves to a new cell, parameters first. -/
def Ops.makeCells (O : Ops X S) : List Name → Env X → S → Env X × S
  | [], L, s => (L, s)
  | x :: xs, L, s =>
    let (c, s) := O.newCell (L x) s
    O.makeCells xs (L.set x (some c)) s

def Src.eval (O : Ops X S) (n : Nat) (sc : Scope) : Src → SM X S (Flow X)
  | .fn _ body => evalSs O n sc body none
  | .genexp elt gens =>
    if gens.count = 0 then SM.stop else do
    let i ← lift fun L => O.loadName sc dot0 L none
    evalGens O n sc gens (some i) (do
      let v ← lift fun L => (evalE O n sc elt).val L none
      let _ ← lift fun _ => O.call .yield [v] none
      pure .go) none

/-- A run of the function `src` that stands in the surroundings `cx`:
    `args` are the values of its parameters (after argument binding, defaults filled in), `clos`
    the cells of its closure, `s` the external state, `n` the loop budget. For a generator this is
    the run of its body from the first `next` to its end; an exception that leaves the body goes
    through `stopIter`. -/
def Src.run (O : Ops X S) (src : Src) (cx : Around) (args clos : List (Val X)) (s : S)
    (n : Nat) : Option (Outcome X × S) :=
  let sc := src.scope cx
  let xs := src.closure cx.outer
  let start : Env X := bindAll (src.params ++ xs) (args ++ clos)
  let (L, s) := O.makeCells sc.cell start s
  match src.eval O n sc L s with
  | none => none
  | some (.ok .go, _, s) => some (.ret (.lit .none), s)
  | some (.ok (.ret v), _, s) => some (.ret v, s)
  | some (.error e, _, s) =>
    if src.info.yld then
      match O.opc .stopIter [e] none s with
      | (.ok e, s) => some (.exc e, s)
      | (.error e, s) => some (.exc e, s)
    else some (.exc e, s)

end PyBC
