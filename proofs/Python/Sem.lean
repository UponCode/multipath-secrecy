import Python.Lawful
set_option autoImplicit false

/-!
# A semantics of the Python subset of the controller

Values, expressions and statements of the part of the subset translated by `scripts/host_ast.py`
that the dumped functions use, and their meaning in the monad `M` of `HostRuntime.lean`: an
exception is `raised`, a lost process is `died`, and no `except` clause catches the latter.
Exceptions carry no type: `except Exception` catches every `raised` (`Stmt.tryExcept`), which is
a modelling choice. Operations whose meaning is written by hand in `scripts/host_table.py` (SQL,
files, attributes of a store, conditions the model leaves open) are leaves: an expression or
statement node that carries its Lean meaning as a function on values.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- Host objects that Python code holds and passes on. -/
inductive Obj where
  | ref (r : Ref)
  | store (s : Store)
  | status (s : Status)
  | request (r : Request)
  | material (m : Material)
  | device (d : Device)
  | spot (s : Spot)
  /-- An argument of a type the code does not expect. -/
  | other

/-- Python values of the subset. -/
inductive Val where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | bytes (b : Bytes)
  | str (s : String)
  | tuple (xs : List Val)
  | list (xs : List Val)
  | obj (o : Obj)

/-- Python truth value. -/
@[reducible] def Val.truthy : Val → Bool
  | .none => false
  | .bool b => b
  | .int i => i != 0
  | .bytes b => !b.isEmpty
  | .str s => !s.isEmpty
  | .tuple xs => !xs.isEmpty
  | .list xs => !xs.isEmpty
  | .obj _ => true

inductive Cmp where
  | lt | le | gt | ge | eq | ne | is_ | isNot

inductive Op where
  | add | sub | mul

/-- Local variables of a function. -/
abbrev Locals := String → Option Val

def Locals.set (env : Locals) (x : String) (v : Val) : Locals := fun y => if y = x then some v else env y

/-- Unbind a local, as `del x` does. -/
def Locals.del (env : Locals) (x : String) : Locals := fun y => if y = x then none else env y

/-- The outcome of running statements: the next state (locals and, in a generator, what the
caller's `with` body produced at the `yield`), or a returned value. -/
inductive Out where
  | next (loc : Locals) (got : Option Out)
  | ret (v : Val)

/-- Continue after a statement: with the next state, or pass a return on. -/
def Out.andThen (o : Out) (k : Locals → Option Out → M Out) : M Out :=
  match o with
  | .next loc got => k loc got
  | .ret v => pure (.ret v)

/-- The value a function call returns: `None` when it falls off the end. -/
def Out.value : Out → Val
  | .next _ _ => .none
  | .ret v => v

/-- What a generator context manager hands back: the caller's outcome at its `yield`. -/
def Out.gotM : Out → M Out
  | .next _ (some got) => pure got
  | _ => raise

/-- `try: body` / `except Exception: handler` on outcomes: when the body raises, the handler
runs from the environment and the world that the body left; a normal outcome (a value, which for
statements includes a `return`) and a lost process (`died`) pass through. This is the
translation's `attempt` with a handler (`attempt_eq_catchRaised` of `Python.Natural`). -/
def catchRaised {α : Type} (body handler : M α) : M α := fun e w =>
  match body e w with
  | (.raised,e,v) => handler e v
  | z => z

/-- The locals of the handler of `except Exception as x`: `x` is bound to the placeholder
`.obj .other`, the one value for every exception (exceptions carry no value here). -/
def bindExc (loc : Locals) : Option String → Locals
  | none => loc
  | some x => loc.set x (.obj .other)

/-- After the handler of `except Exception as x`, CPython deletes `x`. -/
def Out.dropExc : Option String → Out → Out
  | some x, .next loc got => .next (loc.del x) got
  | _, o => o

/-- Translated functions callable by name. -/
abbrev Methods := String → List Val → M Val
/-- Translated generator context managers, given the caller's `with` body. -/
abbrev Gens := String → List Val → M Out → M Out

inductive Expr where
  | name (x : String)
  | const (v : Val)
  /-- A leaf: its meaning is written by hand, applied to the values of its arguments. -/
  | leaf (f : List Val → M Val) (args : List Expr)
  | and_ (xs : List Expr)
  | or_ (xs : List Expr)
  | not_ (a : Expr)
  /-- `a op1 b1 op2 b2 ...`, evaluated left to right with short-circuit. -/
  | cmp (a : Expr) (ops : List Cmp) (rest : List Expr)
  | bin (o : Op) (a b : Expr)
  | tuple (xs : List Expr)
  | list (xs : List Expr)
  | ifexp (c a b : Expr)
  /-- `a[lo:hi]` on bytes, a tuple or a list; a missing bound is the constant `None`. -/
  | slice (a lo hi : Expr)
  /-- `[body for xs in it]`, one generator without conditions. -/
  | comp (xs : List String) (it body : Expr)
  | call (f : String) (args : List Expr)

inductive Stmt where
  | expr (e : Expr)
  /-- `x = e`, or `x1, x2, ... = e` with unpacking of a tuple or list. -/
  | assign (xs : List String) (e : Expr)
  /-- A statement leaf: reads its arguments, writes the listed locals. -/
  | leafS (args : List Expr) (outs : List String) (f : List Val → M (List Val))
  | if_ (c : Expr) (t f : List Stmt)
  | ret (e : Expr)
  | raise_
  | pass
  /-- `with` over a context manager whose meaning is a leaf (a transaction). -/
  | withLeaf (args : List Expr) (wrap : List Val → M Out → M Out) (body : List Stmt)
  /-- `with` over a translated generator context manager. -/
  | withGen (g : String) (args : List Expr) (body : List Stmt)
  /-- `for xs in it: body`, with unpacking when `xs` has several names. -/
  | for_ (xs : List String) (it : Expr) (body : List Stmt)
  /-- `try: body` / `except BaseException: handler; raise`. The handler runs on the locals from
  before the `try`; the dump refuses a body that may bind a local that the handler reads, as for
  `tryExcept`. -/
  | cleanup (body handler : List Stmt)
  /-- `try: body` / `except Exception: handler`, or `except Exception as x: handler`, whose
  handler need not re-raise (`catchRaised`). Exceptions carry no type in this model, so the
  handler runs on every `raised` outcome of the body: a modelling choice, since CPython's
  `except Exception` lets exceptions of other classes pass. A normal outcome of the body, a
  `return` included, and a lost process (`died`) pass through without the handler. The handler
  runs on the locals (and the caller's outcome of a generator) from before the `try`, where
  CPython keeps what the body bound before it raised. `scripts/python_dump.py` refuses a `try`
  whose body may bind a local that is read outside the body (a Python name it stores, the target
  of an augmented assignment, or the output of a statement leaf in its dump; a read is a name
  load or the target of an augmented assignment), and a `try` that holds a `yield`, so the
  difference does not arise in the dump. In the handler `x` is the placeholder `.obj .other` (`bindExc`), and it
  is unbound after the handler (`Out.dropExc`), as in CPython. -/
  | tryExcept (body : List Stmt) (x : Option String) (handler : List Stmt)
  | yield_

/-- CPython `==` on the values here: `True == 1`, sequences of the same kind compare element by
element, a list never equals a tuple, a handle is equal only to itself, a stream position (a
frozen dataclass) is compared by its fields. Other objects are never equal, not even to
themselves, which is narrower than CPython. -/
def eqSem : Val → Val → Bool
  | .none, .none => true
  | .bool a, .bool b => a == b
  | .bool a, .int b => (if a then 1 else 0) == b
  | .int a, .bool b => a == (if b then 1 else 0)
  | .int a, .int b => a == b
  | .bytes a, .bytes b => a == b
  | .str a, .str b => a == b
  | .tuple xs, .tuple ys => eqSeq xs ys
  | .list xs, .list ys => eqSeq xs ys
  | .obj (.ref a), .obj (.ref b) => decide (a = b)
  | .obj (.spot a), .obj (.spot b) => decide (a = b)
  | _, _ => false
where
  eqSeq : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqSem x y && eqSeq xs ys
  | _, _ => false

def cmpSem : Cmp → Val → Val → M Bool
  | .lt, .int a, .int b => pure (decide (a < b))
  | .le, .int a, .int b => pure (decide (a ≤ b))
  | .gt, .int a, .int b => pure (decide (a > b))
  | .ge, .int a, .int b => pure (decide (a ≥ b))
  | .eq, a, b => pure (eqSem a b)
  | .ne, a, b => pure (!eqSem a b)
  | .is_, a, .none => pure (eqSem a .none)
  | .isNot, a, .none => pure (!eqSem a .none)
  | _, _, _ => raise

def binSem : Op → Val → Val → M Val
  | .add, .int a, .int b => pure (.int (a + b))
  | .sub, .int a, .int b => pure (.int (a - b))
  | .mul, .int a, .int b => pure (.int (a * b))
  | .add, .bytes a, .bytes b => pure (.bytes (a ++ b))
  | .add, .tuple a, .tuple b => pure (.tuple (a ++ b))
  | _, _, _ => raise

/-- A Python slice bound on a sequence of length `len`: a negative bound counts from the end;
the result is clamped to `0 .. len`. -/
def sliceBound (len : Nat) : Val → M Nat
  | .int i => pure (if i < 0 then (len + i).toNat else min i.toNat len)
  | _ => raise

/-- `b[lo:hi]` on bytes, on a tuple or on a list, with `None` for a missing bound. -/
def sliceSem : Val → Val → Val → M Val
  | .bytes b, lo, hi => do
    let l ← (match lo with
      | .none => pure 0
      | v => sliceBound b.length v)
    let h ← (match hi with
      | .none => pure b.length
      | v => sliceBound b.length v)
    pure (.bytes ((b.drop l).take (h - l)))
  | .tuple xs, lo, hi => do
    let l ← (match lo with
      | .none => pure 0
      | v => sliceBound xs.length v)
    let h ← (match hi with
      | .none => pure xs.length
      | v => sliceBound xs.length v)
    pure (.tuple ((xs.drop l).take (h - l)))
  | .list xs, lo, hi => do
    let l ← (match lo with
      | .none => pure 0
      | v => sliceBound xs.length v)
    let h ← (match hi with
      | .none => pure xs.length
      | v => sliceBound xs.length v)
    pure (.list ((xs.drop l).take (h - l)))
  | _, _, _ => raise

/-- Bind the names of an assignment: one name, or unpacking a tuple or list of the same
length. -/
def bindNames (env : Locals) : List String → Val → M Locals
  | [x], v => pure (env.set x v)
  | xs, .tuple vs =>
    if xs.length = vs.length then pure ((xs.zip vs).foldl (fun e p => e.set p.1 p.2) env)
    else raise
  | xs, .list vs =>
    if xs.length = vs.length then pure ((xs.zip vs).foldl (fun e p => e.set p.1 p.2) env)
    else raise
  | _, _ => raise

def lookupM (env : Locals) (x : String) : M Val :=
  match env x with
  | some v => pure v
  | none => raise

mutual
def evalE (meth : Methods) (env : Locals) : Expr → M Val
  | .name x => lookupM env x
  | .const v => pure v
  | .leaf f args => do let vs ← evalL meth env args; f vs
  | .and_ xs => evalAnd meth env xs
  | .or_ xs => evalOr meth env xs
  | .not_ a => do let v ← evalE meth env a; pure (.bool (!v.truthy))
  | .cmp a ops rest => do let v ← evalE meth env a; let b ← evalCmp meth env v ops rest; pure (.bool b)
  | .bin o a b => do let x ← evalE meth env a; let y ← evalE meth env b; binSem o x y
  | .tuple xs => do let vs ← evalL meth env xs; pure (.tuple vs)
  | .list xs => do let vs ← evalL meth env xs; pure (.list vs)
  | .ifexp c a b => do
    let v ← evalE meth env c
    if v.truthy then evalE meth env a else evalE meth env b
  | .slice a lo hi => do
    let v ← evalE meth env a
    let l ← evalE meth env lo
    let h ← evalE meth env hi
    sliceSem v l h
  | .comp xs it body => do
    let v ← evalE meth env it
    match v with
    | .list vs => do
      let rs ← vs.mapM fun x => do let env' ← bindNames env xs x; evalE meth env' body
      pure (.list rs)
    | .tuple vs => do
      let rs ← vs.mapM fun x => do let env' ← bindNames env xs x; evalE meth env' body
      pure (.list rs)
    | _ => raise
  | .call f args => do let vs ← evalL meth env args; meth f vs
def evalL (meth : Methods) (env : Locals) : List Expr → M (List Val)
  | [] => pure []
  | x :: xs => do let v ← evalE meth env x; let vs ← evalL meth env xs; pure (v :: vs)
def evalAnd (meth : Methods) (env : Locals) : List Expr → M Val
  | [] => pure (.bool true)
  | [x] => evalE meth env x
  | x :: xs => do let v ← evalE meth env x; if v.truthy then evalAnd meth env xs else pure v
def evalOr (meth : Methods) (env : Locals) : List Expr → M Val
  | [] => pure (.bool false)
  | [x] => evalE meth env x
  | x :: xs => do let v ← evalE meth env x; if v.truthy then pure v else evalOr meth env xs
def evalCmp (meth : Methods) (env : Locals) (left : Val) : List Cmp → List Expr → M Bool
  | op :: ops, r :: rs => do
    let v ← evalE meth env r
    let t ← cmpSem op left v
    if t then (match ops with
      | [] => pure true
      | _ => evalCmp meth env v ops rs)
    else pure false
  | _, _ => pure true
end

mutual
def execOne (meth : Methods) (gens : Gens) (y : M Out) (loc : Locals) (got : Option Out) :
    Stmt → M Out
  | .expr e => do let _ ← evalE meth loc e; pure (.next loc got)
  | .assign xs e => do
    let v ← evalE meth loc e
    let loc' ← bindNames loc xs v
    pure (.next loc' got)
  | .leafS args outs f => do
    let vs ← evalL meth loc args
    let rs ← f vs
    if outs.length = rs.length then
      pure (.next ((outs.zip rs).foldl (fun e p => e.set p.1 p.2) loc) got)
    else raise
  | .if_ c t f => do
    let v ← evalE meth loc c
    if v.truthy then exec meth gens y loc got t else exec meth gens y loc got f
  | .ret e => do let v ← evalE meth loc e; pure (.ret v)
  | .raise_ => raise
  | .pass => pure (.next loc got)
  | .withLeaf args wrap body => do
    let vs ← evalL meth loc args
    wrap vs (exec meth gens y loc got body)
  | .withGen g args body => do
    let vs ← evalL meth loc args
    gens g vs (exec meth gens y loc got body)
  | .for_ xs it body => do
    let v ← evalE meth loc it
    match v with
    | .list vs => loop meth gens y xs body loc got vs
    | .tuple vs => loop meth gens y xs body loc got vs
    | _ => raise
  | .cleanup body handler =>
    Host.cleanup (exec meth gens y loc got body) (do let _ ← exec meth gens y loc got handler; pure ())
  | .tryExcept body x handler =>
    catchRaised (exec meth gens y loc got body)
      (Out.dropExc x <$> exec meth gens y (bindExc loc x) got handler)
  | .yield_ => do
    let o ← y
    pure (.next loc (some o))
def exec (meth : Methods) (gens : Gens) (y : M Out) (loc : Locals) (got : Option Out) :
    List Stmt → M Out
  | [] => pure (.next loc got)
  | s :: ss => do
    let o ← execOne meth gens y loc got s
    o.andThen fun loc' got' => exec meth gens y loc' got' ss
def loop (meth : Methods) (gens : Gens) (y : M Out) (xs : List String) (body : List Stmt)
    (loc : Locals) (got : Option Out) : List Val → M Out
  | [] => pure (.next loc got)
  | v :: vs => do
    let loc' ← bindNames loc xs v
    let o ← exec meth gens y loc' got body
    o.andThen fun loc' got' => loop meth gens y xs body loc' got' vs
end

/-- The locals of a call: parameter names bound to argument values. -/
def argsEnv : List String → List Val → Locals
  | p :: ps, v :: vs => fun x => if x = p then some v else argsEnv ps vs x
  | _, _ => fun _ => none

/-- Call a function body with its parameters bound; falling off the end returns `None`. -/
def run (meth : Methods) (gens : Gens) (params : List String) (body : List Stmt)
    (args : List Val) : M Val :=
  Out.value <$> exec meth gens raise (argsEnv params args) none body

/-- Run a generator context manager: the caller's body runs at the `yield`; the result is what
the body produced. A generator that never yields fails, as `contextlib` does. -/
def genRun (meth : Methods) (gens : Gens) (params : List String) (body : List Stmt)
    (args : List Val) (act : M Out) : M Out := do
  let o ← exec meth gens act (argsEnv params args) none body
  o.gotM

@[simp] theorem catchRaised_raise {α : Type} (handler : M α) :
    catchRaised (raise : M α) handler = handler := rfl
@[simp] theorem catchRaised_pure {α : Type} (a : α) (handler : M α) :
    catchRaised (pure a : M α) handler = pure a := rfl

/-- The statement is not empty: a body that raises runs the handler, which here binds `x`; after
the handler `x` is unbound again. -/
example (meth : Methods) (gens : Gens) (y : M Out) (loc : Locals) :
    execOne meth gens y loc none (.tryExcept [.raise_] (some "x") [.assign ["r"] (.name "x")]) =
      pure (.next (((loc.set "x" (.obj .other)).set "r" (.obj .other)).del "x") none) := by
  simp [execOne, exec, evalE, lookupM, bindNames, bindExc, Out.dropExc, Locals.set,
    raise_bind, Out.andThen]

/-- A body that completes passes its outcome on without the handler. -/
example (meth : Methods) (gens : Gens) (y : M Out) (loc : Locals) :
    execOne meth gens y loc none (.tryExcept [.pass] none [.raise_]) = pure (.next loc none) := by
  simp [execOne, exec, Out.andThen]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
