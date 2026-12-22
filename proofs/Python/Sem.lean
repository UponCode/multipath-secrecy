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
  /-- An object of which the model knows only that it is not `None`: a path, a registry path, a
  profile, a digest, a connection, a caught exception, a class, a source of random bytes, and a
  caller's argument of a type the code does not expect. Its truth value, `==` with it and every
  operator on it are outside the model (`Val.unknown`, `Val.plain`, `Val.kind`). A caller may also
  pass `None` where the code expects another type; it is represented by this object too, which is
  right as long as such an argument is not tested with `is None`. `scripts/python_dump.py` checks
  that (`Dumper.compare`). -/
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

/-- The truth value of the object is not known: the placeholder `.obj .other`, and the objects that
stand for rows, dicts and connections. A `Core`, an `Endpoint`, a path, a pair of paths, a `Request`,
a `Material` and a `StreamPosition` are true: none of their classes has `__bool__` or `__len__`. -/
def Val.unknown : Val → Bool
  | .obj (.ref _) | .obj (.request _) | .obj (.material _) | .obj (.spot _) => false
  | .obj _ => true
  | _ => false

/-- The unknown of the semantics: an environment for every place where a run meets what the model
does not have. It is a parameter of the semantics and of every theorem about it (`variable [Stop]`),
and no instance is declared, so a theorem holds for every value of it. -/
class Stop where
  env : Env → World → Env
variable [Stop]

/-- What the model does not have: an operation on values outside the subset, a value that a leaf
does not decode, an unknown function name, a call deeper than allowed, a part that the dump calls
never run. The run ends there with the environment `Stop.env e w`, of which nothing is known. The
outcome is `died` because no handler of the semantics catches it; what tells it from a lost process
is that environment. A run whose result is the same for every `Stop` does not end here
(`Python.Supported`). An exception of CPython is `raise`, never `bad`. -/
def bad {α : Type} : M α := fun e w => (.died,Stop.env e w,w)
@[simp] theorem bad_bind {α β : Type} (f : α → M β) : (bad >>= f) = bad := rfl
@[simp] theorem map_bad {α β : Type} (f : α → β) : (f <$> (bad : M α)) = bad := rfl

/-- `bool(v)`, as a test takes it. -/
def Val.test (v : Val) : M Bool := if v.unknown then bad else pure v.truthy
theorem test_known (v : Val) (h : v.unknown = false) : v.test = pure v.truthy := by
  unfold Val.test
  rw [h]
  rfl
@[simp] theorem test_none : (Val.none).test = pure (Val.none).truthy := rfl
@[simp] theorem test_bool (b : Bool) : (Val.bool b).test = pure (Val.bool b).truthy := rfl
@[simp] theorem test_int (i : Int) : (Val.int i).test = pure (Val.int i).truthy := rfl
@[simp] theorem test_bytes (b : Bytes) : (Val.bytes b).test = pure (Val.bytes b).truthy := rfl
@[simp] theorem test_str (s : String) : (Val.str s).test = pure (Val.str s).truthy := rfl
@[simp] theorem test_tuple (xs : List Val) : (Val.tuple xs).test = pure (Val.tuple xs).truthy := rfl
@[simp] theorem test_list (xs : List Val) : (Val.list xs).test = pure (Val.list xs).truthy := rfl
@[simp] theorem test_ref (r : Ref) :
    (Val.obj (.ref r)).test = pure (Val.obj (.ref r)).truthy := rfl
@[simp] theorem test_spot (s : Spot) :
    (Val.obj (.spot s)).test = pure (Val.obj (.spot s)).truthy := rfl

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
  | .next _ none => raise
  | .ret _ => bad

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
frozen dataclass) is compared by its fields. The answer for the other objects is not used
(`Val.plain`). -/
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

/-- A number against a byte string, at the top or in the same place of two tuples or two lists, at
any depth. In CPython they are never equal; here a session label of eight bytes is a number
(`Python.Records`), so such a comparison would stand for one of bytes against bytes, and the model
leaves it out (`cmpSem` gives `bad`). Two tuples or two lists are walked in step to the end of the
shorter one, so the test covers every pair that `eqSem` compares; it also covers the pairs after the
first difference, where CPython has its answer already.

What `==` and `!=` still answer: two values of the subset without such a pair. A tuple against a list
and a sequence against any other value are different whatever they hold, since CPython compares no
element there. A number against a number is answered as numbers. That is right for two labels, because
the number of a label is one-to-one; that a label is never compared with an integer of the program is
not stated by a type here, since both are `.int`. -/
@[simp] def Val.numBytes : Val → Val → Bool
  | .int _, .bytes _ | .bool _, .bytes _ | .bytes _, .int _ | .bytes _, .bool _ => true
  | .tuple xs, .tuple ys | .list xs, .list ys => numBytesSeq xs ys
  | _, _ => false
where
  @[simp] numBytesSeq : List Val → List Val → Bool
  | x :: xs, y :: ys => x.numBytes y || numBytesSeq xs ys
  | _, _ => false

/-- `==` is known for the value: it holds no object other than a handle or a stream position. -/
@[simp] def Val.plain : Val → Bool
  | .tuple xs | .list xs => plainSeq xs
  | .obj (.ref _) | .obj (.spot _) => true
  | .obj _ => false
  | _ => true
where
  @[simp] plainSeq : List Val → Bool
  | [] => true
  | x :: xs => x.plain && plainSeq xs

/-- The integer that a number is in arithmetic, in `<` and as a slice bound: a bool is 0 or 1. -/
def Val.num : Val → Option Int
  | .int i => some i
  | .bool b => some (if b then 1 else 0)
  | _ => Option.none

/-- The kinds of the built-in values here; a bool is a number. A host object has no kind: what
CPython does with it is not known here. -/
inductive Kind where
  | none | num | bytes | str | tuple | list
deriving DecidableEq

def Val.kind : Val → Option Kind
  | .none => some .none
  | .bool _ | .int _ => some .num
  | .bytes _ => some .bytes
  | .str _ => some .str
  | .tuple _ => some .tuple
  | .list _ => some .list
  | .obj _ => Option.none

/-- An operator on two built-in values of kinds for which it has no meaning in CPython (`ok` says for
which it has one) is a `TypeError`; when it has a meaning that is not written here, or a host object
is an operand, it is outside the model. -/
def kinds {α : Type} (ok : Kind → Kind → Bool) (a b : Val) : M α :=
  match a.kind, b.kind with
  | some x, some y => if ok x y then bad else raise
  | _, _ => bad

/-- `<`, `<=`, `>`, `>=` and `+` on two sequences, or two numbers. -/
def Kind.alike (x y : Kind) : Bool := decide (x = y ∧ x ≠ .none)

/-- `*` of two numbers, or of a sequence and a number. -/
def Kind.repeats : Kind → Kind → Bool
  | .num, y => decide (y ≠ .none)
  | x, .num => decide (x ≠ .none)
  | _, _ => false

/-- The comparisons that `cmpSem` does not list: with a bool, which is 0 or 1, and those that are a
`TypeError`. `is` and `is not` are here only for a second operand other than `None`. -/
def cmpMore (o : Cmp) (a b : Val) : M Bool :=
  match o, a.num, b.num with
  | .lt, some x, some y => pure (decide (x < y))
  | .le, some x, some y => pure (decide (x ≤ y))
  | .gt, some x, some y => pure (decide (x > y))
  | .ge, some x, some y => pure (decide (x ≥ y))
  | .lt, _, _ | .le, _, _ | .gt, _, _ | .ge, _, _ => kinds Kind.alike a b
  | _, _, _ => bad

/-- The arithmetic that `binSem` does not list, as in `cmpMore`. -/
def binMore (o : Op) (a b : Val) : M Val :=
  match o, a.num, b.num with
  | .add, some x, some y => pure (.int (x + y))
  | .sub, some x, some y => pure (.int (x - y))
  | .mul, some x, some y => pure (.int (x * y))
  | .add, _, _ => kinds Kind.alike a b
  | .sub, _, _ => kinds (fun x y => decide (x = .num ∧ y = .num)) a b
  | .mul, _, _ => kinds Kind.repeats a b

def cmpSem : Cmp → Val → Val → M Bool
  | .lt, .int a, .int b => pure (decide (a < b))
  | .le, .int a, .int b => pure (decide (a ≤ b))
  | .gt, .int a, .int b => pure (decide (a > b))
  | .ge, .int a, .int b => pure (decide (a ≥ b))
  | .eq, a, b => if a.plain && b.plain && !Val.numBytes a b then pure (eqSem a b) else bad
  | .ne, a, b => if a.plain && b.plain && !Val.numBytes a b then pure (!eqSem a b) else bad
  | .is_, a, .none => pure (eqSem a .none)
  | .isNot, a, .none => pure (!eqSem a .none)
  | o, a, b => cmpMore o a b

def binSem : Op → Val → Val → M Val
  | .add, .int a, .int b => pure (.int (a + b))
  | .sub, .int a, .int b => pure (.int (a - b))
  | .mul, .int a, .int b => pure (.int (a * b))
  | .add, .bytes a, .bytes b => pure (.bytes (a ++ b))
  | .add, .tuple a, .tuple b => pure (.tuple (a ++ b))
  | o, a, b => binMore o a b

/-- A Python slice bound on a sequence of length `len`: a negative bound counts from the end;
the result is clamped to `0 .. len`. A bool is 0 or 1; another built-in value is a `TypeError`
(`None` is a missing bound, which `sliceSem` reads). -/
def sliceBound (len : Nat) : Val → M Nat
  | .int i => pure (if i < 0 then (len + i).toNat else min i.toNat len)
  | .bool b => pure (min (if b then 1 else 0) len)
  | .none | .obj _ => bad
  | _ => raise

/-- `b[lo:hi]` on bytes, on a tuple or on a list, with `None` for a missing bound. `None` and a
number have no subscript (`TypeError`); a slice of a text is not written here. -/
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
  | .none, _, _ | .bool _, _, _ | .int _, _, _ => raise
  | _, _, _ => bad

/-- Bind the names of an assignment: one name, or unpacking a tuple or list of the same
length. `None` and a number cannot be unpacked (`TypeError`), a sequence of another length neither
(`ValueError`); CPython unpacks bytes and texts, which is not written here. -/
def bindNames (env : Locals) : List String → Val → M Locals
  | [x], v => pure (env.set x v)
  | xs, .tuple vs =>
    if xs.length = vs.length then pure ((xs.zip vs).foldl (fun e p => e.set p.1 p.2) env)
    else raise
  | xs, .list vs =>
    if xs.length = vs.length then pure ((xs.zip vs).foldl (fun e p => e.set p.1 p.2) env)
    else raise
  | _, .none | _, .bool _ | _, .int _ => raise
  | _, _ => bad

/-- Read a local. CPython raises `UnboundLocalError` for a local that is not bound; here that is
outside the model, because a local that the dump leaves unset (it names them) may be bound in CPython.
So the theorems also show that no run reads one. -/
def lookupM (env : Locals) (x : String) : M Val :=
  match env x with
  | some v => pure v
  | none => bad

mutual
def evalE (meth : Methods) (env : Locals) : Expr → M Val
  | .name x => lookupM env x
  | .const v => pure v
  | .leaf f args => do let vs ← evalL meth env args; f vs
  | .and_ xs => evalAnd meth env xs
  | .or_ xs => evalOr meth env xs
  | .not_ a => do let v ← evalE meth env a; let t ← v.test; pure (.bool (!t))
  | .cmp a ops rest => do let v ← evalE meth env a; let b ← evalCmp meth env v ops rest; pure (.bool b)
  | .bin o a b => do let x ← evalE meth env a; let y ← evalE meth env b; binSem o x y
  | .tuple xs => do let vs ← evalL meth env xs; pure (.tuple vs)
  | .list xs => do let vs ← evalL meth env xs; pure (.list vs)
  | .ifexp c a b => do
    let v ← evalE meth env c
    let t ← v.test
    if t then evalE meth env a else evalE meth env b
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
    | .none | .bool _ | .int _ => raise  -- not iterable: a `TypeError`
    | _ => bad
  | .call f args => do let vs ← evalL meth env args; meth f vs
def evalL (meth : Methods) (env : Locals) : List Expr → M (List Val)
  | [] => pure []
  | x :: xs => do let v ← evalE meth env x; let vs ← evalL meth env xs; pure (v :: vs)
def evalAnd (meth : Methods) (env : Locals) : List Expr → M Val
  | [] => bad
  | [x] => evalE meth env x
  | x :: xs => do let v ← evalE meth env x; let t ← v.test; if t then evalAnd meth env xs else pure v
def evalOr (meth : Methods) (env : Locals) : List Expr → M Val
  | [] => bad
  | [x] => evalE meth env x
  | x :: xs => do let v ← evalE meth env x; let t ← v.test; if t then pure v else evalOr meth env xs
def evalCmp (meth : Methods) (env : Locals) (left : Val) : List Cmp → List Expr → M Bool
  | op :: ops, r :: rs => do
    let v ← evalE meth env r
    let t ← cmpSem op left v
    if t then (match ops with
      | [] => pure true
      | _ => evalCmp meth env v ops rs)
    else pure false
  | _, _ => bad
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
    else bad
  | .if_ c t f => do
    let v ← evalE meth loc c
    let holds ← v.test
    if holds then exec meth gens y loc got t else exec meth gens y loc got f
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
    | .none | .bool _ | .int _ => raise
    | _ => bad
  | .cleanup body handler =>
    Host.cleanup (exec meth gens y loc got body) (do let _ ← exec meth gens y loc got handler; pure ())
  | .tryExcept body x handler =>
    catchRaised (exec meth gens y loc got body)
      (Out.dropExc x <$> exec meth gens y (bindExc loc x) got handler)
  | .yield_ =>
    match got with
    | none => do
      let o ← y
      pure (.next loc (some o))
    | some _ => bad  -- a second `yield`: `contextlib` raises after the body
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

/-- Call a function body with its parameters bound; falling off the end returns `None`. The dump
passes every argument, defaults included, so another number of arguments is outside the model. -/
def run (meth : Methods) (gens : Gens) (params : List String) (body : List Stmt)
    (args : List Val) : M Val :=
  if params.length = args.length then
    Out.value <$> exec meth gens bad (argsEnv params args) none body
  else bad

theorem run_args (meth : Methods) (gens : Gens) (params : List String) (body : List Stmt)
    (args : List Val) (h : params.length = args.length) :
    run meth gens params body args =
      Out.value <$> exec meth gens bad (argsEnv params args) none body := by
  unfold run
  rw [ite_eq_left h]

/-- Run a generator context manager: the caller's body runs at the `yield`; the result is what
the body produced. A generator that never yields fails, as `contextlib` does. -/
def genRun (meth : Methods) (gens : Gens) (params : List String) (body : List Stmt)
    (args : List Val) (act : M Out) : M Out :=
  if params.length = args.length then do
    let o ← exec meth gens act (argsEnv params args) none body
    o.gotM
  else bad

/-! Numbers, kinds, iteration and unpacking as CPython 3.13 gives them (each line was run there). -/
example : binSem .add (.bool false) (.int 1) = pure (.int 1) := rfl
example : binSem .mul (.bool true) (.bool true) = pure (.int 1) := rfl
example : cmpSem .lt (.bool true) (.int 2) = pure true := rfl
example : cmpSem .ge (.int 0) (.bool true) = pure false := rfl
example : cmpSem .lt .none (.int 1) = raise := rfl
example : cmpSem .lt (.str "a") (.int 1) = raise := rfl
example : binSem .add (.bytes [97]) (.int 1) = raise := rfl
example : binSem .add (.bool true) (.str "a") = raise := rfl
example : binSem .sub (.str "a") (.str "a") = raise := rfl
example : binSem .mul .none (.int 2) = raise := rfl
example : sliceSem (.bytes [97,98,99]) .none (.bool true) = pure (.bytes [97]) := rfl
example : sliceSem .none (.int 1) (.int 2) = raise := rfl
example (env : Locals) : bindNames env ["a","b"] .none = raise := rfl
example (env : Locals) : bindNames env ["a","b"] (.tuple [.int 1]) = raise := rfl
/-! What CPython has and the model does not: `"a" + "b"`, `(1,) < (2,)`, `2 * b"a"`, `a, b = b"ab"`, and
every operator on a host object. -/
example : binSem .add (.str "a") (.str "b") = bad := rfl
example : cmpSem .lt (.tuple [.int 1]) (.tuple [.int 2]) = bad := rfl
example : binSem .mul (.int 2) (.bytes [97]) = bad := rfl
example (env : Locals) : bindNames env ["a","b"] (.bytes [97,98]) = bad := rfl
example : cmpSem .lt (.obj .other) (.int 1) = bad := rfl
example : cmpSem .eq (.obj .other) (.obj .other) = bad := rfl
example : cmpSem .ne (.tuple [.int 1,.obj .other]) (.tuple [.int 1,.int 2]) = bad := rfl
example : (Val.obj .other).test = bad := rfl
/-! A number against a byte string, which may stand for a session label: outside the model at the top
and inside tuples and lists, whatever stands before or after it. -/
example : cmpSem .eq (.int 0) (.bytes [0,0,0,0,0,0,0,0]) = bad := rfl
example : cmpSem .eq (.tuple [.int 0]) (.tuple [.bytes [0,0,0,0,0,0,0,0]]) = bad := rfl
example : cmpSem .ne (.list [.int 0]) (.list [.bytes [0,0,0,0,0,0,0,0]]) = bad := rfl
example : cmpSem .eq (.tuple [.int 1,.list [.bytes [0]]]) (.tuple [.int 2,.list [.bool false]]) =
  bad := rfl
/-! Without such a pair the answer is CPython's: other kinds and lengths, and a tuple against a list. -/
example : cmpSem .eq (.tuple [.int 0,.bytes [1]]) (.tuple [.bool false,.bytes [1]]) = pure true := rfl
example : cmpSem .eq (.list [.int 0]) (.list [.int 0,.bytes [1]]) = pure false := rfl
example : cmpSem .ne (.tuple [.int 0]) (.list [.bytes [0]]) = pure true := rfl
example : cmpSem .eq (.tuple [.int 0]) (.bytes [0]) = pure false := rfl

omit [Stop] in
@[simp] theorem catchRaised_raise {α : Type} (handler : M α) :
    catchRaised (raise : M α) handler = handler := rfl
omit [Stop] in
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
