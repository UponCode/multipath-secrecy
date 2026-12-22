/-
Raw syntax trees of Python functions and the scope analysis that the evaluator uses.

What the dumper drops (and nothing else): source positions, `ctx` (it checks that `ctx` is the one
that the position implies), string prefixes, type comments. A node or a field that has no
constructor below makes the dumper refuse the function. Decorators, defaults, annotations and the
docstring position of an outermost function are evaluated when the `def` statement runs, not when
the function runs; they are not part of a run and are not dumped.

Names and strings are numbers: the bytes of the UTF-8 text, big endian, after a leading byte 1.
The macro `n!"text"` writes that number.
-/
set_option autoImplicit false
namespace PyBC

abbrev Name := Nat

/-- The number of a text: byte 1, then the UTF-8 bytes, big endian. -/
def encode (s : String) : Nat := s.toUTF8.foldl (fun n b => n * 256 + b.toNat) 1

syntax:max "n!" str : term
macro_rules
  | `(n!$s:str) => `($(Lean.Syntax.mkNumLit (toString (encode s.getString))))

mutual
/-- Constants of code objects and trees. `code i` is the code object of nested scope number `i`. -/
inductive Const
  | none
  | bool (b : Bool)
  | int (n : Nat)
  | str (n : Name)
  | bytes (n : Nat)
  | code (id : Nat)
  | tuple (cs : Consts)
inductive Consts
  | nil
  | cons (c : Const) (cs : Consts)
end

inductive BinOp
  | add | and | floordiv | lshift | matmul | mult | mod | or | pow | rshift | sub | div | xor

inductive CmpOp
  | lt | le | eq | ne | gt | ge | is | isNot | isIn | notIn

inductive CompKind
  | list | set

mutual
/-- Expressions. Store targets are expressions too, as in `ast`. -/
inductive Expr
  | const (c : Const)
  | name (x : Name)
  | attr (e : Expr) (a : Name)
  | subscript (e i : Expr)
  /-- `lo:hi`; a missing bound is `absent`; a step is refused by the dumper -/
  | slice (lo hi : Expr)
  | binop (o : BinOp) (l r : Expr)
  | not (e : Expr)
  | boolop (isOr : Bool) (es : Exprs)
  | compare (l : Expr) (ops : List CmpOp) (rs : Exprs)
  /-- positional arguments (starred ones included), then keyword names and keyword values -/
  | call (f : Expr) (args : Exprs) (kws : List Name) (kwVals : Exprs)
  | ifExp (c a b : Expr)
  | tuple (es : Exprs)
  | list (es : Exprs)
  | set (es : Exprs)
  /-- keys and values alternate -/
  | dict (kvs : Exprs)
  | starred (e : Expr)
  | joined (es : Exprs)
  /-- no conversion; a missing format specification is `absent` -/
  | formatted (e spec : Expr)
  | comp (k : CompKind) (elt : Expr) (gens : Gens)
  | genexp (id : Nat) (elt : Expr) (gens : Gens)
  | yield (e : Expr)
  /-- an optional field that is not there -/
  | absent
inductive Exprs
  | nil
  | cons (e : Expr) (es : Exprs)
/-- The `for target in iter if cond ...` parts of a comprehension. -/
inductive Gens
  | nil
  | cons (t it : Expr) (ifs : Exprs) (rest : Gens)
end

mutual
inductive Stmt
  | expr (e : Expr)
  | assign (ts : Exprs) (v : Expr)
  | aug (t : Expr) (o : BinOp) (v : Expr)
  | ite (c : Expr) (a b : Stmts)
  /-- `for` without `else` -/
  | forIn (t it : Expr) (body : Stmts)
  | with_ (items : Items) (body : Stmts)
  | try_ (body : Stmts) (hs : Handlers) (orelse fin : Stmts)
  | raise (e cause : Expr)
  | ret (e : Expr)
  | pass
  /-- a nested function: scope number, name, parameters, defaults of the last parameters, body -/
  | def_ (id : Nat) (name : Name) (params : List Name) (defaults : Exprs) (body : Stmts)
inductive Stmts
  | nil
  | cons (s : Stmt) (ss : Stmts)
inductive Items
  | nil
  | cons (ctx tgt : Expr) (rest : Items)
inductive Handlers
  | nil
  | cons (typ : Expr) (name : Option Name) (body : Stmts) (rest : Handlers)
end

/-- What one code object was compiled from. -/
inductive Src
  | fn (params : List Name) (body : Stmts)
  | genexp (elt : Expr) (gens : Gens)

def Exprs.count : Exprs → Nat
  | .nil => 0
  | .cons _ es => es.count + 1

def Exprs.hasStar : Exprs → Bool
  | .nil => false
  | .cons (.starred _) _ => true
  | .cons _ es => es.hasStar

/-- Position of the first starred element. -/
def Exprs.starPos : Exprs → Option Nat
  | .nil => .none
  | .cons (.starred _) _ => some 0
  | .cons _ es => es.starPos.map (· + 1)

/-! ### Names used, captured and bound -/

/-- `use`: names read (free names of nested scopes included). `cap`: names that nested function
    scopes use and do not bind. `bind`: names bound in this scope. `yld`: a `yield` belongs to
    this scope. -/
structure Info where
  use : List Name := []
  cap : List Name := []
  bind : List Name := []
  yld : Bool := false

def Info.add (a b : Info) : Info :=
  ⟨a.use ++ b.use, a.cap ++ b.cap, a.bind ++ b.bind, a.yld || b.yld⟩

infixr:65 " +ᵢ " => Info.add

/-- Names bound by an inlined comprehension are its own. -/
def Info.hide (a : Info) (xs : List Name) : Info :=
  ⟨a.use.filter (!xs.contains ·), a.cap.filter (!xs.contains ·), [], a.yld⟩

/-- Everything a nested function scope uses and does not bind is captured. -/
def Info.close (a : Info) (xs : List Name) : Info :=
  let u := a.use.filter (!xs.contains ·)
  ⟨u, u, [], false⟩

mutual
/-- Names bound by a store target. -/
def Expr.targets : Expr → List Name
  | .name x => [x]
  | .tuple es => es.targets
  | .starred e => e.targets
  | _ => []
def Exprs.targets : Exprs → List Name
  | .nil => []
  | .cons e es => e.targets ++ es.targets
end

def Gens.targets : Gens → List Name
  | .nil => []
  | .cons t _ _ rest => t.targets ++ rest.targets

def Gens.count : Gens → Nat
  | .nil => 0
  | .cons _ _ _ rest => rest.count + 1

mutual
def Expr.info : Expr → Info
  | .const _ => {}
  | .name x => {use := [x]}
  | .attr e _ => e.info
  | .subscript e i => e.info +ᵢ i.info
  | .slice a b => a.info +ᵢ b.info
  | .binop _ l r => l.info +ᵢ r.info
  | .not e => e.info
  | .boolop _ es => es.info
  | .compare l _ rs => l.info +ᵢ rs.info
  | .call f args _ kw => f.info +ᵢ args.info +ᵢ kw.info
  | .ifExp c a b => c.info +ᵢ a.info +ᵢ b.info
  | .tuple es => es.info
  | .list es => es.info
  | .set es => es.info
  | .dict es => es.info
  | .starred e => e.info
  | .joined es => es.info
  | .formatted e s => e.info +ᵢ s.info
  | .comp _ elt gens => gens.first +ᵢ (elt.info +ᵢ gens.inner).hide gens.targets
  | .genexp _ elt gens => gens.first +ᵢ (elt.info +ᵢ gens.inner).close gens.targets
  | .yield e => e.info +ᵢ {yld := true}
  | .absent => {}
def Exprs.info : Exprs → Info
  | .nil => {}
  | .cons e es => e.info +ᵢ es.info
/-- The outermost iterable is evaluated in the enclosing scope. -/
def Gens.first : Gens → Info
  | .nil => {}
  | .cons _ it _ _ => it.info
def Gens.inner : Gens → Info
  | .nil => {}
  | .cons t _ ifs rest => t.info +ᵢ ifs.info +ᵢ rest.first +ᵢ rest.inner
end

/-- Store targets: names are bound, everything else in the target is read. -/
def bindInfo (t : Expr) : Info :=
  match t with
  | .name _ | .tuple _ | .starred _ => {bind := t.targets}
  | _ => t.info

def bindInfos : Exprs → Info
  | .nil => {}
  | .cons t ts => bindInfo t +ᵢ bindInfos ts

mutual
def Stmt.info : Stmt → Info
  | .expr e => e.info
  | .assign ts v => v.info +ᵢ bindInfos ts
  | .aug t _ v => t.info +ᵢ bindInfo t +ᵢ v.info
  | .ite c a b => c.info +ᵢ a.info +ᵢ b.info
  | .forIn t it body => it.info +ᵢ bindInfo t +ᵢ body.info
  | .with_ items body => items.info +ᵢ body.info
  | .try_ body hs orelse fin => body.info +ᵢ hs.info +ᵢ orelse.info +ᵢ fin.info
  | .raise e c => e.info +ᵢ c.info
  | .ret e => e.info
  | .pass => {}
  | .def_ _ x ps ds body => ds.info +ᵢ {bind := [x]} +ᵢ body.info.close (ps ++ body.info.bind)
def Stmts.info : Stmts → Info
  | .nil => {}
  | .cons s ss => s.info +ᵢ ss.info
def Items.info : Items → Info
  | .nil => {}
  | .cons c t rest => c.info +ᵢ bindInfo t +ᵢ rest.info
def Handlers.info : Handlers → Info
  | .nil => {}
  | .cons t x body rest => t.info +ᵢ {bind := x.toList} +ᵢ body.info +ᵢ rest.info
end

/-- Without repetitions; the first occurrence stays. -/
def dedup : List Name → List Name
  | [] => []
  | x :: xs => x :: (dedup xs).filter (· != x)

/-- Where a name lives. `cell`: in a cell object, own or of an enclosing function. -/
inductive Kind
  | fast | cell | global

/-- `fast`: plain locals. `cell`: own locals captured by a nested function. `free`: names of
    enclosing functions. Any other name is global (or built in). -/
structure Scope where
  fast : List Name
  cell : List Name
  free : List Name
  /-- names bound by `import` statements at module level -/
  imports : List Name

/-- What surrounds a function: names local to the enclosing functions, and names that the module
    binds by `import`. -/
structure Around where
  outer : List Name
  imports : List Name

def Scope.kind (sc : Scope) (x : Name) : Kind :=
  if sc.fast.contains x then .fast
  else if sc.cell.contains x || sc.free.contains x then .cell
  else .global

/-- Inside a comprehension its targets are plain locals. -/
def Scope.within (sc : Scope) (xs : List Name) : Scope :=
  {sc with fast := xs ++ sc.fast}

def Scope.all (sc : Scope) : List Name := sc.fast ++ sc.cell ++ sc.free

/-- The hidden parameter of a generator expression (`.0`). -/
def dot0 : Name := n!".0"

def Src.params : Src → List Name
  | .fn ps _ => ps
  | .genexp _ _ => [dot0]

def Src.info : Src → Info
  | .fn _ body => body.info
  | .genexp elt gens =>
    let i := elt.info +ᵢ gens.inner
    ⟨i.use, i.cap, gens.targets, true⟩

/-- The scope of a function. -/
def Src.scope (src : Src) (cx : Around) : Scope :=
  let i := src.info
  let locals := dedup (src.params ++ i.bind)
  ⟨locals.filter (!i.cap.contains ·), locals.filter (i.cap.contains ·),
   cx.outer.filter (!locals.contains ·), cx.imports⟩

/-- `mod.a(...)` with an imported module `mod`: here CPython reads the attribute as usual, for any
    other `v.a(...)` it looks up a method. -/
def Scope.isImport (sc : Scope) (e : Expr) : Bool :=
  match e with
  | .name x => sc.imports.contains x
  | _ => false

/-- Base-256 digits, most significant first, without the leading marker byte. -/
def digits : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | f + 1, n, acc => if n ≤ 1 then acc else digits f (n / 256) (n % 256 :: acc)

def lexLt : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => if a = b then lexLt as bs else a < b

/-- Alphabetical order of names. -/
def nameLt (a b : Name) : Bool := lexLt (digits 200 a []) (digits 200 b [])

def insertName (x : Name) : List Name → List Name
  | [] => [x]
  | y :: ys => if nameLt x y then x :: y :: ys else y :: insertName x ys

/-- The names of enclosing functions that a function uses, alphabetically: the order of the cells
    in its closure. -/
def Src.closure (src : Src) (outer : List Name) : List Name :=
  let i := src.info
  let locals := src.params ++ i.bind
  ((dedup i.use).filter fun x => outer.contains x && !locals.contains x).foldr insertName []

/-! ### Constant expressions -/

/-- `2 ** 64` and the like: exact arithmetic on integer literals. -/
def foldInt : BinOp → Nat → Nat → Option Nat
  | .add, a, b => some (a + b)
  | .mult, a, b => some (a * b)
  | .pow, a, b => some (a ^ b)
  | _, _, _ => .none

mutual
/-- Literals, tuples of literals and foldable arithmetic on integer literals. -/
def constOf : Expr → Option Const
  | .const c => some c
  | .absent => some .none
  | .binop o l r =>
    match constOf l, constOf r with
    | some (.int a), some (.int b) => (foldInt o a b).map .int
    | _, _ => .none
  | .tuple es => (constsOf es).map .tuple
  | .joined (.cons (.const c) .nil) => some c
  | _ => .none
def constsOf : Exprs → Option Consts
  | .nil => some .nil
  | .cons e es =>
    match constOf e, constsOf es with
    | some c, some cs => some (.cons c cs)
    | _, _ => .none
end

end PyBC
