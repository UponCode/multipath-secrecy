/-
A compiler from raw trees to a list of micro operations, in the order in which CPython 3.13 emits
instructions. Nothing here has to be trusted: `Correct.lean` proves that running the result agrees
with the evaluator, and `Check.lean` compares the result with the captured code.

Code is written backwards from its continuation `k`. The position of an instruction is the number
of instructions from it to the end, so labels do not change when code is put in front. Every
instruction carries its exception handler.
-/
import PyBC.Machine
set_option autoImplicit false
namespace PyBC

structure Ins where
  m : Mic
  tgt : Nat
  h : Option Hd

abbrev Cd := List Ins

/-- The code from position `l` on. -/
def lab (C : Cd) (l : Nat) : Cd := C.drop (C.length - l)

variable {X S : Type}

/-- One step of compiled code. Slots are the names themselves. -/
def cstep (O : Ops X S) (C : Cd) : Cfg Cd X S → Cfg Cd X S
  | .run (i :: k) d => (exec O id i.m d).cfg k (lab C) i.tgt i.h
  | .run [] _ => .stuck
  | r => r

def pi (h : Option Hd) (m : PMic) : Ins := ⟨.pur m, 0, h⟩
def ji (h : Option Hd) (m : PMic) (l : Nat) : Ins := ⟨.pur m, l, h⟩
def li (h : Option Hd) (a : LMic) (x : Name) : Ins := ⟨.loc a x, 0, h⟩

/-- Jump to a position. -/
def jmp (l : Nat) : Ins := ji none .jmp l

/-- For forms without a meaning: loops for ever, as the evaluator gives no result. -/
def spin (k : Cd) : Cd := jmp (k.length + 1) :: k

/-- Code in a context: handler, stack depth, continuation. -/
abbrev CoV := Option Hd → Nat → Cd → Cd

structure CoE where
  /-- push the value -/
  val : CoV
  /-- jump to the label if the truth value is the given one, else go on -/
  cond : Bool → Nat → CoV
  /-- push callable and self or NULL -/
  callee : CoV

def CoE.of (v : CoV) : CoE :=
  ⟨v, fun c l h d k => v h d (pi h .toBool :: ji h (.pjump c) l :: k),
   fun h d k => v h d (pi h .null :: k)⟩

def cSpin : CoV := fun _ _ k => spin k

def loadName (sc : Scope) (x : Name) : CoV := fun h _ k =>
  match sc.kind x with
  | .fast => li h .fastChk x :: k
  | .cell => li h .derefChk x :: k
  | .global => pi h (.op (.global x) 0) :: k

def setName (sc : Scope) (x : Name) : CoV := fun h _ k =>
  match sc.kind x with
  | .fast => li h .setV x :: k
  | .cell => li h .setDerefChk x :: k
  | .global => spin k

def cmpMic : CmpOp → PMic
  | .is => .isOp false
  | .isNot => .isOp true
  | .isIn => .contains false
  | .notIn => .contains true
  | o => .op (.compare o) 2

/-- The result of `is`, `in` and their negations is a truth value already. -/
def testCmp (o : CmpOp) (h : Option Hd) (k : Cd) : Cd :=
  match o with
  | .is | .isNot | .isIn | .notIn => k
  | _ => pi h .toBool :: k

/-- The last comparison of a condition; `x is not None` is tested as `x is None`. -/
def lastCmp (o : CmpOp) (r : Expr) (c : Bool) (l : Nat) (h : Option Hd) (k : Cd) : Cd :=
  match o, r with
  | .isNot, .const .none => pi h (.isOp false) :: ji h (.pjump !c) l :: k
  | o, _ => pi h (cmpMic o) :: testCmp o h (ji h (.pjump c) l :: k)

def namesConst (xs : List Name) : Const := .tuple (xs.foldr (fun x cs => .cons (.str x) cs) .nil)

/-- Closure cells, then the function object. -/
def cFun (id : Nat) (xs : List Name) (h : Option Hd) (k : Cd) : Cd :=
  if xs.isEmpty then pi h (.const (.code id)) :: pi h (.op .mkFun 1) :: k
  else xs.foldr (fun x k => li h .fastChk x :: k)
    (pi h (.tuple xs.length) :: pi h (.const (.code id)) :: pi h (.op .mkFun 1) ::
      pi h (.op (.setFunAttr 8) 2) :: k)

/-- Keys of a display if all of them are literals. -/
def keyConsts : Exprs → Option Consts
  | .nil => some .nil
  | .cons (.const c) (.cons _ kvs) => (keyConsts kvs).map (.cons c)
  | _ => none

def Consts.toList : Consts → List Const
  | .nil => []
  | .cons c cs => c :: cs.toList

def Consts.ofList : List Const → Consts
  | [] => .nil
  | c :: cs => .cons c (.ofList cs)

/-- Save and unbind the targets of a comprehension. -/
def saves (h : Option Hd) (xs : List Name) (k : Cd) : Cd :=
  xs.foldr (fun x k => li h .clear x :: k) k

def restores (h : Option Hd) (xs : List Name) (k : Cd) : Cd :=
  xs.foldr (fun x k => li h .set x :: k) k

/-- An inlined comprehension with targets `xs`. `first` pushes the iterator of the enclosing scope,
    `loops` runs the loops, `out` is the normal end, before the jump to `k`. -/
def compCode (kd : CompKind) (xs : List Name) (first loops : CoV) (out : Option Hd → Cd → Cd) :
    CoV := fun h d k =>
  let clean := pi h (.swap 0) :: pi h .pop :: pi h (.swap (xs.length - 1)) ::
    restores h xs.reverse (pi h (.reraise 0) :: k)
  let hc := some ⟨clean.length, d + xs.length + 1, false⟩
  first h d (saves h xs (pi h (.swap (xs.length - 1)) :: pi hc (.op kd.new 0) ::
    pi hc (.swap 0) :: loops hc (d + xs.length + 1) (out h (jmp k.length :: clean))))

/-- The normal end of a comprehension: the result goes under the saved variables. -/
def compOut (xs : List Name) (h : Option Hd) (k : Cd) : Cd :=
  pi h (.swap (xs.length - 1)) :: restores h xs.reverse k

/-- The normal end when the result is assigned to a plain local variable `t` that is not one of
    the targets: CPython stores it first and then restores the saved variables. -/
def compOutTo (t : Name) (xs : List Name) (h : Option Hd) (k : Cd) : Cd :=
  li h .setV t :: restores h (xs.dropLast.reverse ++ xs.getLast?.toList) k

/-- The next target is the same plain local variable: the first value is dropped at once. -/
def sameNext (sc : Scope) (t : Expr) (ts : Exprs) : Bool :=
  match t, ts with
  | .name x, .cons (.name y) _ =>
    match sc.kind x with
    | .fast => x == y
    | _ => false
  | _, _ => false

/-- A loop whose head has the label that `body` is given for its back jumps. -/
def fixHead (body : Nat → Cd) : Cd := body (body 0).length

mutual
def cE : Scope → Expr → CoE
  | _, .const c => .of fun h _ k => pi h (.const c) :: k
  | sc, .name x => .of (loadName sc x)
  | sc, .attr e a =>
    { CoE.of fun h d k => (cE sc e).val h d (pi h (.op (.attr a) 1) :: k) with
      callee := fun h d k => (cE sc e).val h d (
        if sc.isImport e then pi h (.op (.attr a) 1) :: pi h .null :: k
        else pi h (.method a) :: k) }
  | sc, .subscript e (.slice lo hi) => .of fun h d k =>
    (cE sc e).val h d ((cE sc lo).val h (d + 1) ((cE sc hi).val h (d + 2)
      (pi h (.op .slice 3) :: k)))
  | sc, .subscript e i => .of fun h d k =>
    (cE sc e).val h d ((cE sc i).val h (d + 1) (pi h (.op .subscr 2) :: k))
  | _, .slice _ _ => .of cSpin
  | sc, .binop o l r => .of fun h d k =>
    match constOf (.binop o l r) with
    | some c => pi h (.const c) :: k
    | none => (cE sc l).val h d ((cE sc r).val h (d + 1) (pi h (.op (.binary o false) 2) :: k))
  | sc, .not e =>
    { val := fun h d k => (cE sc e).val h d (pi h .toBool :: pi h .not :: k)
      cond := fun c l => (cE sc e).cond (!c) l
      callee := cSpin }
  | sc, .boolop isOr es =>
    { val := cBool sc isOr es
      cond := cBoolC sc isOr es
      callee := cSpin }
  | sc, .compare l ops rs =>
    { val := fun h d k => if ops.length ≠ rs.count then spin k else (cE sc l).val h d (
        if ops.length = 1 then cCmp sc ops rs 0 h d k
        else
          let clean := pi h (.swap 0) :: pi h .pop :: k
          cCmp sc ops rs clean.length h d (jmp k.length :: clean))
      cond := fun c j h d k => if ops.length ≠ rs.count then spin k else (cE sc l).val h d (
        if ops.length = 1 then cCmpC sc ops rs c j 0 h d k
        else
          let clean := pi h .pop :: (if c then k else jmp j :: k)
          cCmpC sc ops rs c j clean.length h d (jmp k.length :: clean))
      callee := cSpin }
  | sc, .call f args kws kvs => .of fun h d k =>
    if kws.length ≠ kvs.count then spin k
    else if args.hasStar then
      let kw : Cd :=
        if kws.isEmpty then pi h (.callEx false) :: k
        else if kvs.count = 1 then
          pi h (.const (.str (kws.headD 0))) :: cEs sc kvs h (d + 4) (pi h (.op .dict 2) ::
            pi h (.callEx true) :: k)
        else cEs sc kvs h (d + 3) (pi h (.const (namesConst kws)) ::
              pi h (.keyMap kvs.count) :: pi h (.callEx true) :: k)
      (cE sc f).val h d (pi h .null ::
        match args with
        | .cons (.starred e) .nil => (cE sc e).val h (d + 2) kw
        | args => cStar sc args 0 h (d + 2) (pi h (.op .listToTuple 1) :: kw))
    else
      (cE sc f).callee h d (cEs sc args h (d + 2) (
        if kws.isEmpty then pi h (.call args.count) :: k
        else cEs sc kvs h (d + 2 + args.count) (pi h (.const (namesConst kws)) ::
          pi h (.callKw (args.count + kvs.count)) :: k)))
  | sc, .ifExp c a b =>
    { val := fun h d k =>
        let cb := (cE sc b).val h d k
        (cE sc c).cond false cb.length h d ((cE sc a).val h d (jmp k.length :: cb))
      cond := fun cc l h d k =>
        let cb := (cE sc b).cond cc l h d k
        (cE sc c).cond false cb.length h d ((cE sc a).cond cc l h d (jmp k.length :: cb))
      callee := cSpin }
  | sc, .tuple es => .of fun h d k =>
    if es.hasStar then cStar sc es 0 h d (pi h (.op .listToTuple 1) :: k)
    else match constsOf es with
      | some cs => pi h (.const (.tuple cs)) :: k
      | none => cEs sc es h d (pi h (.tuple es.count) :: k)
  | sc, .list es => .of fun h d k =>
    if es.hasStar then cStar sc es 0 h d k
    else match constsOf es, decide (2 < es.count) with
      | some cs, true => pi h (.op .list 0) :: pi h (.const (.tuple cs)) ::
          pi h (.into .listExtend 1 0) :: k
      | _, _ => cEs sc es h d (pi h (.op .list es.count) :: k)
  | sc, .set es => .of fun h d k =>
    if es.hasStar then spin k
    else cEs sc es h d (pi h (.op .set es.count) :: k)
  | sc, .dict kvs => .of fun h d k =>
    if kvs.count ≤ 2 * bigDict then
      match keyConsts kvs, decide (2 < kvs.count) with
      | some cs, true => cVals sc kvs h d (pi h (.const (.tuple cs)) ::
          pi h (.keyMap (kvs.count / 2)) :: k)
      | _, _ => cEs sc kvs h d (pi h (.op .dict kvs.count) :: k)
    else if kvs.count < 2 * (bigDict + 3) || 2 * (2 * bigDict + 1) < kvs.count then spin k
    else pi h (.op .dict 0) :: cAdd sc (bigDict + 1) [] kvs h d k
  | _, .starred _ => .of cSpin
  | sc, .joined (.cons e .nil) => .of (cE sc e).val
  | sc, .joined es => .of fun h d k => cEs sc es h d (pi h (.op .joinStr es.count) :: k)
  | sc, .formatted e .absent => .of fun h d k => (cE sc e).val h d (pi h (.op .format 1) :: k)
  | sc, .formatted e spec => .of fun h d k =>
    (cE sc e).val h d ((cE sc spec).val h (d + 1) (pi h (.op .formatSpec 2) :: k))
  | sc, .comp kd elt gens => .of
    (if gens.targets.isEmpty then cSpin
     else
      compCode kd (dedup gens.targets) (cFirst sc gens)
        (cGens (sc.within gens.targets) gens true gens.count (fun i h d k =>
          (cE (sc.within gens.targets) elt).val h d (pi h (.into kd.add 1 i) :: k)))
        (compOut (dedup gens.targets)))
  | sc, .genexp id elt gens => .of fun h d k =>
    cFun id ((Src.genexp elt gens).closure sc.all) h (cFirst sc gens h (d + 1)
      (pi h (.call 0) :: k))
  | sc, .yield e => .of fun h d k => (cE sc e).val h d (pi h (.op .yield 1) :: k)
  | _, .absent => .of fun h _ k => pi h (.const .none) :: k

def cBool : Scope → Bool → Exprs → CoV
  | _, _, .nil => cSpin
  | sc, _, .cons e .nil => (cE sc e).val
  | sc, isOr, .cons e es => fun h d k =>
    (cE sc e).val h d (pi h (.copy 0) :: pi h .toBool :: ji h (.pjump isOr) k.length ::
      pi h .pop :: cBool sc isOr es h d k)

def cBoolC : Scope → Bool → Exprs → Bool → Nat → CoV
  | _, _, .nil, _, _ => cSpin
  | sc, _, .cons e .nil, c, l => (cE sc e).cond c l
  | sc, isOr, .cons e es, c, l => fun h d k =>
    (cE sc e).cond isOr (if isOr = c then l else k.length) h d (cBoolC sc isOr es c l h d k)

/-- A chain of comparisons. The left operand is on the stack; `d` does not count it. `lc` is the
    position where a false comparison goes that is not the last one: there the result and, below
    it, the operand that was kept for the next comparison lie on the stack. -/
def cCmp : Scope → List CmpOp → Exprs → Nat → CoV
  | sc, [o], .cons r .nil, _ => fun h d k => (cE sc r).val h (d + 1) (pi h (cmpMic o) :: k)
  | sc, o :: ops, .cons r rs, lc => fun h d k =>
    (cE sc r).val h (d + 1) (pi h (.swap 0) :: pi h (.copy 1) :: pi h (cmpMic o) ::
      pi h (.copy 0) :: pi h .toBool :: ji h (.pjump false) lc :: pi h .pop ::
      cCmp sc ops rs lc h d k)
  | _, _, _, _ => cSpin

/-- The same for a condition; at `lc` only the kept operand is on the stack. -/
def cCmpC : Scope → List CmpOp → Exprs → Bool → Nat → Nat → CoV
  | sc, [o], .cons r .nil, c, l, _ => fun h d k =>
    (cE sc r).val h (d + 1) (lastCmp o r c l h k)
  | sc, o :: ops, .cons r rs, c, l, lc => fun h d k =>
    (cE sc r).val h (d + 1) (pi h (.swap 0) :: pi h (.copy 1) :: pi h (cmpMic o) ::
      testCmp o h (ji h (.pjump false) lc :: cCmpC sc ops rs c l lc h d k))
  | _, _, _, _, _, _ => cSpin

def cEs : Scope → Exprs → CoV
  | _, .nil => fun _ _ k => k
  | sc, .cons e es => fun h d k => (cE sc e).val h d (cEs sc es h (d + 1) k)

/-- `n` elements lie on the stack above depth `d`. -/
def cStar : Scope → Exprs → Nat → CoV
  | _, .nil, n => fun h _ k => pi h (.op .list n) :: k
  | sc, .cons (.starred e) es, n => fun h d k =>
    pi h (.op .list n) :: (cE sc e).val h (d + 1) (pi h (.into .listExtend 1 0) ::
      cMore sc es h d k)
  | sc, .cons e es, n => fun h d k => (cE sc e).val h (d + n) (cStar sc es (n + 1) h d k)

/-- The list lies on the stack above depth `d`. -/
def cMore : Scope → Exprs → CoV
  | _, .nil => fun _ _ k => k
  | sc, .cons (.starred e) es => fun h d k =>
    (cE sc e).val h (d + 1) (pi h (.into .listExtend 1 0) :: cMore sc es h d k)
  | sc, .cons e es => fun h d k =>
    (cE sc e).val h (d + 1) (pi h (.into .listAppend 1 0) :: cMore sc es h d k)

/-- The values of a dictionary display. -/
def cVals : Scope → Exprs → CoV
  | sc, .cons _ (.cons v kvs) => fun h d k => (cE sc v).val h d (cVals sc kvs h (d + 1) k)
  | _, _ => fun _ _ k => k

/-- The dictionary lies on the stack above depth `d`, and above it the values for `ks`. -/
def cAdd : Scope → Nat → List Const → Exprs → CoV
  | sc, m + 1, ks, .cons a (.cons v kvs) => fun h d k =>
    (cE sc a).val h (d + 1) ((cE sc v).val h (d + 2) (pi h (.into .mapAdd 2 0) ::
      cAdd sc m ks kvs h d k))
  | sc, 0, ks, .cons (.const c) (.cons v kvs) => fun h d k =>
    (cE sc v).val h (d + 1 + ks.length) (cAdd sc 0 (ks ++ [c]) kvs h d k)
  | _, 0, ks, .nil => fun h _ k =>
    pi h (.const (.tuple (.ofList ks))) :: pi h (.keyMap ks.length) ::
      pi h (.into .dictUpdate 1 0) :: k
  | _, _, _, _ => cSpin

def cFirst : Scope → Gens → CoV
  | _, .nil => cSpin
  | sc, .cons _ it _ _ => fun h d k => (cE sc it).val h d (pi h (.op .iter 1) :: k)

/-- `d` does not count the value of the first iterable. The body is told how many iterators lie
    between the top of the stack and the container. -/
def cGens : Scope → Gens → Bool → Nat → (Nat → CoV) → CoV
  | _, .nil, _, i, body => body i
  | sc, .cons t it ifs rest, first, i, body => fun h d k =>
    let loop := pi h (.op .iter 1) :: fixHead fun l =>
      ji h .forIter k.length :: cT sc t h (d + 1) (cIfs sc ifs l h (d + 1)
        (cGens sc rest false i body h (d + 1) (jmp l :: k)))
    if first then loop else (cE sc it).val h d (pi h (.op .iter 1) :: loop)

def cIfs : Scope → Exprs → Nat → CoV
  | _, .nil, _ => fun _ _ k => k
  | sc, .cons c cs, l => fun h d k => (cE sc c).cond false l h d (cIfs sc cs l h d k)

/-- Store the top of the stack; `d` does not count it. -/
def cT : Scope → Expr → CoV
  | sc, .name x => setName sc x
  | sc, .attr e a => fun h d k => (cE sc e).val h (d + 1) (pi h (.eff (.storeAttr a) 2) :: k)
  | _, .subscript _ (.slice _ _) => cSpin
  | sc, .subscript e i => fun h d k =>
    (cE sc e).val h (d + 1) ((cE sc i).val h (d + 2) (pi h (.eff .storeSubscr 3) :: k))
  | sc, .tuple es => fun h d k =>
    (match es.starPos with
      | none => pi h (.unpack es.count none)
      | some i => pi h (.unpack i (some (es.count - i - 1)))) :: cTs sc es h d k
  | sc, .starred e => cT sc e
  | _, _ => cSpin

def cTs : Scope → Exprs → CoV
  | _, .nil => fun _ _ k => k
  | sc, .cons t ts => fun h d k =>
    if sameNext sc t ts then pi h .pop :: cTs sc ts h d k
    else cT sc t h (d + ts.count) (cTs sc ts h d k)
end

/-- `t1 = t2 = ... = v` with the value on the stack; `d` does not count it. -/
def cEach (sc : Scope) : Exprs → CoV
  | .nil => fun h _ k => pi h .pop :: k
  | .cons t .nil => cT sc t
  | .cons t ts => fun h d k => pi h (.copy 0) :: cT sc t h (d + 1) (cEach sc ts h d k)

/-- What a `return` has to undo on its way out, innermost block first, with the handler that is
    active outside the block. `stop`: no meaning. -/
inductive Block
  | with_ (h : Option Hd)
  | loop (h : Option Hd)
  | stop

/-- Leave all blocks and return: the value on top of the stack, or a constant. -/
def leave (c : Option Const) (k : Cd) : List Block → Cd
  | [] =>
    match c with
    | none => pi none .ret :: k
    | some c => pi none (.const c) :: pi none .ret :: k
  | .with_ h :: bs =>
    let rest := pi h (.const .none) :: pi h (.const .none) :: pi h (.const .none) ::
      pi h (.call 2) :: pi h .pop :: leave c k bs
    match c with
    | none => pi h (.swap 0) :: rest
    | some _ => rest
  | .loop h :: bs =>
    match c with
    | none => pi h (.swap 0) :: pi h .pop :: leave c k bs
    | some _ => pi h .pop :: leave c k bs
  | .stop :: _ => spin k

abbrev CoS := Option Hd → Nat → List Block → Cd → Cd

/-- The last part of every handler that ran with an exception being handled: restore the previous
    one and go on with the new exception. -/
def cleanup (h : Option Hd) (k : Cd) : Cd :=
  pi h (.copy 2) :: pi h .popExc :: pi h (.reraise 1) :: k

def finallyCode (m fin : CoS) : CoS := fun h d _ k =>
  let clean := cleanup h k
  let hc := some ⟨clean.length, d + 1, true⟩
  let hand := pi hc .pushExc :: fin hc (d + 2) [.stop] (pi hc (.reraise 0) :: clean)
  m (some ⟨hand.length, d, false⟩) d [.stop] (fin h d [.stop] (jmp k.length :: hand))

/-- `hs` gets the label of the end, the outer handler, the inner one and the depth. -/
def exceptCode (m : CoS) (hs : Nat → Option Hd → CoV) (els : CoS) : CoS := fun h d bs k =>
  let clean := cleanup h k
  let hc := some ⟨clean.length, d + 1, true⟩
  let hand := pi hc .pushExc :: hs k.length h hc d (pi hc (.reraise 0) :: clean)
  m (some ⟨hand.length, d, false⟩) d bs (els h d bs (jmp k.length :: hand))

/-- One `with` item; `inner` is the store or pop of the value and the rest. -/
def withCode (inner : CoS) : CoS := fun h d bs k =>
  let clean := cleanup h k
  let hc := some ⟨clean.length, d + 3, true⟩
  let sup := pi hc .pop :: pi h .popExc :: pi h .pop :: pi h .pop :: jmp k.length :: clean
  let hand := pi hc .pushExc :: pi hc .exitExc :: pi hc .toBool ::
    ji hc (.pjump true) sup.length :: pi hc (.reraise 2) :: sup
  pi h .enter :: inner (some ⟨hand.length, d + 1, true⟩) (d + 1) (.with_ h :: bs)
    (pi h (.const .none) :: pi h (.const .none) :: pi h (.const .none) :: pi h (.call 2) ::
      pi h .pop :: jmp k.length :: hand)

def plainNames (sc : Scope) (a b : Expr) : Option (Name × Name) :=
  match a, b with
  | .name x, .name y =>
    match sc.kind x, sc.kind y with
    | .fast, .fast => if x = y then none else some (x, y)
    | _, _ => none
  | _, _ => none

mutual
def cS : Scope → Stmt → CoS
  | _, .expr (.const _) => fun _ _ _ k => k
  | sc, .expr e => fun h d _ k => (cE sc e).val h d (pi h .pop :: k)
  | sc, .assign ts e => fun h d _ k =>
    match ts, e with
    | .cons (.tuple (.cons t1 (.cons t2 .nil))) .nil, .tuple (.cons e1 (.cons e2 .nil)) =>
      if (constsOf (.cons e1 (.cons e2 .nil))).isSome || (Exprs.cons e1 (.cons e2 .nil)).hasStar
          || (Exprs.cons t1 (.cons t2 .nil)).hasStar then
        (cE sc (.tuple (.cons e1 (.cons e2 .nil)))).val h d
          (cEach sc (.cons (.tuple (.cons t1 (.cons t2 .nil))) .nil) h d k)
      else
        -- no tuple is built
        (cE sc e1).val h d ((cE sc e2).val h (d + 1) (
          match plainNames sc t1 t2 with
          | some (x, y) => li h .setV y :: li h .setV x :: k
          | none => pi h (.swap 0) :: cT sc t1 h (d + 1) (cT sc t2 h d k)))
    | .cons (.name t) .nil, .comp kd elt gens =>
      match sc.kind t, gens.targets.contains t, gens.targets.isEmpty with
      | .fast, false, false =>
        compCode kd (dedup gens.targets) (cFirst sc gens)
          (cGens (sc.within gens.targets) gens true gens.count (fun i h d k =>
            (cE (sc.within gens.targets) elt).val h d (pi h (.into kd.add 1 i) :: k)))
          (compOutTo t (dedup gens.targets)) h d k
      | _, _, _ => (cE sc (.comp kd elt gens)).val h d (cT sc (.name t) h d k)
    | ts, e => (cE sc e).val h d (cEach sc ts h d k)
  | sc, .aug (.name x) o e => fun h d _ k =>
    loadName sc x h d ((cE sc e).val h (d + 1) (pi h (.op (.binary o true) 2) ::
      setName sc x h d k))
  | sc, .aug (.attr t a) o e => fun h d _ k =>
    (cE sc t).val h d (pi h (.copy 0) :: pi h (.op (.attr a) 1) :: (cE sc e).val h (d + 2)
      (pi h (.op (.binary o true) 2) :: pi h (.swap 0) :: pi h (.eff (.storeAttr a) 2) :: k))
  | _, .aug _ _ _ => fun _ _ _ k => spin k
  | sc, .ite c a b => fun h d bs k =>
    let cb := cSs sc b h d bs k
    (cE sc c).cond false cb.length h d (cSs sc a h d bs (jmp k.length :: cb))
  | sc, .forIn t it body => fun h d bs k =>
    (cE sc it).val h d (pi h (.op .iter 1) :: fixHead fun l =>
      ji h .forIter k.length :: cT sc t h (d + 1) (cSs sc body h (d + 1) (.loop h :: bs)
        (jmp l :: k)))
  | sc, .with_ items body => cWith sc items (cSs sc body)
  | sc, .try_ body hs orelse fin =>
    let inner : CoS := match hs with
      | .nil => cSs sc body
      | hs => exceptCode (cSs sc body) (cHs sc hs) (cSs sc orelse)
    match fin with
    | .nil => inner
    | fin => finallyCode inner (cSs sc fin)
  | _, .raise .absent _ => fun h _ _ k => pi h (.raise 0) :: k
  | sc, .raise e .absent => fun h d _ k => (cE sc e).val h d (pi h (.raise 1) :: k)
  | sc, .raise e c => fun h d _ k =>
    (cE sc e).val h d ((cE sc c).val h (d + 1) (pi h (.raise 2) :: k))
  | sc, .ret e => fun h d bs k =>
    match constOf e with
    | some c => leave (some c) k bs
    | none => (cE sc e).val h d (leave none k bs)
  | _, .pass => fun _ _ _ k => k
  | sc, .def_ id x ps ds body => fun h d _ k =>
    match ds with
    | .nil => cFun id ((Src.fn ps body).closure sc.all) h (setName sc x h d k)
    | ds => (cE sc (.tuple ds)).val h d (cFun id ((Src.fn ps body).closure sc.all) h
        (pi h (.op (.setFunAttr 1) 2) :: setName sc x h d k))

def cSs : Scope → Stmts → CoS
  | _, .nil => fun _ _ _ k => k
  | sc, .cons s ss => fun h d bs k => cS sc s h d bs (cSs sc ss h d bs k)

def cWith : Scope → Items → CoS → CoS
  | _, .nil, body => body
  | sc, .cons c t rest, body => fun h d bs k =>
    (cE sc c).val h d (withCode (fun h d bs k =>
      (match t with
        | .absent => (pi h .pop :: ·)
        | t => cT sc t h d) (cWith sc rest body h d bs k)) h d bs k)

/-- `hc` is the handler of the clause, `h` the outer one, `d` the depth outside. -/
def cHs : Scope → Handlers → Nat → Option Hd → CoV
  | _, .nil, _, _ => fun _ _ k => k
  | sc, .cons t x body rest, lend, h => fun hc d k =>
    let next := cHs sc rest lend h hc d k
    (match t with
      | .absent => id
      | t => fun k => (cE sc t).val hc (d + 2) (pi hc .excMatch ::
          ji hc (.pjump false) next.length :: k))
      (match x with
        | none => pi hc .pop :: cSs sc body hc (d + 1) [.stop] (pi h .popExc :: jmp lend :: next)
        | some x =>
          match sc.kind x with
          | .fast =>
            let clean := pi hc (.const .none) :: li hc .setV x :: li hc .del x ::
              pi hc (.reraise 1) :: next
            li hc .setV x :: cSs sc body (some ⟨clean.length, d + 1, true⟩) (d + 1) [.stop]
              (pi h .popExc :: pi h (.const .none) :: li h .setV x :: li h .del x ::
                jmp lend :: clean)
          | _ => spin next)
end

/-- What an exception that leaves a generator body meets. -/
def genTail : Cd := [pi none (.op .stopIter 1), pi none (.reraise 1)]

/-- The code of a function: move captured locals to cells, start, body. -/
def Src.compile (src : Src) (cx : Around) : Cd :=
  let sc := src.scope cx
  let body : Cd :=
    if src.info.yld then
      let h : Option Hd := some ⟨2, 0, true⟩
      let k := pi none (.const .none) :: pi none .ret :: genTail
      pi none (.const .none) :: pi none .pop ::
        match src with
        | .fn _ body => cSs sc body h 0 [] k
        | .genexp elt gens => if gens.count = 0 then spin k else loadName sc dot0 h 0 (cGens sc gens true 0 (fun _ h d k =>
            (cE sc elt).val h d (pi h (.op .yield 1) :: pi h .pop :: k)) h 0 k)
    else
      match src with
      | .fn _ body => cSs sc body none 0 [] [pi none (.const .none), pi none .ret]
      | .genexp _ _ => spin []
  sc.cell.foldr (fun x k => li none .mkCell x :: k) body

end PyBC
