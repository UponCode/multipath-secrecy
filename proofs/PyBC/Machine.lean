/-
Machine semantics: the CPython 3.13 instructions that occur, over the same primitives.

A captured code object is the raw `co_code` (as `dis` shows it with `adaptive=False`: no
specialised instructions, inline caches still in place), the raw `co_exceptiontable`, the
constants, the names and the names of the local slots. Decoding is done here, not by the script.
Every instruction is a short list of micro operations on the operand stack, the local slots, the
exception being handled in this frame and the external state. A state without a meaning (wrong kind
of stack item, stack too short, unbound local read by an unchecked `LOAD_FAST`, unknown opcode,
index out of range) is `stuck`, which is neither a return nor an exception.

This is a specification of the interpreter loop for these instructions, written by hand after the
documentation of `dis` and the behaviour of CPython 3.13.14; it is trusted, like the evaluator.
The stack size, the flags of the code object and its line table are not used.

Conventions, besides those of the evaluator:
* `RESUME`, `NOP`, `COPY_FREE_VARS` (the cells of the closure are in their slots from the start)
  do nothing. `RETURN_GENERATOR` pushes the `None` that the first `next` sends, so a machine run of
  a generator starts with its first resumption; creating the generator object is the caller's
  `call` primitive. A generator that gets `throw` or `close` before its first `next` runs none of
  its body and is not modelled.
* `CALL` passes the item below the arguments as first argument unless it is NULL. This is how
  method calls and the normal `with` exit work.
* The integer `lasti` that an exception table entry asks to push only serves tracebacks; it is a
  stack item without content. `PUSH_EXC_INFO`/`POP_EXCEPT` save and restore the handled exception
  of this frame; `none` stands for "none in this frame" and what callers handle is a part of the
  external state.
* `END_FOR; POP_TOP` after a loop is skipped by an exhausted `FOR_ITER`, as in 3.13.
* `DICT_MERGE` has the stack effect of `DICT_UPDATE`. Which forms have a meaning is up to the primitive `dictMerge`; the one of
  `BCRun.Call` has one only for the empty dictionary of `BUILD_MAP 0` as target and a dictionary as source, the form of a call
  `f(.., **kwargs)` without other keywords.
-/
import PyBC.Eval
set_option autoImplicit false
namespace PyBC

/-- Operand stack items. -/
inductive Item (X : Type)
  | val (v : Val X)
  | null
  | lasti
  /-- the handled exception saved by `PUSH_EXC_INFO` -/
  | saved (p : Option (Val X))

/-- Micro operations that do not touch local slots. -/
inductive PMic
  | jmp
  | const (c : Const)
  | null
  | tuple (n : Nat)
  /-- pop `n` values, push the result -/
  | op (o : Op) (n : Nat)
  /-- pop `n` values, drop the result -/
  | eff (o : Op) (n : Nat)
  /-- pop `n` values; the container is `i` items further down and stays; drop the result -/
  | into (o : Op) (n i : Nat)
  /-- dictionary from `n` values and a tuple of `n` keys on top -/
  | keyMap (n : Nat)
  | method (a : Name)
  | call (n : Nat)
  | callKw (n : Nat)
  | callEx (kw : Bool)
  | isOp (inv : Bool)
  | contains (inv : Bool)
  | excMatch
  | not
  | toBool
  | unpack (before : Nat) (after : Option Nat)
  | pop
  /-- push a copy of the item with `i` items above it -/
  | copy (i : Nat)
  /-- exchange the top with the item that has `i + 1` items above it -/
  | swap (i : Nat)
  | forIter
  | enter
  | exitExc
  | pushExc
  | popExc
  | raise (n : Nat)
  | reraise (n : Nat)
  /-- pop a truth value, jump if it is `b` -/
  | pjump (b : Bool)
  | ret

/-- Micro operations on a local slot. The variants `..Chk` and `setV` are used by compiled trees
    only; the others are what the captured instructions mean. -/
inductive LMic
  /-- `LOAD_FAST`: stuck if unbound -/
  | fast
  /-- `LOAD_FAST_CHECK`: raises if unbound -/
  | fastChk
  /-- `STORE_FAST`: a NULL on the stack unbinds the slot -/
  | set
  /-- as `set`, stuck on NULL -/
  | setV
  | del
  /-- `LOAD_FAST_AND_CLEAR`: pushes NULL for an unbound slot -/
  | clear
  /-- `LOAD_DEREF`: stuck if the slot has no cell, raises if the cell is empty -/
  | deref
  /-- as `deref`, raises also if the slot has no cell -/
  | derefChk
  | setDeref
  | setDerefChk
  | mkCell

inductive Mic
  | pur (m : PMic)
  | loc (a : LMic) (x : Nat)

variable {X S : Type}

/-- State of a machine without its position. `L` maps slots to their contents. -/
structure Data (X S : Type) where
  stk : List (Item X)
  L : Nat → Option (Val X)
  cur : Option (Val X)
  s : S

/-- Result of a micro operation. -/
inductive Act (A X S : Type)
  | next (a : A)
  /-- take the jump of the instruction -/
  | jump (a : A)
  | exc (e : Val X) (a : A)
  | ret (v : Val X) (s : S)
  | stuck

/-- The part of the state that `PMic` works on. -/
structure PData (X S : Type) where
  stk : List (Item X)
  cur : Option (Val X)
  s : S

/-- Pop `n` values; they are returned in the order in which they were pushed. -/
def takeVals : Nat → List (Item X) → Option (List (Val X) × List (Item X))
  | 0, st => some ([], st)
  | n + 1, .val v :: st =>
    match takeVals n st with
    | some (vs, r) => some (vs ++ [v], r)
    | none => none
  | _, _ => none

/-- Push the result of a primitive, or raise. -/
def push (r : List (Item X)) (cur : Option (Val X)) :
    Except (Val X) (Val X) × S → Act (PData X S) X S
  | (.ok v, s) => .next ⟨.val v :: r, cur, s⟩
  | (.error e, s) => .exc e ⟨r, cur, s⟩

/-- Drop the result of a primitive, or raise. -/
def drop (r : List (Item X)) (cur : Option (Val X)) :
    Except (Val X) (Val X) × S → Act (PData X S) X S
  | (.ok _, s) => .next ⟨r, cur, s⟩
  | (.error e, s) => .exc e ⟨r, cur, s⟩

/-- Raise the exception object that a primitive makes, or the one it fails with. -/
def fail {A : Type} (mk : S → A) : Except (Val X) (Val X) × S → Act A X S
  | (.ok e, s) => .exc e (mk s)
  | (.error e, s) => .exc e (mk s)

def selfArgs : Item X → Option (List (Val X))
  | .val v => some [v]
  | .null => some []
  | _ => none

def Item.isLasti : Item X → Bool
  | .lasti => true
  | _ => false

/-- Meaning of the micro operations that do not touch local slots. -/
def pexec (O : Ops X S) : PMic → PData X S → Act (PData X S) X S
  | .jmp, p => .jump p
  | .const c, p => .next {p with stk := .val (constVal c) :: p.stk}
  | .null, p => .next {p with stk := .null :: p.stk}
  | .tuple n, p =>
    match takeVals n p.stk with
    | some (vs, r) => .next {p with stk := .val (.tup vs) :: r}
    | none => .stuck
  | .op o n, p =>
    match takeVals n p.stk with
    | some (vs, r) => push r p.cur (O.opc o vs p.cur p.s)
    | none => .stuck
  | .eff o n, p =>
    match takeVals n p.stk with
    | some (vs, r) => drop r p.cur (O.opc o vs p.cur p.s)
    | none => .stuck
  | .into o n i, p =>
    match takeVals n p.stk with
    | some (vs, r) =>
      match r[i]? with
      | some (.val a) => drop r p.cur (O.opc o (a :: vs) p.cur p.s)
      | _ => .stuck
    | none => .stuck
  | .keyMap n, ⟨.val (.tup ks) :: st, cur, s⟩ =>
    match takeVals n st with
    | some (vs, r) =>
      if ks.length = n then push r cur (O.opc .dict (interleave ks vs) cur s) else .stuck
    | none => .stuck
  | .method a, ⟨.val v :: r, cur, s⟩ =>
    match O.method a v cur s with
    | (.ok (f, some w), s) => .next ⟨.val w :: .val f :: r, cur, s⟩
    | (.ok (f, none), s) => .next ⟨.null :: .val f :: r, cur, s⟩
    | (.error e, s) => .exc e ⟨r, cur, s⟩
  | .call n, p =>
    match takeVals n p.stk with
    | some (vs, it :: .val f :: r) =>
      match selfArgs it with
      | some w => push r p.cur (O.opc .call (f :: w ++ vs) p.cur p.s)
      | none => .stuck
    | _ => .stuck
  | .callKw n, ⟨.val (.tup ks) :: st, cur, s⟩ =>
    match takeVals n st with
    | some (vs, it :: .val f :: r) =>
      match selfArgs it with
      | some w => push r cur (O.opc .callKw (f :: w ++ vs ++ [.tup ks]) cur s)
      | none => .stuck
    | _ => .stuck
  | .callEx false, ⟨.val a :: .null :: .val f :: r, cur, s⟩ =>
    push r cur (O.opc .callEx [f, a] cur s)
  | .callEx true, ⟨.val d :: .val a :: .null :: .val f :: r, cur, s⟩ =>
    push r cur (O.opc .callEx [f, a, d] cur s)
  | .isOp inv, ⟨.val b :: .val a :: r, cur, s⟩ =>
    .next ⟨.val (.lit (.bool (if inv then !O.is_ a b else O.is_ a b))) :: r, cur, s⟩
  | .contains inv, ⟨.val b :: .val a :: r, cur, s⟩ =>
    match O.test .contains [a, b] cur s with
    | (.ok t, s) => .next ⟨.val (.lit (.bool (if inv then !t else t))) :: r, cur, s⟩
    | (.error e, s) => .exc e ⟨r, cur, s⟩
  | .excMatch, ⟨.val t :: .val e :: r, cur, s⟩ =>
    match O.test .excMatch [e, t] cur s with
    | (.ok b, s) => .next ⟨.val (.lit (.bool b)) :: .val e :: r, cur, s⟩
    | (.error x, s) => .exc x ⟨.val e :: r, cur, s⟩
  | .not, ⟨.val (.lit (.bool b)) :: r, cur, s⟩ => .next ⟨.val (.lit (.bool !b)) :: r, cur, s⟩
  | .toBool, ⟨.val v :: r, cur, s⟩ =>
    match O.truthOf v cur s with
    | (.ok b, s) => .next ⟨.val (.lit (.bool b)) :: r, cur, s⟩
    | (.error e, s) => .exc e ⟨r, cur, s⟩
  | .unpack before after, ⟨.val v :: r, cur, s⟩ =>
    match O.unpackOf before after v cur s with
    | (.ok f, s) =>
      let m := match after with
        | none => before
        | some a => before + a + 1
      .next ⟨(List.range' 0 m).map (fun i => .val (f i)) ++ r, cur, s⟩
    | (.error e, s) => .exc e ⟨r, cur, s⟩
  | .pop, ⟨.val _ :: r, cur, s⟩ => .next ⟨r, cur, s⟩
  | .pop, ⟨.lasti :: r, cur, s⟩ => .next ⟨r, cur, s⟩
  | .copy i, p =>
    match p.stk[i]? with
    | some .null => .stuck
    | some x => .next {p with stk := x :: p.stk}
    | none => .stuck
  | .swap i, ⟨a :: r, cur, s⟩ =>
    match r[i]? with
    | some b => .next ⟨b :: r.set i a, cur, s⟩
    | none => .stuck
  | .forIter, ⟨.val it :: r, cur, s⟩ =>
    match O.next it cur s with
    | (.ok (some v), s) => .next ⟨.val v :: .val it :: r, cur, s⟩
    | (.ok none, s) => .jump ⟨r, cur, s⟩
    | (.error e, s) => .exc e ⟨.val it :: r, cur, s⟩
  | .enter, ⟨.val m :: r, cur, s⟩ =>
    match O.enter m cur s with
    | (.ok (x, v), s) => .next ⟨.val v :: .val x :: r, cur, s⟩
    | (.error e, s) => .exc e ⟨r, cur, s⟩
  | .exitExc, ⟨.val e :: .saved p :: .lasti :: .val x :: r, cur, s⟩ =>
    push (.val e :: .saved p :: .lasti :: .val x :: r) cur (O.opc .exitExc [x, e] cur s)
  | .pushExc, ⟨.val e :: r, cur, s⟩ => .next ⟨.val e :: .saved cur :: r, some e, s⟩
  | .popExc, ⟨.saved p :: r, _, s⟩ => .next ⟨r, p, s⟩
  | .raise 0, ⟨r, some e, s⟩ => .exc e ⟨r, some e, s⟩
  | .raise n, p =>
    match takeVals n p.stk with
    | some (vs, r) => fail (fun s => ⟨r, p.cur, s⟩) (O.opc .raise vs p.cur p.s)
    | none => .stuck
  | .reraise 0, ⟨.val e :: r, cur, s⟩ => .exc e ⟨r, cur, s⟩
  | .reraise (n + 1), ⟨.val e :: r, cur, s⟩ =>
    if (r[n]?.map Item.isLasti).getD false then .exc e ⟨r, cur, s⟩ else .stuck
  | .pjump b, ⟨.val (.lit (.bool c)) :: r, cur, s⟩ =>
    if c = b then .jump ⟨r, cur, s⟩ else .next ⟨r, cur, s⟩
  | .ret, ⟨[.val v], _, s⟩ => .ret v s
  | _, _ => .stuck

/-- Meaning of the micro operations on slot `x`. The primitive for an unbound variable gets the
    name `nm x` of the slot. -/
def lexec (O : Ops X S) (nm : Nat → Name) : LMic → Nat → Data X S → Act (Data X S) X S
  | .fast, x, d =>
    match d.L x with
    | some v => .next {d with stk := .val v :: d.stk}
    | none => .stuck
  | .fastChk, x, d =>
    match d.L x with
    | some v => .next {d with stk := .val v :: d.stk}
    | none => fail (fun s => {d with s := s}) (O.opc (.unbound (nm x)) [] d.cur d.s)
  | .set, x, ⟨.val v :: r, L, cur, s⟩ => .next ⟨r, Env.set L x (some v), cur, s⟩
  | .set, x, ⟨.null :: r, L, cur, s⟩ => .next ⟨r, Env.set L x none, cur, s⟩
  | .setV, x, ⟨.val v :: r, L, cur, s⟩ => .next ⟨r, Env.set L x (some v), cur, s⟩
  | .del, x, d =>
    match d.L x with
    | some _ => .next {d with L := Env.set d.L x none}
    | none => fail (fun s => {d with s := s}) (O.opc (.unbound (nm x)) [] d.cur d.s)
  | .clear, x, d =>
    .next {d with
      stk := (match d.L x with | some v => .val v | none => .null) :: d.stk
      L := Env.set d.L x none}
  | .deref, x, d =>
    match d.L x with
    | some c =>
      match O.cellGet c d.s with
      | some v => .next {d with stk := .val v :: d.stk}
      | none => fail (fun s => {d with s := s}) (O.opc (.unbound (nm x)) [] d.cur d.s)
    | none => .stuck
  | .derefChk, x, d =>
    match d.L x with
    | some c =>
      match O.cellGet c d.s with
      | some v => .next {d with stk := .val v :: d.stk}
      | none => fail (fun s => {d with s := s}) (O.opc (.unbound (nm x)) [] d.cur d.s)
    | none => fail (fun s => {d with s := s}) (O.opc (.unbound (nm x)) [] d.cur d.s)
  | .setDeref, x, ⟨.val v :: r, L, cur, s⟩ =>
    match L x with
    | some c => .next ⟨r, L, cur, O.cellSet c (some v) s⟩
    | none => .stuck
  | .setDerefChk, x, ⟨.val v :: r, L, cur, s⟩ =>
    match L x with
    | some c => .next ⟨r, L, cur, O.cellSet c (some v) s⟩
    | none => fail (fun s => ⟨r, L, cur, s⟩) (O.opc (.unbound (nm x)) [] cur s)
  | .mkCell, x, d =>
    .next {d with
      L := Env.set d.L x (some (O.newCell (d.L x) d.s).1)
      s := (O.newCell (d.L x) d.s).2}
  | _, _, _ => .stuck

/-- Put the local slots back into the result of a `PMic`. -/
def Act.withL (L : Nat → Option (Val X)) : Act (PData X S) X S → Act (Data X S) X S
  | .next p => .next ⟨p.stk, L, p.cur, p.s⟩
  | .jump p => .jump ⟨p.stk, L, p.cur, p.s⟩
  | .exc e p => .exc e ⟨p.stk, L, p.cur, p.s⟩
  | .ret v s => .ret v s
  | .stuck => .stuck

/-- Meaning of a micro operation; `nm` gives the names of the slots. -/
def exec (O : Ops X S) (nm : Nat → Name) : Mic → Data X S → Act (Data X S) X S
  | .pur m, d => (pexec O m ⟨d.stk, d.cur, d.s⟩).withL d.L
  | .loc a x, d => lexec O nm a x d

/-- An exception handler: position, stack depth to keep, push `lasti`. -/
structure Hd where
  lbl : Nat
  depth : Nat
  lasti : Bool

/-- A machine configuration; `A` is the type of positions. -/
inductive Cfg (A X S : Type)
  | run (a : A) (d : Data X S)
  | done (o : Outcome X) (s : S)
  | stuck

/-- Go to the handler with the stack cut to its depth, or leave the function. -/
def unwind {A : Type} (goto : Nat → A) (h : Option Hd) (e : Val X) (d : Data X S) : Cfg A X S :=
  match h with
  | none => .done (.exc e) d.s
  | some h =>
    if h.depth ≤ d.stk.length then
      .run (goto h.lbl) {d with
        stk := .val e :: ((if h.lasti then [.lasti] else []) ++
          d.stk.drop (d.stk.length - h.depth))}
    else .stuck

/-- The configuration after an instruction. -/
def Act.cfg {A : Type} (nxt : A) (goto : Nat → A) (tgt : Nat) (h : Option Hd) :
    Act (Data X S) X S → Cfg A X S
  | .next d => .run nxt d
  | .jump d => .run (goto tgt) d
  | .exc e d => unwind goto h e d
  | .ret v s => .done (.ret v) s
  | .stuck => .stuck

/-- `n` steps. -/
def steps {A : Type} (f : Cfg A X S → Cfg A X S) : Nat → Cfg A X S → Cfg A X S
  | 0, c => c
  | n + 1, c => steps f n (f c)

/-! ### Captured code objects -/

structure Code where
  /-- `co_code`, little endian: unit `i` is `units / 65536 ^ i % 65536` -/
  units : Nat
  /-- number of units -/
  size : Nat
  /-- `co_exceptiontable`, little endian -/
  etab : Nat
  /-- its length in bytes -/
  etabLen : Nat
  consts : List Const
  names : List Name
  /-- names of the slots: `co_varnames`, then other cell variables, then free variables -/
  slots : List Name
  /-- number of free variables -/
  nfree : Nat
  /-- number of parameters -/
  nargs : Nat

/-- One entry of the exception table: units `start ≤ pc < stop`. -/
structure Entry where
  start : Nat
  stop : Nat
  h : Hd

/-- A varint of 6-bit groups, most significant first; bit 6 says that more follow. Returns the
    value and the rest of the bytes. -/
def varint : Nat → Nat → Nat → Nat × Nat
  | 0, _, bs => (0, bs)
  | f + 1, acc, bs =>
    let b := bs % 256
    let acc := acc * 64 + b % 64
    if b / 64 % 2 = 1 then varint f acc (bs / 256) else (acc, bs / 256)

/-- Every entry is start, length, target (in units), and `depth * 2 + lasti`. `len` bounds the
    number of entries, `bs = 0` ends the table. -/
def parseTable : Nat → Nat → List Entry
  | 0, _ => []
  | f + 1, bs =>
    if bs = 0 then []
    else
      let (a, bs) := varint 6 0 bs
      let (n, bs) := varint 6 0 bs
      let (t, bs) := varint 6 0 bs
      let (d, bs) := varint 6 0 bs
      ⟨a, a + n, ⟨t, d / 2, d % 2 = 1⟩⟩ :: parseTable f bs

def Code.table (c : Code) : List Entry := parseTable c.etabLen c.etab

/-- The first entry that covers the unit. -/
def findHandler (t : List Entry) (pc : Nat) : Option Hd :=
  match t with
  | [] => none
  | e :: t => if e.start ≤ pc ∧ pc < e.stop then some e.h else findHandler t pc

/-- A decoded instruction: position of its opcode, micro operations, jump target, next
    instruction. -/
structure DIns where
  pos : Nat
  ms : List Mic
  tgt : Nat
  nxt : Nat

def Code.opAt (c : Code) (pc : Nat) : Nat := (c.units >>> (16 * pc)) % 256
def Code.argAt (c : Code) (pc : Nat) : Nat := (c.units >>> (16 * pc + 8)) % 256

/-- Opcode, argument with its `EXTENDED_ARG` prefixes, position of the opcode. -/
def Code.fetch (c : Code) : Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _ => none
  | f + 1, pc, ext =>
    if pc < c.size then
      let a := ext * 256 + c.argAt pc
      if c.opAt pc = 71 then c.fetch f (pc + 1) a else some (c.opAt pc, a, pc)
    else none

/-- Number of inline cache units after an instruction. -/
def caches (op : Nat) : Nat :=
  match op with
  | 5 | 39 | 45 | 58 | 59 | 72 | 77 | 97 | 98 | 99 | 100 | 117 => 1
  | 40 | 53 => 3
  | 91 | 108 => 4
  | 82 => 9
  | _ => 0

def binOps : List (BinOp × Bool) :=
  let l : List BinOp := [.add, .and, .floordiv, .lshift, .matmul, .mult, .mod, .or, .pow, .rshift,
    .sub, .div, .xor]
  l.map (·, false) ++ l.map (·, true)

def cmpOps : List CmpOp := [.lt, .le, .eq, .ne, .gt, .ge]

/-- The micro operations of an instruction; `none` for an unknown opcode or a bad argument.
    `nxt` is the position after the instruction and its caches; the last component is the jump
    target. -/
def Code.micros (c : Code) (op a nxt : Nat) : Option (List Mic × Nat) :=
  let one (m : PMic) : Option (List Mic × Nat) := some ([.pur m], 0)
  let two (m k : PMic) : Option (List Mic × Nat) := some ([.pur m, .pur k], 0)
  let loc (m : LMic) : Option (List Mic × Nat) := some ([.loc m a], 0)
  let into (o : Op) (n : Nat) : Option (List Mic × Nat) :=
    if a = 0 then none else one (.into o n (a - 1))
  let nm (i : Nat) (f : Name → Option (List Mic × Nat)) : Option (List Mic × Nat) :=
    c.names[i]? >>= f
  match op with
  | 2 => one .enter                                             -- BEFORE_WITH
  | 4 => one (.op .slice 3)                                     -- BINARY_SLICE
  | 5 => one (.op .subscr 2)                                    -- BINARY_SUBSCR
  | 7 => one .excMatch                                          -- CHECK_EXC_MATCH
  | 14 => one (.op .format 1)                                   -- FORMAT_SIMPLE
  | 15 => one (.op .formatSpec 2)                               -- FORMAT_WITH_SPEC
  | 19 => one (.op .iter 1)                                     -- GET_ITER
  | 26 => one (.op .mkFun 1)                                    -- MAKE_FUNCTION
  | 30 => some ([], 0)                                          -- NOP
  | 31 => one .popExc                                           -- POP_EXCEPT
  | 32 => one .pop                                              -- POP_TOP
  | 33 => one .pushExc                                          -- PUSH_EXC_INFO
  | 34 => one .null                                             -- PUSH_NULL
  | 35 => one (.const .none)                                    -- RETURN_GENERATOR
  | 36 => one .ret                                              -- RETURN_VALUE
  | 39 => one (.eff .storeSubscr 3)                             -- STORE_SUBSCR
  | 40 => one .toBool                                           -- TO_BOOL
  | 43 => one .not                                              -- UNARY_NOT
  | 44 => one .exitExc                                          -- WITH_EXCEPT_START
  | 45 => binOps[a]? >>= fun (o, i) => one (.op (.binary o i) 2) -- BINARY_OP
  | 46 => one (.keyMap a)                                       -- BUILD_CONST_KEY_MAP
  | 47 => one (.op .list a)                                     -- BUILD_LIST
  | 48 => one (.op .dict (2 * a))                               -- BUILD_MAP
  | 49 => one (.op .set a)                                      -- BUILD_SET
  | 51 => one (.op .joinStr a)                                  -- BUILD_STRING
  | 52 => one (.tuple a)                                        -- BUILD_TUPLE
  | 53 => one (.call a)                                         -- CALL
  | 54 => if a ≤ 1 then one (.callEx (a = 1)) else none         -- CALL_FUNCTION_EX
  | 55 =>                                                       -- CALL_INTRINSIC_1
    if a = 3 then one (.op .stopIter 1)
    else if a = 6 then one (.op .listToTuple 1)
    else none
  | 57 => one (.callKw a)                                       -- CALL_KW
  | 58 => cmpOps[a / 32]? >>= fun o =>                          -- COMPARE_OP
    if a / 16 % 2 = 1 then two (.op (.compare o) 2) .toBool else one (.op (.compare o) 2)
  | 59 => if a ≤ 1 then one (.contains (a = 1)) else none       -- CONTAINS_OP
  | 61 => if a = 0 then none else one (.copy (a - 1))           -- COPY
  | 62 => if a = c.nfree then some ([], 0) else none            -- COPY_FREE_VARS
  | 65 => loc .del                                              -- DELETE_FAST
  | 68 => into .dictMerge 1                                     -- DICT_MERGE
  | 69 => into .dictUpdate 1                                    -- DICT_UPDATE
  | 72 =>                                                       -- FOR_ITER
    if c.opAt (nxt + a) = 11 && c.opAt (nxt + a + 1) = 32 then
      some ([.pur .forIter], nxt + a + 2)
    else none
  | 76 => if a ≤ 1 then one (.isOp (a = 1)) else none           -- IS_OP
  | 77 | 78 => if a ≤ nxt then some ([.pur .jmp], nxt - a) else none -- JUMP_BACKWARD(_NO_INTERRUPT)
  | 79 => some ([.pur .jmp], nxt + a)                           -- JUMP_FORWARD
  | 80 => into .listAppend 1                                    -- LIST_APPEND
  | 81 => into .listExtend 1                                    -- LIST_EXTEND
  | 82 => nm (a / 2) fun x =>                                   -- LOAD_ATTR
    if a % 2 = 1 then one (.method x) else one (.op (.attr x) 1)
  | 83 => c.consts[a]? >>= fun k => one (.const k)              -- LOAD_CONST
  | 84 => loc .deref                                            -- LOAD_DEREF
  | 85 => loc .fast                                             -- LOAD_FAST
  | 86 => loc .clear                                            -- LOAD_FAST_AND_CLEAR
  | 87 => loc .fastChk                                          -- LOAD_FAST_CHECK
  | 88 => some ([.loc .fast (a / 16), .loc .fast (a % 16)], 0)  -- LOAD_FAST_LOAD_FAST
  | 91 => nm (a / 2) fun x =>                                   -- LOAD_GLOBAL
    if a % 2 = 1 then two (.op (.global x) 0) .null else one (.op (.global x) 0)
  | 94 => loc .mkCell                                           -- MAKE_CELL
  | 95 => into .mapAdd 2                                        -- MAP_ADD
  | 97 => some ([.pur (.pjump false)], nxt + a)                 -- POP_JUMP_IF_FALSE
  | 98 =>                                                       -- POP_JUMP_IF_NONE
    some ([.pur (.const .none), .pur (.isOp false), .pur (.pjump true)], nxt + a)
  | 99 =>                                                       -- POP_JUMP_IF_NOT_NONE
    some ([.pur (.const .none), .pur (.isOp false), .pur (.pjump false)], nxt + a)
  | 100 => some ([.pur (.pjump true)], nxt + a)                 -- POP_JUMP_IF_TRUE
  | 101 => if a ≤ 2 then one (.raise a) else none               -- RAISE_VARARGS
  | 102 => one (.reraise a)                                     -- RERAISE
  | 103 => c.consts[a]? >>= fun k => two (.const k) .ret        -- RETURN_CONST
  | 105 => into .setAdd 1                                       -- SET_ADD
  | 106 => one (.op (.setFunAttr a) 2)                          -- SET_FUNCTION_ATTRIBUTE
  | 108 => c.names[a]? >>= fun x => one (.eff (.storeAttr x) 2) -- STORE_ATTR
  | 109 => loc .setDeref                                        -- STORE_DEREF
  | 110 => loc .set                                             -- STORE_FAST
  | 111 => some ([.loc .set (a / 16), .loc .fast (a % 16)], 0)  -- STORE_FAST_LOAD_FAST
  | 112 => some ([.loc .set (a / 16), .loc .set (a % 16)], 0)   -- STORE_FAST_STORE_FAST
  | 115 => if a < 2 then none else one (.swap (a - 2))          -- SWAP
  | 116 => one (.unpack (a % 256) (some (a / 256)))             -- UNPACK_EX
  | 117 => one (.unpack a none)                                 -- UNPACK_SEQUENCE
  | 118 => one (.op .yield 1)                                   -- YIELD_VALUE
  | 149 => some ([], 0)                                         -- RESUME
  | _ => none

def Code.decode (c : Code) (pc : Nat) : Option DIns :=
  match c.fetch 4 pc 0 with
  | none => none
  | some (op, a, p) =>
    let nxt := p + 1 + caches op
    match c.micros op a nxt with
    | none => none
    | some (ms, tgt) => some ⟨p, ms, tgt, nxt⟩

/-- Micro operations of one instruction in sequence. Only the last one may jump. -/
def execs (O : Ops X S) (nm : Nat → Name) : List Mic → Data X S → Act (Data X S) X S
  | [], d => .next d
  | [m], d => exec O nm m d
  | m :: ms, d =>
    match exec O nm m d with
    | .next d => execs O nm ms d
    | .jump _ => .stuck
    | r => r

def Code.slotName (c : Code) (i : Nat) : Name := c.slots[i]?.getD 0

/-- One instruction. -/
def Code.step (O : Ops X S) (c : Code) : Cfg Nat X S → Cfg Nat X S
  | .run pc d =>
    match c.decode pc with
    | none => .stuck
    | some i =>
      (execs O c.slotName i.ms d).cfg i.nxt id i.tgt (findHandler c.table i.pos)
  | r => r

/-- The state at the first instruction: parameters in the first slots, closure cells in the last
    ones, all other slots unbound, empty stack, no exception being handled. -/
def Code.start (c : Code) (args clos : List (Val X)) (s : S) : Cfg Nat X S :=
  .run 0 {
    stk := []
    L := fun i =>
      if i < c.nargs then args[i]?
      else if c.slots.length - c.nfree ≤ i then clos[i - (c.slots.length - c.nfree)]?
      else none
    cur := none
    s := s }

/-- The machine after `n` instructions. -/
def Code.run (O : Ops X S) (c : Code) (args clos : List (Val X)) (s : S) (n : Nat) :
    Cfg Nat X S :=
  steps (c.step O) n (c.start args clos s)

end PyBC
