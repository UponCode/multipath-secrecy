/-
The layout checker: is the captured code the compiled code up to layout?

It follows both codes at once. Jumps and instructions without effect are followed on both sides,
instructions that stand for several micro operations are split, and every micro operation must be
the same. A certificate, which is not trusted, cuts the captured code into segments and tells for
each one which position of the compiled code it corresponds to and which slots are known to be
bound there. `Sound.lean` proves that a successful check implies equal behaviour.
-/
import PyBC.Compile
set_option autoImplicit false
namespace PyBC

mutual
def Const.beq : Const → Const → Bool
  | .none, .none => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .bytes a, .bytes b => a == b
  | .code a, .code b => a == b
  | .tuple a, .tuple b => a.beq b
  | _, _ => false
def Consts.beq : Consts → Consts → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => a.beq b && as.beq bs
  | _, _ => false
end

deriving instance DecidableEq for BinOp
deriving instance DecidableEq for CmpOp
deriving instance DecidableEq for Op
deriving instance DecidableEq for LMic

def PMic.beq : PMic → PMic → Bool
  | .const a, .const b => a.beq b
  | .jmp, .jmp => true
  | .null, .null => true
  | .tuple a, .tuple b => a == b
  | .op o n, .op o' n' => n == n' && decide (o = o')
  | .eff o n, .eff o' n' => n == n' && decide (o = o')
  | .into o n i, .into o' n' i' => n == n' && i == i' && decide (o = o')
  | .keyMap a, .keyMap b => a == b
  | .method a, .method b => a == b
  | .call a, .call b => a == b
  | .callKw a, .callKw b => a == b
  | .callEx a, .callEx b => a == b
  | .isOp a, .isOp b => a == b
  | .contains a, .contains b => a == b
  | .excMatch, .excMatch => true
  | .not, .not => true
  | .toBool, .toBool => true
  | .unpack a b, .unpack a' b' => a == a' && b == b'
  | .pop, .pop => true
  | .copy a, .copy b => a == b
  | .swap a, .swap b => a == b
  | .forIter, .forIter => true
  | .enter, .enter => true
  | .exitExc, .exitExc => true
  | .pushExc, .pushExc => true
  | .popExc, .popExc => true
  | .raise a, .raise b => a == b
  | .reraise a, .reraise b => a == b
  | .pjump a, .pjump b => a == b
  | .ret, .ret => true
  | _, _ => false

/-- One segment of the certificate. -/
structure Seg where
  /-- first captured instruction -/
  pc : Nat
  /-- corresponding position of the compiled code; no jump stands there -/
  lbl : Nat
  /-- slots that are bound, as bits -/
  mask : Nat
  /-- number of captured instructions to follow -/
  cnt : Nat

/-- Follow jumps of the compiled code. `k` is the code at position `p`. -/
def skip (C : Cd) (len : Nat) : Nat → Nat → Cd → Nat × Cd
  | 0, p, k => (p, k)
  | f + 1, p, k =>
    match k with
    | ⟨.pur .jmp, l, _⟩ :: _ => if l ≤ len then skip C len f l (C.drop (len - l)) else (p, k)
    | _ => (p, k)

/-- Follow captured instructions without effect. -/
def quiet (c : Code) : Nat → Nat → Nat
  | 0, pc => pc
  | f + 1, pc =>
    match c.decode pc with
    | some i =>
      match i.ms with
      | [] => quiet c f i.nxt
      | [.pur .jmp] => quiet c f i.tgt
      | _ => pc
    | none => pc

def hasBit (mask i : Nat) : Bool := mask.testBit i
def setBit (mask i : Nat) : Nat := mask ||| 2 ^ i
def clearBit (mask i : Nat) : Nat := if mask.testBit i then mask ^^^ 2 ^ i else mask

/-- Local operation `a` on slot `i` against compiled operation `b` on name `x`: the known slots
    afterwards. -/
def matchLoc (slots : List Name) (mask : Nat) (a : LMic) (i : Nat) (b : LMic) (x : Name) :
    Option Nat :=
  if slots[i]? = some x then
    match a, b with
    | .fast, .fastChk => if hasBit mask i then some mask else none
    | .fastChk, .fastChk => some (setBit mask i)
    | .set, .setV => some (setBit mask i)
    | .set, .set => some (clearBit mask i)
    | .del, .del => some (clearBit mask i)
    | .clear, .clear => some (clearBit mask i)
    | .deref, .derefChk => if hasBit mask i then some mask else none
    | .setDeref, .setDerefChk => if hasBit mask i then some mask else none
    | .mkCell, .mkCell => some (setBit mask i)
    | _, _ => none
  else none

/-- Operations that never raise; their handlers need not agree. -/
def quietMic : PMic → Bool
  | .const _ | .null | .tuple _ | .isOp _ | .not | .pop | .copy _ | .swap _ | .pushExc | .popExc
  | .pjump _ | .ret | .jmp => true
  | _ => false

/-- Slot operations that never raise. -/
def quietLoc : LMic → Bool
  | .set | .clear | .mkCell | .setDeref | .fast => true
  | _ => false

/-- Operations after which control never goes on. -/
def lastMic : PMic → Bool
  | .raise _ | .reraise _ | .ret => true
  | _ => false

section
variable (c : Code) (C : Cd) (len : Nat) (table : List Entry) (segs : List Seg)

/-- Captured position `pc` and compiled position `p` with code `k` start a segment. -/
def lands (pc p : Nat) (k : Cd) (mask : Nat) : Bool :=
  match segs.find? (·.pc == quiet c 4 pc) with
  | some s => s.lbl == (skip C len 8 p k).1 && s.mask &&& mask == s.mask
  | none => false

def landsAt (pc l mask : Nat) : Bool := l ≤ len && lands c C len segs pc l (C.drop (len - l)) mask

def matchHd (a b : Option Hd) (mask : Nat) : Bool :=
  match a, b with
  | none, none => true
  | some a, some b => a.depth == b.depth && a.lasti == b.lasti && landsAt c C len segs a.lbl b.lbl mask
  | _, _ => false

/-- What following one captured instruction gives. -/
inductive Walk
  | bad
  /-- control does not go on -/
  | stop
  | go (p : Nat) (k : Cd) (mask : Nat)

/-- Follow the micro operations of the instruction at `pc` with jump target `tgt`. -/
def walkMics (pc tgt : Nat) : List Mic → Nat → Cd → Nat → Walk
  | [], p, k, mask => .go p k mask
  | m :: ms, p, k, mask =>
    match skip C len 8 p k with
    | (_, []) => .bad
    | (p, i :: k) =>
      match m, i.m with
      | .loc a s, .loc b x =>
        match matchLoc c.slots mask a s b x with
        | none => .bad
        | some mask' =>
          if quietLoc a ||
              matchHd c C len segs (findHandler table pc) i.h mask then
            walkMics pc tgt ms (p - 1) k mask'
          else .bad
      | .pur (.pjump a), .pur (.pjump b) =>
        if !ms.isEmpty then .bad
        else if a = b then
          if landsAt c C len segs tgt i.tgt mask then .go (p - 1) k mask else .bad
        else if i.tgt ≤ len && lands c C len segs tgt (p - 1) k mask then
          .go i.tgt (C.drop (len - i.tgt)) mask
        else .bad
      | .pur .forIter, .pur .forIter =>
        if ms.isEmpty && landsAt c C len segs tgt i.tgt mask &&
            matchHd c C len segs (findHandler table pc) i.h mask then .go (p - 1) k mask
        else .bad
      | .pur .jmp, _ => .bad
      | .pur a, .pur b =>
        if a.beq b && (quietMic a || matchHd c C len segs (findHandler table pc) i.h mask) then
          if lastMic a then (if ms.isEmpty then .stop else .bad)
          else walkMics pc tgt ms (p - 1) k mask
        else .bad
      | _, _ => .bad

/-- Follow `n` captured instructions from `pc`. `moved` tells whether the compiled code has made
    a step. -/
def walk : Nat → Nat → Nat → Cd → Nat → Bool → Bool
  | 0, pc, p, k, mask, moved => moved && lands c C len segs pc p k mask
  | n + 1, pc, p, k, mask, moved =>
    match c.decode pc with
    | none => false
    | some i =>
      match i.ms with
      | [] => walk n i.nxt p k mask moved
      | [.pur .jmp] => walk n i.tgt p k mask moved
      | ms =>
        match walkMics c C len table segs i.pos i.tgt ms p k mask with
        | .bad => false
        | .stop => true
        | .go p k mask => walk n i.nxt p k mask true

def checkSeg (s : Seg) : Bool :=
  s.lbl ≤ len && walk c C len table segs s.cnt s.pc s.lbl (C.drop (len - s.lbl)) s.mask false

/-- Every segment checks, and the first instruction starts one with the parameters and the cells
    of the closure as the only slots taken to be bound. -/
def checkSegs (mask0 : Nat) : Bool :=
  segs.all (checkSeg c C len table segs) && landsAt c C len segs 0 len mask0
end

/-- The slots bound at the start: parameters and closure cells. -/
def Code.mask0 (c : Code) : Nat :=
  (2 ^ c.nargs - 1) ||| ((2 ^ c.nfree - 1) <<< (c.slots.length - c.nfree))

def nodup : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodup xs

end PyBC
