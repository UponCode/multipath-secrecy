import BCRun.Call

set_option autoImplicit false

/-!
A quicker `callF` for executions: every code object is decoded once. `fast_eq` says that it is the
same function. Used by `pilot/ByteRun.lean` only.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto)

/-- The decoded instructions of a code object with their exception handlers. -/
def decoded (c : Code) : Array (Option (DIns × Option Hd)) :=
  let t := c.table
  Array.ofFn fun pc : Fin c.size => (c.decode pc).map fun i => (i, findHandler t i.pos)

def decodedAll : Array (Array (Array (Option (DIns × Option Hd)))) :=
  (Fn.all.map fun e => ((e.1.info.code :: e.1.info.nested).map decoded).toArray).toArray

def decodedOf (f : Fn) (i : Option Nat) (c : Code) : Array (Option (DIns × Option Hd)) :=
  match decodedAll[f.ctorIdx]?.bind (·[match i with | none => 0 | some i => i + 1]?) with
  | some d => d
  | none => decoded c

def fastStep (O : Ops Obj St) (c : Code) (dec : Array (Option (DIns × Option Hd))) (pc : Nat)
    (d : Data Obj St) : Cfg Nat Obj St :=
  match dec[pc]? with
  | some (some (i, h)) => (execs O c.slotName i.ms d).cfg i.nxt id i.tgt h
  | _ => .stuck

def fastTo (O : Ops Obj St) (c : Code) (dec : Array (Option (DIns × Option Hd))) :
    Nat → Cfg Nat Obj St → Cfg Nat Obj St
  | 0, r => r
  | n + 1, .run pc d => fastTo O c dec n (fastStep O c dec pc d)
  | _ + 1, r => r

def fast (C : Crypto) (fuel : Nat) : Nat → Runner
  | 0 => fun _ _ _ _ _ s => lostRun .depth s
  | d + 1 => fun f i y args cells s =>
    match codeOf f i with
    | none => lostRun (.noMeaning "code" 0) s
    | some c =>
      match fastTo (prims C (fast C fuel d) f y) c (decodedOf f i c) fuel (c.start args cells s) with
      | .done o t => give o t
      | _ => lostRun .diverges s

theorem decode_none (c : Code) (pc : Nat) (h : c.size ≤ pc) : c.decode pc = none := by
  unfold Code.decode
  rw [Code.fetch]
  simp [show ¬pc < c.size by omega]

theorem fastStep_eq (O : Ops Obj St) (c : Code) (pc : Nat) (d : Data Obj St) :
    fastStep O c (decoded c) pc d = c.step O (.run pc d) := by
  unfold fastStep Code.step decoded
  by_cases h : pc < c.size
  · simp only [Array.getElem?_ofFn, h, dite_true]
    cases c.decode pc <;> simp
  · simp only [Array.getElem?_ofFn, h, dite_false, decode_none c pc (by omega)]

theorem fastTo_eq (O : Ops Obj St) (c : Code) (n : Nat) (r : Cfg Nat Obj St) :
    fastTo O c (decoded c) n r = runTo O c n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => cases r <;> simp [fastTo, runTo, fastStep_eq, ih]

theorem decodedOf_eq (f : Fn) (i : Option Nat) (c : Code) (h : codeOf f i = some c) :
    decodedOf f i c = decoded c := by
  have key : decodedAll[f.ctorIdx]? = some ((f.info.code :: f.info.nested).map decoded).toArray := by
    cases f <;> rfl
  unfold decodedOf
  rw [key]
  cases i with
  | none =>
    simp only [codeOf, Option.some.injEq] at h
    simp [h]
  | some i =>
    simp only [codeOf] at h
    simp [h]

theorem fast_eq (C : Crypto) (fuel : Nat) : ∀ d, fast C fuel d = callF C fuel d
  | 0 => rfl
  | d + 1 => by
    funext f i y args cells s
    simp only [fast, callF]
    cases h : codeOf f i with
    | none => rfl
    | some c =>
      simp only [decodedOf_eq f i c h, fastTo_eq, fast_eq C fuel d]
      rfl

end BCRun
