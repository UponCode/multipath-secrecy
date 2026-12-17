import PostTrials

set_option autoImplicit false

namespace Retry.Renewal.Post
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}

variable {r : Nat}

open Ledger (Book Entry record reply Chunk)

open Returns (Batch Cache remaining turn feed names Frontier)
variable {label : Bytes} {start : Cache d w}

open Ledger (draws Coins redraw)

/-!
# Terminal 256-bit key material
On a 1024-byte payload the first 8192 bits yield 32 whole keys.
The trailing tag pad is discarded. A common issuance uses the same
sequence on both sides. No claim about the store or grant protocol.
-/

abbrev Key := BitVec 256
abbrev Parts := Tape Key 32

/-- Low word first internally. Reverse for wire order. -/
def pieces : (n : Nat) → BitVec (256*n) → Tape Key n
  | 0, _ => .nil
  | n+1, x =>
    .cons (KeyGrowth.padOf (g := 256*n) (w := 256) x)
      (pieces n (KeyGrowth.outOf (g := 256*n) (w := 256) x))

def order : {n : Nat} → Tape Key n → List Key
  | _, .nil => []
  | _, .cons x xs => order xs ++ [x]

theorem parts_count {n : Nat} (xs : Tape Key n) : (order xs).length = n := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [order,ih]

theorem parts_uniform (n : Nat) (F : Tape Key n → Nat) :
    mass (words (256*n)) (fun x => F (pieces n x)) = mass (WC.tapes (words 256) n) F := by
  induction n with
  | zero =>
    simp only [pieces,mass_const,WC.words_length,mass_tapes_zero]
    simp
  | succ n ih =>
    change mass (words (256*n + 256)) (fun x => F (pieces (n+1) x)) = _
    rw [KeyGrowth.mass_split,mass_swap,mass_tapes]
    apply mass_congr
    intro x
    simp only [pieces,KeyGrowth.outOf_joinKey,KeyGrowth.padOf_joinKey]
    exact ih (fun ys => F (.cons x ys))

def keysOf (x : Chunk 1024 w) : Parts :=
  pieces 32 (KeyGrowth.outOf (g := 8*1024) (w := 8*w) x)

theorem cut_uniform (F : Parts → Nat) :
    mass (words (8*1024+8*w)) (fun x => F (keysOf (w := w) x)) =
      N w * mass (WC.tapes (words 256) 32) F := by
  rw [KeyGrowth.mass_split]
  simp only [keysOf,KeyGrowth.outOf_joinKey,mass_const,WC.words_length,mass_scale_left]
  exact congrArg (fun n => N w * n) (parts_uniform 32 F)

def groups : {n : Nat} → Coins 1024 w n → Tape Parts n
  | _, .nil => .nil
  | _, .cons x xs => .cons (keysOf x) (groups xs)

theorem groups_uniform (n : Nat) (F : Tape Parts n → Nat) :
    mass (draws 1024 w n) (fun xs => F (groups xs)) =
      N w ^ n * mass (WC.tapes (WC.tapes (words 256) 32) n) F := by
  induction n with
  | zero => simp [draws,mass_tapes_zero,groups]
  | succ n ih =>
    rw [draws,mass_tapes,mass_tapes (WC.tapes (words 256) 32),Nat.pow_succ',Nat.mul_assoc]
    simp only [groups]
    rw [cut_uniform (w := w) (fun x =>
      mass (WC.tapes (words (8*1024+8*w)) n) (fun xs => F (.cons x (groups xs))))]
    apply congrArg (fun n => N w * n)
    rw [← mass_scale_left]
    exact mass_congr _ fun x => ih (fun xs => F (.cons x xs))

abbrev KeysView (w : Nat) :=
  List (Pad w × Option (Bytes × List Key)) × List (Option (List Key)) × Pool w

def terminalKeys (z : PairView 1024 w) : KeysView w :=
  (z.1.map (fun e => (e.1,e.2.map (fun p => (p.1,order (keysOf p.2))))),
    z.2.1.map (fun e => e.map (fun x => order (keysOf x))), z.2.2)

theorem paired_keys (P : Net 1024 16 m label [] r) (conf : Config) (hl : label.length = 8)
    (c : Nat) (test : KeysView 16 → Bytes → Bool) (a b : Bool) :
    let value := score (byteKeys 1104) wideHash conf P c (fun z => test (terminalKeys z)) false
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (draws 1024 16 r).length * (2 * overhead 1024 16 r (byteKeys 1104).length (quota conf c r)) :=
  wide_replace P conf hl c (fun z => test (terminalKeys z)) a b

end Retry.Renewal.Post
