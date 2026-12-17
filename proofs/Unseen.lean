import Redraw

set_option autoImplicit false

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Lifetime

/-- A lost slot consumes no receiver check. One final candidate per abandoned send. -/
def hit : {n : Nat} → Tape (Raw d w) n → (Nat → Option (Pad w)) → Bool
  | _, .nil, _ => false
  | _, .cons x xs, g =>
    decide (g 0 = some (Returns.token x)) || hit xs (fun i => g (i+1))

theorem lost_bound (d w n : Nat) (g : Nat → Option (Pad w)) :
    N w * mass (WC.tapes (words (Wd d w)) n) (fun xs => flag (hit xs g)) ≤
      n * (WC.tapes (words (Wd d w)) n).length := by
  induction n generalizing g with
  | zero => simp [mass_tapes_zero,hit,flag]
  | succ n ih =>
    let a := words (Wd d w)
    let b := WC.tapes a n
    let f := fun x : Raw d w => flag (decide (g 0 = some (Returns.token x)))
    let h := fun xs : Tape (Raw d w) n => flag (hit xs (fun i => g (i+1)))
    have single : N w * mass a f ≤ a.length := by
      cases e : g 0 with
      | none => simp [f,e,flag,mass_const]
      | some y =>
        simp [f,e,flag]
        simp only [eq_comm (a := y)]
        exact Nat.le_of_eq ((Returns.one_token (d := d) y).trans (WC.words_length _).symm)
    rw [mass_tapes]
    refine Nat.le_trans (show _ ≤ N w * mass a (fun x => mass b fun xs => f x + h xs) from ?_) ?_
    · apply Nat.mul_le_mul_left; apply mass_mono; intro x; apply mass_mono; intro xs
      unfold f h
      rw [hit]
      generalize decide (g 0 = some (Returns.token x)) = u
      generalize hit _ _ = v
      cases u <;> cases v <;> decide
    simp only [mass_add,mass_const,mass_scale_left,Nat.mul_add]
    have q := Nat.add_le_add (Nat.mul_le_mul_left b.length single)
      (Nat.mul_le_mul_left a.length (ih (fun i => g (i+1))))
    rw [Nat.mul_left_comm (N w) b.length,Nat.mul_left_comm (N w) a.length]
    apply Nat.le_trans q
    apply Nat.le_of_eq
    simp only [b,a,WC.tapes_length,Nat.pow_succ,Nat.succ_mul]
    rw [Nat.add_comm]
    ac_rfl

/-- The readable frame body. The complementary body's translation may depend on
the whole hidden tape. The choice is made before this slot's split draw. -/
inductive Lens (t : Nat) : Nat → Type where
  | done : Lens t 0
  | step {n : Nat} (shift : BitVec t) (next : BitVec t → Lens t n) : Lens t (n+1)

def expose {t : Nat} : {n : Nat} → Lens t n → Tape (BitVec t) n → Tape (BitVec t) n
  | _, .done, .nil => .nil
  | _, .step a next, .cons x xs => .cons (a ^^^ x) (expose (next (a ^^^ x)) xs)

theorem lens_uniform {t n : Nat} (l : Lens t n) (F : Tape (BitVec t) n → Nat) :
    mass (WC.tapes (words t) n) (fun ys => F (expose l ys)) =
      mass (WC.tapes (words t) n) F := by
  induction l with
  | done => rw [mass_tapes_zero,mass_tapes_zero]; rfl
  | step a next ih =>
    rw [mass_tapes,mass_tapes]
    simp only [expose]
    rw [xor_mass a (fun z => mass _ fun xs => F (.cons z (expose (next z) xs)))]
    apply mass_congr; intro z
    exact ih z (fun xs => F (.cons z xs))

theorem lost_layout (l : Tape (Raw 1024 16) r → Lens 8832 r)
    (F : Tape (Raw 1024 16) r → Post.SplitTape r → Nat) :
    mass (WC.tapes (words (8*2192)) r) (fun xs =>
      let p := Post.separate (g := 8704) (t := 8832) xs
      F p.1 (expose (l p.1) p.2)) =
    mass (Post.independentDraws r) (fun ys =>
      mass (WC.tapes (words 8704) r) (fun xs => F xs ys)) := by
  rw [Post.fresh_layout (fun xs ys => F xs (expose (l xs) ys)),mass_swap]
  unfold Post.independentDraws
  rw [mass_swap (WC.tapes (words 8832) r)]
  apply mass_congr; intro xs
  exact lens_uniform _ (F xs)

end Lifetime
end Retry.Renewal.Onward
