import Unseen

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

/-- A public halt or a private next seed and public controller state. -/
abbrev Edge (S X : Type) := Sum Bool (S × X)

variable {S X C : Type}
def renew (k : S) : Edge S X → Edge S X
  | .inl b => .inl b
  | .inr (_,x) => .inr (k,x)

def follow (f : S → X → Bool) : Edge S X → Bool
  | .inl b => b
  | .inr (k,x) => f k x

structure Chain (S X C : Type) where
  keys : List S
  coins : List C
  step : Bool → X → S → C → Edge S X
  finish : X → Bool

namespace Chain
variable (p : Chain S X C) (D A : Nat)

def run (side : Bool) : {n : Nat} → S → X → Tape C n → Bool
  | _, _, x, .nil => p.finish x
  | _, k, x, .cons c cs => follow (fun h y => run side h y cs) (p.step side x k c)

def score (n : Nat) (side : Bool) (x : X) :=
  mass p.keys fun k => mass (WC.tapes p.coins n) fun cs => flag (p.run side k x cs)

def sumStep (x : X) (side : Bool) (F : Edge S X → Nat) :=
  mass p.keys fun k => mass p.coins fun c => F (p.step side x k c)

def Close := ∀ (x : X) (F : Edge S X → Bool) (a b : Bool),
  D * p.sumStep x a (fun z => flag (F z)) ≤
    D * p.sumStep x b (fun z => flag (F z)) + A * (p.keys.length * p.coins.length)

def Fresh := ∀ (x : X) (F : Edge S X → Nat),
  p.keys.length * p.sumStep x true F =
    p.sumStep x true (fun z => mass p.keys fun k => F (renew k z))

def future (n : Nat) (side : Bool) (z : Edge S X) :=
  mass (WC.tapes p.coins n) fun cs => flag (follow (fun k x => p.run side k x cs) z)

theorem expand (n : Nat) (side : Bool) (x : X) :
    p.score (n+1) side x = p.sumStep x side (p.future n side) := by
  unfold score sumStep
  apply mass_congr; intro k
  rw [mass_tapes]
  rfl

theorem now (close : p.Close D A) (x : X) (a b s : Bool) (n : Nat) :
    D * p.sumStep x a (p.future n s) ≤ D * p.sumStep x b (p.future n s) +
      A * (p.keys.length * (WC.tapes p.coins (n+1)).length) := by
  let T := WC.tapes p.coins n
  let f := fun cs : Tape C n => fun z : Edge S X => follow (fun k y => p.run s k y cs) z
  have eq (u : Bool) : p.sumStep x u (p.future n s) =
      mass T (fun cs => p.sumStep x u fun z => flag (f cs z)) := by
    unfold sumStep future
    rw [mass_swap T]
    apply mass_congr; intro k
    rw [mass_swap T]
  rw [eq,eq]
  apply Nat.le_trans (Post.sum_cost T _ _ D _ (fun cs => close x (f cs) a b))
  apply Nat.le_of_eq; congr 1
  simp only [T,WC.tapes_length,Nat.pow_succ]
  ac_rfl

theorem later (pos : 0 < p.keys.length) (fresh : p.Fresh)
    (n : Nat) (a b : Bool) (x : X)
    (ih : ∀ y, D * p.score n a y ≤ D * p.score n b y +
      n * A * (p.keys.length * (WC.tapes p.coins n).length)) :
    D * p.sumStep x true (p.future n a) ≤ D * p.sumStep x true (p.future n b) +
      n * A * (p.keys.length * (WC.tapes p.coins (n+1)).length) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add,Nat.mul_left_comm p.keys.length D,Nat.mul_left_comm p.keys.length D,
    fresh,fresh]
  let fee := n * A * (p.keys.length * (WC.tapes p.coins n).length)
  have e (z : Edge S X) :
      D * mass p.keys (fun k => p.future n a (renew k z)) ≤
      D * mass p.keys (fun k => p.future n b (renew k z)) + fee := by
    cases z with
    | inl b => simp [renew,future,follow]
    | inr z => exact ih z.2
  unfold sumStep
  apply Nat.le_trans (Post.sum_cost p.keys _ _ D _ fun k =>
    Post.sum_cost p.coins _ _ D _ fun c => e (p.step true x k c))
  apply Nat.le_of_eq; congr 1
  simp only [fee,WC.tapes_length,Nat.pow_succ]
  ac_rfl

/-- Arbitrary finite horizon. The real chain uses the derived seed, never
an extra independent draw. Only the ideal transition must satisfy Fresh. -/
theorem lifetime (pos : 0 < p.keys.length) (close : p.Close D A) (fresh : p.Fresh)
    (n : Nat) (a b : Bool) (x : X) :
    D * p.score n a x ≤ D * p.score n b x +
      n * A * (p.keys.length * (WC.tapes p.coins n).length) := by
  induction n generalizing x with
  | zero => simp [score,mass_tapes_zero,run]
  | succ n ih =>
    rw [expand,expand]
    have t := p.later D A pos fresh n a b x ih
    have u := p.now D A close x a b a n
    have v := p.now D A close x a b b n
    rw [Nat.succ_mul,Nat.add_mul]
    cases a <;> cases b <;> omega

end Chain

end Lifetime
end Retry.Renewal.Onward
