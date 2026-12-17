import StreamTicket

set_option autoImplicit false
namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Lifetime.Transition.Stream
open Direct (adapt showView paint credit put)
variable {X : Type}

/-- A round experiment allowing immediate feedback. The caller installs the
name filter before running the plan. The loss ballot also sees only the filtered view. -/
def guesses (s : Session X r) (v : View) (k : Bytes) :=
  s.guess (visible s.plan v.1 v.2.2) k

variable {l : Nat} (cfg : Config) (s : Session X r)

namespace Rounds
open Session (trials length_trials add_loss)

def view (k : Seed) (xs : RawTape r) (p : Wide s.lab r) :=
  reference (Post.wideHash k.1) cfg p ⟨k.2,0⟩ xs

def actual (k : Seed) (xs : RawTape r) :=
  real (Post.wideHash k.1) cfg (shield s.plan) ⟨k.2,0⟩ xs

def emit (k : Bytes) (v : View) : Output := some (k,v)

/-- Absence records a discrepancy. -/
def plain (side : Bool) (k : Seed) (xs : RawTape r) (lost : RawTape l) : Output :=
  if side then emit k.1 (Rounds.view cfg s k xs (shield s.plan))
  else
    let v := Rounds.actual cfg s k xs
    if broken (shield s.plan) v || hit lost (guesses s v k.1) then none else emit k.1 v

def step (side : Bool) (k : Seed) (c : Dice r l) : Output :=
  if side then
    let f := offsets c.2.2
    emit k.1 (Direct.showView f (Rounds.view cfg s k c.1 (Direct.adapt (shield s.plan) f)))
  else Rounds.plain cfg s false k c.1 c.2.1

def gap (k : Seed) (xs : RawTape r) :=
  fault (Post.wideHash k.1) cfg (compile (shield s.plan) []) ⟨k.2,0⟩ [] xs
    (ballot (shield s.plan))

theorem point (strict : cfg.strict = true) (k : Seed) (fr : Frontier (names k.2))
    (xs : RawTape r) (lost : RawTape l) (F : Output → Bool) (a b : Bool) :
    flag (F (Rounds.plain cfg s a k xs lost)) ≤ flag (F (Rounds.plain cfg s b k xs lost)) +
    flag (Rounds.gap cfg s k xs) + flag (hit lost (guesses s (Rounds.actual cfg s k xs) k.1)) := by
  cases e : Rounds.gap cfg s k xs with
  | true => generalize F _ = z; cases z <;> simp [flag] <;> omega
  | false =>
    cases u : hit lost (guesses s (Rounds.actual cfg s k xs) k.1) with
    | true => generalize F _ = z; cases z <;> simp [flag] <;> omega
    | false =>
      have eq : Rounds.actual cfg s k xs = Rounds.view cfg s k xs (shield s.plan) :=
        coupled _ cfg strict s.size _ _ _ fr e
      have ok : broken (shield s.plan) (Rounds.actual cfg s k xs) = false :=
        sound _ cfg strict s.size _ _ _ fr e
      simp only [plain,u,ok,Bool.or_self,Bool.false_eq_true,ite_false,flag,Nat.add_zero]
      simp only [eq,ite_self]
      exact Nat.le_refl _

theorem integrate (F : Output → Bool) (side : Bool) (l : Nat) :
    mass seeds (fun k => mass (dice r l) fun c => flag (F (Rounds.step cfg s side k c))) =
    mass seeds (fun k => mass (dice r l) fun c =>
      flag (F (Rounds.plain cfg s side k c.1 c.2.1))) := by
  cases side with
  | false => rfl
  | true =>
    have h := Direct.exact_reference cfg (byteKeys 1104) Post.wideHash (shield s.plan) 0
      (fun v k => F (emit k v)) true false
    unfold Direct.experiment at h
    simp only [zero_tape,ite_true,Bool.false_eq_true,ite_false] at h
    rw [Direct.swap_coins, Direct.swap_coins] at h
    simp only [joint2_nil,joint] at h
    simp only [seeds,dice,mass_pairs,step,plain,view,ite_true,mass_const,mass_scale_left]
    simp only [mass_const,mass_scale_left] at h
    rw [pairs_length,Nat.mul_assoc]
    exact congrArg ((raw l).length * ·) h


theorem gap_bound (strict : cfg.strict = true) :
    scale * mass (trials r) (fun t => flag (Rounds.gap cfg s t.1 t.2)) ≤
    (2 * Post.budget (wire cfg) 0 r * R 1024 16 + Post.budget (wire cfg) 0 r * N 16) *
      (trials r).length := by
  have h := wide_onward cfg strict (compile (shield s.plan) []) 0 (ballot (shield s.plan))
  unfold tally at h
  rw [joint2_nil] at h
  have sz : (trials r).length =
      total2 (d := 1024) (w := 16) (byteKeys 1104) Octet.up [] r :=
    length_trials _ _ _ _ _
  rw [sz,trials,mass_pairs,seeds,mass_pairs]
  exact h

theorem close (strict : cfg.strict = true) (l : Nat) (F : Output → Bool) (a b : Bool) :
    scale * mass seeds (fun k => mass (dice r l) fun c => flag (F (Rounds.step cfg s a k c))) ≤
    scale * mass seeds (fun k => mass (dice r l) fun c => flag (F (Rounds.step cfg s b k c))) +
      charge cfg r l * (seeds.length * (dice r l).length) := by
  let fn := fun (side : Bool) (t : Seed × RawTape r) (v : RawTape l) =>
    flag (F (Rounds.plain cfg s side t.1 t.2 v))
  have zz := add_loss (trials r) (raw l) _ l (N 16) (R 1024 16) (fn a) (fn b)
    (fun t => flag (Rounds.gap cfg s t.1 t.2))
    (fun t v => flag (hit v (guesses s (Rounds.actual cfg s t.1 t.2) t.1.1)))
    (by
      rintro ⟨⟨k,p⟩,xs⟩ ht v
      simp [trials,seeds,pairs] at ht
      apply Rounds.point cfg s strict _ _ _ v F a b
      change Frontier (names p)
      rw [show names p = Octet.up from stock_names _ _ ht.1.2]
      exact Returns.roots)
    (Rounds.gap_bound cfg s strict) (fun _ => lost_bound _ _ _ _)
  have eq (u : Bool) : mass seeds (fun k => mass (dice r l) fun c =>
      flag (F (Rounds.step cfg s u k c))) =
      (draws 1024 16 r).length * mass (trials r) (fun t => mass (raw l) (fn u t)) := by
    rw [Rounds.integrate cfg s]
    simp only [trials,dice,mass_pairs,fn,mass_const,mass_scale_left]
  rw [eq,eq,Nat.mul_left_comm scale,Nat.mul_left_comm scale]
  apply Nat.le_trans (Nat.mul_le_mul_left _ zz)
  rw [Nat.mul_add]
  apply Nat.le_of_eq
  have sz : (draws 1024 16 r).length * ((trials r).length * (raw l).length) =
      seeds.length * (dice r l).length := by
    simp only [trials,dice,pairs_length]
    exact (show ∀ a b c d : Nat, a * (b*c*d) = b*(c*(d*a)) from
      fun _ _ _ _ => by ac_rfl) _ _ _ _
  rw [← sz, Nat.mul_left_comm (charge cfg r l) (draws 1024 16 r).length]
  simp only [scale,charge]

end Rounds

end Lifetime.Transition.Stream
end Retry.Renewal.Onward
