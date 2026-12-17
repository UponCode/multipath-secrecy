import ClosedStage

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

namespace Transition
variable {X : Type}
local notation "docScale" => (2^128 * R 1024 16 * List.length (words 512))
local notation "docFee" => (R 1024 16 * List.length (words 512) + 8*(2^128*R 1024 16))

variable {l : Nat} (cfg : Config) (s : Session X r) (make : X → Contract X)

def deliver (ref : Bool) (old : Bytes) : Output → Result X
  | none => .inl true
  | some (k,v) => named s.plan (fun u => make (s.out u k)) ref old v

def hybrid (a b : Bool) (k : Full) (c : Dice r l) :=
  deliver s make b k.1 (Stage.step cfg s a k.2 c)

def evalStep (l : Nat) (a b : Bool) (F : Result X → Nat) :=
  mass fullKeys fun k => mass (dice r l) fun c => F (hybrid cfg s make a b k c)

theorem old_key (l : Nat) (a b : Bool) (F : Result X → Nat) :
    evalStep cfg s make l a b F =
    mass dataKeys fun old => mass seeds fun k => mass (dice r l) fun c =>
      F (deliver s make b old (Stage.step cfg s a k c)) := by
  rw [evalStep,fullKeys,mass_pairs]
  rfl

theorem round_bound (strict : cfg.strict = true) (l : Nat) (a b z : Bool)
    (F : Result X → Bool) :
    scale * evalStep cfg s make l a z (fun v => flag (F v)) ≤
    scale * evalStep cfg s make l b z (fun v => flag (F v)) +
      charge cfg r l * (fullKeys.length * (dice r l).length) := by
  rw [old_key,old_key]
  apply Nat.le_trans (Post.sum_cost dataKeys _ _ scale _ fun old =>
    Stage.close cfg s strict l (fun v => F (deliver s make z old v)) a b)
  apply Nat.le_of_eq
  have aux (x y z w : Nat) : x*(y*(z*w)) = y*(x*z*w) := by ac_rfl
  rw [fullKeys,pairs_length,aux dataKeys.length (charge cfg r l) seeds.length (dice r l).length]

theorem pass (l : Nat) (a b : Bool) (F G : Result X → Nat)
    (stop : F (.inl false) ≤ G (.inl false))
    (four : ∀ (p : Policy X) (h : Digest),
      mass dataKeys (fun k => allFour (fun i j u d => F (send p h a k i j u d))) ≤
      mass dataKeys (fun k => allFour (fun i j u d => G (send p h b k i j u d)))) :
    evalStep cfg s make l true a F ≤ evalStep cfg s make l true b G := by
  rw [old_key,old_key]
  simp only [dice,mass_pairs,Stage.step,ite_true,closed_fixed,Stage.emit,deliver]
  rw [mass_swap dataKeys seeds,mass_swap dataKeys seeds]
  apply mass_mono; intro k
  rw [mass_swap dataKeys (raw r),mass_swap dataKeys (raw r)]
  apply mass_mono; intro xs
  rw [mass_swap dataKeys (raw l),mass_swap dataKeys (raw l)]
  apply mass_mono; intro lost
  exact transfer s.plan (fun u => make (s.out u k.1))
    (Stage.view cfg s k xs (closed s.plan)) a b F G stop four

theorem take_out (l : Nat) (a b : Bool) (A D : Nat) (F : Result X → Bool)
    (h : evalStep cfg s make l true a (fun v => D * flag (F v)) ≤
      evalStep cfg s make l true b (fun v => D * flag (F v) + A)) :
    D * evalStep cfg s make l true a (fun v => flag (F v)) ≤
    D * evalStep cfg s make l true b (fun v => flag (F v)) +
      A * (fullKeys.length * (dice r l).length) := by
  simp only [evalStep,mass_add,mass_scale_left,mass_const] at h ⊢
  rw [Nat.mul_comm A,Nat.mul_assoc fullKeys.length,
    Nat.mul_left_comm fullKeys.length (dice r l).length A]
  exact h

theorem control_bound (l : Nat) (a b : Bool) (F : Result X → Bool) :
    docScale * evalStep cfg s make l true a (fun v => flag (F v)) ≤
    docScale * evalStep cfg s make l true b (fun v => flag (F v)) +
      docFee * (fullKeys.length * (dice r l).length) := by
  apply take_out cfg s make l a b docFee docScale F
  exact pass cfg s make l a b (fun v => docScale * flag (F v))
    (fun v => docScale * flag (F v) + docFee)
    (Nat.le_add_right (docScale * flag (F (.inl false))) docFee) (fun p g => send_close p g a b F)

theorem regenerate (l : Nat) (F : Result X → Nat) :
    fullKeys.length * evalStep cfg s make l true true F =
    evalStep cfg s make l true true (fun z => mass fullKeys fun k => F (renew k z)) := by
  let A := fun z => fullKeys.length * F z
  let B := fun z => mass fullKeys fun k => F (renew k z)
  have stop : A (.inl false) = B (.inl false) := by simp only [A,B,renew,mass_const]
  have e := Nat.le_antisymm (pass cfg s make l true true A B (Nat.le_of_eq stop)
    (fun p g => Nat.le_of_eq (send_fresh p g F)))
    (pass cfg s make l true true B A (Nat.le_of_eq stop.symm)
      (fun p g => Nat.le_of_eq (send_fresh p g F).symm))
  simpa only [evalStep,A,B,mass_scale_left] using e

theorem compose (D A E B w : Nat) (f : Bool → Bool → Nat)
    (rounds : ∀ a b, D * f a false ≤ D * f b false + A*w)
    (control : ∀ a b, E * f true a ≤ E * f true b + B*w) (a b : Bool) :
    D*E * f a a ≤ D*E * f b b + (E*A+D*B)*w := by
  have r (u v : Bool) : D*E*f u false ≤ D*E*f v false + E*A*w := by
    have h := Nat.mul_le_mul_left E (rounds u v)
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm E D] at h
    exact h
  have c (u v : Bool) : D*E*f true u ≤ D*E*f true v + D*B*w := by
    have h := Nat.mul_le_mul_left D (control u v)
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc] at h
    exact h
  rw [Nat.add_mul]
  have h1 := r false true
  have h2 := r true false
  have h3 := c false true
  have h4 := c true false
  cases a <;> cases b <;> omega

theorem combined (strict : cfg.strict = true) (l : Nat) (F : Result X → Bool) (a b : Bool) :
    (scale * docScale) * evalStep cfg s make l a a (fun v => flag (F v)) ≤
    (scale * docScale) * evalStep cfg s make l b b (fun v => flag (F v)) +
      (docScale * charge cfg r l + scale * docFee) * (fullKeys.length * (dice r l).length) := by
  exact compose scale (charge cfg r l) docScale docFee (fullKeys.length * (dice r l).length)
    (fun u v => evalStep cfg s make l u v (fun z => flag (F z)))
    (fun u v => round_bound cfg s make strict l u v false F)
    (fun u v => control_bound cfg s make l u v F) a b

end Transition

end Lifetime
end Retry.Renewal.Onward
