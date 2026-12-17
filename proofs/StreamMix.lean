import StreamRound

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

local notation "docScale" => (2^128 * R 1024 16 * List.length (words 512))
local notation "docFee" => (R 1024 16 * List.length (words 512) + 8*(2^128*R 1024 16))

variable {l : Nat} (cfg : Config) (s : Session X r) (make : X → Choice X) (last : X → Bool)

/-- The application may retain every payload from ID 12 on. A final test
can read this trace even when no rotation occurs. Control values never enter
the choice of label, document policy, next public state or stopping test. -/
def process (side : Bool) (old k : Bytes) (book : Book 1024 16) (pool : Pool 16) : Result X :=
  let u := visible s.plan book pool
  let x := s.out u k
  let c := decideMode (make x) (logOf (shield s.plan) u.1) u.2.1
  report (last x) (enact c.1 side old (collect s.plan book c.2))

def deliver (side : Bool) (old : Bytes) : Output → Result X
  | none => .inl true
  | some (k,v) => process s make last side old k v.1 v.2.2

def hybrid (a b : Bool) (k : Full) (c : Dice r l) :=
  deliver s make last b k.1 (Rounds.step cfg s a k.2 c)

def evalStep (l : Nat) (a b : Bool) (F : Result X → Nat) :=
  mass fullKeys fun k => mass (dice r l) fun c => F (hybrid cfg s make last a b k c)

def Observed (a b : Bool) (F G : Result X → Nat) :=
  ∀ stop, Compare a b (fun z => F (report stop z)) (fun z => G (report stop z))

theorem fixed (k : Bytes) (book : Book 1024 16) (pool : Pool 16) (a b : Bool)
    (F G : Result X → Nat) (cmp : Observed a b F G) :
    mass (draws 1024 16 r) (fun z => mass dataKeys fun old =>
      F (process s make last a old k (rekey s.plan (offsets z) book) pool)) ≤
    mass (draws 1024 16 r) (fun z => mass dataKeys fun old =>
      G (process s make last b old k (rekey s.plan (offsets z) book) pool)) := by
  let u := visible s.plan book pool
  let x := s.out u k
  let t := decideMode (make x) (logOf (shield s.plan) u.1) u.2.1
  obtain ⟨n,c,law⟩ := selected s.plan book t.2
  have form (old : Bytes) (side : Bool) (J : Result X → Nat) :
      mass (draws 1024 16 r) (fun z =>
        J (process s make last side old k (rekey s.plan (offsets z) book) pool)) =
      c * samples n (fun xs => J (report (last x) (enact t.1 side old xs))) := by
    simp only [process,invariant]
    exact law (fun xs => J (report (last x) (enact t.1 side old xs)))
  rw [mass_swap,mass_swap (draws 1024 16 r)]
  simp only [form,mass_scale_left]
  exact Nat.mul_le_mul_left c (cmp (last x) t.1 n)

def value (k : Seed) (xs : RawTape r) (z : Ledger.Coins 1024 16 r)
    (side : Bool) (F : Result X → Nat) :=
  mass dataKeys fun old => F (deliver s make last side old
    (Rounds.emit k.1 (showView (offsets z)
      (Rounds.view cfg s k xs (adapt (shield s.plan) (offsets z))))))

theorem repeat_sum (k : Seed) (xs : RawTape r) (a : Bool) (F : Result X → Nat) :
    (draws 1024 16 r).length * mass (draws 1024 16 r) (fun z =>
      value cfg s make last k xs z a F) =
    trial (Post.wideHash k.1) cfg s.plan [] ⟨k.2,0⟩ [] xs
      (fun book pool => mass dataKeys fun old => F (process s make last a old k.1 book pool))
      true := by
  rw [shuffle]
  simp only [trial,Bool.false_eq_true,ite_false,mass_const,mass_scale_left]
  rfl

theorem compare_step (k : Seed) (xs : RawTape r) (a b : Bool) (F G : Result X → Nat)
    (cmp : Observed a b F G) :
    mass (draws 1024 16 r) (fun z => value cfg s make last k xs z a F) ≤
    mass (draws 1024 16 r) (fun z => value cfg s make last k xs z b G) := by
  have pos : 0 < (draws 1024 16 r).length := by
    have hp (w : Nat) : 0 < (words w).length := by
      rw [WC.words_length]; exact Nat.pow_pos (by decide)
    rw [draws,WC.tapes_length]
    exact Nat.pow_pos (hp _)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [repeat_sum,repeat_sum]
  unfold trial
  apply mass_mono; intro z
  simp only [ite_true]
  exact fixed s make last k.1 _ _ a b F G cmp

theorem pass (l : Nat) (a b : Bool) (F G : Result X → Nat) (cmp : Observed a b F G) :
    evalStep cfg s make last l true a F ≤ evalStep cfg s make last l true b G := by
  simp only [evalStep,hybrid,fullKeys,dice,mass_pairs,Rounds.step,ite_true]
  rw [mass_swap dataKeys seeds,mass_swap dataKeys seeds]
  apply mass_mono; intro k
  rw [mass_swap dataKeys (raw r),mass_swap dataKeys (raw r)]
  apply mass_mono; intro xs
  rw [mass_swap dataKeys (raw l),mass_swap dataKeys (raw l)]
  apply mass_mono; intro lost
  rw [mass_swap dataKeys (draws 1024 16 r),mass_swap dataKeys (draws 1024 16 r)]
  exact compare_step cfg s make last k xs a b F G cmp

theorem old_key (l : Nat) (a b : Bool) (F : Result X → Nat) :
    evalStep cfg s make last l a b F =
    mass dataKeys fun old => mass seeds fun k => mass (dice r l) fun c =>
      F (deliver s make last b old (Rounds.step cfg s a k c)) := by
  rw [evalStep,fullKeys,mass_pairs]
  rfl

theorem round_bound (strict : cfg.strict = true) (l : Nat) (a b z : Bool)
    (F : Result X → Bool) :
    scale * evalStep cfg s make last l a z (fun v => flag (F v)) ≤
    scale * evalStep cfg s make last l b z (fun v => flag (F v)) +
      charge cfg r l * (fullKeys.length * (dice r l).length) := by
  rw [old_key,old_key]
  apply Nat.le_trans (Post.sum_cost dataKeys _ _ scale _ fun old =>
    Rounds.close cfg s strict l (fun v => F (deliver s make last z old v)) a b)
  apply Nat.le_of_eq
  have aux (x y z w : Nat) : x*(y*(z*w)) = y*(x*z*w) := by ac_rfl
  rw [fullKeys,pairs_length,aux dataKeys.length (charge cfg r l) seeds.length (dice r l).length]

theorem take_out (l : Nat) (a b : Bool) (A D : Nat) (F : Result X → Bool)
    (h : evalStep cfg s make last l true a (fun v => D * flag (F v)) ≤
      evalStep cfg s make last l true b (fun v => D * flag (F v) + A)) :
    D * evalStep cfg s make last l true a (fun v => flag (F v)) ≤
    D * evalStep cfg s make last l true b (fun v => flag (F v)) +
      A * (fullKeys.length * (dice r l).length) := by
  simp only [evalStep,mass_add,mass_scale_left,mass_const] at h ⊢
  rw [Nat.mul_comm A,Nat.mul_assoc fullKeys.length,
    Nat.mul_left_comm fullKeys.length (dice r l).length A]
  exact h

theorem control_bound (l : Nat) (a b : Bool) (F : Result X → Bool) :
    docScale * evalStep cfg s make last l true a (fun v => flag (F v)) ≤
    docScale * evalStep cfg s make last l true b (fun v => flag (F v)) +
      docFee * (fullKeys.length * (dice r l).length) := by
  apply take_out cfg s make last l a b docFee docScale F
  exact pass cfg s make last l a b (fun v => docScale * flag (F v))
    (fun v => docScale * flag (F v) + docFee)
    (fun stop => cmp_close a b (fun z => F (report stop z)))

theorem regenerate (l : Nat) (F : Result X → Nat) :
    fullKeys.length * evalStep cfg s make last l true true F =
    evalStep cfg s make last l true true (fun z => mass fullKeys fun k => F (renew k z)) := by
  let A := fun z => fullKeys.length * F z
  let B := fun z => mass fullKeys fun k => F (renew k z)
  have eq (stop : Bool) (mode : Mode X) (n : Nat) :
      mass dataKeys (fun k => samples n (fun xs => A (report stop (enact mode true k xs)))) =
      mass dataKeys (fun k => samples n (fun xs => B (report stop (enact mode true k xs)))) := by
    simpa only [A,B,report_renew] using cmp_fresh (fun z => F (report stop z)) mode n
  have h := Nat.le_antisymm
    (pass cfg s make last l true true A B (fun t m n => Nat.le_of_eq (eq t m n)))
    (pass cfg s make last l true true B A (fun t m n => Nat.le_of_eq (eq t m n).symm))
  simpa only [evalStep,A,B,mass_scale_left] using h

theorem combined (strict : cfg.strict = true) (l : Nat) (F : Result X → Bool) (a b : Bool) :
    (scale * docScale) * evalStep cfg s make last l a a (fun v => flag (F v)) ≤
    (scale * docScale) * evalStep cfg s make last l b b (fun v => flag (F v)) +
      (docScale * charge cfg r l + scale * docFee) * (fullKeys.length * (dice r l).length) := by
  exact compose scale (charge cfg r l) docScale docFee (fullKeys.length * (dice r l).length)
    (fun u v => evalStep cfg s make last l u v (fun z => flag (F z)))
    (fun u v => round_bound cfg s make last strict l u v false F)
    (fun u v => control_bound cfg s make last l u v F) a b


end Lifetime.Transition.Stream
end Retry.Renewal.Onward
