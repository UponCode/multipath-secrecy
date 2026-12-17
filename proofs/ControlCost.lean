import LifetimeWire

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

abbrev Text := BitVec 8192
abbrev Tag := BitVec 128
abbrev Packet := Text × Tag
abbrev Receipt := BitVec 512
abbrev Full := Bytes × Seed
abbrev Result (X : Type) := Edge Full X
def dataKeys := byteKeys 1040
def fullKeys := pairs dataKeys seeds
def dataHash (k : Bytes) : Text → Tag := Toeplitz.hash 128 (keyBits 8319 k)

theorem data_xu : AuthRound.ExactXU dataKeys dataHash (2^1 * 2^8191) :=
  byte_xu 1040 8191 128 1 rfl

/-- A fixed carrier, one comparison. An absent ticket can be represented by
deliver = false. Pre-release attempts follow the all-refusal path. -/
structure Policy (X : Type) where
  text : Text
  propose : Packet → Packet
  deliver : Packet → Bool
  early : Packet → List Receipt
  cap : ∀ t, (early t).length ≤ 8
  openAfter : Packet → Receipt → Bool
  out : Packet → Receipt → X

def forgery (k : Bytes) (t u : Packet) : Bool :=
  decide (t.1 ≠ u.1 ∧ dataHash k u.1 ^^^ dataHash k t.1 = u.2 ^^^ t.2)

theorem forgery_count (t u : Packet) :
    2^128 * mass dataKeys (fun k => flag (forgery k t u)) ≤ dataKeys.length := by
  have aux {K M : Type} {w : Nat} [DecidableEq M] (ks : List K) (H : K → M → BitVec w)
      (share : Nat) (xu : AuthRound.ExactXU ks H share) (x y : M) (delta : BitVec w) :
      2^w * mass ks (fun k => flag (decide (x ≠ y ∧ H k y ^^^ H k x = delta))) ≤
      ks.length := by
    by_cases e : x = y
    · simp [e,flag,mass_const]
    have h := xu.2 x y (Ne.symm e) delta
    unfold WC.diffCount at h
    simp only [flag,decide_eq_true_eq,e,ne_eq,not_false_eq_true,true_and]
    rw [h,xu.1,Nat.mul_comm]
    exact Nat.le_refl _
  exact aux _ _ _ data_xu t.1 u.1 (u.2 ^^^ t.2)

theorem ticket_check (k : Bytes) (c : Text) (pad : Tag) (u : Packet) :
    let t := (c,tag (dataHash k) pad c)
    tag (dataHash k) pad u.1 = u.2 ↔ u = t ∨ forgery k t u = true := by
  intro t
  by_cases e : c = u.1
  · obtain ⟨x,y⟩ := u
    change c = x at e
    subst x
    simp [t,forgery,eq_comm]
  · have ne : u ≠ t := fun h => e (congrArg Prod.fst h.symm)
    simp only [ne,false_or,forgery,decide_eq_true_eq,t,Ne,not_false_eq_true,e,true_and]
    unfold tag
    rw [← Counting.xor_eq_iff (dataHash k u.1 ^^^ dataHash k c) (dataHash k c ^^^ pad) u.2,
      BitVec.xor_assoc,Counting.xor_cancel_left]

theorem listed {w : Nat} (gs : List (BitVec w)) :
    mass (words w) (fun z => flag (decide (z ∈ gs))) ≤ gs.length := by
  induction gs with
  | nil => simp [flag,mass_const]
  | cons a gs ih =>
    have e (z : BitVec w) : flag (decide (z ∈ a::gs)) ≤
        (if z = a then 1 else 0) + flag (decide (z ∈ gs)) := by
      by_cases h : z = a <;> simp [h,flag] <;> split <;> omega
    apply Nat.le_trans (mass_mono (words w) e)
    rw [mass_add,one_word,List.length_cons]
    omega

/-- The ideal transition requires the original ticket and an actual opening.
A changed ticket which passes the real tag test is conservatively an error,
even if decoding would fail. -/
def ideal (p : Policy X) (s : Full) (t : Packet) (z : Receipt) : Result X :=
  if p.deliver t && decide (p.propose t = t) && p.openAfter t z then
    .inr (s,p.out t z)
  else .inl false

def check (p : Policy X) (ref : Bool) (k : Bytes) (s : Full) (t : Packet)
    (z : Receipt) : Result X :=
  if !ref && ((p.deliver t && forgery k t (p.propose t)) || decide (z ∈ p.early t))
  then .inl true else ideal p s t z

theorem point (p : Policy X) (k : Bytes) (s : Full) (t : Packet) (z : Receipt)
    (a b : Bool) (F : Result X → Bool) :
    flag (F (check p a k s t z)) ≤ flag (F (check p b k s t z)) +
      flag (forgery k t (p.propose t)) + flag (decide (z ∈ p.early t)) := by
  unfold check
  generalize forgery _ _ _ = h
  generalize decide (z ∈ p.early t) = u
  have atMost (v : Bool) : flag v ≤ 1 := by cases v <;> decide
  cases h <;> cases u
  · simp [flag]
  all_goals apply Nat.le_trans (atMost _); simp [flag] <;> omega

/-- Sum the two failure indicators without charging the ticket term twice. -/
theorem charge_two {U V : Type} (us : List U) (vs : List V)
    (D A B : Nat) (f g : U → V → Nat) (e : U → Nat) (h : V → Nat)
    (pt : ∀ u v, f u v ≤ g u v + e u + h v)
    (a : D * mass us e ≤ A * us.length) (b : D * mass vs h ≤ B * vs.length) :
    mass us (fun u => mass vs fun v => D * f u v) ≤
    mass us (fun u => mass vs fun v => D * g u v + (A+B)) := by
  have d := mass_mono us fun u => mass_mono vs fun v => Nat.mul_le_mul_left D (pt u v)
  simp only [Nat.mul_add,mass_add,mass_const,mass_scale_left] at d ⊢
  apply Nat.le_trans d
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left vs.length a)
    (Nat.mul_le_mul_left us.length b))
  apply Nat.le_of_eq
  ac_rfl

theorem fee (a b c x y : Nat) (hyp : a*x ≤ y) :
    a*b*c*x ≤ b*c*y := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left (b*c) hyp)
  exact Nat.le_of_eq (by ac_rfl)

theorem rates {U V : Type} (us : List U) (vs : List V)
    (A R : Nat) (f g : U → V → Nat) (e : U → Nat) (h : V → Nat)
    (pt : ∀ u v, f u v ≤ g u v + e u + h v)
    (a : A * mass us e ≤ us.length) (b : mass vs h ≤ 8) :
    mass us (fun u => mass vs fun v => A*R*vs.length * f u v) ≤
    mass us (fun u => mass vs fun v => A*R*vs.length * g u v + (R*vs.length+8*(A*R))) := by
  refine charge_two _ _ _ _ _ f g e h pt (fee _ _ _ _ _ a) ?_
  rw [Nat.mul_comm,Nat.mul_assoc 8]
  exact Nat.mul_le_mul_right _ b

theorem documents (p : Policy X) (s : Full) (t : Packet) (a b : Bool)
    (F : Result X → Bool) :
    mass dataKeys (fun k => mass (words 512) fun z =>
      2^128 * R 1024 16 * (words 512).length * flag (F (check p a k s t z))) ≤
    mass dataKeys (fun k => mass (words 512) fun z =>
      2^128 * R 1024 16 * (words 512).length * flag (F (check p b k s t z)) +
      (R 1024 16 * (words 512).length+8*(2^128*R 1024 16))) := by
  have h := rates dataKeys (words 512) (2^128) (R 1024 16)
    (fun k z => flag (F (check p a k s t z))) (fun k z => flag (F (check p b k s t z)))
    (fun k => flag (forgery k t (p.propose t))) (fun z => flag (decide (z ∈ p.early t)))
    (fun k z => point p k s t z a b F) (forgery_count t (p.propose t))
    (Nat.le_trans (listed (p.early t)) (p.cap t))
  exact h

end Transition

end Lifetime
end Retry.Renewal.Onward
