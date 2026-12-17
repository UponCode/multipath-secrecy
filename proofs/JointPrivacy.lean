import JointIssue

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

open Returns (Cache names Frontier)
variable {label : Bytes} {start : Cache d w}

open Ledger (draws Coins redraw)

/-!
# Replacement of delayed grants at both endpoints
Compare terminal distributions, with one random replacement per check
shared between both copies. The extra tape is sampled even on the real
side, so both counts have the same denominator.
-/

theorem short_ideal (H : Hash d w) (cfg : Rules) (P : Tree d w m r)
    (s : State w) (xs : Tape (Raw d w) r) :
    (Ledger.transcript H cfg P s xs).1.length ≤ r := by
  induction P generalizing s with
  | done => cases xs; exact Nat.le_refl _
  | step i a next ih =>
    cases xs with
    | cons x xs =>
      rw [Ledger.transcript]
      split
      · exact Nat.succ_le_succ (ih _ _ _ _)
      · exact Nat.zero_le _

theorem short_run (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (prev : List (Slot w)) (buf : Cache d w) (store : Pool w)
    (s : State w) (xs : Tape (Raw d w) r) :
    (run H cfg P prev buf store s xs).1.length ≤ r := by
  induction P generalizing prev buf store s with
  | done => cases xs; exact Nat.le_refl _
  | step i a next ih =>
    cases xs with
    | cons x xs =>
      rw [run]
      split
      · dsimp only
        split
        · exact Nat.zero_le _
        · exact Nat.succ_le_succ (ih _ _ _ _ _ _ _)
      · exact Nat.zero_le _

abbrev Test (K : Type) (d w : Nat) := PairView d w → K → Bool

def evalTest (T : Test K d w) (switch : Bool) (z : PairView d w)
    (k : K) (coins : Coins d w r) :=
  flag (T (if switch then replace coins z else z) k)

variable (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Net d w m label start r) (c : Nat) (T : Test K d w)

def score (spec change : Bool) :=
  joint ks Octet.up fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let value := if spec then reference (h k) cfg P ⟨p,c⟩ xs else real (h k) cfg P ⟨p,c⟩ xs
    mass (draws d w r) (evalTest T change value k)

def base : Ledger.Test K d w :=
  fun ys k p => flag (T (build P ys p) k)

theorem ideal_redraw (k : K) (book : Book d w) (p : Pool w) (len : book.length ≤ r) :
    mass (draws d w r) (evalTest T true (build P book p) k) =
      mass (draws d w r) (fun xs =>
        Ledger.shifted (Ledger.offsets xs) (base P T) book k p) := by
  unfold evalTest
  simp only [ite_true,red_build _ P book len]
  exact Ledger.redraw_mass book len (fun ys => flag (T (build P ys p) k))

theorem perfect :
    score ks h cfg P c T true true = score ks h cfg P c T true false := by
  let W := fun coins : Coins d w r => Ledger.shifted (Ledger.offsets coins) (base P T)
  let value := Ledger.score ks h (wire cfg) (compile P []) c Octet.up
  refine Eq.trans (b := mass (draws d w r) (fun coins => value (W coins))) ?_ ?_
  · unfold score value Ledger.score joint Ledger.testCount
    rw [mass_swap (draws d w r) ks]
    apply mass_congr
    intro k
    rw [mass_swap (draws d w r) (stocks w Octet.up)]
    apply mass_congr
    intro p
    rw [mass_swap (draws d w r) (WC.tapes (words (Wd d w)) r)]
    apply mass_congr
    intro xs
    exact ideal_redraw P T k _ _
      (short_ideal (h k) (wire cfg) (compile P []) ⟨p,c⟩ xs)
  · have e (coins : Coins d w r) : value (W coins) = value (base P T) :=
      Ledger.chunks_uniform ks h (wire cfg) (compile P []) c Octet.up
        (Ledger.offsets coins) (base P T)
    rw [mass_congr _ e,mass_const]
    unfold score value Ledger.score Ledger.testCount joint evalTest
    simp only [Bool.false_eq_true,ite_false,ite_true,mass_const,mass_scale_left]
    rfl

theorem compare (hl : label.length = 8) (a b change : Bool) :
    score ks h cfg P c T a change ≤ score ks h cfg P c T b change +
      (draws d w r).length * tally ks h (wire cfg) (compile P []) c Octet.up (ballot P) := by
  unfold score tally joint
  rw [← mass_scale_left,← mass_add]
  apply mass_mono
  intro k
  rw [← mass_scale_left,← mass_add]
  apply Ticket.mass_mono_mem
  intro p hp
  have front : Frontier (names p) := by
    rw [show names p = Octet.up from stock_names _ _ hp]
    exact Returns.roots
  rw [← mass_scale_left,← mass_add]
  apply mass_mono
  intro xs
  cases e : fault (h k) (wire cfg) (compile P []) ⟨p,c⟩ xs (ballot P) with
  | false =>
    rw [coupled _ _ P hl _ _ front e,ite_self,ite_self]
    exact Nat.le_add_right _ _
  | true =>
    rw [← mass_const (draws d w r) (flag true),← mass_add]
    apply mass_mono
    intro coins
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    unfold evalTest
    exact (show ∀ q, flag q ≤ flag true by intro q; cases q <;> decide) _

theorem both_ways (hl : label.length = 8) (a b : Bool) :
    score ks h cfg P c T false a ≤ score ks h cfg P c T false b +
      2 * ((draws d w r).length * tally ks h (wire cfg) (compile P []) c Octet.up (ballot P)) := by
  have e := compare ks h cfg P c T hl false true a
  have f := compare ks h cfg P c T hl true false b
  have eq : score ks h cfg P c T true a = score ks h cfg P c T true b := by
    cases a <;> cases b <;> simp [perfect]
  rw [eq] at e
  rw [Nat.two_mul,← Nat.add_assoc]
  exact Nat.le_trans e (Nat.add_le_add_right f _)

theorem stretch (n a b f t z : Nat) (le : a ≤ b + 2*(n*t)) (ok : z*t ≤ f) :
    z*a ≤ z*b + n*(2*f) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ le)
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  apply Nat.le_trans _ (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 ok))
  exact Nat.le_of_eq (by ac_rfl)

/-- At most 2*(2r/2^64+r/2^8448) in either direction, even with
delayed adaptive candidates and unsolicited live receiver checks. -/
theorem pilot3_joint_replace (net : Net 1024 8 2 label [] r) (hl : label.length = 8)
    (test : Test Bytes 1024 8) (a b : Bool) :
    let value := score (byteKeys 1064) pilot3Hash cfg net c test false
    Ledger.weight * value a ≤ Ledger.weight * value b +
      (draws 1024 8 r).length * (2 * Ledger.factor false r) :=
  stretch _ _ _ _ _ _
    (both_ways (byteKeys 1064) pilot3Hash cfg net c test hl a b)
    (pilot3_post (wire cfg) (compile net []) c (ballot net))

end Retry.Renewal.Post
