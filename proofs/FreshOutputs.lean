import DualView

set_option autoImplicit false

namespace Retry.Renewal.Ledger
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}


variable {r : Nat}

open Returns
variable {label : Bytes} {start : Cache d w}

abbrev Coins (d w n : Nat) := Tape (Chunk d w) n

def draws (d w n : Nat) := WC.tapes (words (8*d+8*w)) n

def offsets : {n : Nat} → Coins d w n → Nat → Chunk d w
  | _, .nil, _ => 0
  | _, .cons x _, 0 => x
  | _, .cons _ xs, j+1 => offsets xs j

/-- Sample one fresh block per time slot. At a refusal its draw is discarded.
Surplus draws are discarded too. A short tape would truncate the book. -/
def redraw : {n : Nat} → Coins d w n → Book d w → Book d w
  | _, .nil, _ => []
  | _, .cons _ _, [] => []
  | _, .cons x xs, (u,a)::rest =>
    (u,a.map (fun e => (e.1,x)))::redraw xs rest

theorem book_short (H : Hash d w) (cfg : Config) (P : Flow d w label start r)
    (buf : Cache d w) (a : Pool w) (s : State w) (xs : Tape (Raw d w) r) :
    (capture H cfg P buf a s xs).1.length ≤ r := by
  induction P generalizing buf a s with
  | done => cases xs; exact Nat.le_refl _
  | step i g next ih =>
    cases xs with
    | cons x xs =>
      rw [capture]
      split
      · dsimp only
        split
        · exact Nat.zero_le _
        · exact Nat.succ_le_succ (ih _ _ _ _ _ _)
      · exact Nat.zero_le _

theorem redraw_mass (book : Book d w) (len : book.length ≤ r)
    (F : Book d w → Nat) :
    mass (draws d w r) (fun xs => F (redraw xs book)) =
      mass (draws d w r) (fun xs => F (twist (offsets xs) book)) := by
  induction r generalizing F book with
  | zero =>
    have e : book = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst book
    rw [draws,mass_tapes_zero,mass_tapes_zero]; rfl
  | succ r ih =>
    rw [draws,mass_tapes,mass_tapes]
    cases book with
    | nil => rfl
    | cons entry rest =>
      have lt : rest.length ≤ r := Nat.le_of_succ_le_succ len
      obtain ⟨u,e⟩ := entry
      cases e with
      | none =>
        apply mass_congr
        intro x
        exact ih rest lt (fun t => F ((u,none)::t))
      | some pair =>
        obtain ⟨ack,z⟩ := pair
        let G := fun x => mass (draws d w r) (fun xs =>
          F ((u,some (ack,x))::twist (offsets xs) rest))
        refine Eq.trans (b := mass (words (8*d+8*w)) G) ?_ ?_
        · apply mass_congr
          intro x
          exact ih rest lt (fun t => F ((u,some (ack,x))::t))
        · rw [← xor_mass z G]
          apply mass_congr
          intro x
          rw [BitVec.xor_comm z x]
          rfl

/-- There is one independent fresh tape in addition to all protocol draws.
A test receives unchanged tags, ACKs, both reserves, and the secret hash key.
Only the accepted chunks are switched. -/
def experiment (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Flow d w label start r) (c : Nat) (ns : List Nat)
    (T : View d w → K → Bool) (replace : Bool) :=
  joint ks ns fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let z := capture (h k) cfg P start p ⟨p,c⟩ xs
    mass (draws d w r) fun coins =>
      flag (T ((if replace then redraw coins z.1 else z.1),z.2) k)

def switched (T : View d w → K → Bool) (on : Bool) (coins : Coins d w r) :
    View d w → K → Bool :=
  if on then fun z => T (translate (offsets coins) z) else T

theorem experiment_eq (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Flow d w label start r) (c : Nat) (ns : List Nat)
    (T : View d w → K → Bool) (on : Bool) :
    experiment ks h cfg P c ns T on =
      mass (draws d w r) (fun coins =>
        countView ks h cfg P c ns (switched T on coins) false) := by
  unfold experiment countView joint
  rw [mass_swap (draws d w r) ks]
  apply mass_congr
  intro k
  rw [mass_swap (draws d w r) (stocks w ns)]
  apply mass_congr
  intro p
  rw [mass_swap (draws d w r) (WC.tapes (words (Wd d w)) r)]
  apply mass_congr
  intro xs
  cases on with
  | false => rfl
  | true =>
    let z := capture (h k) cfg P start p ⟨p,c⟩ xs
    exact redraw_mass z.1 (book_short _ _ _ _ _ _ _) (fun hist => flag (T (hist,z.2) k))

theorem switched_ideal (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Flow d w label start r) (c : Nat) (ns : List Nat)
    (T : View d w → K → Bool) (on : Bool) (coins : Coins d w r) :
    countView ks h cfg P c ns (switched T on coins) true =
      countView ks h cfg P c ns T true := by
  cases on with
  | false => rfl
  | true => exact uniform_view ks h cfg P c ns T (offsets coins)

theorem pilot3_replace (cfg : Config) (P : Flow 1024 8 label [] r)
    (hl : label.length = 8) (c : Nat)
    (T : View 1024 8 → Bytes → Bool) (a b : Bool)
    (blind : Bool) (ok : blind = true → silent (plan P Octet.up)) :
    let value := experiment (byteKeys 1064) pilot3Hash cfg P c Octet.up T
    weight * value a ≤ weight * value b + (draws 1024 8 r).length * (2 * factor blind r) := by
  dsimp only
  rw [experiment_eq,experiment_eq,← mass_scale_left,← mass_scale_left,
    ← mass_const (draws 1024 8 r) (2 * factor blind r),← mass_add]
  apply mass_mono
  intro coins
  have left := pilot3_joint cfg P hl c (switched T a coins) false true blind ok
  have right := pilot3_joint cfg P hl c (switched T b coins) true false blind ok
  simp only [switched_ideal] at left right
  rw [Nat.two_mul,← Nat.add_assoc]
  exact Nat.le_trans left (Nat.add_le_add_right right _)

theorem draws_positive (n : Nat) : 0 < (draws d w n).length := by
  rw [draws,WC.tapes_length,WC.words_length]
  exact Nat.pow_pos (Nat.two_pow_pos _)

theorem experiments_positive (n : Nat) :
    0 < (draws 1024 8 n).length * total 1024 8 n (byteKeys 1064).length Octet.up := by
  exact Nat.mul_pos (draws_positive n) (pilot3_positive n)

end Retry.Renewal.Ledger
