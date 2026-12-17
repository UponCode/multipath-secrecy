import LaterGuess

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

/-!
# Joint charge for receiver divergence and retrospective false confirmations
The first term uses the original one-time MAC bound (no ACK guesses).
The second counts a guess per rejected slot, with the whole future book.
-/

def fault (H : Hash d w) (cfg : Rules) (P : Tree d w m r) (s : State w)
    (xs : Tape (Raw d w) r) (g : Rule d w) :=
  fails H cfg false P s xs || lucky H cfg P s xs g

def tally (ks : List K) (h : K → Hash d w) (cfg : Rules)
    (P : Tree d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :=
  joint ks ns fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    flag (fault (h k) cfg P ⟨p,c⟩ xs g)

theorem joint_charge (ks : List K) (h : K → Hash d w) (cfg : Rules)
    (P : Tree d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :
    N w * tally ks h cfg P c ns g ≤
      N w * bad ks h cfg false P c ns + r * total d w r ks.length ns := by
  apply Nat.le_trans _ (Nat.add_le_add_left (post_bound ks h cfg P c ns g) _)
  unfold tally bad cost tests losses joint
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono
  intro k
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono
  intro p
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono
  intro xs
  unfold fault
  cases fails (h k) cfg false P ⟨p,c⟩ xs <;> cases lucky (h k) cfg P ⟨p,c⟩ xs g <;> simp [flag]

theorem fee_add (x y t n z l : Nat) (a : n*x ≤ n*y+l*t)
    (b : n*z*y ≤ (l*z+l*n)*t) : n*z*x ≤ (2*l*z+l*n)*t := by
  have e := Nat.mul_le_mul_left z a
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm z n,
    ← Nat.mul_assoc,Nat.mul_comm z l] at e
  apply Nat.le_trans e
  apply Nat.le_trans (Nat.add_le_add_right b _)
  rw [Nat.two_mul,Nat.add_mul]
  simp only [Nat.add_mul]
  omega

theorem pilot3_post (cfg : Rules) (P : Tree 1024 8 2 r) (c : Nat) (g : Rule 1024 8) :
    Ledger.weight * tally (byteKeys 1064) pilot3Hash cfg P c Octet.up g ≤
      Ledger.factor false r := by
  have e := rate pilot3_xu cfg false c P Octet.up
  simp only [extra,Bool.false_eq_true,ite_false,Nat.add_zero] at e
  have z := fee_add _ _ _ _ _ _ (joint_charge _ _ _ _ _ _ g) e
  unfold N R at z
  simp only [show Wd 1024 8 = 8448 by decide,show 8*8 = 64 by decide] at z
  unfold Ledger.weight Ledger.factor
  simp only [Bool.false_eq_true,ite_false]
  exact z

/-- One candidate per transmission slot, possibly selected retrospectively.
A missing entry represents a lost reply or an unsolicited receiver check. -/
abbrev Ballot (w : Nat) := Nat → Option (Pad w)
abbrev Pay (d w : Nat) := List (Option (Chunk d w))
def tl (v : Ballot w) : Ballot w := fun j => v (j+1)

/-- Actual comparison uses Alice's raw material, including on refusals.
The book controls only the number of processed slots. -/
def localPay : {n : Nat} → Tape (Raw d w) n → Book d w → Ballot w → Pay d w
  | _, .nil, _, _ => []
  | _, .cons _ _, [], _ => []
  | _, .cons x xs, _::ys, v =>
    (if v 0 = some (Returns.token x) then some (legitimate 0 x).1.chunk else none) ::
      localPay xs ys (tl v)

/-- Reconstruct Alice's grants solely from the accepted records and
public candidates. No information from a rejected raw word is needed. -/
def credited (a : Entry d w) (v : Option (Pad w)) : Option (Chunk d w) :=
  match a with
  | none => none
  | some (ack,y) =>
    if v = Ledger.Demo.forward w (some ack) then some y else none

def remotePay : Book d w → Ballot w → Pay d w
  | [], _ => []
  | (_,a)::ys, v => credited a (v 0) :: remotePay ys (tl v)

theorem no_unbacked (book : Book d w) (v : Ballot w) (j : Nat) (z : Chunk d w)
    (found : (remotePay book v)[j]? = some (some z)) :
    ∃ u ack, book[j]? = some (u,some (ack,z)) := by
  induction book generalizing v j with
  | nil => simp [remotePay] at found
  | cons e ys ih =>
    obtain ⟨u,a⟩ := e
    cases j with
    | succ j =>
      simp only [remotePay,List.getElem?_cons_succ] at found ⊢
      exact ih _ _ found
    | zero =>
      cases a with
      | none => simp [remotePay,credited] at found
      | some p =>
        obtain ⟨ack,y⟩ := p
        refine ⟨u,ack,?_⟩
        simp [remotePay,credited] at found
        simp [found]

theorem match_pay (H : Hash d w) (cfg : Rules) (P : Tree d w m r) (s : State w)
    (xs : Tape (Raw d w) r) (g : Rule d w) (ok : lucky H cfg P s xs g = false) :
    let book := (Ledger.transcript H cfg P s xs).1
    localPay xs book (g book) = remotePay book (g book) := by
  induction P generalizing s g with
  | done => cases xs; rfl
  | step i act next ih =>
    cases xs with
    | cons x xs =>
      cases go : valid cfg s.checks (s.masks.map Prod.fst) i with
      | false => simp only [Ledger.transcript,go,Bool.false_eq_true,ite_false,localPay,remotePay]
      | true =>
        let u := tag H ((maskOf s.masks i).getD 0) x
        let pass := intact (act u) u
        let out := ideal i s.checks (spend s.masks i) pass x
        let a := record out.1
        let ys := (Ledger.transcript H cfg (next u (reply a)) out.2 xs).1
        simp only [lucky,go,ite_true,Bool.or_eq_false_iff] at ok
        have tail := ih u (reply a) out.2 xs (later g u a) ok.2
        have head : (if g ((u,a)::ys) 0 = some (Returns.token x)
            then some (legitimate 0 x).1.chunk else none) = credited a (g ((u,a)::ys) 0) := by
          have miss : strike g u a x ys = false := ok.1
          unfold strike at miss
          generalize g ((u,a)::ys) 0 = v at miss ⊢
          cases e : pass with
          | true =>
            have ha : a = some ((legitimate i x).2,(legitimate 0 x).1.chunk) := by
              unfold a out; rw [e]; rfl
            rw [ha,credited,Ledger.Demo.forwarded]
          | false =>
            have ha : a = none := by unfold a out; rw [e]; rfl
            simp [ha] at miss
            simp [credited,ha,miss]
        simp only [Ledger.transcript,go,ite_true,localPay,remotePay]
        exact congr (congrArg List.cons head) tail

end Retry.Renewal.Post
