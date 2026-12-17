import PostNetwork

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
# Delayed key issue at both endpoints
The terminal view includes Bob's accepted book, Alice's local grants by
send slot (not arrival order), and Bob's final reserve. The schedule,
names and actual order of first responses are reconstructible from the
fixed plan and book. A slot holding both copies gets one random word.
-/

abbrev PairView (d w : Nat) := Book d w × Pay d w × Pool w

def real (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (s : State w) (xs : Tape (Raw d w) r) : PairView d w :=
  let z := run H cfg P [] start s.masks s xs
  (z.1,localPay xs z.1 (ballot P z.1),z.2)

def build (P : Net d w m label start r) (book : Book d w) (p : Pool w) : PairView d w :=
  (book,remotePay book (ballot P book),p)

def reference (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (s : State w) (xs : Tape (Raw d w) r) : PairView d w :=
  let z := Ledger.transcript H (wire cfg) (compile P []) s xs
  build P z.1 z.2

theorem coupled (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (hl : label.length = 8) (s : State w) (xs : Tape (Raw d w) r)
    (front : Frontier (names s.masks))
    (good : fault H (wire cfg) (compile P []) s xs (ballot P) = false) :
    real H cfg P s xs = reference H cfg P s xs := by
  obtain ⟨ok,luck⟩ := Bool.or_eq_false_iff.mp good
  have re := run_eq H cfg hl P [] [] s.masks s xs (fun j h => ⟨h,rfl⟩)
    front (fun _ _ _ _ => rfl) luck ok
  unfold real reference build
  rw [re]
  dsimp only
  rw [match_pay H (wire cfg) _ s xs (ballot P) luck]

theorem same_key (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (hl : label.length = 8) (s : State w) (xs : Tape (Raw d w) r)
    (front : Frontier (names s.masks))
    (good : fault H (wire cfg) (compile P []) s xs (ballot P) = false)
    (j : Nat) (z : Chunk d w)
    (got : (real H cfg P s xs).2.1[j]? = some (some z)) :
    ∃ u ack, (real H cfg P s xs).1[j]? = some (u,some (ack,z)) := by
  rw [coupled _ _ P hl _ _ front good] at got ⊢
  exact no_unbacked _ _ _ _ got

def honestSlots (P : Net d w m label start r) (book : Book d w) :=
  (logOf P book).all fun z => z.sent || z.ack.isNone

theorem no_solo (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (prev : List (Slot w)) (s : State w) (xs : Tape (Raw d w) r) :
    honestSlots P (Ledger.transcript H (wire cfg) (compile P prev) s xs).1 = true := by
  induction P generalizing prev s with
  | done => cases xs; rfl
  | step i a next ih =>
    cases xs with
    | cons x xs =>
      rw [compile,Ledger.transcript]
      split
      · dsimp only
        unfold honestSlots
        rw [logOf,List.all_cons,Bool.and_eq_true]
        refine ⟨?_,ih _ _ _ _ _⟩
        let u := tag H ((maskOf s.masks (gate i a.own prev)).getD 0) x
        cases e : a.own with
        | true => simp [stamp,e]
        | false =>
          have no := (solo_fixed a u u x x e).2
          unfold u at no
          rw [e] at no
          simp only [stamp,e,no,ideal,Bool.false_eq_true,ite_false,record,reply]
          rfl
      · rfl

def broken (P : Net d w m label start r) (v : PairView d w) :=
  !(honestSlots P v.1 && decide (v.2.1 = remotePay v.1 (ballot P v.1)))

theorem sound (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (hl : label.length = 8) (s : State w) (xs : Tape (Raw d w) r)
    (front : Frontier (names s.masks))
    (good : fault H (wire cfg) (compile P []) s xs (ballot P) = false) :
    broken P (real H cfg P s xs) = false := by
  rw [coupled _ _ _ hl _ _ front good]
  simp [broken,reference,build,no_solo]

def errors (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Net d w m label start r) (c : Nat) (ns : List Nat) :=
  joint ks ns fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    flag (broken P (real (h k) cfg P ⟨p,c⟩ xs))

theorem auth_reduction (ks : List K) (h : K → Hash d w) (P : Net d w m label [] r)
    (cfg : Config) (hl : label.length = 8) (c : Nat) :
    errors ks h cfg P c Octet.up ≤ tally ks h (wire cfg) (compile P []) c Octet.up (ballot P) := by
  apply mass_mono
  intro k
  apply Ticket.mass_mono_mem
  intro p hp
  have fr : Frontier (names p) := by
    rw [show names p = Octet.up from stock_names _ _ hp]; exact Returns.roots
  apply mass_mono
  intro xs
  cases e : fault (h k) (wire cfg) (compile P []) ⟨p,c⟩ xs (ballot P) with
  | false => rw [sound _ _ _ hl _ _ fr e]; exact Nat.le_refl _
  | true => simp [flag]; split <;> omega

theorem pilot3_auth (P : Net 1024 8 2 label [] r) (cfg : Config) (hl : label.length = 8)
    (c : Nat) :
    Ledger.weight * errors (byteKeys 1064) pilot3Hash cfg P c Octet.up ≤
      Ledger.factor false r := by
  apply Nat.le_trans (Nat.mul_le_mul_left Ledger.weight
    (auth_reduction (byteKeys 1064) pilot3Hash P cfg hl c))
  exact pilot3_post (wire cfg) (compile P []) c (ballot P)

/-- Replacement preserves which endpoint issued and which did not. -/
def paidAgain : {n : Nat} → Coins d w n → Pay d w → Pay d w
  | _, .nil, _ => []
  | _, .cons _ _, [] => []
  | _, .cons x xs, y::ys => (y.map (fun _ => x))::paidAgain xs ys

def replace (coins : Coins d w r) (z : PairView d w) : PairView d w :=
  (redraw coins z.1,paidAgain coins z.2.1,z.2.2)

theorem red_log (coins : Coins d w r) (P : Net d w m label start r) (book : Book d w)
    (len : book.length ≤ r) : logOf P (redraw coins book) = logOf P book := by
  induction P generalizing book with
  | done => rfl
  | step i a next ih =>
    cases coins with
    | cons x xs =>
      cases book with
      | nil => rfl
      | cons p ys =>
        obtain ⟨u,e⟩ := p
        have eq : reply (e.map (fun z => (z.1,x))) = reply e := by cases e <;> rfl
        simp only [redraw,logOf,eq,ih _ _ xs ys (Nat.le_of_succ_le_succ len)]

theorem red_pay (coins : Coins d w r) (book : Book d w) (v : Ballot w) :
    paidAgain coins (remotePay book v) = remotePay (redraw coins book) v := by
  induction coins generalizing book v with
  | nil => rfl
  | cons x xs ih =>
    cases book with
    | nil => rfl
    | cons p ys =>
      obtain ⟨u,e⟩ := p
      cases e with
      | none => simp [remotePay,credited,redraw,paidAgain,ih]
      | some z =>
        obtain ⟨ack,c⟩ := z
        simp [remotePay,credited,redraw,paidAgain,ih]

theorem red_build (coins : Coins d w r) (P : Net d w m label start r) (book : Book d w)
    (len : book.length ≤ r) (p : Pool w) :
    replace coins (build P book p) = build P (redraw coins book) p := by
  simp only [replace,build,red_pay,ballot,red_log coins P book len]

end Retry.Renewal.Post
