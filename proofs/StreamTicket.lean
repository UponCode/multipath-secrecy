import StreamSelect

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

open KeyGrowth (joinKey padOf padOf_joinKey mass_split)

/-- No offer is needed for a receiver to have the carrier. The first check
spends it. A passing tag is charged even for an invalid plaintext. -/
def earlyHit (k : Bytes) (u : Packet) (d : Block) : Bool :=
  decide (tag (dataHash k) (padOf (g := 8192) (w := 128) d) u.1 = u.2)

theorem blind_count (k : Bytes) (u : Packet) :
    2^128 * mass blocks (fun d => flag (earlyHit k u d)) = blocks.length := by
  have split (g : Block → Nat) : mass blocks g = mass (words 8192) fun c =>
      mass (words 128) fun t => g (joinKey c t) := mass_split (g := 8192) (w := 128) g
  rw [split]
  have e := xor_mass (dataHash k u.1) (fun t => if t = u.2 then 1 else 0)
  rw [one_word] at e
  simp only [earlyHit,tag,padOf_joinKey,flag,decide_eq_true_eq,e,mass_const,Nat.mul_one]
  have size (m n : Nat) : 2^n * (words m).length = (words (m+n)).length := by
    rw [WC.words_length,WC.words_length,Nat.mul_comm,Nat.pow_add]
  exact size 8192 128

def unsolicited (ref : Bool) (k : Bytes) (u : Packet) (d : Block) : Result X :=
  .inl (!ref && earlyHit k u d)

theorem blind_bound (k : Bytes) (u : Packet) (a b : Bool) (F : Result X → Bool) :
    mass blocks (fun d => docScale * flag (F (unsolicited a k u d))) ≤
    mass blocks (fun d => docScale * flag (F (unsolicited b k u d)) + docFee) := by
  have pt (d : Block) : flag (F (unsolicited a k u d)) ≤
      flag (F (unsolicited b k u d)) + flag (earlyHit k u d) := by
    unfold unsolicited
    cases earlyHit k u d
    · simp
    · have le (v : Bool) : flag v ≤ 1 := by cases v <;> decide
      exact Nat.le_trans (le _) (Nat.le_add_left _ _)
  have h := mass_mono blocks (fun d => Nat.mul_le_mul_left docScale (pt d))
  simp only [Nat.mul_add,mass_add,mass_const,mass_scale_left] at h ⊢
  apply Nat.le_trans h
  apply Nat.add_le_add_left
  rw [Nat.mul_comm blocks.length]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  exact fee _ _ _ _ _ (Nat.le_of_eq (blind_count k u))

/-- Either a single check before the offer, a normal offer, or no transfer.
The controller may also finish with a test of the application trace. -/
structure Choice (X : Type) where
  labels : Labels
  policy : Policy X
  early : Option Packet
  offer : Bool

inductive Mode (X : Type) where
  | stop
  | before (t : Packet)
  | normal (p : Policy X) (h : Digest)

def decideMode (choice : Choice X) (slots : List (Slot 16)) (pay : Pay 1024 16) :
    Mode X × List Bool :=
  match choice.early with
  | some u => (.before u, slots.map fun z => decide (z.id = 11))
  | none =>
    if choice.offer && ready 11 slots pay then
      let c := configure choice.labels choice.policy
      (.normal c.policy c.digest,takeMarks 11 slots pay)
    else (.stop,[])

def enact (mode : Mode X) (ref : Bool) (old : Bytes) (xs : List Block) : Result X :=
  match mode,xs with
  | .normal p h,[a,b,c,d] => send p h ref old a b c d
  | .before u,[d] => unsolicited ref old u d
  | _,_ => .inl false

def report (done : Bool) : Result X → Result X
  | .inl z => .inl (z || done)
  | .inr z => .inr z

theorem report_renew (done : Bool) (k : Full) (z : Result X) :
    report done (renew k z) = renew k (report done z) := by cases z <;> rfl

/-- A common comparison for any test at the end of the observed stream. -/
def Compare (a b : Bool) (F G : Result X → Nat) :=
  ∀ (mode : Mode X) (n : Nat),
    mass dataKeys (fun k => samples n (fun xs => F (enact mode a k xs))) ≤
    mass dataKeys (fun k => samples n (fun xs => G (enact mode b k xs)))

theorem compare_cases (a b : Bool) (F G : Result X → Nat)
    (stop : F (.inl false) ≤ G (.inl false))
    (one : ∀ k u, mass blocks (fun d => F (unsolicited a k u d)) ≤
      mass blocks (fun d => G (unsolicited b k u d)))
    (four : ∀ p h, mass dataKeys (fun k => allFour (fun i j l d => F (send p h a k i j l d))) ≤
      mass dataKeys (fun k => allFour (fun i j l d => G (send p h b k i j l d)))) :
    Compare a b F G := by
  intro mode n
  by_cases good : match mode with
    | .normal _ _ => n = 4
    | .before _ => n = 1
    | .stop => False
  · cases mode with
    | stop => contradiction
    | before u =>
      change n = 1 at good
      subst n
      exact mass_mono _ (fun k => one k u)
    | normal p h =>
      change n = 4 at good
      subst n
      exact four p h
  apply mass_mono; intro k
  apply samples_congr; intro xs len
  have e (side : Bool) : enact mode side k xs = .inl false := by
    unfold enact
    split
    · simp_all
    · simp_all
    · rfl
  rw [e,e]; exact stop

theorem cmp_close (a b : Bool) (F : Result X → Bool) :
    Compare a b (fun z => docScale * flag (F z)) (fun z => docScale * flag (F z) + docFee) :=
  compare_cases a b _ _ (Nat.le_add_right _ _) (fun k u => blind_bound k u a b F)
    (fun p h => send_close p h a b F)

theorem cmp_fresh (F : Result X → Nat) (mode : Mode X) (n : Nat) :
    mass dataKeys (fun k => samples n (fun xs => fullKeys.length * F (enact mode true k xs))) =
    mass dataKeys (fun k => samples n (fun xs =>
      mass fullKeys fun u => F (renew u (enact mode true k xs)))) := by
  let A := fun z => fullKeys.length * F z
  let B := fun z => mass fullKeys fun u => F (renew u z)
  have eq (b : Bool) : A (.inl b) = B (.inl b) := by simp only [A,B,renew,mass_const]
  have one (k : Bytes) (u : Packet) :
      mass blocks (fun d => A (unsolicited true k u d)) =
      mass blocks (fun d => B (unsolicited true k u d)) := by
    apply mass_congr; intro d
    exact eq _
  exact Nat.le_antisymm
    (compare_cases true true A B (Nat.le_of_eq (eq _)) (fun k u => (Nat.le_of_eq (one k u)))
      (fun p h => (Nat.le_of_eq (send_fresh p h F))) mode n)
    (compare_cases true true B A (Nat.le_of_eq (eq _).symm) (fun k u => (Nat.le_of_eq (one k u).symm))
      (fun p h => (Nat.le_of_eq (send_fresh p h F).symm)) mode n)

end Lifetime.Transition.Stream
end Retry.Renewal.Onward
