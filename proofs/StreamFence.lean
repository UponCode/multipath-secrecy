import StreamBridge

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

/-- A receiver check presented with a complete set. The flag is what
verification would return if the high-water gate allowed this check. -/
inductive Event where
  | fence (id : Nat)
  | check (id : Nat) (valid : Bool)
  | reopen

structure Gate where
  floor : Nat
  left : Nat

def stepGate (g : Gate) : Event → Gate × Option Nat
  | .fence i => (⟨max g.floor i,g.left⟩,none)
  | .reopen => (g,none)
  | .check i ok =>
    if g.left = 0 then (g,none)
    else if g.floor < i ∧ ok then (⟨i,g.left-1⟩,some i)
    else (⟨g.floor,g.left-1⟩,none)

def traceGate (g : Gate) : List Event → Gate × List Nat
  | [] => (g,[])
  | e::es =>
    let h := stepGate g e
    let z := traceGate h.1 es
    (z.1,h.2.toList ++ z.2)

theorem step_floor (g : Gate) (e : Event) :
    g.floor ≤ (stepGate g e).1.floor ∧
    ∀ i ∈ (stepGate g e).2.toList, g.floor < i ∧ i ≤ (stepGate g e).1.floor := by
  cases e with
  | reopen => simp [stepGate]
  | fence i => simp [stepGate,Nat.le_max_left]
  | check i valid =>
    simp only [stepGate]
    split
    · simp
    · split
      next h => simp [h.1,Nat.le_of_lt h.1]
      next => simp

theorem trace_floor (g : Gate) (es : List Event) :
    (∀ i ∈ (traceGate g es).2, g.floor < i) ∧ (traceGate g es).2.Pairwise (· < ·) := by
  induction es generalizing g with
  | nil => simp [traceGate]
  | cons e es ih =>
    have h := step_floor g e
    have t := ih (stepGate g e).1
    simp only [traceGate,List.mem_append,List.pairwise_append]
    constructor
    · intro i mem
      cases mem with
      | inl u => exact (h.2 _ u).1
      | inr u => exact Nat.lt_of_le_of_lt h.1 (t.1 _ u)
    refine ⟨?_,t.2,?_⟩
    · cases (stepGate g e).2 <;> simp
    · intro i hi j hj
      exact Nat.lt_of_le_of_lt (h.2 _ hi).2 (t.1 _ hj)

/-- The exclusion survives arbitrary later traffic and faithful reopens. -/
theorem permanent (g : Gate) (id : Nat) (es : List Event) :
    id ∉ (traceGate g (.fence id :: es)).2 := by
  intro mem
  have h := (trace_floor ⟨max g.floor id,g.left⟩ es).1 id mem
  exact Nat.not_lt_of_ge (Nat.le_max_right _ _) h

theorem stale_check (g : Gate) (id : Nat) (ok : Bool) (late : id ≤ g.floor)
    (budget : 0 < g.left) :
    stepGate g (.check id ok) = (⟨g.floor,g.left-1⟩,none) := by
  simp [stepGate,Nat.ne_of_gt budget,Nat.not_lt_of_ge late]

/-- Only correctly addressed, canonical-length candidates enter this list.
A byte mismatch consumes a comparison, including after reopening the store. -/
def testReceipts (z : Receipt) : Nat → List Receipt → Bool
  | 0,_ => false
  | _+1,[] => false
  | n+1,t::ts => if toBytes 64 t = toBytes 64 z then true else testReceipts z n ts

theorem receipt_cap (z : Receipt) (n : Nat) (ts : List Receipt) :
    testReceipts z n ts = true ↔ z ∈ ts.take n := by
  induction n generalizing ts with
  | zero => simp [testReceipts]
  | succ n ih =>
    cases ts with
    | nil => simp [testReceipts]
    | cons x xs => by_cases e : x = z <;> simp [testReceipts,receipt_equal,e,ih,Ne.symm]

theorem bounded_ballot (ts : List Receipt) :
    mass (words 512) (fun z => flag (testReceipts z 8 ts)) ≤ 8 := by
  have e (z : Receipt) : testReceipts z 8 ts = decide (z ∈ ts.take 8) := by
    rw [Bool.eq_iff_iff,receipt_cap,decide_eq_true_eq]
  simp only [e]
  exact Nat.le_trans (listed _) (by rw [List.length_take]; exact Nat.min_le_left _ _)

/-- A whole payload is divided into consecutive 32-byte application keys. -/
def pieces : Nat → Bytes → List Bytes
  | 0,_ => []
  | n+1,bs => bs.take 32 :: pieces n (bs.drop 32)

theorem exact_cut (bs : Bytes) (n : Nat) (sz : bs.length = 32*n) :
    (pieces n bs).length = n ∧ (pieces n bs).flatten = bs ∧
    ∀ x ∈ pieces n bs, x.length = 32 := by
  induction n generalizing bs with
  | zero => simp [pieces,List.eq_nil_of_length_eq_zero sz]
  | succ n ih =>
    obtain ⟨len,eq,allKeys⟩ := ih (bs.drop 32) (by rw [List.length_drop]; omega)
    simp only [pieces,List.length_cons,len,List.flatten_cons,eq,List.take_append_drop,
      List.mem_cons,true_and]
    intro x hx
    rcases hx with h|h
    · rw [h,List.length_take]; omega
    · exact allKeys _ h

end Lifetime.Transition.Stream
end Retry.Renewal.Onward
