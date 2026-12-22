import BCRun.StatusUse

set_option autoImplicit false

/-! The dictionaries that `hand_over`, `take_over` and `open_with_receipt` return. Only the entries that the controller
reads are described: `state` and `document`. -/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Word Answer Ref)

/-- The state that `open_with_receipt` reports. It has another text than `status()` for a store that waits. -/
def receiptWordV : Word → V
  | .waitingReceipt => strV n!"waiting_for_receipt"
  | x => wordV x

/-- `v` is a new dictionary with the entry `state`. -/
def Reports (s s' : St) (state : V) (v : V) (more : List (V × V) → Prop) : Prop :=
  ∃ i kvs, v = .obj (.ref i) ∧ s'.cell i = some (.dict kvs) ∧ s.next ≤ i ∧ i < s'.next ∧
    dictFind (strV n!"state") kvs = some (some state) ∧ more kvs

/-- `v` is the answer `x`. A refused ticket has no document. -/
def AnswerV (s s' : St) (x : Answer) (v : V) : Prop :=
  Reports s s' (wordV x.state) v fun kvs => x.state = .refused ∨ dictFind (strV n!"document") kvs = some (some (bytesV x.document))
def OptAnswerV (s s' : St) : Option Answer → V → Prop
  | none, v => v = noneV
  | some x, v => AnswerV s s' x v

theorem Reports.of {s0 s s' : St} {state v : V} {m : List (V × V) → Prop} (h : Reports s s' state v m) (l : s0.next ≤ s.next) :
    Reports s0 s' state v m := by
  obtain ⟨i, kvs, h1, h2, h3, h4⟩ := h
  exact ⟨i, kvs, h1, h2, Nat.le_trans l h3, h4⟩
theorem OptAnswerV.of {s0 s s' : St} {x : Option Answer} {v : V} (h : OptAnswerV s s' x v) (l : s0.next ≤ s.next) :
    OptAnswerV s0 s' x v := by
  cases x
  · exact h
  · exact Reports.of h l

/-- The two places that `_files(root, epoch, side)` gives. -/
def storeV (p : Ref) : V := .obj (.path (.store p false))
def anchorV (p : Ref) : V := .obj (.path (.anchor p false))
end BCRun
