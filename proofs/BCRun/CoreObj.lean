import BCRun.Lib3b

set_option autoImplicit false

/-! The object of a `Core`. The translation has one handle for a `Core` and its endpoint; Python has two objects. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Role)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The attributes of a `Core`: `__init__` sets one. -/
def coreFields (a : Adr) : List (Name × V) := [(n!"_ep", .obj (.ref a.obj))]

/-- The cell `c` is the `Core` over the endpoint object at `a`. -/
structure Co (s : St) (c : Nat) (a : Adr) : Prop where
  cell : s.cell c = some (.inst .Core (coreFields a))
  lt : c < s.next
  own : c ∉ a.own

theorem Co.grow {s s' : St} {c : Nat} {a : Adr} (h : Co s c a) (g : Grow a.own s s') : Co s' c a :=
  ⟨(g.cells c h.lt h.own).trans h.cell, Nat.lt_of_lt_of_le h.lt g.next, h.own⟩

/-- No method of its endpoint changes a `Core`. -/
theorem Co.post {s s' : St} {w w' : World} {c n : Nat} {a : Adr} {r : Ref} (h : Co s c a)
    (p : Post r a n s w s' w') : Co s' c a := h.grow p.grow

@[bc] theorem eqTop_role (s : St) (a b : Role) : eqTop s (roleV a) (roleV b) = some (decide (a = b)) := by
  cases a <;> cases b <;> simp only [roleV, strV, eqTop, eqV_lit, constEq] <;> rfl

/-- If a statement has left the store as it was, it has written what was there. -/
theorem changed_field {β : Type} (g : Host.Store → β) {w : World} {r : Ref} {x z : Host.Store}
    (k : (putStore w (.store r) x).store r = some z) : g x = g z := by
  rw [store_putStore] at k; cases k; rfl

theorem fence_max (a b : Nat) : Host.rule Dispatch.fenceDecisionTree a b 0 0 0 = max a b := Dispatch.fence_max a b
@[bc] theorem fenceFloor_nat (a b : Nat) : intV (fenceFloor (a : Int) (b : Int)) = .lit (.int (max a b)) := by
  unfold fenceFloor
  by_cases h : a < b
  · rw [ite_eq_left (by omega), show max a b = b by omega]; rfl
  · rw [ite_eq_right (by omega), show max a b = a by omega]; rfl

end BCRun
