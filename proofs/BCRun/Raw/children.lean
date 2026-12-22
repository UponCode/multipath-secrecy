import BCRun.Lib3

set_option autoImplicit false

/-! `oem_pilot.children`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def children_sc : Scope := ⟨[n!"name"], [], [], children_around.imports⟩

/-- `children(name)` for a nonnegative integer: the same pair of numbers, and an exception for the
same numbers. It changes nothing. -/
theorem raw_children (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (name : Nat) :
    Ends q s.txns (Host.children name) w (supply s.env)
      (fun x v s' w' => (v = .tup [nat (2 * name), nat (2 * name + 1)] ∧ x = (2 * name, 2 * name + 1) ∧
        8 ≤ name ∧ name < 2147483648) ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 1) .children none y [nat name] [] s) := by
  refine of_tree children_same C d .children none rfl y _ _ s children_sc
    [n!"name"] false 0 rfl rfl rfl rfl rfl rfl ?_
  ev [children_src, Src.eval, children_body, h]
  simp only [Host.children, tr]
  splits
  all_goals first
    | exact .raises h hq (isExc _ _) .raise ⟨rfl, rfl⟩
    | exact .returns h hq (.pure _) ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end BCRun
