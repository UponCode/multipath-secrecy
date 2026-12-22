import BCRun.Lib3

set_option autoImplicit false

/-! `oem_pilot.wire_id`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def wireId_sc : Scope := ⟨[n!"name"], [], [], wireId_around.imports⟩

/-- `wire_id(name)` for a nonnegative integer: the same four bytes, and an exception for the same
numbers. It changes nothing. -/
theorem raw_wireId (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (name : Nat) :
    Ends q s.txns (Host.wireId name) w (supply s.env)
      (fun x v s' w' => v = bytesV x ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 1) .wireId none y [nat name] [] s) := by
  refine of_tree wireId_same C d .wireId none rfl y _ _ s wireId_sc
    [n!"name"] false 0 rfl rfl rfl rfl rfl rfl ?_
  ev [wireId_src, Src.eval, wireId_body, h]
  simp only [Host.wireId, tr]
  splits
  all_goals first
    | exact .raises h hq (isExc _ _) .raise ⟨rfl, rfl⟩
    | exact .returns h hq (.pure _) ⟨rfl, rfl, rfl⟩
    | contradiction

end BCRun
