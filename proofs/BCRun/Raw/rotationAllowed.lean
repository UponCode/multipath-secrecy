import BCRun.CoreObj
import BCRun.Raw.transition

set_option autoImplicit false

/-! `Core._rotation_allowed`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def rotationAllowed_sc : Scope := ⟨[n!"self"], [], [], Core_rotationAllowed_around.imports⟩

/-- `self._rotation_allowed()`. -/
theorem raw_rotationAllowed (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) :
    Ends q s.txns (Host.Core.rotationAllowed r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 2) .Core_rotationAllowed none y [.obj (.ref c)] [] s) := by
  refine of_tree Core_rotationAllowed_same C (d + 1) .Core_rotationAllowed none rfl y _ _ s rotationAllowed_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have eo := e.obj
  have ec := e.conn
  have oc := o.cell
  ev [Core_rotationAllowed_src, Src.eval, Core_rotationAllowed_body, h, eo, ec, oc]
  simp only [Host.Core.rotationAllowed, tr]
  callee raw_transition q C d _ s w r a n c h hq f e o
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx⟩, hs, hw⟩
  same hs hw
  subst v
  splits
  · raises .raise, ⟨rfl, rfl⟩
  · returns (.pure _), ⟨rfl, rfl, rfl⟩

end BCRun
