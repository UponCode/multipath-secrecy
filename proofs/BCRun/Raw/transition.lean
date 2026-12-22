import BCRun.CoreObj

set_option autoImplicit false

/-! `Core._transition`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def transition_sc : Scope := ⟨[n!"self", n!"ep"], [], [], Core_transition_around.imports⟩

/-- `self._transition()`: is this no terminal session? -/
theorem raw_transition (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (_f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) :
    Ends q s.txns (Host.Core.transition r) w (supply s.env)
      (fun x v s' w' => (v = boolV x ∧ x = decide ((w.handle r).depth + 1 < (w.handle r).sessionCap)) ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 1) .Core_transition none y [.obj (.ref c)] [] s) := by
  refine of_tree Core_transition_same C d .Core_transition none rfl y _ _ s transition_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have eo := e.obj
  have ec := e.conn
  have oc := o.cell
  ev [Core_transition_src, Src.eval, Core_transition_body, h, eo, ec, oc]
  simp only [Host.Core.transition, tr]
  returns (.pure _), ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end BCRun
