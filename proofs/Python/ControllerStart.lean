import Python.Ast
import Python.Kept
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

theorem guard_map {α β : Type} (req : Loose Request) (f : α → β) (X : M α) :
    f <$> Controller.guard req X = Controller.guard req (f <$> X) := by
  unfold Controller.guard
  simp

/-- The decorator `_guard` is a frozen leaf: its meaning is `Controller.guard` of the decorated
body, so agreement of bodies carries over. -/
theorem eqOn_guard {α : Type} {P : World → Prop} (req : Loose Request) {X₁ X₂ : M α}
    (h : EqOn P X₁ X₂) : EqOn P (Controller.guard req X₁) (Controller.guard req X₂) := by
  unfold Controller.guard
  exact eqOn_bind_left _ h

/-- `Controller.start` as Python runs it: the frozen decorator `_guard` around the body of the
method, whose calls run as Python. -/
theorem Controller_start_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_authorize : ∀ (v : Val) (r : Loose Request), EqOn (fun w => StartsWithinCap w.ctl.a w)
      (meth "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r))
    (hc_start : ∀ x, EqOn (StartsWithinCap x) (meth "Core.start" [enc x]) (enc <$> Core.start C x)) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      (Controller.guard req (run meth gens ["self","req"] (Controller_startAst C) [self, enc req]))
      (enc <$> Controller.start C req) := by
  simp only [enc_ref] at hc_start
  unfold Controller.start
  rw [guard_map]
  refine eqOn_guard req ?_
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Controller_startAst]
  refine eqOn_bind_map (Q := fun w => StartsWithinCap w.ctl.a w) enc (hc_authorize self req)
    (okInto_of_eqOn enc (hc_authorize self req) (okInto_of_sigKeep (sigKeep_authorize req) bySig_starts_ctl))
    fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_weaken (fun w h => ?_) (hc_start a)
  obtain ⟨hs,ha⟩ := h
  rw [ha] at hs
  exact hs

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
