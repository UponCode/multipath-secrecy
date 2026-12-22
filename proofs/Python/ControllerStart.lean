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

/-- The body of `Controller.start` inside its decorator, as the translation writes it inside
`Controller.guard` (`start_guard` checks it against `HostSource.lean`). -/
def startBody (C : Crypto) (req : Loose Request) : M (List Bytes) := do
  let _ ← Controller.authorize req
  let t2 ← self? Control.a
  Core.start C t2

theorem start_guard (C : Crypto) (req : Loose Request) :
    Controller.start C req = Controller.guard req (startBody C req) := rfl

variable [Stop] in
/-- The dumped body of `Controller.start` (without its decorator) as Python runs it, with its
calls run as Python, gives the encoded result of the translation's body `startBody` on worlds
where the start counter of the controller's first handle is within its cap. -/
theorem Controller_start_body (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_authorize : ∀ (v : Val) (r : Loose Request), EqOn (fun w => StartsWithinCap w.ctl.a w)
      (meth "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r))
    (hc_start : ∀ x, EqOn (StartsWithinCap x) (meth "Core.start" [enc x]) (enc <$> Core.start C x)) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      (run meth gens ["self","req"] (Controller_startAst C) [self, enc req])
      (enc <$> startBody C req) := by
  simp only [enc_ref] at hc_start
  unfold startBody
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Controller_startAst]
  refine eqOn_bind_map (Q := fun w => StartsWithinCap w.ctl.a w) enc (hc_authorize self req)
    (okInto_of_eqOn enc (hc_authorize self req) (okInto_of_sigKeep (sigKeep_authorize req) bySig_starts_ctl))
    fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_weaken (fun w h => ?_) (hc_start a)
  obtain ⟨hs,ha⟩ := h
  rw [ha] at hs
  exact hs

variable [Stop] in
/-- `Controller.start` as `startProg` runs it: the decorator `_guard` as the frozen leaf
`Controller.guard` around the dumped body, whose calls run as Python. (`Python.Program` runs the
decorator as Python: `Python.Guard`.) -/
theorem Controller_start_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_authorize : ∀ (v : Val) (r : Loose Request), EqOn (fun w => StartsWithinCap w.ctl.a w)
      (meth "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r))
    (hc_start : ∀ x, EqOn (StartsWithinCap x) (meth "Core.start" [enc x]) (enc <$> Core.start C x)) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      (Controller.guard req (run meth gens ["self","req"] (Controller_startAst C) [self, enc req]))
      (enc <$> Controller.start C req) := by
  rw [start_guard,guard_map]
  exact eqOn_guard req (Controller_start_body C meth gens self req hc_authorize hc_start)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
