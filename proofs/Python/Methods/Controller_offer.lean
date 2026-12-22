import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- The dumped body of `Controller.offer` (without its decorator `_guard`) as Python runs it,
with its calls run as Python. It gives the encoded result of the translation's body
(`offerBody`) on worlds where the start counter of Alice's handle is within its cap (the condition under which `_authorize` agrees, which `_authorize`
keeps for the call of `offer_rotation` on that handle). The call
`self._a.offer_rotation(*_files(root, depth + 1, "alice"))` runs as Python: it passes the handle
of the new files as the store path and the placeholder `.obj .other` as the anchor path. -/
theorem Controller_offer_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_authorize : ∀ (v : Val) (r : Loose Request), EqOn (fun w => StartsWithinCap w.ctl.a w)
      (meth "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r))
    (hc_offerRotation : ∀ (x store : Ref),
      EqOn (fun w => RoleIs x .alice w → StartsWithinCap x w)
        (meth "Core.offerRotation" [enc x, enc store, .obj .other, .bool false])
        (enc <$> Core.offerRotation C x store)) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      (run meth gens ["self", "req"] (Controller_offerAst C) [self, enc req])
      (enc <$> offerBody C req) := by
  unfold offerBody
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,evalOr,lookupM,bindNames,Locals.set,
    Controller_offerAst]
  refine eqOn_bind_map (Q := fun w => StartsWithinCap w.ctl.a w) enc (hc_authorize self req)
    (okInto_of_eqOn enc (hc_authorize self req)
      (okInto_of_sigKeep (sigKeep_authorize req) bySig_starts_ctl)) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_ctl _ fun d => ?_
  refine eqOn_bind_map (Q := fun _ => True) enc (eqOn_weaken (fun w h _ => by
      obtain ⟨⟨h1,h2⟩,_⟩ := h
      rw [← h2]
      exact h1) (hc_offerRotation a ⟨.alice,d+1⟩)) (fun _ _ _ _ _ _ _ => trivial) fun r => ?_
  refine eqOn_of_eq ?_
  cases r with
  | none => simp
  | some x => by_cases h : x.state = .handedOut <;> simp [h]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
