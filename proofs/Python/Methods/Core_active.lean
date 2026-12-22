import Python.StatusKey
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Core._active` as Python runs it equals the translation, from every environment and world.
Python calls `status()` only after it has read the role Bob, so only the specification of
`status()` on a handle of Bob is used. -/
theorem Core_active_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref)
    (hc_status_b : ∀ x, EqOn (RoleIs x .bob) (meth "Core.status" [enc x]) (encBob <$> Core.status x)) :
    run meth gens ["self"] (Core_activeAst C) [enc self] = enc <$> Core.active self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalCmp,lookupM,Val.truthy,Core_activeAst,Core.active]
  apply M.ext; intro e w
  rw [attr_role_run,attr_role_run]
  rcases hr : (w.handle self).role with _ | _
  · rfl
  · exact eqOn_status_key_bob (P := RoleIs self .bob) hc_status_b self "state" _
      statusKey_bob_state (fun _ h => h) (fun s => by by_cases h : s.state = .open <;> simp [h])
      e w hr

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
