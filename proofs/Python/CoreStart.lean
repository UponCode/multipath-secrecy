import Python.Ast
import Python.Worlds
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

set_option maxHeartbeats 4000000 in
theorem Core_start_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref)
    (hc_Core_side : ∀ (x0 : Ref) (x1 : Role), meth "Core.side" [enc x0, enc x1] = enc <$> Core.side x0 x1)
    (hc_Endpoint_live : ∀ (x0 : Ref), meth "Endpoint.live" [enc x0] = enc <$> Endpoint.live x0)
    (hc_Core_status : ∀ (x0 : Ref), EqOn (fun w => RoleIs x0 .alice w ∧ StartsWithinCap x0 w)
      (meth "Core.status" [enc x0]) (enc <$> Core.status x0))
    (hc_Endpoint_nextParent : ∀ (x0 : Ref),
      meth "Endpoint.nextParent" [enc x0] = enc <$> Endpoint.nextParent x0)
    (hc_Endpoint_start : ∀ (x0 : Ref) (x1 : Nat),
      meth "Endpoint.start" [enc x0, enc x1] = enc <$> Endpoint.start C x0 x1) :
    EqOn (StartsWithinCap self) (run meth gens ["self"] (Core_startAst C) [enc self])
      (enc <$> Core.start C self) := by
  simp only [enc_ref] at hc_Core_side hc_Endpoint_live hc_Core_status hc_Endpoint_nextParent hc_Endpoint_start
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,
    Val.truthy,Core_startAst,Core.start,hc_Core_side,hc_Endpoint_live,hc_Endpoint_nextParent]
  refine eqOn_side self .alice ?_
  refine eqOn_bind_right (still_live self) fun _ => ?_
  refine eqOn_bind_right (still_attr _ _) fun _ => ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_bind_map (Q := fun _ => True) enc
    (eqOn_weaken (fun _ h => ⟨h.2,h.1⟩) (hc_Core_status self)) (fun _ _ _ _ _ _ _ => trivial)
    (fun b => eqOn_of_eq ?_)
  simp []
  all_goals py_close
  all_goals (rw [hc_Endpoint_start]; simp [need]; py_close)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
