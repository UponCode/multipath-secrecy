import Python.Methods.CoreLemmas
import Python.StatusAny
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- The callee `take_over(ticket, store, anchor)` gets four values; the translation
`Endpoint.takeOver C ep ticket store` has no anchor. Its specification is stated for the given
`anchor`. The test `self.status()["state"] not in ("frozen", "closed")` runs `status()` as Python
and reads its component `state` (`StatusAt`), from every world. -/
theorem Core_takeRotation_sem (C : Crypto) (meth : Methods) (gens : Gens) (anchor : Val) (self : Ref) (ticket : Bytes) (store : Ref) (hc_Core_rotationAllowed : ∀ (x0 : Ref), meth "Core.rotationAllowed" [enc x0] = enc <$> Core.rotationAllowed x0) (hc_Core_side : ∀ (x0 : Ref) (x1 : Role), meth "Core.side" [enc x0, enc x1] = enc <$> Core.side x0 x1) (hc_status : StatusAt meth) (hc_Endpoint_takeOver : ∀ (x1 : Ref) (x2 : Bytes) (x3 : Ref), meth "Endpoint.takeOver" [enc x1, enc x2, enc x3, anchor] = enc <$> Endpoint.takeOver C x1 x2 x3) :
    run meth gens ["self", "ticket", "store", "anchor"] (Core_takeRotationAst C) [enc self, enc ticket, enc store, anchor] = enc <$> Core.takeRotation C self ticket store := by
  simp only [enc_ref,enc_bytes] at hc_Core_rotationAllowed hc_Core_side hc_Endpoint_takeOver
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,Val.truthy,Core_takeRotationAst,Core.takeRotation,hc_Core_rotationAllowed,hc_Core_side,statusAt_state_bind hc_status,hc_Endpoint_takeOver]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
