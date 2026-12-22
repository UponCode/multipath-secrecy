import Python.Methods.CoreLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Core_prepareRotation_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (hc_Core_rotationAllowed : ∀ (x0 : Ref), meth "Core.rotationAllowed" [enc x0] = enc <$> Core.rotationAllowed x0) (hc_Core_stream : ∀ (x0 : Ref) (x1 : Role), meth "Core.stream" [enc x0, enc x1] = enc <$> Core.stream x0 x1) (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self"] (Core_prepareRotationAst C) [enc self] = enc <$> Core.prepareRotation self := by
  simp only [enc_ref] at hc_Core_rotationAllowed hc_Core_stream
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Core_prepareRotationAst,Core.prepareRotation,hc_Core_rotationAllowed,hc_Core_stream,hg]
  all_goals py_close
  all_goals (refine step_value_B _ _ _ _ ?_; simp)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
