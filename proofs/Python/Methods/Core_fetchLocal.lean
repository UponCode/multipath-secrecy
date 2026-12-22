import Python.Methods.CoreLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Core_fetchLocal_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (request : Batch) (hc_Core_active : ∀ (x0 : Ref), meth "Core.active" [enc x0] = enc <$> Core.active x0) (hc_Core_stream : ∀ (x0 : Ref) (x1 : Role), meth "Core.stream" [enc x0, enc x1] = enc <$> Core.stream x0 x1) (hc_localBatch : ∀ (x0 : Ref) (x1 : List Nat), meth "localBatch" [enc x0, enc x1] = enc <$> localBatch x0 x1) (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self", "request"] (Core_fetchLocalAst C) [enc self, enc request] = enc <$> Core.fetchLocal self request := by
  simp only [enc_ref] at hc_Core_active hc_Core_stream
  simp only [enc_ref,enc_list] at hc_localBatch
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalOr,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Core_fetchLocalAst,Core.fetchLocal,hc_Core_active,hc_Core_stream,hc_localBatch,hg]
  all_goals py_close
  all_goals (refine step_value_B _ _ _ _ ?_; simp)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
