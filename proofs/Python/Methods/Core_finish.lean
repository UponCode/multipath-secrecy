import Python.Methods.CoreLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Core_finish_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (ack : Loose Bytes) (hc_Core_side : ∀ (x0 : Ref) (x1 : Role), meth "Core.side" [enc x0, enc x1] = enc <$> Core.side x0 x1) (hc_Endpoint_confirm : ∀ (x0 : Ref) (x1 : Bytes), meth "Endpoint.confirm" [enc x0, enc x1] = enc <$> Endpoint.confirm x0 x1) :
    run meth gens ["self", "ack"] (Core_finishAst C) [enc self, enc ack] = enc <$> Core.finish self ack := by
  simp only [enc_ref,enc_bytes] at hc_Core_side hc_Endpoint_confirm
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,Core_finishAst,Core.finish,hc_Core_side,hc_Endpoint_confirm]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
