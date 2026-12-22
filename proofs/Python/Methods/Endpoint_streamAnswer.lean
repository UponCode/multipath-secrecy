import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

set_option maxHeartbeats 4000000 in
theorem Endpoint_streamAnswer_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (name : Nat) (echo : Bytes)
    (hc_Endpoint_grant : ∀ (x0 : Ref) (x1 : Nat) (x2 : Material),
      meth "Endpoint.grant" [enc x0, enc x1, enc x2] = enc <$> Endpoint.grant x0 x1 x2) :
    run meth gens ["self", "name", "echo"] (Endpoint_streamAnswerAst C) [enc self, enc name, enc echo] =
      enc <$> Endpoint.streamAnswer self name echo := by
  simp only [enc_ref] at hc_Endpoint_grant
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalCmp,lookupM,bindNames,Locals.set,
    Val.truthy,Endpoint_streamAnswerAst,Endpoint.streamAnswer,answer_rule]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
