import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_confirm_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (frame : Bytes)
    (hc_Endpoint_live : ∀ (x0 : Ref), meth "Endpoint.live" [enc x0] = enc <$> Endpoint.live x0)
    (hc_Endpoint_streamAnswer : ∀ (x0 : Ref) (x1 : Nat) (x2 : Bytes),
      meth "Endpoint.streamAnswer" [enc x0, enc x1, enc x2] = enc <$> Endpoint.streamAnswer x0 x1 x2)
    (hc_parseFrame : ∀ (x0 : Bytes) (x1 : Nat), meth "parseFrame" [enc x0, enc x1] = enc <$> parseFrame x0 x1)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self", "frame"] (Endpoint_confirmAst C) [enc self, enc frame] = enc <$> Endpoint.confirm self frame := by
  simp only [enc_ref,enc_bytes] at hc_Endpoint_live hc_Endpoint_streamAnswer hc_parseFrame
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Locals.set,Val.truthy,
    Endpoint_confirmAst,Endpoint.confirm,hc_Endpoint_live,hc_Endpoint_streamAnswer,hc_parseFrame,hg,step_map]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
