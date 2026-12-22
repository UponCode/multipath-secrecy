import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

set_option maxHeartbeats 4000000 in
theorem Endpoint_receiveRound_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (frames : List Bytes)
    (hc_Endpoint_live : ∀ (x0 : Ref), meth "Endpoint.live" [enc x0] = enc <$> Endpoint.live x0)
    (hc_Endpoint_streamReceive : ∀ (x1 : Ref) (x2 : Nat) (x3 : List (Nat × Bytes)) (x4 : Bytes),
      meth "Endpoint.streamReceive" [enc x1, enc x2, enc x3, enc x4] = enc <$> Endpoint.streamReceive C x1 x2 x3 x4)
    (hc_children : ∀ (x0 : Nat), meth "children" [enc x0] = enc <$> children x0)
    (hc_parseFrame : ∀ (x0 : Bytes) (x1 : Nat), meth "parseFrame" [enc x0, enc x1] = enc <$> parseFrame x0 x1)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self", "frames"] (Endpoint_receiveRoundAst C) [enc self, enc frames] =
      enc <$> Endpoint.receiveRound C self frames := by
  have hsr : ∀ (x1 : Ref) (x2 a1 a2 : Nat) (b1 b2 x4 : Bytes),
      meth "Endpoint.streamReceive" [.obj (.ref x1), enc x2, .list [.tuple [enc a1, .bytes b1],
        .tuple [enc a2, .bytes b2]], .bytes x4] =
      enc <$> Endpoint.streamReceive C x1 x2 [(a1,b1),(a2,b2)] x4 :=
    fun x1 x2 a1 a2 b1 b2 x4 => hc_Endpoint_streamReceive x1 x2 [(a1,b1),(a2,b2)] x4
  simp only [enc_ref,enc_bytes] at hc_Endpoint_live hc_children hc_parseFrame
  rcases frames with _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, rest⟩⟩⟩
  all_goals simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Locals.set,loop,
    Val.truthy,Endpoint_receiveRoundAst,Endpoint.receiveRound,hc_Endpoint_live,hsr,hc_children,
    hc_parseFrame,hg,mapEach,each]
  all_goals py_close
  all_goals (apply step_value_map; simp)


end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
