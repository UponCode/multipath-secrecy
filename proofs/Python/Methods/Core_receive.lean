import Python.Methods.CoreLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `receive(routes)`. The dump calls `core.RoundFrames(b"", routes)` by name; its
specification `hc_RoundFrames` is the representation that `Endpoint.receive_round` uses: a
`RoundFrames` with the empty header is the list of its route frames. -/
theorem Core_receive_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (routes : Loose (List (Loose Bytes))) (hc_Core_active : ∀ (x0 : Ref), meth "Core.active" [enc x0] = enc <$> Core.active x0) (hc_Core_side : ∀ (x0 : Ref) (x1 : Role), meth "Core.side" [enc x0, enc x1] = enc <$> Core.side x0 x1) (hc_RoundFrames : ∀ (x : List Bytes), meth "core.RoundFrames" [.bytes [], enc x] = pure (enc x)) (hc_Endpoint_receiveRound : ∀ (x1 : Ref) (x2 : List Bytes), meth "Endpoint.receiveRound" [enc x1, enc x2] = enc <$> Endpoint.receiveRound C x1 x2) :
    run meth gens ["self", "routes"] (Core_receiveAst C) [enc self, enc routes] = enc <$> Core.receive C self routes := by
  simp only [enc_ref] at hc_Core_active hc_Core_side
  simp only [enc_ref,enc_list] at hc_RoundFrames hc_Endpoint_receiveRound
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,Core_receiveAst,Core.receive,hc_Core_active,hc_Core_side,hc_RoundFrames,hc_Endpoint_receiveRound]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
