import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

set_option maxHeartbeats 4000000 in
theorem Endpoint_open_sem (C : Crypto) (meth : Methods) (gens : Gens) (path : Val) (anchor : Val) (self : Ref)
    (minimum : Nat)
    (hc_Endpoint_anchored : ∀ (x0 : Ref), meth "Endpoint.anchored" [enc x0] = enc <$> Endpoint.anchored x0)
    (hc_Endpoint_sweep : ∀ (x0 : Ref), meth "Endpoint.sweep" [enc x0] = enc <$> Endpoint.sweep x0)
    (hc_Endpoint_writeAnchor : ∀ (x0 : Ref),
      meth "Endpoint.writeAnchor" [enc x0] = enc <$> Endpoint.writeAnchor x0) :
    run meth gens ["self", "path", "anchor", "minimum"] (Endpoint_openAst C) [enc self, path, anchor, enc minimum] =
      enc <$> Endpoint.open self minimum := by
  simp only [enc_ref] at hc_Endpoint_anchored hc_Endpoint_sweep hc_Endpoint_writeAnchor
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,Locals.set,Val.truthy,
    Endpoint_openAst,Endpoint.open,hc_Endpoint_anchored,map_cleanup]
  apply bind_ext; intro _
  apply bind_ext; intro _
  refine congrArg (fun b => Host.cleanup b (closeHandle self)) ?_
  apply bind_ext; intro _
  rw [transaction_keep _ ["self"] _ _ (by
    intro o
    cases o with
    | next L g => cases g <;> simp [Out.keep,Locals.keep]
    | ret v => simp [Out.keep])]
  refine transaction_bind_congr _ _ _
    (fun (_ : Unit) => Out.next (fun x => if x = "self" then some (Val.obj (Obj.ref self)) else none) none)
    _ _ ?_ ?_
  · simp [Out.keep,Locals.keep,Locals.set]
    all_goals py_close
  · intro b
    simp [hc_Endpoint_writeAnchor,hc_Endpoint_sweep]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
