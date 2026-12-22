import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

set_option maxHeartbeats 4000000 in
/-- `_local_batch` as Python runs it, given that `_released` and `_take_chunk(name,
purpose="local")` are the translation's. -/
theorem localBatch_sem (C : Crypto) (meth : Methods) (gens : Gens) (ep : Ref) (names : List Nat)
    (hc_takeChunk : ∀ (x : Ref) (k : Nat),
      meth "Endpoint.takeChunk" [enc x, enc k, .str "local"] = enc <$> Endpoint.takeChunk x k .local)
    (hc_Endpoint_released : ∀ (x0 : Ref) (x1 : Nat),
      meth "Endpoint.released" [enc x0, enc x1] = enc <$> Endpoint.released x0 x1) :
    run meth gens ["ep", "names"] (localBatchAst C) [enc ep, enc names] = enc <$> localBatch ep names := by
  simp only [enc_ref] at hc_Endpoint_released hc_takeChunk
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,
    localBatchAst,localBatch]
  refine loop_each meth gens bad ["name"] _ _
    (fun (keys : List Bytes) (loc : Locals) => loc "ep" = some (.obj (.ref ep)) ∧
      loc "names" = some (enc names) ∧ loc "keys" = some (enc keys)) ?_ names [] _ _ _ ?_ ?_
  · intro s loc a k k' h hk
    obtain ⟨h1,h2,h3⟩ := h
    simp [bindNames,exec,execOne,evalE,evalL,evalOr,evalCmp,lookupM,Locals.set,Val.truthy,h1,h3,hc_takeChunk]
    all_goals py_close
    all_goals first | (exfalso; omega) | (apply hk; simp [Locals.set,h1,h2])
  · intro s loc h
    obtain ⟨h1,h2,h3⟩ := h
    simp [h1,h2,h3,hc_Endpoint_released]
  · simp [Locals.set]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
