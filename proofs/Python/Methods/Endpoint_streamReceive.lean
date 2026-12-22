import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_streamReceive_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (name : Nat) (routes : List (Nat × Bytes)) (claimed_tag : Bytes) (hc_Endpoint_grant : ∀ (x0 : Ref) (x1 : Nat) (x2 : Material), meth "Endpoint.grant" [enc x0, enc x1, enc x2] = enc <$> Endpoint.grant x0 x1 x2) (hc_Endpoint_takeMask : ∀ (x0 : Ref) (x1 : Nat), meth "Endpoint.takeMask" [enc x0, enc x1] = enc <$> Endpoint.takeMask x0 x1) (hc_fromRaw : ∀ (x0 : Bytes) (x1 : Nat) (x2 : Nat), meth "fromRaw" [enc x0, enc x1, enc x2] = enc <$> fromRaw x0 x1 x2)
    (hc_wireId : ∀ (x0 : Nat), meth "wireId" [enc x0] = enc <$> wireId x0) :
    run meth gens ["self", "name", "routes", "claimed_tag"] (Endpoint_streamReceiveAst C) [enc self, enc name, enc routes, enc claimed_tag] = enc <$> Endpoint.streamReceive C self name routes claimed_tag := by
  try simp only [enc_ref] at hc_Endpoint_grant
  try simp only [enc_ref] at hc_Endpoint_takeMask
  try simp only [enc_bytes] at hc_fromRaw
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Endpoint_streamReceiveAst,Endpoint.streamReceive,hc_Endpoint_grant,hc_Endpoint_takeMask,hc_fromRaw,
    hc_wireId,binSem]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
