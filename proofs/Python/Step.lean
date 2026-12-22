import Python.Ast
import Python.Keep
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_step_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (act : M Out) (hc_Endpoint_anchored : ∀ (x0 : Ref), meth "Endpoint.anchored" [enc x0] = enc <$> Endpoint.anchored x0) (hc_Endpoint_writeAnchor : ∀ (x0 : Ref), meth "Endpoint.writeAnchor" [enc x0] = enc <$> Endpoint.writeAnchor x0) :
    genRun meth gens ["self"] (Endpoint_stepAst C) [enc self] act = Endpoint.step self act := by
  try simp only [enc_ref] at hc_Endpoint_anchored
  try simp only [enc_ref] at hc_Endpoint_writeAnchor
  simp [genRun,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Endpoint_stepAst,Endpoint.step,hc_Endpoint_anchored]
  rw [transaction_keep _ ["changed","self"] _ _ (by
    intro o
    cases o with
    | next L g => cases g <;> simp [Out.keep,Locals.keep]
    | ret v => simp [Out.keep])]
  refine transaction_bind_congr _ _ _
    (fun q => Out.next (fun x => if x = "changed" then some (Val.bool q.1) else
      if x = "self" then some (Val.obj (Obj.ref self)) else none) (some q.2)) _ _ ?_ ?_
  · simp [Out.keep,Locals.keep,Locals.set]
  · intro b; simp [hc_Endpoint_writeAnchor]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
