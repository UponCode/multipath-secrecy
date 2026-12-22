import Python.Ast
import Python.Keep
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_start_sem (C : Crypto) (meth : Methods) (gens : Gens) (random_bytes : Val) (self : Ref) (name : Nat) (hc_Endpoint_live : ∀ (x0 : Ref), meth "Endpoint.live" [enc x0] = enc <$> Endpoint.live x0) (hc_Endpoint_spendStart : ∀ (x0 : Ref), meth "Endpoint.spendStart" [enc x0] = enc <$> Endpoint.spendStart x0) (hc_Endpoint_takeMask : ∀ (x0 : Ref) (x1 : Nat), meth "Endpoint.takeMask" [enc x0, enc x1] = enc <$> Endpoint.takeMask x0 x1) (hc_children : ∀ (x0 : Nat), meth "children" [enc x0] = enc <$> children x0) (hc_fromRaw : ∀ (x0 : Bytes) (x1 : Nat) (x2 : Nat), meth "fromRaw" [enc x0, enc x1, enc x2] = enc <$> fromRaw x0 x1 x2) (hc_wireId : ∀ (x0 : Nat), meth "wireId" [enc x0] = enc <$> wireId x0) (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self", "name", "random_bytes"] (Endpoint_startAst C) [enc self, enc name, random_bytes] = enc <$> Endpoint.start C self name := by
  try simp only [enc_ref] at hc_Endpoint_live
  try simp only [enc_ref] at hc_Endpoint_spendStart
  try simp only [enc_ref] at hc_Endpoint_takeMask
  try simp only [enc_ref,enc_bytes,enc_unit,enc_bool] at hc_children
  try simp only [enc_bytes] at hc_fromRaw
  try simp only [enc_ref,enc_bytes,enc_unit,enc_bool] at hc_wireId
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalCmp,lookupM,bindNames,Locals.set,loop,Val.truthy,each,Endpoint_startAst,Endpoint.start,hc_Endpoint_live,hc_Endpoint_spendStart,hc_Endpoint_takeMask,hc_children,hc_fromRaw,hc_wireId,hg]
  all_goals py_close
  all_goals (
    rw [step_keep _ ["frames","material","name","self"] _ _ (by
      intro o
      cases o with
      | next L g => cases g <;> simp [Out.keep,Locals.keep]
      | ret v => simp [Out.keep])]
    refine step_bind_congr _ _ _
      (fun q => match q with
        | .inl v => Out.ret (enc v)
        | .inr (fr,mat) => Out.next (fun x => if x = "frames" then some (enc fr) else
            if x = "material" then some (enc mat) else if x = "name" then some (enc name) else
            if x = "self" then some (enc self) else none) none) _ _ ?_ ?_
    · simp [Out.keep,Locals.keep,Locals.set]
      all_goals py_close
    · intro b
      cases b <;> simp)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
