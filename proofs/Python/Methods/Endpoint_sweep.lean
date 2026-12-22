import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_sweep_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self"] (Endpoint_sweepAst C) [enc self] = enc <$> Endpoint.sweep self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Locals.set,Val.truthy,
    Endpoint_sweepAst,Endpoint.sweep,hg]
  refine step_bind_congr _ _ _ (fun (q : Unit ⊕ (Option Ref × Bool)) => match q with
    | .inl v => Out.ret (enc v)
    | .inr (row, c) => Out.next (Locals.set (Locals.set (fun x => if x = "self" then
        some (Val.obj (Obj.ref self)) else none) "row" (enc row)) "committed" (Val.bool c)) none) _ _ ?_ ?_
  · simp
  · intro b
    rcases b with v | ⟨row, c⟩
    · simp
    · cases row <;> cases c <;> simp [Locals.set,hg,step_map,cmpSem,eqSem]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
