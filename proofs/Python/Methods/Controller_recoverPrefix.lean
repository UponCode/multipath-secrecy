import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- The dumped body of `Controller.recover_prefix` (without its decorator `_guard`) as Python
runs it, with its calls run as Python. It gives the encoded result of the translation's body
(`recoverPrefixBody`) on worlds where the start counter of Alice's handle is within its cap (the
condition under which `_authorize` agrees). The two
`with ep._step():` blocks are `Endpoint.step`; a `return` inside the first block is the
translation's `Sum.inl`. -/
theorem Controller_recoverPrefix_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_authorize : ∀ (v : Val) (r : Loose Request), EqOn (fun w => StartsWithinCap w.ctl.a w)
      (meth "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r))
    (hc_status : StatusSpec meth)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      (run meth gens ["self", "req"] (Controller_recoverPrefixAst C) [self, enc req])
      (enc <$> recoverPrefixBody req) := by
  unfold recoverPrefixBody
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,evalOr,lookupM,bindNames,Locals.set,
    Controller_recoverPrefixAst,hg]
  refine eqOn_bind_map (Q := fun w => StartsWithinCap w.ctl.a w) enc (hc_authorize self req)
    (okInto_of_eqOn enc (hc_authorize self req)
      (okInto_of_sigKeep (sigKeep_authorize req) bySig_starts_ctl)) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_status_outstanding hc_status a
    (fun w h _ => cond_ctl (Φ := StartsWithinCap) Control.a a (fun _ h => h) w h) (fun st => ?_)
  rcases st.outstanding with _ | pos
  · simp [cmpSem,eqSem]
  · simp [cmpSem,eqSem]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    apply bind_ext; intro a
    apply bind_ext; intro p
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    apply bind_ext; intro b
    refine step_bind_congr _ _ _
      (fun t => match t with
        | .inl v => Out.ret (enc v)
        | .inr _ => Out.next ((Locals.set (fun x => if x = "self" then some self else
            if x = "req" then some (enc req) else none) "pos" (Val.obj (Obj.spot pos))).set
            "row" Val.none) none) _ _ ?_ ?_
    · simp
      apply bind_ext; intro c
      apply bind_ext; intro row
      cases row <;> simp
    · intro t
      cases t with
      | inl v => simp
      | inr u =>
        simp [Locals.set]
        apply bind_ext; intro d
        exact step_ret_congr _ _ _ _ (by simp)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
