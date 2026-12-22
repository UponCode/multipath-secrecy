import Python.Methods.CoreLemmas
import Python.StatusKey
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Core.settle` as Python runs it agrees with the translation on the worlds where the start
counter of the handle is within its cap if the handle is Alice's (the condition of
`Core_status_sem` for the call of `status()`; Python calls it after `_stream("alice")`). -/
theorem Core_settle_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (fence : Spot)
    (hc_Core_stream : ∀ (x0 : Ref) (x1 : Role), meth "Core.stream" [enc x0, enc x1] = enc <$> Core.stream x0 x1)
    (hc_status : StatusSpec meth)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    EqOn (fun w => RoleIs self .alice w → StartsWithinCap self w)
      (run meth gens ["self", "fence"] (Core_settleAst C) [enc self, enc fence])
      (enc <$> Core.settle self fence) := by
  simp only [enc_ref] at hc_Core_stream
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Core_settleAst,Core.settle,hc_Core_stream,hg]
  refine eqOn_bind_right (still_stream _ _) fun ep => ?_
  refine eqOn_status_outstanding hc_status self (fun _ h => h) (fun st => ?_)
  simp only [cmp_ne_spot_opt,pure_bind]
  by_cases h1 : st.outstanding = some fence <;> simp [h1]
  py_close
  all_goals (
    refine step_bind_bind_B _ _ _ _ _ ["ep"] ?_
      (fun _ => Out.next (fun x => if x = "ep" then some (.obj (.ref ep)) else none) none) ?_ ?_
    · intro o
      cases o with
      | next L g => simp [Out.keep,Locals.keep]
      | ret v => simp [Out.keep]
    · simp [Out.keep,Locals.keep,Locals.set]
    · intro a; simp)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
