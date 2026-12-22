import Python.StatusKey
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Core._settled` as Python runs it agrees with the translation on the worlds where the start
counter of the handle is within its cap if the handle is Alice's (the condition of
`Core_status_sem`; a handle of Bob needs none). -/
theorem Core_settled_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref)
    (hc_status : StatusSpec meth) :
    EqOn (fun w => RoleIs self .alice w → StartsWithinCap self w)
      (run meth gens ["self"] (Core_settledAst C) [enc self]) (enc <$> Core.settled self) := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalCmp,lookupM,Val.truthy,Core_settledAst,
    Core.settled]
  exact eqOn_status_outstanding hc_status self (fun _ h => h)
    (fun s => by cases s.outstanding <;> simp [cmpSem,eqSem])

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
