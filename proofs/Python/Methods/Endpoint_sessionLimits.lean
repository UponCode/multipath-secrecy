import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_sessionLimits_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self"] (Endpoint_sessionLimitsAst C) [enc self] = enc <$> Endpoint.sessionLimits self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Endpoint_sessionLimitsAst,Endpoint.sessionLimits,hg,step_map]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
