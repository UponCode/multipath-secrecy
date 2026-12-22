import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Controller._stage` as Python runs it equals the translation. The call `self._history()` runs
as Python (`hc_history`); `self._stamp not in ...` is the leaf over the two values. -/
theorem Controller_stage_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (hc_history : meth "Controller.history" [self] = enc <$> Controller.history) :
    run meth gens ["self"] (Controller_stageAst C) [self] = enc <$> Controller.stage := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,Val.truthy,Controller_stageAst,Controller.stage,hc_history]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
