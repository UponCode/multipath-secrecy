import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Controller_history_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val) :
    run meth gens ["self"] (Controller_historyAst C) [self] = enc <$> Controller.history := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,Val.truthy,Controller_historyAst,Controller.history]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
