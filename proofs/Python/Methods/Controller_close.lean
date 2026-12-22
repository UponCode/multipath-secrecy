import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Controller_close_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val) :
    run meth gens ["self"] (Controller_closeAst C) [self] = enc <$> Controller.close := by
  simp [run,argsEnv,exec,execOne,evalL,Controller_closeAst,Controller.close]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
