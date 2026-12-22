import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem marksOf_sem (C : Crypto) (meth : Methods) (gens : Gens) (a : Ref) (b : Ref) :
    run meth gens ["a", "b"] (marksOfAst C) [enc a, enc b] = enc <$> marksOf a b := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,marksOfAst,marksOf]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
