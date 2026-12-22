import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_released_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (count : Nat) :
    run meth gens ["self", "count"] (Endpoint_releasedAst C) [enc self, enc count] = enc <$> Endpoint.released self count := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Endpoint_releasedAst,Endpoint.released]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
