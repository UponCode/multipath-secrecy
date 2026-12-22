import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_successor_sem (C : Crypto) (meth : Methods) (gens : Gens) (identifiers : Val) (self : Ref) :
    run meth gens ["self", "identifiers"] (Endpoint_successorAst C) [enc self, identifiers] = enc <$> Endpoint.successor self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Val.truthy,Endpoint_successorAst,Endpoint.successor]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
