import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- Python returns the pair of the two paths; the translation returns the handle of the store. -/
theorem Endpoint_paths_sem (C : Crypto) (meth : Methods) (gens : Gens) (new_anchor : Val) (self : Ref) (new_store : Ref) (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self", "new_store", "new_anchor"] (Endpoint_pathsAst C) [enc self, enc new_store, new_anchor] =
      (fun b => Val.tuple [enc b, new_anchor]) <$> Endpoint.paths self new_store := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Endpoint_pathsAst,Endpoint.paths,hg,step_map]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
