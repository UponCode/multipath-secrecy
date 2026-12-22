import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- Python subtracts integers: with `label + count = 0` it computes `last = -1` and the
dump then fails to read `-1` as a natural number, where the translation computes `0`. -/
theorem reserve_sem (C : Crypto) (meth : Methods) (gens : Gens) (path : Val) (pair : Nat) (label : Nat) (count : Nat)
    (hpos : 1 ≤ label + count) :
    run meth gens ["path", "pair", "label", "count"] (reserveAst C) [path, enc pair, enc label, enc count] = enc <$> reserve pair label count := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,reserveAst,reserve,bin_sub _ _ hpos]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
