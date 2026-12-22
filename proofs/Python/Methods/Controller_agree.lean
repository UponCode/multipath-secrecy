import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Controller._agree` as Python runs it equals the translation `Controller.agree`. -/
theorem Controller_agree_sem (C : Crypto) (meth : Methods) (gens : Gens) (issued fetched : Batch) :
    run meth gens ["issued", "fetched"] (Controller_agreeAst C) [enc issued, enc fetched] =
      enc <$> Controller.agree issued fetched := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Controller_agreeAst,Controller.agree]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
