import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Controller._fail` as Python runs it equals the translation `Controller.fail` from every
environment and world, given that `revoke` is the translation's: both call `revoke` and then
raise. The dump writes `try: self.revoke() except Exception as exc: raise RuntimeError(...) from
exc` as the call alone (an exception stays an exception; the model carries no exception type),
and the operands of both `raise` statements are not evaluated (the dump checks that they have no
effect). Python never returns a value here, so the result type is `Val`. -/
theorem Controller_fail_sem (C : Crypto) (meth : Methods) (gens : Gens) (self reason : Val)
    (hc_revoke : meth "Controller.revoke" [self] = enc <$> Controller.revoke) :
    run meth gens ["self", "reason"] (Controller_failAst C) [self, reason] =
      (Controller.fail : M Val) := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Controller_failAst,Controller.fail,hc_revoke]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
