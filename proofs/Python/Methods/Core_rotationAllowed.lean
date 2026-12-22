import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Core_rotationAllowed_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (hc_Core_transition : ∀ (x0 : Ref), meth "Core.transition" [enc x0] = enc <$> Core.transition x0) :
    run meth gens ["self"] (Core_rotationAllowedAst C) [enc self] = enc <$> Core.rotationAllowed self := by
  try simp only [enc_ref] at hc_Core_transition
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,lookupM,Val.truthy,Core_rotationAllowedAst,Core.rotationAllowed,hc_Core_transition]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
