import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Core_stream_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (role : Role) (hc_Core_side : ∀ (x0 : Ref) (x1 : Role), meth "Core.side" [enc x0, enc x1] = enc <$> Core.side x0 x1) (hc_Endpoint_live : ∀ (x0 : Ref), meth "Endpoint.live" [enc x0] = enc <$> Endpoint.live x0) :
    run meth gens ["self", "role"] (Core_streamAst C) [enc self, enc role] = enc <$> Core.stream self role := by
  try simp only [enc_ref] at hc_Core_side
  try simp only [enc_ref] at hc_Endpoint_live
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,Val.truthy,Core_streamAst,Core.stream,hc_Core_side,hc_Endpoint_live]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
