import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Core_activate_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (receipt : Bytes) (previous_session : Nat) (hc_Core_side : ∀ (x0 : Ref) (x1 : Role), meth "Core.side" [enc x0, enc x1] = enc <$> Core.side x0 x1) (hc_Endpoint_openWithReceipt : ∀ (x1 : Ref) (x2 : Bytes) (x3 : Nat), meth "Endpoint.openWithReceipt" [enc x1, enc x2, enc x3] = enc <$> Endpoint.openWithReceipt C x1 x2 x3) :
    run meth gens ["self", "receipt", "previous_session"] (Core_activateAst C) [enc self, enc receipt, enc previous_session] = enc <$> Core.activate C self receipt previous_session := by
  try simp only [enc_ref] at hc_Core_side
  try simp only [enc_ref,enc_bytes] at hc_Endpoint_openWithReceipt
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Core_activateAst,Core.activate,hc_Core_side,hc_Endpoint_openWithReceipt]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
