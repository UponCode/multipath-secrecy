import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- The role is the text that Python passes, `"issuer"` or `"taker"` (`issuerText`). -/
theorem Endpoint_remember_sem (C : Crypto) (meth : Methods) (gens : Gens) (identifiers : Val) (digest : Val) (new_anchor : Val) (self : Ref) (role : Bool) (label : Nat) (document : Bytes) (new_store : Ref) :
    run meth gens ["self", "role", "label", "identifiers", "document", "digest", "new_store", "new_anchor"] (Endpoint_rememberAst C) [enc self, .str (issuerText role), enc label, identifiers, enc document, digest, enc new_store, new_anchor] = enc <$> Endpoint.remember self role label document new_store := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Val.truthy,Endpoint_rememberAst,Endpoint.remember,issuerM_text]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
