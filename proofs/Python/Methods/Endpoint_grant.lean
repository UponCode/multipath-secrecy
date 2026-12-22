import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_grant_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (name : Nat) (material : Material) (hc_children : ∀ (x0 : Nat), meth "children" [enc x0] = enc <$> children x0) :
    run meth gens ["self", "name", "material"] (Endpoint_grantAst C) [enc self, enc name, enc material] = enc <$> Endpoint.grant self name material := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Locals.set,Endpoint_grantAst,Endpoint.grant,hc_children]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
