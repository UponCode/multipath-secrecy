import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_samePlace_sem (C : Crypto) (meth : Methods) (gens : Gens) (new_anchor : Val) (record : Handover) (new_store : Ref) :
    run meth gens ["record", "new_store", "new_anchor"] (Endpoint_samePlaceAst C) [enc record, enc new_store, new_anchor] = enc <$> Endpoint.samePlace record new_store := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Endpoint_samePlaceAst,Endpoint.samePlace]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
