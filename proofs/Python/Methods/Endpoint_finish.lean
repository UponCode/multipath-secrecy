import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_finish_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (record : Handover) :
    run meth gens ["self", "record"] (Endpoint_finishAst C) [enc self, enc record] = enc <$> Endpoint.finish self record := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,Val.truthy,Endpoint_finishAst,Endpoint.finish]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
