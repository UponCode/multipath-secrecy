import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Endpoint_takeChunk_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (name : Nat) (purpose : Purpose) :
    run meth gens ["self", "name", "purpose"] (Endpoint_takeChunkAst C) [enc self, enc name, enc purpose] = enc <$> Endpoint.takeChunk self name purpose := by
  cases purpose <;> simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,Endpoint_takeChunkAst,Endpoint.takeChunk]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
