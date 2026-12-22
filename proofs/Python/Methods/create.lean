import Python.Methods.EndpointLemmas
set_option autoImplicit false

/-! `core.create` calls `oem_pilot.provision` (imported by name). -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `create` as Python runs it: its refusals are choices of the environment, then the call of
`provision` with the values Python passes: the final store, the constants `"alice-to-bob"`, the
placeholder `.obj .other` for `PILOT_6`, `strict=True`, `status=False`, `whole_batches=True`, and
the defaults `opening=None` and `depth=0`. -/
theorem create_sem (C : Crypto) (meth : Methods) (gens : Gens) (anchor stream managed : Val) (store : Ref) (role : Role) (seed : Bytes) (session : Nat) (limit : Nat) (rotation_starts : Nat) (session_cap : Nat)
    (hc_provision : meth "provision" [enc store, enc role, enc seed, .str "alice-to-bob",
      .obj .other, enc session, enc limit, enc limit, anchor, .bool true, .bool false, .none,
      enc (0 : Nat), .bool true, enc rotation_starts, enc session_cap, stream, managed] =
      enc <$> provision (.final store) role seed session limit limit none 0 rotation_starts
        session_cap) :
    run meth gens ["store", "anchor", "role", "seed", "session", "limit", "rotation_starts", "session_cap", "stream", "managed"] (createAst C)
      [enc store, anchor, enc role, enc seed, enc session, enc limit, enc rotation_starts, enc session_cap, stream, managed] =
      enc <$> create store role seed session limit rotation_starts session_cap := by
  simp only [enc_ref,enc_bytes] at hc_provision
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,createAst,create,hc_provision]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
