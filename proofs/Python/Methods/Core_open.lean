import Python.Methods.CoreLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Core(store, anchor, minimum=m)`: the keyword-only parameter `minimum` is passed after the
positional ones, as the dump passes keyword arguments at call sites. The constructor of the
endpoint `_Store(Path(store), Path(anchor), minimum=minimum)` runs `Endpoint.__init__` as Python on
the handle `self` (a Core and its endpoint are one handle), with the paths as given (`Path(x)` is
represented by `x`, which `Endpoint.__init__` does not read), and so does `ep.session_limits()`. -/
theorem Core_open_sem (C : Crypto) (meth : Methods) (gens : Gens) (store : Val) (anchor : Val) (self : Ref) (minimum : Nat)
    (hc_open : ∀ (path anchor : Val) (s : Ref) (m : Nat),
      meth "Endpoint.open" [enc s, path, anchor, enc m] = enc <$> Endpoint.open s m)
    (hc_limits : ∀ (s : Ref), meth "Endpoint.sessionLimits" [enc s] = enc <$> Endpoint.sessionLimits s) :
    run meth gens ["self", "store", "anchor", "minimum"] (Core_openAst C) [enc self, store, anchor, enc minimum] = enc <$> Core.open self minimum := by
  simp only [enc_ref] at hc_open hc_limits
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,Core_openAst,Core.open,cleanup_map_B,
    hc_open,hc_limits]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
