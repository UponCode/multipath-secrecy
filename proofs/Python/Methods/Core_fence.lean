import Python.Methods.CoreLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem Core_fence_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (attempt : Spot) (hc_Core_active : ∀ (x0 : Ref), meth "Core.active" [enc x0] = enc <$> Core.active x0) (hc_Core_stream : ∀ (x0 : Ref) (x1 : Role), meth "Core.stream" [enc x0, enc x1] = enc <$> Core.stream x0 x1) (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self", "attempt"] (Core_fenceAst C) [enc self, enc attempt] = enc <$> Core.fence self attempt := by
  simp only [enc_ref] at hc_Core_active hc_Core_stream
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalOr,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Core_fenceAst,Core.fence,hc_Core_active,hc_Core_stream,hg]
  all_goals py_close
  all_goals (
    refine step_bind_map_B _ _ _ _ _ ["attempt"] ?_
      (fun _ => Out.next (fun x => if x = "attempt" then some (enc attempt) else none) none) ?_ ?_
    · intro o
      cases o with
      | next L g => simp [Out.keep,Locals.keep]
      | ret v => simp [Out.keep]
    · simp [Out.keep,Locals.keep,Locals.set]
    · intro a; simp)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
