import Python.Methods.CoreLemmas
import Python.StatusKey
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Core.issue_local` as Python runs it agrees with the translation on the worlds where the start
counter of the handle is within its cap if the handle is Alice's (the condition of `_settled`,
which Python calls after `_stream("alice")`). -/
theorem Core_issueLocal_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (blocks : Nat)
    (hc_Core_settled : ∀ (x0 : Ref), EqOn (fun w => RoleIs x0 .alice w → StartsWithinCap x0 w)
      (meth "Core.settled" [enc x0]) (enc <$> Core.settled x0))
    (hc_Core_stream : ∀ (x0 : Ref) (x1 : Role), meth "Core.stream" [enc x0, enc x1] = enc <$> Core.stream x0 x1) (hc_localBatch : ∀ (x0 : Ref) (x1 : List Nat), meth "localBatch" [enc x0, enc x1] = enc <$> localBatch x0 x1) (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    EqOn (fun w => RoleIs self .alice w → StartsWithinCap self w)
      (run meth gens ["self", "blocks"] (Core_issueLocalAst C) [enc self, enc blocks])
      (enc <$> Core.issueLocal self blocks) := by
  simp only [enc_ref] at hc_Core_settled hc_Core_stream
  simp only [enc_ref,enc_list] at hc_localBatch
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Core_issueLocalAst,Core.issueLocal,hc_Core_stream,hc_localBatch,hg]
  refine eqOn_ite _ ?_ (eqOn_of_eq rfl)
  refine eqOn_bind_right (still_stream _ _) fun ep => ?_
  refine eqOn_bind_map (Q := fun _ => True) enc (hc_Core_settled self) (fun _ _ _ _ _ _ _ => trivial)
    fun _ => eqOn_of_eq ?_
  refine step_value_B _ _ _ _ ?_
  simp
  py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
