import Python.StatusAny
import Python.KeepStarts
set_option autoImplicit false

/-!
`Controller._authorize` on every world. It calls `status()` on both handles and discards the
dicts, so the specification `StatusAt` of `status()` (which holds on every world) suffices, and
no condition on the start counters is needed.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

set_option maxHeartbeats 4000000 in
/-- `Controller._authorize` as Python runs it gives the encoded result of the translation, from
every environment and every world, given that `_identities`, `self._floor()` and
`site_ledger.witness` (as `_authorize` calls it) are the translation's and that `status()`
satisfies `StatusAt`. -/
theorem Controller_authorize_any (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_identities : ∀ (x0 x1 : Ref) (x2 x3 : Nat),
      meth "identities" [enc x0, enc x1, enc x2, enc x3] = enc <$> identities x0 x1 x2 x3)
    (hc_floor : ∀ v, meth "Controller.floor" [v] = enc <$> Controller.floor)
    (hc_witness : ∀ (pair epoch serial : Nat) (marks : Nat × Nat) (owner s : Nat),
      meth "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks, .bool false,
        .bool false, enc (OwnerId.of owner), .bool false, .tuple [enc s], .none, .tuple [], .none] =
      enc <$> witness pair epoch serial marks false false owner false [s] 0 [] none)
    (hc_status : StatusAt meth) :
    EqOn (fun _ => True)
      (run meth gens ["self","req"] (Controller_authorizeAst C) [self, enc req])
      (enc <$> Controller.authorize req) := by
  simp only [enc_ref] at hc_identities
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalOr,evalCmp,lookupM,Locals.set,
    Val.truthy,Controller_authorizeAst,Controller.authorize,hc_identities,hc_floor,hc_witness]
  refine eqOn_ctl _ fun _ => ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_transaction _ ?_
  refine eqOn_bind_right still_policy_read fun pol => ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_ctl _ fun _ => ?_
  refine eqOn_ite _ ?_ (eqOn_of_eq rfl)
  refine eqOn_ctl _ fun _ => ?_
  refine eqOn_ite _ ?_ (eqOn_of_eq rfl)
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_ctl _ fun b => ?_
  refine eqOn_bind_right (still_identities _ _ _ _) fun _ => ?_
  refine eqOn_ite _ ?_ (eqOn_of_eq rfl)
  refine eqOn_bind_right still_floor fun _ => ?_
  refine eqOn_ctl _ fun _ => ?_
  refine eqOn_ctl _ fun _ => ?_
  refine eqOn_bind_ok (Q := fun _ => True) (fun _ _ _ _ _ _ _ => trivial) fun _ => ?_
  refine eqOn_ctl _ fun a' => ?_
  refine eqOn_statusAt (Q := fun _ => True) hc_status a' (fun _ _ _ _ _ _ _ => trivial)
    fun _ _ _ => ?_
  refine eqOn_ctl _ fun b' => ?_
  refine eqOn_statusAt (Q := fun _ => True) hc_status b' (fun _ _ _ _ _ _ _ => trivial)
    fun _ _ _ => ?_
  exact eqOn_of_eq rfl

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
