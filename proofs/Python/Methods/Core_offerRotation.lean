import Python.Methods.CoreLemmas
import Python.StatusKey
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `offer_rotation(store, anchor, again=False)`: the translation has no `again` and is the
method with its default `again=False`; the keyword-only argument is passed last. The callee
`hand_over(store, anchor, again=again)` gets the same four values; its specification is stated
for the given `anchor` and `again=False`. It agrees on the worlds where the start counter of the
handle is within its cap if the handle is Alice's (the condition of `_settled`). -/
theorem Core_offerRotation_sem (C : Crypto) (meth : Methods) (gens : Gens) (anchor : Val) (self : Ref) (store : Ref) (hc_Core_rotationAllowed : ∀ (x0 : Ref), meth "Core.rotationAllowed" [enc x0] = enc <$> Core.rotationAllowed x0)
    (hc_Core_settled : ∀ (x0 : Ref), EqOn (fun w => RoleIs x0 .alice w → StartsWithinCap x0 w)
      (meth "Core.settled" [enc x0]) (enc <$> Core.settled x0))
    (hc_Core_side : ∀ (x0 : Ref) (x1 : Role), meth "Core.side" [enc x0, enc x1] = enc <$> Core.side x0 x1) (hc_Endpoint_handOver : ∀ (x1 : Ref) (x2 : Ref), meth "Endpoint.handOver" [enc x1, enc x2, anchor, .bool false] = enc <$> Endpoint.handOver C x1 x2) :
    EqOn (fun w => RoleIs self .alice w → StartsWithinCap self w)
      (run meth gens ["self", "store", "anchor", "again"] (Core_offerRotationAst C)
        [enc self, enc store, anchor, .bool false])
      (enc <$> Core.offerRotation C self store) := by
  simp only [enc_ref] at hc_Core_rotationAllowed hc_Core_settled hc_Core_side hc_Endpoint_handOver
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,lookupM,bindNames,Locals.set,Val.truthy,Core_offerRotationAst,Core.offerRotation,hc_Core_rotationAllowed,hc_Core_side,hc_Endpoint_handOver]
  refine eqOn_bind_right (still_side _ _) fun ep => ?_
  refine eqOn_bind_right (still_attr _ _) fun _ => ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_bind_right (still_rotationAllowed _) fun _ => ?_
  exact eqOn_bind_map (Q := fun _ => True) enc (hc_Core_settled self) (fun _ _ _ _ _ _ _ => trivial)
    fun _ => eqOn_of_eq rfl

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
