import Python.Ast
import Python.StatusBob
import Python.Kept
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

set_option maxHeartbeats 4000000 in
theorem Controller_authorize_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_identities : ∀ (x0 x1 : Ref) (x2 x3 : Nat),
      meth "identities" [enc x0, enc x1, enc x2, enc x3] = enc <$> identities x0 x1 x2 x3)
    (hc_floor : ∀ v, meth "Controller.floor" [v] = enc <$> Controller.floor)
    (hc_witness : ∀ (pair epoch serial : Nat) (marks : Nat × Nat) (owner s : Nat),
      meth "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks, .bool false,
        .bool false, enc (OwnerId.of owner), .bool false, .tuple [enc s], .none, .tuple [], .none] =
      enc <$> witness pair epoch serial marks false false owner false [s] 0 [] none)
    (hc_status_a : ∀ x, EqOn (fun w => RoleIs x .alice w ∧ StartsWithinCap x w)
      (meth "Core.status" [enc x]) (enc <$> Core.status x))
    (hc_status_b : ∀ x, EqOn (RoleIs x .bob) (meth "Core.status" [enc x]) (encBob <$> Core.status x)) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      (run meth gens ["self","req"] (Controller_authorizeAst C) [self, enc req])
      (enc <$> Controller.authorize req) := by
  simp only [enc_ref] at hc_identities hc_status_a hc_status_b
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
  refine eqOn_bind_post (still_identities _ _ _ _) (identities_post _ _ _ _ _) fun _ => ?_
  refine eqOn_ite _ ?_ (eqOn_of_eq rfl)
  refine eqOn_bind_right still_floor fun _ => ?_
  refine eqOn_ctl _ fun _ => ?_
  refine eqOn_ctl _ fun _ => ?_
  refine eqOn_bind_sig (eqOn_of_eq rfl) (sigKeep_witness _ _ _ _ _ _ _ _ _ _ _ _) (by by_sig) fun _ => ?_
  refine eqOn_ctl _ fun a' => ?_
  refine eqOn_bind_map enc (eqOn_weaken (fun w h => by
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,_⟩,_⟩,_⟩,ha⟩,_⟩,hra,_⟩,_⟩,_⟩,ha'⟩ := h
      have e : a = a' := ha.symm.trans ha'
      subst e
      rw [ha] at hs
      exact ⟨hra,hs⟩) (hc_status_a a'))
    (okInto_of_eqOn enc (eqOn_weaken (fun w h => by
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,_⟩,_⟩,_⟩,ha⟩,_⟩,hra,_⟩,_⟩,_⟩,ha'⟩ := h
      have e : a = a' := ha.symm.trans ha'
      subst e
      rw [ha] at hs
      exact ⟨hra,hs⟩) (hc_status_a a'))
      (okInto_of_sigKeep (sigKeep_status a') (by by_sig))) fun _ => ?_
  refine eqOn_ctl _ fun b' => ?_
  refine eqOn_bind_map encBob (eqOn_weaken (fun w h => by
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hb⟩,_,hrb⟩,_⟩,_⟩,_⟩,hb'⟩ := h
      have e : b = b' := hb.symm.trans hb'
      subst e
      exact hrb) (hc_status_b b'))
    (okInto_of_eqOn encBob (eqOn_weaken (fun w h => by
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hb⟩,_,hrb⟩,_⟩,_⟩,_⟩,hb'⟩ := h
      have e : b = b' := hb.symm.trans hb'
      subst e
      exact hrb) (hc_status_b b'))
      (okInto_of_sigKeep (sigKeep_status b') (by by_sig))) fun _ => ?_
  exact eqOn_of_eq rfl

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
