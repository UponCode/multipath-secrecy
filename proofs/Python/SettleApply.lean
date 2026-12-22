import Python.Methods.ControllerLemmas
set_option autoImplicit false

/-!
`Controller.settle` without its retirement branch. `Controller_settle_sem` needs a
specification of `Controller.revoke` (on `prog`, `controller_revoke_composed` gives it, and
`controller_settle_composed` covers both branches). With a `retire_pair` that is not `True`,
`settle` never calls `revoke`: when the outstanding name is below 12 (a control send) it raises
before the call, as the translation does, and otherwise it settles the application. This theorem
is that case, with no hypothesis about `revoke`.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Controller.settle` as Python runs it agrees with the translation on worlds where the start
counter of Alice's handle is within its cap (the condition under which `_authorize` agrees), for
a `retire_pair` that is not `True` (`retire_pair.is true = false`). `position` is any Python
value that decodes to the caller's position `pos`. Python returns `None` after an application
settlement, where the translation returns `false` (`settleVal`). `_publish` is called with the
default `names=()`, the empty tuple. -/
theorem Controller_settle_apply (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request) (position : Val) (pos : Loose Position)
    (hpos : (Dec.dec position : Option (Loose Position)) = some pos) (retire_pair : Loose Bool)
    (hr : retire_pair.is true = false)
    (hc_authorize : ∀ (v : Val) (r : Loose Request), EqOn (fun w => StartsWithinCap w.ctl.a w)
      (meth "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r))
    (hc_status : StatusSpec meth)
    (hc_fence : ∀ (x : Ref) (s : Spot), meth "Core.fence" [enc x, enc s] = enc <$> Core.fence x s)
    (hc_settle : ∀ (x : Ref) (s : Spot), EqOn (fun w => RoleIs x .alice w → StartsWithinCap x w)
      (meth "Core.settle" [enc x, enc s]) (enc <$> Core.settle x s))
    (hc_publish : ∀ (s : Nat), EqOn (PolicyAgrees s)
      (meth "Controller.publish" [self, enc s, .tuple []]) (enc <$> Controller.publish s [])) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      (run meth gens ["self", "req", "position", "retire_pair"] (Controller_settleAst C)
        [self, enc req, position, enc retire_pair])
      (settleVal <$> Controller.settle req pos retire_pair) := by
  have hd : (decM position : M (Loose Position)) = pure pos := by simp [decM,hpos]
  simp only [enc_ref,enc_spot] at hc_fence hc_settle
  unfold Controller.settle
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,
    Controller_settleAst,hd,hr,hc_fence]
  refine eqOn_bind_map (Q := fun w => StartsWithinCap w.ctl.a w ∧ PolicyAgrees (serialOf req) w)
    enc (hc_authorize self req) (okInto_of_eqOn enc (hc_authorize self req)
      (fun e w x e' w' hw hr => ⟨okInto_of_sigKeep (sigKeep_authorize req) bySig_starts_ctl e w x e' w'
        hw hr,authorize_agrees req e w x e' w' trivial hr⟩)) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_status_outstanding_on hc_status a
    (fun w h _ => by obtain ⟨⟨h1,_⟩,h2⟩ := h; rw [← h2]; exact h1)
    (okInto_sig_pol (sigKeep_status a) (polKeep_status a) fun w v hs hp hw =>
      ⟨⟨(bySig_starts_ctl v w hs).mpr hw.1.1,agrees_polSig hp hw.1.2⟩,by rw [ctl_sig hs]; exact hw.2⟩)
    (fun st => ?_)
  simp only [decM_enc_simp,pure_bind]
  refine eqOn_bind_right (still_samePosition _ _) fun c => ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_ctl _ fun a1 => ?_
  refine eqOn_ctl _ fun b1 => ?_
  refine eqOn_bind_ok (okInto_sigS_pol (sigSKeep_fence _ _) (polKeep_fence _ _)
    fun w v hs hp hw => by
      obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hw
      have hc := ctl_sigS hs
      refine ⟨⟨⟨⟨?_,agrees_polSig hp h2⟩,by rw [hc]; exact h3⟩,by rw [hc]; exact h4⟩,
        by rw [hc]; exact h5⟩
      rw [hc]
      exact starts_sigS _ hs h1) fun f => ?_
  have hset : EqOn (fun w => (((StartsWithinCap w.ctl.a w ∧ PolicyAgrees (serialOf req) w) ∧
      w.ctl.a = a) ∧ w.ctl.a = a1) ∧ w.ctl.b = b1)
      (meth "Core.settle" [.obj (.ref a1), .obj (.spot f)]) (enc <$> Core.settle a1 f) :=
    eqOn_weaken (fun w h _ => by obtain ⟨⟨⟨⟨h1,_⟩,_⟩,h4⟩,_⟩ := h; rw [← h4]; exact h1)
      (hc_settle a1 f)
  refine eqOn_bind_map (Q := PolicyAgrees (serialOf req)) enc hset (okInto_of_eqOn enc hset
    (okInto_weaken (fun w h => h.1.1.1.2) (okInto_polKeep (polKeep_coreSettle a1 f) _))) fun _ => ?_
  have hp := eqOn_map (fun _ => Val.none) (hc_publish (serialOf req))
  rw [Functor.map_map] at hp
  exact hp

/-- The condition is not empty: `retire_pair=False`, the default, satisfies it. -/
example : (Loose.val false : Loose Bool).is true = false := rfl

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
