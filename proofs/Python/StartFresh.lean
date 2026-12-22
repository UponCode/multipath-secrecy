import Python.StatusFresh
import Python.AuthPost
import Python.ControllerStart
set_option autoImplicit false

/-!
`Core.start` where its handle is opened and satisfies `CapFits`, and `Controller.start` where
every handle does. That
condition holds in every world of every history of the translated controller
(`history_capFits`), unlike `StartsWithinCap`, which says nothing about whether the handle still
matches its store.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

set_option maxHeartbeats 4000000 in
/-- `Core.start` as Python runs it gives the encoded result of the translation, from every
environment and from every world in which its handle is opened (identity not 0) and `CapFits`
holds for it, given that its callees are the translation's (`status()` on the worlds of
`Core_status_fresh`). -/
theorem Core_start_fresh (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref)
    (hc_Core_side : ∀ (x0 : Ref) (x1 : Role), meth "Core.side" [enc x0, enc x1] = enc <$> Core.side x0 x1)
    (hc_Endpoint_live : ∀ (x0 : Ref), meth "Endpoint.live" [enc x0] = enc <$> Endpoint.live x0)
    (hc_Core_status : ∀ (x0 : Ref), EqOn (fun w => RoleIs x0 .alice w ∧
      (w.handle x0).identity ≠ 0 ∧ CapFits x0 w)
      (meth "Core.status" [enc x0]) (enc <$> Core.status x0))
    (hc_Endpoint_nextParent : ∀ (x0 : Ref),
      meth "Endpoint.nextParent" [enc x0] = enc <$> Endpoint.nextParent x0)
    (hc_Endpoint_start : ∀ (x0 : Ref) (x1 : Nat),
      meth "Endpoint.start" [enc x0, enc x1] = enc <$> Endpoint.start C x0 x1) :
    EqOn (fun w => (w.handle self).identity ≠ 0 ∧ CapFits self w)
      (run meth gens ["self"] (Core_startAst C) [enc self])
      (enc <$> Core.start C self) := by
  simp only [enc_ref] at hc_Core_side hc_Endpoint_live hc_Core_status hc_Endpoint_nextParent hc_Endpoint_start
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,
    Val.truthy,Core_startAst,Core.start,hc_Core_side,hc_Endpoint_live,hc_Endpoint_nextParent]
  refine eqOn_side self .alice ?_
  refine eqOn_bind_right (still_live self) fun _ => ?_
  refine eqOn_bind_right (still_attr _ _) fun _ => ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_bind_map (Q := fun _ => True) enc
    (eqOn_weaken (fun _ h => ⟨h.2,h.1.1,h.1.2⟩) (hc_Core_status self)) (fun _ _ _ _ _ _ _ => trivial)
    (fun b => eqOn_of_eq ?_)
  simp []
  all_goals py_close
  all_goals (rw [hc_Endpoint_start]; simp [need]; py_close)

/-- The dumped body of `Controller.start` (without its decorator) as Python runs it gives the
encoded result of the translation's body `startBody`, from every environment and from every world
in which every handle satisfies `CapFits`, given that `_authorize` is the translation's (on every
world) and `Core.start` is on the worlds of `Core_start_fresh`. `_authorize` leaves the first
handle opened and keeps `CapFits` (`authorize_capFits`). -/
theorem Controller_start_fresh_body (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_authorize : ∀ (v : Val) (r : Loose Request),
      meth "Controller.authorize" [v, enc r] = enc <$> Controller.authorize r)
    (hc_start : ∀ x, EqOn (fun w => (w.handle x).identity ≠ 0 ∧ CapFits x w)
      (meth "Core.start" [enc x]) (enc <$> Core.start C x)) :
    EqOn (fun w => ∀ q, CapFits q w)
      (run meth gens ["self","req"] (Controller_startAst C) [self, enc req])
      (enc <$> startBody C req) := by
  simp only [enc_ref] at hc_start
  unfold startBody
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Controller_startAst]
  refine eqOn_bind_map (Q := fun w => (w.handle w.ctl.a).identity ≠ 0 ∧ ∀ q, CapFits q w) enc
    (eqOn_of_eq (hc_authorize self req))
    (okInto_of_eqOn enc (eqOn_of_eq (hc_authorize self req)) (authorize_capFits req)) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_weaken (fun w h => ?_) (hc_start a)
  obtain ⟨⟨hi,hs⟩,ha⟩ := h
  rw [ha] at hi
  exact ⟨hi,hs a⟩

/-- `Controller.start` as `startProg` runs it: the decorator `_guard` as the frozen leaf
`Controller.guard` around the dumped body, whose calls run as Python. It gives the encoded result
of the translation from every environment and from every world in which every handle satisfies
`CapFits`, under the hypotheses of `Controller_start_fresh_body`. (`Python.Program` runs the
decorator as Python: `Python.Guard`.) -/
theorem Controller_start_fresh (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_authorize : ∀ (v : Val) (r : Loose Request),
      meth "Controller.authorize" [v, enc r] = enc <$> Controller.authorize r)
    (hc_start : ∀ x, EqOn (fun w => (w.handle x).identity ≠ 0 ∧ CapFits x w)
      (meth "Core.start" [enc x]) (enc <$> Core.start C x)) :
    EqOn (fun w => ∀ q, CapFits q w)
      (Controller.guard req (run meth gens ["self","req"] (Controller_startAst C) [self, enc req]))
      (enc <$> Controller.start C req) := by
  rw [start_guard,guard_map]
  exact eqOn_guard req (Controller_start_fresh_body C meth gens self req hc_authorize hc_start)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
