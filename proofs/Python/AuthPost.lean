import Python.FrameKeep
import Python.PolicyKeep
set_option autoImplicit false

/-!
What a successful `Controller.authorize` leaves, from a world where every handle satisfies
`CapFits`: every handle still does, and the first handle of the controller is opened (its
identity is not 0, which `identities` checks).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-! ### Postconditions by the structure of a program (in addition to those of `Python.PolicyKeep`) -/

/-- A program that changes nothing: what held before holds after, with any result. -/
theorem okPost_still {α : Type} {P : World → Prop} {R : α → World → Prop} {m : M α}
    (hm : Still m) (h : ∀ a w, P w → R a w) : OkPost P R m := by
  intro e w a e' w' hw hr
  have hs := hm e w
  rw [hr] at hs
  simp only at hs
  subst hs
  exact h a _ hw

/-- A program that changes nothing keeps what held before, next to what its success shows. -/
theorem okPost_and_still {α : Type} {P : World → Prop} {R : α → World → Prop} {m : M α}
    (hm : Still m) (h : OkPost P R m) : OkPost P (fun a w => P w ∧ R a w) m := by
  intro e w a e' w' hw hr
  have hs := hm e w
  rw [hr] at hs
  simp only at hs
  subst hs
  exact ⟨hw,h e _ a e' _ hw hr⟩

theorem okPost_of_okInto {α : Type} {P Q : World → Prop} {m : M α} (h : OkInto P Q m) :
    OkPost P (fun _ => Q) m := h

theorem okInto_of_okPost {α : Type} {P Q : World → Prop} {m : M α} (h : OkPost P (fun _ => Q) m) :
    OkInto P Q m := h

/-- `identities` succeeds only when the first handle is Alice's, the second is Bob's, and both
are opened: their identities are not 0. -/
theorem identities_post_id (P : World → Prop) (a b : Ref) (label depth : Nat) :
    OkPost P (fun _ w => RoleIs a .alice w ∧ RoleIs b .bob w ∧ (w.handle a).identity ≠ 0 ∧
      (w.handle b).identity ≠ 0) (identities a b label depth) := by
  intro e w x e' w' hp hr
  have hrole := identities_post P a b label depth e w x e' w' hp hr
  have hs := still_identities a b label depth e w
  rw [hr] at hs
  simp only at hs
  subst hs
  have ha : (w'.handle a).role = Role.alice := hrole.1
  have hb : (w'.handle b).role = Role.bob := hrole.2
  refine ⟨hrole.1,hrole.2,?_,?_⟩
  all_goals refine Classical.byContradiction fun hn => ?_
  all_goals simp only [ne_eq,Decidable.not_not] at hn
  all_goals simp only [identities,each,bind_run,ite_run,pure_run,raise_run,attr,memory] at hr
  · by_cases h2 : (w'.handle a).label = label <;> by_cases h3 : (w'.handle a).depth = depth <;>
      simp [ha,h2,h3,hn] at hr
  · by_cases h2 : (w'.handle a).label = label <;> by_cases h3 : (w'.handle a).depth = depth <;>
      by_cases h4 : (w'.handle a).identity = 0 <;> by_cases h6 : (w'.handle b).label = label <;>
      by_cases h7 : (w'.handle b).depth = depth <;>
      simp [ha,hb,h2,h3,h4,h6,h7,hn] at hr

/-! ### `Controller.authorize` -/

/-- What `Controller.authorize` leaves after success, from a world where every handle satisfies
`CapFits`: the first handle of the controller is opened (identity not 0), and every handle still
satisfies `CapFits`. -/
theorem authorize_capFits (req : Loose Request) :
    OkInto (fun w => ∀ r, CapFits r w)
      (fun w => (w.handle w.ctl.a).identity ≠ 0 ∧ ∀ r, CapFits r w) (Controller.authorize req) := by
  apply okInto_of_okPost
  unfold Controller.authorize
  refine okPost_bind (R := fun _ w => ∀ r, CapFits r w)
    (okPost_still (still_self _) fun _ _ h => h) fun _ => ?_
  refine okPost_ite _ (fun _ => okPost_raise) fun _ => ?_
  refine okPost_transaction _ ?_
  refine okPost_bind (R := fun _ w => ∀ r, CapFits r w)
    (okPost_still still_policy_read fun _ _ h => h) fun p => ?_
  dsimp only
  refine okPost_bind (R := fun _ w => ∀ r, CapFits r w) (okPost_still (by still) fun _ _ h => h)
    fun _ => ?_
  refine okPost_bind (R := fun _ w => ∀ r, CapFits r w) (okPost_still (by still) fun _ _ h => h)
    fun _ => ?_
  refine okPost_bind (R := fun t w => (∀ r, CapFits r w) ∧
    (t = false → (w.handle w.ctl.a).identity ≠ 0)) ?_ fun t => ?_
  · refine okPost_ite _ (fun _ => okPost_pure _ fun _ h => ⟨h,fun h' => absurd h' (by simp)⟩)
      fun _ => ?_
    refine okPost_bind (okPost_self _) fun x => ?_
    refine okPost_bind (okPost_self _) fun y => ?_
    refine okPost_bind (okPost_and_still (still_identities _ _ _ _) (identities_post_id _ _ _ _ _))
      fun _ => okPost_pure _ fun _ h => ⟨h.1.1.1,fun _ => ?_⟩
    rw [h.1.1.2]
    exact h.2.2.2.1
  · refine okPost_ite _ (fun _ => okPost_raise) fun ht => ?_
    refine okPost_weaken (P' := fun w => (w.handle w.ctl.a).identity ≠ 0 ∧ ∀ r, CapFits r w)
      (fun w h => ⟨h.2 (by simpa using ht),h.1⟩) (fun _ _ h => h) (okPost_of_okInto ?_)
    have hb := hBy_ctlInv
    refine okInto_bind (okInto_of_hKeep (hKeep_bind hKeep_floor fun _ => ?_) hb) fun _ => ?_
    · exact hKeep_bind (hKeep_of_still (still_self _)) fun _ =>
        hKeep_bind (hKeep_of_still (still_self _)) fun _ => hKeep_witness _ _ _ _ _ _ _ _ _ _ _ _
    refine okInto_bind (okInto_of_still (still_self _)) fun _ => ?_
    refine okInto_bind (ctlInv_status _) fun _ => ?_
    refine okInto_bind (okInto_of_still (still_self _)) fun _ => ?_
    refine okInto_bind (ctlInv_status _) fun _ => ?_
    exact okInto_bind (okInto_of_hKeep (hKeep_policy_edit _) hb) fun _ =>
      okInto_of_still (still_pure _)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
