import Python.StatusKey
set_option autoImplicit false

/-!
A coarser signature than `sig` of `Python.Kept`: the controller memory, the role and start cap of
every handle, and the start counter of every store. `Core.fence` changes the device part of Bob's
store (its floor) and so does not keep `sig`, but it keeps this one, and with it the condition
`StartsWithinCap` on every handle.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- The part of a world that the start conditions read. -/
def sigS (w : World) : Control × (Ref → Role × Nat) × (Ref → Option Nat) :=
  (w.ctl, fun r => ((w.handle r).role,(w.handle r).startCap),
    fun r => (w.store r).map (·.dev.starts))

/-- Every successful run keeps `sigS`. -/
def SigSKeep {α : Type} (m : M α) : Prop :=
  ∀ e w a e' w', m e w = (.ok a,e',w') → sigS w' = sigS w

/-- A condition that reads only `sigS`. -/
def BySigS (Φ : World → Prop) : Prop := ∀ w v, sigS w = sigS v → (Φ w ↔ Φ v)

theorem sigS_of_sig {w v : World} (h : sig w = sig v) : sigS w = sigS v := by
  obtain ⟨h1,h2,h3⟩ := sig_parts h
  simp only [sigS,Prod.mk.injEq]
  refine ⟨h1,funext fun r => ?_,funext fun r => ?_⟩
  · rw [(h2 r).1,(h2 r).2]
  · have e : ∀ u : World, (u.store r).map (·.dev.starts) = ((u.store r).map (·.dev)).map (·.starts) :=
      fun u => by cases u.store r <;> rfl
    rw [e w,e v,h3 r]

theorem sigSKeep_of_sigKeep {α : Type} {m : M α} (h : SigKeep m) : SigSKeep m :=
  fun e w a e' w' hr => sigS_of_sig (h e w a e' w' hr)

theorem okInto_of_sigSKeep {α : Type} {Φ : World → Prop} {m : M α} (hm : SigSKeep m)
    (hΦ : BySigS Φ) : OkInto Φ Φ m := fun e w a e' w' hw hr => (hΦ w' w (hm e w a e' w' hr)).2 hw

theorem sigSKeep_bind {α β : Type} {m : M α} {f : α → M β} (hm : SigSKeep m)
    (hf : ∀ a, SigSKeep (f a)) : SigSKeep (m >>= f) := by
  intro e w b e' w' hr
  rw [bind_run] at hr
  rcases h : m e w with ⟨r,e₁,w₁⟩
  rw [h] at hr
  cases r with
  | ok a => rw [hf a e₁ w₁ b e' w' hr,hm e w a e₁ w₁ h]
  | raised => cases hr
  | died => cases hr

theorem sigSKeep_ite {α : Type} (c : Prop) [Decidable c] {a b : M α} (ha : SigSKeep a)
    (hb : SigSKeep b) : SigSKeep (if c then a else b) := by
  by_cases hc : c
  · simp only [hc]; exact ha
  · simp only [hc]; exact hb

theorem sigSKeep_transaction {α : Type} (p : Part) {b : M α} (hb : SigSKeep b) :
    SigSKeep (transaction p b) := by
  intro e w a e' w' hr
  unfold transaction at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases h : b e₁ w with ⟨r,e₂,w₂⟩
  rw [h] at hr
  cases r <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases hf2 : e₂.fault with ⟨k2,e₃⟩
  rw [hf2] at hr
  cases k2 <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hb e₁ w _ e₂ w₂ h

/-- A statement on a device store that keeps its start counter keeps `sigS`. -/
theorem sigSKeep_dev {α : Type} (r : Ref) (f : Device → Option (α × Device))
    (hf : ∀ d a d', f d = some (a,d') → d'.starts = d.starts) : SigSKeep (Sql.dev r f) := by
  intro e w a e' w' hr
  unfold Sql.dev Sql.exec access at hr
  rcases hfe : e.fault with ⟨k,e₁⟩
  rw [hfe] at hr
  cases k <;> simp only [reduceCtorEq,Prod.mk.injEq,false_and] at hr
  rcases hs : w.store r with _ | s <;> simp only [hs,reduceCtorEq,Prod.mk.injEq,false_and] at hr
  rcases hg : f s.dev with _ | ⟨b,d⟩ <;>
    simp only [hg,Option.map,Prod.mk.injEq,reduceCtorEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  simp only [sigS,Prod.mk.injEq,true_and]
  funext q
  simp only [put]
  by_cases hq : q = r
  · subst hq
    simp [hs,hf s.dev b d hg]
  · simp [hq]

theorem sigSKeep_setDev (r : Ref) (f : Device → Device) (hf : ∀ d, (f d).starts = d.starts) :
    SigSKeep (Sql.setDev r f) :=
  sigSKeep_dev r _ fun d a d' h => by
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,rfl⟩ := h
    exact hf d

/-- A step whose body keeps `sigS` keeps it. -/
theorem sigSKeep_step {α : Type} (q : Ref) {X : M α} (hX : SigSKeep X) :
    SigSKeep (Endpoint.step q X) := by
  unfold Endpoint.step Endpoint.writeAnchor
  refine sigSKeep_bind (sigSKeep_transaction _ ?_) fun c => ?_
  · refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_generation q))) fun _ => ?_
    refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_attr _ _))) fun _ => ?_
    refine sigSKeep_ite _ (sigSKeep_of_sigKeep (sigKeep_of_still still_raise)) ?_
    refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_mark q))) fun _ => ?_
    refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_attr _ _))) fun _ => ?_
    refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_ite _ (still_pure _)
      (still_bind (still_anchored q) fun _ => still_bind (still_attr _ _) fun _ => still_pure _))))
      fun _ => ?_
    refine sigSKeep_ite _ (sigSKeep_of_sigKeep (sigKeep_of_still still_raise)) ?_
    refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_row q))) fun _ => ?_
    refine sigSKeep_bind hX fun _ => ?_
    refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_changed q _))) fun _ => ?_
    refine sigSKeep_bind (sigSKeep_ite _ ?_ (sigSKeep_of_sigKeep (sigKeep_of_still (still_pure _))))
      fun _ => sigSKeep_of_sigKeep (sigKeep_of_still (still_pure _))
    exact sigSKeep_of_sigKeep (sigKeep_bind (sigKeep_of_still (still_attr _ _)) fun _ =>
      sigKeep_bind (sigKeep_setMark q _) fun _ => sigKeep_of_still (still_pure _))
  · obtain ⟨c,o⟩ := c
    exact sigSKeep_of_sigKeep (sigKeep_bind (sigKeep_ite _ (sigKeep_bind (sigKeep_setAttr_mark q)
      fun _ => sigKeep_bind (sigKeep_bind (sigKeep_publishMark q) fun _ =>
        sigKeep_of_still (still_pure _)) fun _ => sigKeep_of_still (still_pure _))
      (sigKeep_of_still (still_pure _))) fun _ => sigKeep_of_still (still_pure _))

/-- `Core.fence` keeps `sigS`: it reads, calls `status()` and changes the floor of the store. -/
theorem sigSKeep_fence (b : Ref) (s : Spot) : SigSKeep (Core.fence b s) := by
  unfold Core.fence Core.active
  refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_stream _ _))) fun ep => ?_
  refine sigSKeep_bind (sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_attr _ _)))
    fun _ => sigSKeep_bind (sigSKeep_ite _ (sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_status _))
      fun _ => sigSKeep_of_sigKeep (sigKeep_of_still (still_pure _)))
      (sigSKeep_of_sigKeep (sigKeep_of_still (still_pure _)))) fun _ =>
      sigSKeep_ite _ (sigSKeep_of_sigKeep (sigKeep_of_still still_raise))
        (sigSKeep_of_sigKeep (sigKeep_of_still (still_pure _)))) fun _ => ?_
  refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_attr _ _))) fun _ => ?_
  refine sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_ite _ (still_pure _)
    (still_bind (still_attr _ _) fun _ => still_pure _)))) fun _ => ?_
  refine sigSKeep_ite _ (sigSKeep_of_sigKeep (sigKeep_of_still still_raise)) ?_
  refine sigSKeep_bind (sigSKeep_step _ ?_) fun _ => sigSKeep_of_sigKeep (sigKeep_of_still (still_pure _))
  exact sigSKeep_bind (sigSKeep_of_sigKeep (sigKeep_of_still (still_ask _ _))) fun _ =>
    sigSKeep_bind (sigSKeep_setDev _ _ fun _ => rfl) fun _ =>
      sigSKeep_of_sigKeep (sigKeep_of_still (still_pure _))

theorem bySigS_starts_ctl : BySigS (fun w => StartsWithinCap w.ctl.a w) := fun w v h => by
  simp only [sigS,Prod.mk.injEq] at h
  obtain ⟨h1,h2,h3⟩ := h
  simp only
  rw [h1,startsWithinCap_iff,startsWithinCap_iff]
  have hc := congrFun h2 v.ctl.a
  have hs := congrFun h3 v.ctl.a
  simp only [Prod.mk.injEq] at hc
  constructor
  · intro H d hd
    have e : (v.store v.ctl.a).map (·.dev.starts) = some d.starts := by
      cases hv : v.store v.ctl.a <;> rw [hv] at hd <;> simp at hd
      subst hd; rfl
    rw [← hs] at e
    rcases hw : w.store v.ctl.a with _ | t <;> rw [hw] at e <;> simp at e
    have := H t.dev (by rw [hw]; rfl)
    rw [← hc.2]
    omega
  · intro H d hd
    have e : (w.store v.ctl.a).map (·.dev.starts) = some d.starts := by
      cases hv : w.store v.ctl.a <;> rw [hv] at hd <;> simp at hd
      subst hd; rfl
    rw [hs] at e
    rcases hw : v.store v.ctl.a with _ | t <;> rw [hw] at e <;> simp at e
    have := H t.dev (by rw [hw]; rfl)
    rw [hc.2]
    omega

theorem bySigS_and {Φ Ψ : World → Prop} (h₁ : BySigS Φ) (h₂ : BySigS Ψ) :
    BySigS (fun w => Φ w ∧ Ψ w) :=
  fun w v h => and_congr (h₁ w v h) (h₂ w v h)

theorem bySigS_ctl {α : Type} (f : Control → α) (a : α) : BySigS (fun w => f w.ctl = a) :=
  fun w v h => by
    simp only [sigS,Prod.mk.injEq] at h
    simp only
    rw [h.1]

theorem still_samePosition (p : Loose Position) (s : Option Spot) : Still (samePosition p s) := by
  unfold samePosition
  split
  · exact still_ite _ (still_pure _) still_raise
  · exact still_raise

/-- Both programs start with the same step, after which a condition holds that the step
establishes on its successful runs. -/
theorem eqOn_bind_ok {α β : Type} {P Q : World → Prop} {m : M α} {F G : α → M β}
    (hq : OkInto P Q m) (h : ∀ a, EqOn Q (F a) (G a)) : EqOn P (m >>= F) (m >>= G) :=
  eqOn_bind_map (Q := Q) id (by rw [id_map]; exact eqOn_of_eq rfl) hq h

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
