import Python.Kept
import HostLogic
set_option autoImplicit false

/-!
`Endpoint.step` runs its body only on a handle that is fresh for its store: the generation and
the mark of the store equal those of the handle, and the anchor file holds the identity and the
mark of the handle (`Fresh` of `HostLogic.lean`). The body may use that (`eqOn_step_fresh`).

`CapFits r w`: if the handle `r` is opened (its identity is not 0) and fresh for its store, the
start counter of that store is within the start cap of the handle. Unlike `StartsWithinCap` of
`Python.Worlds`, it says nothing about a handle that no longer matches its store.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- A successful read of the store row returns the row in the world. -/
theorem okPost_row (P : World → Prop) (r : Ref) :
    OkPost P (fun s w => w.store r = some s) (Sql.row r) := by
  intro e w s e' w' _ hr
  unfold Sql.row find access at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [reduceCtorEq,Prod.mk.injEq,false_and] at hr
  rcases hs : w.store r with _ | t <;> simp [hs] at hr
  obtain ⟨rfl,_,rfl⟩ := hr
  exact hs

/-- A successful read of the generation of a store returns the generation of the row. -/
theorem okPost_generation (P : World → Prop) (r : Ref) :
    OkPost P (fun g w => ∃ s, w.store r = some s ∧ s.generation = g) (Sql.generation r) := by
  intro e w g e' w' hw hr
  unfold Sql.generation at hr
  rw [bind_run] at hr
  rcases h : Sql.row r e w with ⟨x,e₁,w₁⟩
  rw [h] at hr
  cases x with
  | ok s =>
    have := okPost_row P r e w s e₁ w₁ hw h
    simp only [pure_run,Prod.mk.injEq,Res.ok.injEq] at hr
    obtain ⟨rfl,_,rfl⟩ := hr
    exact ⟨s,this,rfl⟩
  | raised => cases hr
  | died => cases hr

/-- A successful read of the mark of a store returns the mark of the row. -/
theorem okPost_mark (P : World → Prop) (r : Ref) :
    OkPost P (fun g w => ∃ s, w.store r = some s ∧ s.mark = g) (Sql.mark r) := by
  intro e w g e' w' hw hr
  unfold Sql.mark at hr
  rw [bind_run] at hr
  rcases h : Sql.row r e w with ⟨x,e₁,w₁⟩
  rw [h] at hr
  cases x with
  | ok s =>
    have := okPost_row P r e w s e₁ w₁ hw h
    simp only [pure_run,Prod.mk.injEq,Res.ok.injEq] at hr
    obtain ⟨rfl,_,rfl⟩ := hr
    exact ⟨s,this,rfl⟩
  | raised => cases hr
  | died => cases hr

/-- A read of the handle returns the field of the handle in the world. -/
theorem okPost_attr {α : Type} (P : World → Prop) (r : Ref) (f : Handle → α) :
    OkPost P (fun a w => f (w.handle r) = a) (attr r f) := by
  intro e w a e' w' _ hr
  simp only [attr,memory,Prod.mk.injEq,Res.ok.injEq] at hr
  obtain ⟨rfl,_,rfl⟩ := hr
  rfl

/-- A successful read of the anchor returns a mark that the anchor file holds together with the
identity of the handle. -/
theorem okPost_anchored (P : World → Prop) (r : Ref) :
    OkPost P (fun n w => w.anchor r = some ((w.handle r).identity,n)) (Endpoint.anchored r) := by
  intro e w n e' w' _ hr
  unfold Endpoint.anchored readMark find access at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [reduceCtorEq,Prod.mk.injEq,false_and] at hr
  rcases ha : w.anchor r with _ | ⟨i,m⟩ <;> simp [ha] at hr
  by_cases hi : i = (w.handle r).identity <;> simp [hi] at hr
  obtain ⟨rfl,_,rfl⟩ := hr
  rw [ha,hi]

/-- A test whose two branches agree, each under its own outcome of the test. -/
theorem eqOn_ite_hyp {α : Type} {P : World → Prop} (c : Prop) [Decidable c] {a a' b b' : M α}
    (h₁ : c → EqOn P a a') (h₂ : ¬c → EqOn P b b') :
    EqOn P (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · simp only [hc]; exact h₁ hc
  · simp only [hc]; exact h₂ hc

/-- The body of a step runs only where the handle is fresh for its store: two bodies that agree
on the worlds of `P` where the handle `r` is fresh for some store give steps that agree on `P`. -/
theorem eqOn_step_fresh {α : Type} {P : World → Prop} (r : Ref) {b₁ b₂ : M α}
    (h : EqOn (fun w => P w ∧ ∃ s, Fresh w r s) b₁ b₂) :
    EqOn P (Endpoint.step r b₁) (Endpoint.step r b₂) := by
  unfold Endpoint.step
  refine eqOn_bind_left _ (eqOn_transaction _ ?_)
  refine eqOn_bind_post (still_generation r) (okPost_generation _ r) fun g => ?_
  refine eqOn_bind_post (still_attr _ _) (okPost_attr _ r _) fun t7 => ?_
  refine eqOn_ite_hyp _ (fun _ => eqOn_of_eq rfl) fun hg => ?_
  refine eqOn_bind_post (still_mark r) (okPost_mark _ r) fun stored => ?_
  refine eqOn_bind_post (still_attr _ _) (okPost_attr _ r _) fun t9 => ?_
  by_cases hm : stored ≠ t9
  · simp only [ne_eq,hm,not_false_eq_true,decide_true,↓reduceIte,pure_bind]
    exact eqOn_of_eq rfl
  · simp only [ne_eq,Decidable.not_not] at hm
    subst hm
    simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,bind_assoc]
    refine eqOn_bind_post (still_anchored r) (okPost_anchored _ r) fun t10 => ?_
    refine eqOn_bind_post (still_attr _ _) (okPost_attr _ r _) fun t11 => ?_
    simp only [pure_bind]
    refine eqOn_ite_hyp _ (fun _ => eqOn_of_eq rfl) fun ht => ?_
    refine eqOn_bind_right (still_row r) fun _ => ?_
    refine eqOn_bind_left _ (eqOn_weaken ?_ h)
    intro w hw
    obtain ⟨⟨⟨⟨⟨⟨hP,s,hs,hsg⟩,hg7⟩,s',hs',hsm⟩,hm9⟩,ha⟩,hm11⟩ := hw
    rw [hs] at hs'
    cases hs'
    refine ⟨hP,s,⟨hs,?_,?_,?_⟩⟩
    · simp only [decide_eq_true_eq,ne_eq,Decidable.not_not] at hg
      rw [hsg,hg,← hg7]
    · rw [hsm,← hm9]
    · simp only [decide_eq_true_eq,Decidable.not_not] at ht
      rw [ha,ht,← hm11]

/-- The start counter of the store of `r` is within the start cap of the handle `r`, if the
handle is opened (its identity is not 0) and fresh for that store. -/
def CapFits (r : Ref) (w : World) : Prop :=
  ∀ s, Fresh w r s → (w.handle r).identity ≠ 0 → s.dev.starts ≤ (w.handle r).startCap

/-- `CapFits` is not vacuous: an opened handle with start cap 0, fresh for a store that has made
one start, violates it. -/
example (w : World) (r : Ref) (s : Store) (f : Fresh w r s) (hid : (w.handle r).identity = 1)
    (hc : (w.handle r).startCap = 0) (hs : s.dev.starts = 1) : ¬ CapFits r w := by
  intro h
  have := h s f (by rw [hid]; decide)
  rw [hc,hs] at this
  exact absurd this (by decide)

/-- A handle of Alice that is opened, fits its cap and is fresh for its store satisfies
`StartsWithinCap`: its store is the one it is fresh for. -/
theorem startsWithin_of_fresh {r : Ref} {w : World}
    (h : (RoleIs r .alice w ∧ (w.handle r).identity ≠ 0 ∧ CapFits r w) ∧ ∃ s, Fresh w r s) :
    StartsWithinCap r w := by
  obtain ⟨⟨_,hid,hc⟩,s,hf⟩ := h
  intro s' hs'
  rw [hf.here] at hs'
  cases hs'
  exact hc s hf hid

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
