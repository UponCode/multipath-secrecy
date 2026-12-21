import Python.FreshStep
set_option autoImplicit false

/-!
What the operations around `Core.status` keep of the files and memory that `CapFits` reads.

* `Keeps K m`: every successful run of `m` relates its first and last world by `K`.
* `HKeep m`: every successful run keeps the device stores, the handles, the anchors and the
  controller memory (`hsig`). The policy, the site ledger and the staged files may change.
  The site and policy writes, `witness`, `Policy.edit`, `Controller.floor` and `identities`
  keep it.
* `StepFrame q`: what `Endpoint.step q X` keeps when its body keeps it: the store, handle and
  anchor of every other reference, the device of every store, the identity and the start cap of
  every handle, and the controller memory.
* `step_ok_fresh`: a step that succeeds started on a handle that is fresh for its store.
* Hence a step whose body keeps `StepFrame q`, and `Core.status`, keep `∀ r, CapFits r w` on
  successful runs, with the first handle of the controller staying opened (`ctlInv_status`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-! ### Relations kept by successful runs -/

/-- Every successful run from `w` ends in a world `v` with `K w v`. -/
def Keeps {α : Type} (K : World → World → Prop) (m : M α) : Prop :=
  ∀ e w a e' w', m e w = (.ok a,e',w') → K w w'

/-- A reflexive and transitive relation between worlds. -/
structure IsPre (K : World → World → Prop) : Prop where
  refl : ∀ w, K w w
  trans : ∀ {u v w}, K u v → K v w → K u w

theorem keeps_of_still {α : Type} {K : World → World → Prop} (hK : IsPre K) {m : M α}
    (hm : Still m) : Keeps K m := by
  intro e w a e' w' hr
  have hs := hm e w
  rw [hr] at hs
  simp only at hs
  subst hs
  exact hK.refl _

theorem keeps_bind {α β : Type} {K : World → World → Prop} (hK : IsPre K) {m : M α}
    {f : α → M β} (hm : Keeps K m) (hf : ∀ a, Keeps K (f a)) : Keeps K (m >>= f) := by
  intro e w b e' w' hr
  rw [bind_run] at hr
  rcases h : m e w with ⟨r,e₁,w₁⟩
  rw [h] at hr
  cases r with
  | ok a => exact hK.trans (hm e w a e₁ w₁ h) (hf a e₁ w₁ b e' w' hr)
  | raised => cases hr
  | died => cases hr

/-- A bind whose two parts keep two relations keeps any relation that contains their
composition. -/
theorem keeps_bind' {α β : Type} {K₁ K₂ K₃ : World → World → Prop} {m : M α} {f : α → M β}
    (hm : Keeps K₁ m) (hf : ∀ a, Keeps K₂ (f a)) (ht : ∀ u v w, K₁ u v → K₂ v w → K₃ u w) :
    Keeps K₃ (m >>= f) := by
  intro e w b e' w' hr
  rw [bind_run] at hr
  rcases h : m e w with ⟨r,e₁,w₁⟩
  rw [h] at hr
  cases r with
  | ok a => exact ht _ _ _ (hm e w a e₁ w₁ h) (hf a e₁ w₁ b e' w' hr)
  | raised => cases hr
  | died => cases hr

theorem keeps_ite {α : Type} {K : World → World → Prop} (c : Prop) [Decidable c] {a b : M α}
    (ha : Keeps K a) (hb : Keeps K b) : Keeps K (if c then a else b) := by
  by_cases hc : c
  · simp only [hc]; exact ha
  · simp only [hc]; exact hb

theorem keeps_raise {α : Type} {K : World → World → Prop} : Keeps K (raise : M α) := by
  intro e w a e' w' hr
  rw [raise_run] at hr
  simp at hr

theorem keeps_transaction {α : Type} {K : World → World → Prop} (p : Part) {b : M α}
    (hb : Keeps K b) : Keeps K (transaction p b) := by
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

theorem keeps_access {α : Type} {K : World → World → Prop} (f : World → Option (α × World))
    (hf : ∀ w a v, f w = some (a,v) → K w v) : Keeps K (access f) := by
  intro e w a e' w' hr
  unfold access at hr
  rcases hfe : e.fault with ⟨k,e₁⟩
  rw [hfe] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases h : f w with _ | ⟨b,v⟩ <;> rw [h] at hr <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hf w b v h

theorem keeps_connection {α : Type} {K : World → World → Prop} (hK : IsPre K) {b : M α}
    (hb : Keeps K b) : Keeps K (connection b) :=
  keeps_bind hK (keeps_of_still hK (still_look _)) fun _ => hb

/-! ### Stores, handles, anchors and the controller memory unchanged -/

/-- The device stores, the handles, the anchors and the controller memory of a world. -/
def hsig (w : World) :
    (Ref → Option Store) × (Ref → Handle) × (Ref → Option (Nat × Nat)) × Control :=
  (w.store,w.handle,w.anchor,w.ctl)

/-- `hsig` is the same before and after. -/
def HRel (w v : World) : Prop := hsig v = hsig w

/-- Every successful run keeps `hsig`. The policy, the site ledger and the staged files may
change. -/
def HKeep {α : Type} (m : M α) : Prop := Keeps HRel m

theorem hRel_pre : IsPre HRel := ⟨fun _ => rfl,fun h₁ h₂ => h₂.trans h₁⟩

theorem hKeep_of_still {α : Type} {m : M α} (hm : Still m) : HKeep m := keeps_of_still hRel_pre hm

theorem hKeep_bind {α β : Type} {m : M α} {f : α → M β} (hm : HKeep m) (hf : ∀ a, HKeep (f a)) :
    HKeep (m >>= f) := keeps_bind hRel_pre hm hf

theorem hKeep_ite {α : Type} (c : Prop) [Decidable c] {a b : M α} (ha : HKeep a) (hb : HKeep b) :
    HKeep (if c then a else b) := keeps_ite c ha hb

theorem hKeep_transaction {α : Type} (p : Part) {b : M α} (hb : HKeep b) :
    HKeep (transaction p b) := keeps_transaction p hb

theorem hKeep_connection {α : Type} {b : M α} (hb : HKeep b) : HKeep (connection b) :=
  keeps_connection hRel_pre hb

theorem hKeep_site_edit (pair : Nat) (f : SiteRow → SiteRow) : HKeep (Site.edit pair f) :=
  keeps_access _ fun w a v h => by cases h; rfl

theorem hKeep_site_spend (pair epoch : Nat) (names : List Nat) :
    HKeep (Site.spend pair epoch names) := by
  apply keeps_access
  intro w a v h
  unfold Site.spend at h
  rcases hs : w.site with _ | s <;> rw [hs] at h
  · cases h
  · simp only [Option.bind] at h
    by_cases hp : s.pair = pair <;> simp only [hp,↓reduceIte,reduceCtorEq] at h
    rcases hc : Commit.insertAll s.spent (names.map (epoch,·)) with _ | rows <;> rw [hc] at h
    · cases h
    · simp only [Option.map,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      rfl

theorem hKeep_policy_edit (f : Policy → Policy) : HKeep (Policy.edit f) := by
  apply keeps_access
  intro w a v h
  rcases hp : w.policy with _ | p <;> rw [hp] at h <;> simp at h
  obtain ⟨_,rfl⟩ := h
  rfl

/-- Keeping `hsig`, by the structure of a program. -/
syntax "h_keep" : tactic
macro_rules
  | `(tactic| h_keep) => `(tactic| first
    | (apply hKeep_of_still; still)
    | with_reducible exact hKeep_site_edit _ _ | with_reducible exact hKeep_site_spend _ _ _
    | with_reducible exact hKeep_policy_edit _
    | (with_reducible refine hKeep_connection ?_; h_keep)
    | (with_reducible refine hKeep_transaction _ ?_; h_keep)
    | ((with_reducible refine hKeep_bind ?_ fun _ => ?_) <;> h_keep)
    | ((with_reducible refine hKeep_ite _ ?_ ?_) <;> h_keep)
    | (split <;> h_keep))

theorem hKeep_witness (pair epoch serial : Nat) (marks : Nat × Nat) (publish revoke : Bool)
    (owner : Nat) (claim : Bool) (expected : List Nat) (successor : Nat) (names : List Nat)
    (label : Option Nat) :
    HKeep (witness pair epoch serial marks publish revoke owner claim expected successor names label) := by
  unfold witness Site.read
  h_keep

theorem hKeep_floor : HKeep Controller.floor := hKeep_of_still still_floor

theorem hKeep_identities (a b : Ref) (label depth : Nat) : HKeep (identities a b label depth) :=
  hKeep_of_still (still_identities a b label depth)

/-- A condition that reads only `hsig`. -/
def HBy (Φ : World → Prop) : Prop := ∀ w v, hsig w = hsig v → (Φ w ↔ Φ v)

theorem okInto_of_hKeep {α : Type} {Φ : World → Prop} {m : M α} (hm : HKeep m) (hΦ : HBy Φ) :
    OkInto Φ Φ m := fun e w a e' w' hw hr => (hΦ w' w (hm e w a e' w' hr)).2 hw

/-- A step that keeps `hsig` on the side that is followed; what `P` says stays true. -/
theorem eqOn_bind_hkeep {α β : Type} {P : World → Prop} {m₁ m₂ : M α} {F G : α → M β}
    (h : EqOn P m₁ m₂) (hm : HKeep m₁) (hP : HBy P) (hk : ∀ a, EqOn P (F a) (G a)) :
    EqOn P (m₁ >>= F) (m₂ >>= G) :=
  eqOn_bind_map (Q := P) id (by simpa using h) (okInto_of_hKeep hm hP) hk

theorem hsig_parts {w v : World} (h : hsig w = hsig v) :
    w.store = v.store ∧ w.handle = v.handle ∧ w.anchor = v.anchor ∧ w.ctl = v.ctl := by
  simp only [hsig,Prod.mk.injEq] at h
  exact h

/-- Freshness of a handle reads only its store, its handle and its anchor. -/
theorem fresh_congr {w v : World} {r : Ref} (hs : v.store r = w.store r)
    (hh : v.handle r = w.handle r) (ha : v.anchor r = w.anchor r) (s : Store) :
    Fresh v r s ↔ Fresh w r s := by
  constructor
  · intro f
    exact ⟨by rw [← hs]; exact f.here,by rw [← hh]; exact f.generation,
      by rw [← hh]; exact f.mark,by rw [← ha,← hh]; exact f.anchor⟩
  · intro f
    exact ⟨by rw [hs]; exact f.here,by rw [hh]; exact f.generation,
      by rw [hh]; exact f.mark,by rw [ha,hh]; exact f.anchor⟩

theorem capFits_congr {w v : World} {r : Ref} (hs : v.store r = w.store r)
    (hh : v.handle r = w.handle r) (ha : v.anchor r = w.anchor r) : CapFits r v ↔ CapFits r w := by
  unfold CapFits
  rw [hh]
  exact forall_congr' fun s => by rw [fresh_congr hs hh ha s]

theorem hBy_and {Φ Ψ : World → Prop} (h₁ : HBy Φ) (h₂ : HBy Ψ) : HBy (fun w => Φ w ∧ Ψ w) :=
  fun w v h => and_congr (h₁ w v h) (h₂ w v h)

theorem hBy_ctl {α : Type} (f : Control → α) (a : α) : HBy (fun w => f w.ctl = a) :=
  fun w v h => by simp only; rw [(hsig_parts h).2.2.2]

theorem hBy_role (r : Ref) (ρ : Role) : HBy (RoleIs r ρ) :=
  fun w v h => by unfold RoleIs; rw [(hsig_parts h).2.1]

theorem hBy_identity (r : Ref) : HBy (fun w => (w.handle r).identity ≠ 0) :=
  fun w v h => by simp only; rw [(hsig_parts h).2.1]

theorem hBy_capFits (r : Ref) : HBy (CapFits r) := fun w v h => by
  obtain ⟨hs,hh,ha,_⟩ := hsig_parts h
  exact capFits_congr (congrFun hs r) (congrFun hh r) (congrFun ha r)

theorem hBy_capFits_all : HBy (fun w => ∀ r, CapFits r w) :=
  fun w v h => forall_congr' fun r => hBy_capFits r w v h

theorem hBy_ctlInv : HBy (fun w => (w.handle w.ctl.a).identity ≠ 0 ∧ ∀ r, CapFits r w) :=
  hBy_and (fun w v h => by rw [(hsig_parts h).2.1,(hsig_parts h).2.2.2])
    hBy_capFits_all

syntax "by_h" : tactic
macro_rules
  | `(tactic| by_h) => `(tactic| first
    | exact hBy_capFits_all | exact hBy_ctl _ _ | exact hBy_role _ _ | exact hBy_identity _
    | exact hBy_capFits _ | exact hBy_ctlInv
    | (apply hBy_and <;> by_h))

/-! ### What a step keeps -/

/-- What a step on `q` keeps when its body keeps it: the store, the handle and the anchor of
every other reference, the device of every store, the identity and the start cap of every
handle, and the controller memory. -/
def StepFrame (q : Ref) (w v : World) : Prop :=
  (∀ r, r ≠ q → v.store r = w.store r ∧ v.handle r = w.handle r ∧ v.anchor r = w.anchor r) ∧
  (∀ r, (v.store r).map (·.dev) = (w.store r).map (·.dev)) ∧
  (∀ r, (v.handle r).identity = (w.handle r).identity ∧
    (v.handle r).startCap = (w.handle r).startCap) ∧
  v.ctl = w.ctl

theorem stepFrame_pre (q : Ref) : IsPre (StepFrame q) := by
  refine ⟨fun w => ⟨fun _ _ => ⟨rfl,rfl,rfl⟩,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,rfl⟩,?_⟩
  intro u v w h₁ h₂
  refine ⟨fun r hr => ?_,fun r => (h₂.2.1 r).trans (h₁.2.1 r),fun r => ?_,h₂.2.2.2.trans h₁.2.2.2⟩
  · obtain ⟨a₁,b₁,c₁⟩ := h₁.1 r hr
    obtain ⟨a₂,b₂,c₂⟩ := h₂.1 r hr
    exact ⟨a₂.trans a₁,b₂.trans b₁,c₂.trans c₁⟩
  · exact ⟨(h₂.2.2.1 r).1.trans (h₁.2.2.1 r).1,(h₂.2.2.1 r).2.trans (h₁.2.2.1 r).2⟩

theorem stepFrame_setMark (q : Ref) (n : Nat) : Keeps (StepFrame q) (Sql.setMark q n) := by
  apply keeps_access
  intro w a v h
  rcases hs : w.store q with _ | s <;> rw [hs] at h <;> simp at h
  obtain ⟨_,rfl⟩ := h
  refine ⟨fun r hr => ⟨?_,rfl,rfl⟩,fun r => ?_,fun _ => ⟨rfl,rfl⟩,rfl⟩
  · simp [put,hr]
  · by_cases hr : r = q
    · subst hr; simp [hs]
    · simp [put,hr]

theorem stepFrame_setAttr_mark (q : Ref) :
    Keeps (StepFrame q) (setAttr q fun h => {h with mark := h.mark + 1}) := by
  intro e w a e' w' hr
  simp only [setAttr,memory,Prod.mk.injEq] at hr
  obtain ⟨_,_,rfl⟩ := hr
  refine ⟨fun r hr => ⟨rfl,?_,rfl⟩,fun _ => rfl,fun r => ?_,rfl⟩
  · simp [put,hr]
  · by_cases hq : r = q
    · subst hq; simp
    · simp [put,hq]

theorem stepFrame_publishMark (q : Ref) : Keeps (StepFrame q) (publishMark q) := by
  intro e w a e' w' hr
  unfold publishMark replace at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [reduceCtorEq,Prod.mk.injEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  refine ⟨fun r hr => ⟨rfl,rfl,?_⟩,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,rfl⟩
  simp [put,hr]

/-- A step whose body keeps `StepFrame q` keeps it. -/
theorem stepFrame_step {α : Type} (q : Ref) {X : M α} (hX : Keeps (StepFrame q) X) :
    Keeps (StepFrame q) (Endpoint.step q X) := by
  have hK := stepFrame_pre q
  unfold Endpoint.step Endpoint.writeAnchor
  refine keeps_bind hK (keeps_transaction _ ?_) fun c => ?_
  · refine keeps_bind hK (keeps_of_still hK (still_generation q)) fun _ => ?_
    refine keeps_bind hK (keeps_of_still hK (still_attr _ _)) fun _ => ?_
    refine keeps_ite _ (keeps_of_still hK still_raise) ?_
    refine keeps_bind hK (keeps_of_still hK (still_mark q)) fun _ => ?_
    refine keeps_bind hK (keeps_of_still hK (still_attr _ _)) fun _ => ?_
    refine keeps_bind hK (keeps_of_still hK (still_ite _ (still_pure _)
      (still_bind (still_anchored q) fun _ => still_bind (still_attr _ _) fun _ => still_pure _))) fun _ => ?_
    refine keeps_ite _ (keeps_of_still hK still_raise) ?_
    refine keeps_bind hK (keeps_of_still hK (still_row q)) fun _ => ?_
    refine keeps_bind hK hX fun _ => ?_
    refine keeps_bind hK (keeps_of_still hK (still_changed q _)) fun _ => ?_
    refine keeps_bind hK (keeps_ite _ ?_ (keeps_of_still hK (still_pure _))) fun _ =>
      keeps_of_still hK (still_pure _)
    exact keeps_bind hK (keeps_of_still hK (still_attr _ _)) fun _ =>
      keeps_bind hK (stepFrame_setMark q _) fun _ => keeps_of_still hK (still_pure _)
  · obtain ⟨c,o⟩ := c
    refine keeps_bind hK (keeps_ite _ ?_ (keeps_of_still hK (still_pure _))) fun _ =>
      keeps_of_still hK (still_pure _)
    exact keeps_bind hK (stepFrame_setAttr_mark q) fun _ =>
      keeps_bind hK (keeps_bind hK (stepFrame_publishMark q) fun _ => keeps_of_still hK (still_pure _))
        fun _ => keeps_of_still hK (still_pure _)

/-- A step whose body always raises never succeeds. -/
theorem step_raise_noOk {α : Type} (q : Ref) :
    Keeps (fun _ _ => False) (Endpoint.step q (raise : M α)) := by
  have T : ∀ {β : Type} (m : M β), Keeps (fun _ _ => True) m := fun _ _ _ _ _ _ _ => trivial
  unfold Endpoint.step
  refine keeps_bind' (K₂ := fun _ _ => True) (keeps_transaction _ ?_) (fun _ => T _)
    (fun _ _ _ h _ => h)
  refine keeps_bind' (K₂ := fun _ _ => False) (T _) (fun _ => ?_) (fun _ _ _ _ h => h)
  refine keeps_bind' (K₂ := fun _ _ => False) (T _) (fun _ => ?_) (fun _ _ _ _ h => h)
  refine keeps_ite _ keeps_raise ?_
  refine keeps_bind' (K₂ := fun _ _ => False) (T _) (fun _ => ?_) (fun _ _ _ _ h => h)
  refine keeps_bind' (K₂ := fun _ _ => False) (T _) (fun _ => ?_) (fun _ _ _ _ h => h)
  refine keeps_bind' (K₂ := fun _ _ => False) (T _) (fun _ => ?_) (fun _ _ _ _ h => h)
  refine keeps_ite _ keeps_raise ?_
  refine keeps_bind' (K₂ := fun _ _ => False) (T _) (fun _ => ?_) (fun _ _ _ _ h => h)
  exact keeps_bind' (K₂ := fun _ _ => True) keeps_raise (fun _ => T _) (fun _ _ _ h _ => h)

/-- A step that succeeds started on a handle that is fresh for its store: the body runs only
there, and a step whose body raises never succeeds. -/
theorem step_ok_fresh {α : Type} (q : Ref) (X : M α) (e : Env) (w : World) (a : α) (e' : Env)
    (w' : World) (h : Endpoint.step q X e w = (.ok a,e',w')) : ∃ s, Fresh w q s := by
  refine Classical.byContradiction fun hn => ?_
  have hq : Endpoint.step q X e w = Endpoint.step q (raise : M α) e w :=
    eqOn_step_fresh (P := fun w => ¬∃ s, Fresh w q s) q (b₁ := X) (b₂ := raise)
      (fun _ _ hw => absurd hw.2 hw.1) e w hn
  rw [h] at hq
  exact step_raise_noOk q e w a e' w' hq.symm

/-- If every handle satisfies `CapFits` in `w`, the handle `q` is fresh for its store in `w`, and
`v` is related to `w` by `StepFrame q`, then every handle satisfies `CapFits` in `v`. -/
theorem capFits_of_frame {q : Ref} {w v : World} {s₀ : Store} (k : StepFrame q w v)
    (f₀ : Fresh w q s₀) (hw : ∀ r, CapFits r w) : ∀ r, CapFits r v := by
  intro r
  by_cases hr : r = q
  · subst hr
    intro s f hid
    have hd := k.2.1 r
    rw [f.here,f₀.here] at hd
    simp only [Option.map_some,Option.some.injEq] at hd
    rw [hd,(k.2.2.1 r).2]
    exact hw r s₀ f₀ (by rw [← (k.2.2.1 r).1]; exact hid)
  · obtain ⟨hs,hh,ha⟩ := k.1 r hr
    exact (capFits_congr hs hh ha).2 (hw r)

/-- A step on `q` whose body keeps `StepFrame q` keeps `CapFits` for every handle: on every
successful run from a world where every handle satisfies it, every handle satisfies it in the
final world. -/
theorem capFits_step {α : Type} (q : Ref) {X : M α} (hX : Keeps (StepFrame q) X) :
    OkInto (fun w => ∀ r, CapFits r w) (fun w => ∀ r, CapFits r w) (Endpoint.step q X) := by
  intro e w a e' w' hw hr
  obtain ⟨s₀,f₀⟩ := step_ok_fresh q X e w a e' w' hr
  exact capFits_of_frame (stepFrame_step q hX e w a e' w' hr) f₀ hw

theorem okInto_ctlInv_of {α : Type} {q : Ref} {m : M α} (hk : Keeps (StepFrame q) m)
    (hc : OkInto (fun w => ∀ r, CapFits r w) (fun w => ∀ r, CapFits r w) m) :
    OkInto (fun w => (w.handle w.ctl.a).identity ≠ 0 ∧ ∀ r, CapFits r w)
      (fun w => (w.handle w.ctl.a).identity ≠ 0 ∧ ∀ r, CapFits r w) m := by
  intro e w x e' w' hw hr
  have k := hk e w x e' w' hr
  refine ⟨?_,hc e w x e' w' hw.2 hr⟩
  rw [k.2.2.2,(k.2.2.1 _).1]
  exact hw.1

theorem stepFrame_status (q : Ref) : Keeps (StepFrame q) (Core.status q) := by
  unfold Core.status
  refine keeps_bind (stepFrame_pre q) (stepFrame_step q ?_) fun x => keeps_of_still (stepFrame_pre q) ?_
  · exact keeps_of_still (stepFrame_pre q) (by still)
  · split
    still

theorem capFits_status (q : Ref) :
    OkInto (fun w => ∀ r, CapFits r w) (fun w => ∀ r, CapFits r w) (Core.status q) := by
  unfold Core.status
  refine okInto_bind (capFits_step q ?_) fun x => okInto_of_still ?_
  · exact keeps_of_still (stepFrame_pre q) (by still)
  · split
    still

theorem ctlInv_status (q : Ref) :
    OkInto (fun w => (w.handle w.ctl.a).identity ≠ 0 ∧ ∀ r, CapFits r w)
      (fun w => (w.handle w.ctl.a).identity ≠ 0 ∧ ∀ r, CapFits r w) (Core.status q) :=
  okInto_ctlInv_of (stepFrame_status q) (capFits_status q)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
