import Python.KeepStarts
set_option autoImplicit false

/-!
What `Controller._publish` reads before it calls `self._floor()`: the policy row, and the pair and
the epoch in the controller memory. Python calls `self._floor()` only when the row agrees with
them and with the serial (`PolicyAgrees`); the translation calls `Controller.floor` before the
test. The two agree on the worlds where the row agrees. This module shows that the steps that
`settle` and `__init__` take before `_publish` keep the row and the two fields (`PolKeep`), and that
`_authorize` makes the row agree with the serial of the request.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- The policy row, if there is one, agrees with the controller memory and the serial: the first
two tests of `_publish` (`row[0] != self._pair`, `row[3:6] != (self._depth, serial, 0)`) are
false. With no row the predicate holds, while Python's `row[0]` raises. -/
def PolicyAgrees (serial : Nat) (w : World) : Prop :=
  ∀ p, w.policy = some p →
    p.pair = w.ctl.pair ∧ p.epoch = w.ctl.depth ∧ p.serial = serial ∧ p.revoked = false

/-- The part of a world that `PolicyAgrees` reads. -/
def polSig (w : World) : Option Policy × Nat × Nat := (w.policy, w.ctl.pair, w.ctl.depth)

/-- Every successful run keeps `polSig`. -/
def PolKeep {α : Type} (m : M α) : Prop :=
  ∀ e w a e' w', m e w = (.ok a,e',w') → polSig w' = polSig w

theorem okInto_polKeep {α : Type} {m : M α} (h : PolKeep m) (s : Nat) :
    OkInto (PolicyAgrees s) (PolicyAgrees s) m := by
  intro e w a e' w' hw hr p hp
  have := h e w a e' w' hr
  simp only [polSig,Prod.mk.injEq] at this
  obtain ⟨h1,h2,h3⟩ := this
  rw [h2,h3]
  exact hw p (h1 ▸ hp)

theorem polKeep_of_still {α : Type} {m : M α} (hm : Still m) : PolKeep m := by
  intro e w a e' w' hr
  have hs := hm e w
  rw [hr] at hs
  simp only at hs
  rw [hs]

theorem polKeep_bind {α β : Type} {m : M α} {f : α → M β} (hm : PolKeep m)
    (hf : ∀ a, PolKeep (f a)) : PolKeep (m >>= f) := by
  intro e w b e' w' hr
  rw [bind_run] at hr
  rcases h : m e w with ⟨r,e₁,w₁⟩
  rw [h] at hr
  cases r with
  | ok a => rw [hf a e₁ w₁ b e' w' hr,hm e w a e₁ w₁ h]
  | raised => cases hr
  | died => cases hr

theorem polKeep_ite {α : Type} (c : Prop) [Decidable c] {a b : M α} (ha : PolKeep a)
    (hb : PolKeep b) : PolKeep (if c then a else b) := by
  by_cases hc : c
  · simp only [hc]; exact ha
  · simp only [hc]; exact hb

theorem polKeep_transaction {α : Type} (p : Part) {b : M α} (hb : PolKeep b) :
    PolKeep (transaction p b) := by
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

/-- `try: body except BaseException: handler; raise` succeeds only when the body does. -/
theorem polKeep_cleanup {α : Type} {b : M α} (h : M Unit) (hb : PolKeep b) :
    PolKeep (cleanup b h) := by
  intro e w a e' w' hr
  unfold cleanup at hr
  rcases hbr : b e w with ⟨r,e₁,w₁⟩
  rw [hbr] at hr
  cases r with
  | ok x =>
    simp only [Prod.mk.injEq,Res.ok.injEq] at hr
    obtain ⟨rfl,rfl,rfl⟩ := hr
    exact hb e w x e₁ w₁ hbr
  | raised =>
    dsimp only at hr
    rcases hh : h e₁ w₁ with ⟨r2,e2,w2⟩
    rw [hh] at hr
    cases r2 <;> simp at hr
  | died => simp at hr

theorem polKeep_each {α σ : Type} (f : σ → α → M σ) (hf : ∀ s x, PolKeep (f s x)) :
    ∀ (s : σ) (xs : List α), PolKeep (each f s xs)
  | _, [] => polKeep_of_still (still_pure _)
  | s, x :: xs => polKeep_bind (hf s x) fun t => polKeep_each f hf t xs

theorem polKeep_access {α : Type} (f : World → Option (α × World))
    (hf : ∀ w a v, f w = some (a,v) → polSig v = polSig w) : PolKeep (access f) := by
  intro e w a e' w' hr
  unfold access at hr
  rcases hfe : e.fault with ⟨k,e₁⟩
  rw [hfe] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases h : f w with _ | ⟨b,v⟩ <;> rw [h] at hr <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hf w b v h

theorem polKeep_setAttr (r : Ref) (f : Handle → Handle) : PolKeep (setAttr r f) := by
  intro e w a e' w' hr
  simp only [setAttr,memory,Prod.mk.injEq] at hr
  obtain ⟨_,_,rfl⟩ := hr
  rfl

theorem polKeep_exec {α : Type} (r : Ref) (f : Store → Option (α × Store)) :
    PolKeep (Sql.exec r f) := by
  apply polKeep_access
  intro w a v h
  rcases hs : w.store r with _ | s <;> rw [hs] at h
  · cases h
  · dsimp only at h
    rcases hg : f s with _ | ⟨b,t⟩ <;> rw [hg] at h
    · cases h
    · simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      rfl

theorem polKeep_dev {α : Type} (r : Ref) (f : Device → Option (α × Device)) :
    PolKeep (Sql.dev r f) := polKeep_exec _ _

theorem polKeep_setDev (r : Ref) (f : Device → Device) : PolKeep (Sql.setDev r f) := polKeep_dev _ _

theorem polKeep_guarded (r : Ref) (p : Device → Bool) (f : Device → Device) :
    PolKeep (Sql.guarded r p f) := polKeep_dev _ _

theorem polKeep_replace (f : World → World) (hf : ∀ w, polSig (f w) = polSig w) :
    PolKeep (replace f) := by
  intro e w a e' w' hr
  unfold replace at hr
  rcases hfe : e.fault with ⟨k,e₁⟩
  rw [hfe] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hf w

theorem polKeep_durable (f : World → World) (hf : ∀ w, polSig (f w) = polSig w) :
    PolKeep (durable f) := by
  intro e w a e' w' hr
  unfold durable at hr
  rcases hfe : e.fault with ⟨k,e₁⟩
  rw [hfe] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hf w

theorem polKeep_publishMark (r : Ref) : PolKeep (publishMark r) := polKeep_replace _ fun _ => rfl

theorem polKeep_dropStaged (p : Ref) : PolKeep (dropStaged p) :=
  polKeep_bind (polKeep_durable _ fun _ => rfl) fun _ => polKeep_durable _ fun _ => rfl

theorem polKeep_site_edit (pair : Nat) (f : SiteRow → SiteRow) : PolKeep (Site.edit pair f) :=
  polKeep_access _ fun w a v h => by cases h; rfl

theorem polKeep_site_spend (pair epoch : Nat) (names : List Nat) :
    PolKeep (Site.spend pair epoch names) := by
  apply polKeep_access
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

/-- A change of the controller memory that keeps its pair and epoch. -/
theorem polKeep_setSelf (f : Control → Control) (hf : ∀ c, (f c).pair = c.pair ∧ (f c).depth = c.depth) :
    PolKeep (setSelf f) := by
  intro e w a e' w' hr
  simp only [setSelf,memory,Prod.mk.injEq] at hr
  obtain ⟨_,_,rfl⟩ := hr
  simp only [polSig,Prod.mk.injEq,true_and]
  exact hf w.ctl

/-- Keeping `polSig`, by the structure of a program. -/
syntax "pol_keep" : tactic
macro_rules
  | `(tactic| pol_keep) => `(tactic| first
    | (apply polKeep_of_still; still)
    | with_reducible exact polKeep_setAttr _ _ | with_reducible exact polKeep_exec _ _
    | with_reducible exact polKeep_dev _ _ | with_reducible exact polKeep_setDev _ _
    | with_reducible exact polKeep_guarded _ _ _ | with_reducible exact polKeep_publishMark _
    | with_reducible exact polKeep_dropStaged _ | with_reducible exact polKeep_site_edit _ _
    | with_reducible exact polKeep_site_spend _ _ _
    | (with_reducible refine polKeep_transaction _ ?_; pol_keep)
    | (with_reducible refine polKeep_cleanup _ ?_; pol_keep)
    | ((with_reducible refine polKeep_bind ?_ fun _ => ?_) <;> pol_keep)
    | ((with_reducible refine polKeep_ite _ ?_ ?_) <;> pol_keep)
    | (with_reducible refine polKeep_each _ (fun _ _ => ?_) _ _; pol_keep)
    | (split <;> pol_keep))

theorem polKeep_step {α : Type} (q : Ref) {X : M α} (hX : PolKeep X) : PolKeep (Endpoint.step q X) := by
  unfold Endpoint.step Endpoint.writeAnchor Endpoint.anchored Sql.setMark
  refine polKeep_bind (polKeep_transaction _ ?_) fun c => ?_
  · refine polKeep_bind (polKeep_of_still (still_generation q)) fun _ => ?_
    refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
    refine polKeep_ite _ (polKeep_of_still still_raise) ?_
    refine polKeep_bind (polKeep_of_still (still_mark q)) fun _ => ?_
    refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
    refine polKeep_bind (polKeep_of_still (still_ite _ (still_pure _)
      (still_bind (still_find _) fun _ => still_bind (still_attr _ _) fun _ => still_pure _)))
      fun _ => ?_
    refine polKeep_ite _ (polKeep_of_still still_raise) ?_
    refine polKeep_bind (polKeep_of_still (still_row q)) fun _ => ?_
    refine polKeep_bind hX fun _ => ?_
    refine polKeep_bind (polKeep_of_still (still_changed q _)) fun _ => ?_
    pol_keep
  · obtain ⟨c,o⟩ := c
    pol_keep

macro_rules
  | `(tactic| pol_keep) => `(tactic| first
    | (with_reducible refine polKeep_step _ ?_; pol_keep))

theorem polKeep_status (r : Ref) : PolKeep (Core.status r) := by
  unfold Core.status
  pol_keep

theorem polKeep_fence (b : Ref) (s : Spot) : PolKeep (Core.fence b s) := by
  unfold Core.fence Core.active
  refine polKeep_bind (polKeep_of_still (still_stream _ _)) fun _ => ?_
  refine polKeep_bind (polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ =>
    polKeep_bind (polKeep_ite _ (polKeep_bind (polKeep_status _) fun _ =>
      polKeep_of_still (still_pure _)) (polKeep_of_still (still_pure _))) fun _ =>
      polKeep_ite _ (polKeep_of_still still_raise) (polKeep_of_still (still_pure _))) fun _ => ?_
  pol_keep

theorem polKeep_coreSettle (a : Ref) (s : Spot) : PolKeep (Core.settle a s) := by
  unfold Core.settle
  refine polKeep_bind (polKeep_of_still (still_stream _ _)) fun _ => ?_
  refine polKeep_bind (polKeep_bind (polKeep_status _) fun _ => polKeep_of_still (still_pure _))
    fun _ => ?_
  pol_keep

theorem polKeep_witness (pair epoch serial : Nat) (marks : Nat × Nat) (publish revoke : Bool)
    (owner : Nat) (claim : Bool) (expected : List Nat) (successor : Nat) (names : List Nat)
    (label : Option Nat) :
    PolKeep (witness pair epoch serial marks publish revoke owner claim expected successor names label) := by
  unfold witness Site.read connection mayRefuse
  pol_keep

/-- A condition that reads `sig` and `polSig` is kept by a program that keeps both. -/
theorem okInto_sig_pol {α : Type} {P : World → Prop} {m : M α} (hs : SigKeep m) (hp : PolKeep m)
    (hP : ∀ w v, sig v = sig w → polSig v = polSig w → P w → P v) : OkInto P P m :=
  fun e w a e' w' hw hr => hP w w' (hs e w a e' w' hr) (hp e w a e' w' hr) hw

/-- The same with `sigS` in place of `sig`. -/
theorem okInto_sigS_pol {α : Type} {P : World → Prop} {m : M α} (hs : SigSKeep m) (hp : PolKeep m)
    (hP : ∀ w v, sigS v = sigS w → polSig v = polSig w → P w → P v) : OkInto P P m :=
  fun e w a e' w' hw hr => hP w w' (hs e w a e' w' hr) (hp e w a e' w' hr) hw

theorem agrees_polSig {s : Nat} {w v : World} (h : polSig v = polSig w) (hw : PolicyAgrees s w) :
    PolicyAgrees s v := by
  intro p hp
  simp only [polSig,Prod.mk.injEq] at h
  obtain ⟨h1,h2,h3⟩ := h
  rw [h2,h3]
  exact hw p (h1 ▸ hp)

theorem ctl_sig {w v : World} (h : sig v = sig w) : v.ctl = w.ctl := (sig_parts h).1

theorem ctl_sigS {w v : World} (h : sigS v = sigS w) : v.ctl = w.ctl := by
  simp only [sigS,Prod.mk.injEq] at h
  exact h.1

theorem starts_sigS {w v : World} (r : Ref) (h : sigS v = sigS w) (hw : StartsWithinCap r w) :
    StartsWithinCap r v := by
  have hs := congrFun (congrArg (fun x => x.2.2) h) r
  have hc := congrFun (congrArg (fun x => x.2.1) h) r
  simp only [sigS,Prod.mk.injEq] at hs hc
  intro t ht
  rcases hw' : w.store r with _ | u
  · have : (v.store r).map (·.dev.starts) = none := by rw [hs, hw']; rfl
    rw [ht] at this; cases this
  · have e : t.dev.starts = u.dev.starts := by
      have : (v.store r).map (·.dev.starts) = (w.store r).map (·.dev.starts) := hs
      rw [ht,hw'] at this
      exact Option.some.inj this
    rw [e,hc.2]
    exact hw u hw'

/-- `f <$>` on both sides of an agreement. -/
theorem eqOn_map {α β : Type} {P : World → Prop} (f : α → β) {m₁ m₂ : M α} (h : EqOn P m₁ m₂) :
    EqOn P (f <$> m₁) (f <$> m₂) := by
  intro e w hw
  rw [map_run,map_run,h e w hw]

/-- A fact that every world of the condition gives may be used. -/
theorem eqOn_cases {α : Type} {P : World → Prop} {F : Prop} {m₁ m₂ : M α} (h : ∀ w, P w → F)
    (k : F → EqOn P m₁ m₂) : EqOn P m₁ m₂ := fun e w hw => k (h w hw) e w hw

/-- A transaction on both sides whose bodies agree through `g` on the worlds of `P`, followed by
continuations that agree through `g`. -/
theorem eqOn_transaction_bind_congr {α β γ : Type} {P : World → Prop} (p : Part) (x : M α)
    (y : M β) (g : β → α) (k : α → M γ) (k' : β → M γ) (h : EqOn P x (g <$> y))
    (hk : ∀ b, k (g b) = k' b) : EqOn P (transaction p x >>= k) (transaction p y >>= k') := by
  refine eqOn_bind_map (Q := fun _ => True) g ?_ (fun _ _ _ _ _ _ _ => trivial)
    (fun b => eqOn_of_eq (hk b))
  rw [← transaction_map]
  exact eqOn_transaction p h

/-- The read of the policy row: the rest may use that it is the row of the world. -/
theorem okPost_policy_read (P : World → Prop) :
    OkPost P (fun p w => w.policy = some p) Policy.read := by
  intro e w p e' w' _ hr
  have hs := still_policy_read e w
  rw [hr] at hs
  simp only at hs
  subst hs
  unfold Policy.read find access at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases hp : w'.policy with _ | q <;> rw [hp] at hr <;> simp at hr
  rw [hr.1]

variable [Stop] in
@[simp] theorem itemAt_policy_pair (p : Policy) : itemAt 0 (enc p) = pure (enc p.pair) := rfl

variable [Stop] in
theorem slice_policy_epoch (p : Policy) :
    sliceSem (enc p) (enc (3 : Nat)) (enc (6 : Nat)) =
      pure (.tuple [enc p.epoch, enc p.serial, enc p.revoked]) := by
  show sliceSem (.tuple [enc p.pair, enc p.client, enc p.purpose, enc p.epoch, enc p.serial,
    enc p.revoked, enc p.label, enc p.left, enc p.right]) (enc (3 : Nat)) (enc (6 : Nat)) = _
  simp [sliceSem,sliceBound,enc_nat_def]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-! What a successful run establishes, step by step (`OkPost` of `Python.Kept`). -/

theorem okPost_bind {α β : Type} {P : World → Prop} {R : α → World → Prop} {S : β → World → Prop}
    {m : M α} {f : α → M β} (hm : OkPost P R m) (hf : ∀ a, OkPost (R a) S (f a)) :
    OkPost P S (m >>= f) := by
  intro e w b e' w' hw hr
  rw [bind_run] at hr
  rcases h : m e w with ⟨r,e₁,w₁⟩
  rw [h] at hr
  cases r with
  | ok a => exact hf a e₁ w₁ b e' w' (hm e w a e₁ w₁ hw h) hr
  | raised => cases hr
  | died => cases hr

theorem okPost_pure {α : Type} {P : World → Prop} {R : α → World → Prop} (a : α)
    (h : ∀ w, P w → R a w) : OkPost P R (pure a) := by
  intro e w b e' w' hw hr
  simp only [pure_run,Prod.mk.injEq,Res.ok.injEq] at hr
  obtain ⟨rfl,rfl,rfl⟩ := hr
  exact h w hw

theorem okPost_raise {α : Type} {P : World → Prop} {R : α → World → Prop} :
    OkPost P R (raise : M α) := by
  intro e w b e' w' _ hr
  simp [raise_run] at hr

theorem okPost_ite {α : Type} {P : World → Prop} {R : α → World → Prop} (c : Prop) [Decidable c]
    {a b : M α} (ha : c → OkPost P R a) (hb : ¬c → OkPost P R b) :
    OkPost P R (if c then a else b) := by
  by_cases hc : c
  · simp only [hc,↓reduceIte]; exact ha hc
  · simp only [hc,↓reduceIte]; exact hb hc

theorem okPost_weaken {α : Type} {P P' : World → Prop} {R R' : α → World → Prop} {m : M α}
    (hP : ∀ w, P w → P' w) (hR : ∀ a w, R' a w → R a w) (h : OkPost P' R' m) : OkPost P R m :=
  fun e w a e' w' hw hr => hR a w' (h e w a e' w' (hP w hw) hr)

theorem okPost_self {α : Type} {P : World → Prop} (f : Control → α) :
    OkPost P (fun a w => P w ∧ f w.ctl = a) (self? f) := by
  intro e w a e' w' hw hr
  simp only [self?,memory,Prod.mk.injEq,Res.ok.injEq] at hr
  obtain ⟨rfl,_,rfl⟩ := hr
  exact ⟨hw,rfl⟩

theorem okPost_polKeep {α : Type} {P : World → Prop} {m : M α} (hm : PolKeep m)
    (hP : ∀ w v, polSig v = polSig w → P w → P v) : OkPost P (fun _ => P) m :=
  fun e w a e' w' hw hr => hP w w' (hm e w a e' w' hr) hw

theorem okPost_transaction {α : Type} {P : World → Prop} {R : α → World → Prop} (p : Part)
    {b : M α} (hb : OkPost P R b) : OkPost P R (transaction p b) := by
  intro e w a e' w' hw hr
  unfold transaction at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases h : b e₁ w with ⟨r,e₂,w₂⟩
  rw [h] at hr
  cases r <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases hf2 : e₂.fault with ⟨k2,e₃⟩
  rw [hf2] at hr
  cases k2 <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and,Res.ok.injEq] at hr
  obtain ⟨rfl,_,rfl⟩ := hr
  exact hb e₁ w _ e₂ w₂ hw h

theorem okPost_policy_edit {P : World → Prop} (f : Policy → Policy) :
    OkPost P (fun _ v => ∃ w p, P w ∧ w.policy = some p ∧ v = {w with policy := some (f p)})
      (Policy.edit f) := by
  intro e w a e' w' hw hr
  unfold Policy.edit access at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases hp : w.policy with _ | p <;> rw [hp] at hr <;> simp at hr
  exact ⟨w,p,hw,hp,hr.2.symm⟩

/-- The pinned row of `_authorize` after its tests: the policy is the row `p` that it read, the
controller memory has its pair and epoch, and it is not revoked. -/
def Pinned (p : Policy) (w : World) : Prop :=
  w.policy = some p ∧ w.ctl.pair = p.pair ∧ w.ctl.depth = p.epoch ∧ p.revoked = false

theorem pinned_polSig (p : Policy) : ∀ w v, polSig v = polSig w → Pinned p w → Pinned p v := by
  intro w v h hw
  simp only [polSig,Prod.mk.injEq] at h
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨a1,a2,a3,a4⟩ := hw
  exact ⟨h1.trans a1,h2.trans a2,h3.trans a3,a4⟩

/-- `_authorize` leaves the policy row agreeing with the controller memory and with the serial of
the request: it reads the row, refuses unless the row is not revoked and has the controller's pair
and epoch, and sets its serial to the request's. Between the read and the update it calls
`witness` and `status()`, which keep the policy and the controller memory. -/
theorem authorize_agrees (req : Loose Request) :
    OkPost (fun _ => True) (fun _ => PolicyAgrees (serialOf req)) (Controller.authorize req) := by
  unfold Controller.authorize
  refine okPost_bind (okPost_self _) fun t8 => ?_
  refine okPost_ite _ (fun _ => okPost_raise) fun _ => ?_
  refine okPost_transaction _ ?_
  refine okPost_bind (okPost_weaken (fun w h => h) (fun p w h => h)
    (okPost_policy_read (fun w => True ∧ Control.disabled w.ctl = t8))) fun p => ?_
  dsimp only
  refine okPost_bind (R := fun t10 w => w.policy = some p ∧
      (t10 = false → p.revoked = false ∧ w.ctl.pair = p.pair)) ?_ fun t10 => ?_
  · refine okPost_ite _ (fun _ => okPost_pure _ fun w h => ⟨h,by simp⟩) fun hr => ?_
    refine okPost_bind (okPost_self (P := fun w => w.policy = some p) _) fun x => ?_
    refine okPost_pure _ fun w h => ⟨h.1,fun hx => ⟨by simpa using hr,?_⟩⟩
    have := h.2
    simp only [decide_eq_false_iff_not,Classical.not_not] at hx
    rw [this,hx]
  refine okPost_bind (R := fun t12 w => w.policy = some p ∧
      (t12 = false → p.revoked = false ∧ w.ctl.pair = p.pair ∧ w.ctl.depth = p.epoch)) ?_
    fun t12 => ?_
  · refine okPost_ite _ (fun h1 => okPost_pure _ fun w h => ⟨h.1,by simp⟩) fun h1 => ?_
    refine okPost_bind (okPost_self (P := fun w => w.policy = some p ∧
      (t10 = false → p.revoked = false ∧ w.ctl.pair = p.pair)) _) fun x => ?_
    refine okPost_pure _ fun w h => ⟨h.1.1,fun hx => ?_⟩
    have h10 : t10 = false := by simpa using h1
    obtain ⟨a1,a2⟩ := h.1.2 h10
    simp only [decide_eq_false_iff_not,Classical.not_not] at hx
    exact ⟨a1,a2,by rw [h.2,hx]⟩
  refine okPost_bind (R := fun t14 w => w.policy = some p ∧ (t14 = false →
      p.revoked = false ∧ w.ctl.pair = p.pair ∧ w.ctl.depth = p.epoch)) ?_ fun t14 => ?_
  · refine okPost_ite _ (fun _ => okPost_pure _ fun w h => ⟨h.1,by simp⟩) fun h1 => ?_
    have h12 : t12 = false := by simp_all
    exact okPost_weaken (P' := Pinned p) (R' := fun _ => Pinned p)
      (fun w h => ⟨h.1,(h.2 h12).2.1,(h.2 h12).2.2,(h.2 h12).1⟩)
      (fun _ w h => ⟨h.1,fun _ => ⟨h.2.2.2,h.2.1,h.2.2.1⟩⟩)
      (okPost_polKeep (polKeep_bind (polKeep_of_still (still_self _)) fun _ =>
        polKeep_bind (polKeep_of_still (still_self _)) fun _ =>
          polKeep_bind (polKeep_of_still (still_identities _ _ _ _)) fun _ =>
            polKeep_of_still (still_pure _)) (pinned_polSig p))
  refine okPost_ite _ (fun _ => okPost_raise) fun h14 => ?_
  have h14' : t14 = false := by simpa using h14
  refine okPost_weaken (P' := Pinned p) (fun w h => ⟨h.1,(h.2 h14').2.1,(h.2 h14').2.2,(h.2 h14').1⟩)
    (fun a w h => h) ?_
  refine okPost_bind (okPost_polKeep (polKeep_bind (polKeep_of_still still_floor) fun _ =>
    polKeep_bind (polKeep_of_still (still_self _)) fun _ =>
      polKeep_bind (polKeep_of_still (still_self _)) fun _ => polKeep_witness _ _ _ _ _ _ _ _ _ _ _ _)
    (pinned_polSig p)) fun _ => ?_
  refine okPost_bind (okPost_weaken (fun w h => h) (fun _ w h => h.1) (okPost_self (P := Pinned p) _))
    fun a => ?_
  refine okPost_bind (okPost_polKeep (polKeep_status _) (pinned_polSig p)) fun _ => ?_
  refine okPost_bind (okPost_weaken (fun w h => h) (fun _ w h => h.1) (okPost_self (P := Pinned p) _))
    fun b => ?_
  refine okPost_bind (okPost_polKeep (polKeep_status _) (pinned_polSig p)) fun _ => ?_
  refine okPost_bind (okPost_policy_edit _) fun _ => ?_
  refine okPost_pure _ fun v h => ?_
  obtain ⟨w,q,⟨h1,h2,h3,h4⟩,hq,rfl⟩ := h
  have hpq : p = q := by rw [h1] at hq; exact Option.some.inj hq
  subst hpq
  intro r hr
  simp only [Option.some.injEq] at hr
  subst hr
  exact ⟨h2.symm,h3.symm,rfl,h4⟩

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

theorem polKeep_closeHandle (r : Ref) : PolKeep (closeHandle r) := polKeep_setAttr _ _

theorem polKeep_sweep (r : Ref) : PolKeep (Endpoint.sweep r) := by
  unfold Endpoint.sweep
  refine polKeep_bind (polKeep_step _ (polKeep_of_still (by unfold Sql.intent; still))) fun t => ?_
  rcases t with v | ⟨row, committed⟩
  · exact polKeep_of_still (still_pure _)
  · rcases row with _ | row
    · exact polKeep_of_still (still_pure _)
    · refine polKeep_bind (polKeep_ite _ (polKeep_bind (polKeep_dropStaged _) fun _ =>
        polKeep_of_still (still_pure _)) (polKeep_of_still (still_pure _))) fun _ => ?_
      exact polKeep_step _ (polKeep_bind (polKeep_exec _ _) fun _ => polKeep_of_still (still_pure _))

theorem polKeep_reload (r : Ref) (i : Nat) (row : Nat × Bytes × Bytes) :
    PolKeep (Endpoint.reload r i row) := by
  unfold Endpoint.reload xorB fromRaw
  pol_keep

theorem polKeep_endpointOpen (r : Ref) (m : Nat) : PolKeep (Endpoint.open r m) := by
  unfold Endpoint.open
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_setAttr _ _) fun _ => ?_
  refine polKeep_cleanup _ ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_transaction _ ?_) fun _ =>
    polKeep_bind (polKeep_bind (polKeep_publishMark _) fun _ => polKeep_of_still (still_pure _))
      fun _ => polKeep_bind (polKeep_sweep _) fun _ => polKeep_of_still (still_pure _)
  unfold Endpoint.anchored Sql.setMark Sql.setGeneration
  refine polKeep_bind (polKeep_of_still (still_row _)) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_setAttr _ _) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_row _)) fun _ => ?_
  refine polKeep_bind (polKeep_setAttr _ _) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_setAttr _ _) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
  refine polKeep_bind (polKeep_ite _ (polKeep_bind (polKeep_of_still (still_ask _ _)) fun _ =>
    polKeep_bind (polKeep_each _ (fun _ _ => polKeep_reload _ _ _) _ _) fun _ =>
      polKeep_of_still (still_pure _)) (polKeep_of_still (still_pure _))) fun _ => ?_
  pol_keep

theorem polKeep_sessionLimits (r : Ref) : PolKeep (Endpoint.sessionLimits r) := by
  unfold Endpoint.sessionLimits
  exact polKeep_step _ (polKeep_of_still (still_ask _ _))

theorem polKeep_coreOpen (r : Ref) (m : Nat) : PolKeep (Core.open r m) := by
  unfold Core.open
  refine polKeep_bind (polKeep_endpointOpen _ _) fun _ => ?_
  refine polKeep_cleanup _ ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_sessionLimits _) fun _ => ?_
  exact polKeep_bind (polKeep_of_still (still_look _)) fun _ => polKeep_of_still (still_pure _)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-! The steps of `Controller.__init__` between its read of the policy and `_publish`. -/

theorem eqOn_cleanup {α : Type} {P : World → Prop} {b₁ b₂ : M α} (h : M Unit) (hb : EqOn P b₁ b₂) :
    EqOn P (cleanup b₁ h) (cleanup b₂ h) := by
  intro e w hw
  unfold cleanup
  rw [hb e w hw]

theorem eqOn_ite' {α : Type} {P : World → Prop} (c : Prop) [Decidable c] {a a' b b' : M α}
    (ha : c → EqOn P a a') (hb : ¬c → EqOn P b b') :
    EqOn P (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · simp only [hc,↓reduceIte]; exact ha hc
  · simp only [hc,↓reduceIte]; exact hb hc

theorem okInto_policy_some {α : Type} {m : M α} (h : PolKeep m) (p : Policy) :
    OkInto (fun w => w.policy = some p) (fun w => w.policy = some p) m := by
  intro e w a e' w' hw hr
  have := h e w a e' w' hr
  simp only [polSig,Prod.mk.injEq] at this
  rw [this.1]
  exact hw

theorem okInto_policy_setSelf (f : Control → Control) (p : Policy) :
    OkInto (fun w => w.policy = some p) (fun w => w.policy = some p) (setSelf f) := by
  intro e w a e' w' hw hr
  simp only [setSelf,memory,Prod.mk.injEq] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hw

/-- The last step before `_publish(serial)` in `__init__`: `self._pair, self._depth = pair, depth`
with the pair and epoch of the row it read, which is not revoked. -/
theorem okInto_setSelf_agrees (p : Policy) (pr : Nat) (hpr : pr = p.pair)
    (hrev : ¬p.revoked = true) (f : Control → Control)
    (hf : ∀ c, (f c).pair = pr ∧ (f c).depth = p.epoch) :
    OkInto (fun w => w.policy = some p) (PolicyAgrees p.serial) (setSelf f) := by
  intro e w a e' w' hw hr
  simp only [setSelf,memory,Prod.mk.injEq] at hr
  obtain ⟨_,_,rfl⟩ := hr
  intro q hq
  have hq' : p = q := Option.some.inj (hw.symm.trans hq)
  subst hq'
  refine ⟨by rw [(hf w.ctl).1, hpr],(hf w.ctl).2.symm,rfl,by simpa using hrev⟩

theorem still_token : Still token := by
  intro e w
  unfold token
  split <;> rfl

theorem still_need {α : Type} (o : Option α) : Still (need o) := by
  cases o
  · exact still_raise
  · exact still_pure _

theorem still_loose_need {α : Type} (o : Loose α) : Still o.need := by
  cases o
  · exact still_pure _
  · exact still_raise

theorem still_history : Still Controller.history := by
  unfold Controller.history mayRefuse
  exact still_bind (still_bind still_policy_read fun _ => still_pure _) fun _ =>
    still_bind (still_look _) fun _ => still_pure _

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
