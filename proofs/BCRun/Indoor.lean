import BCRun.Controller

set_option autoImplicit false

/-!
A method of an endpoint that also works on the files of the next epoch leaves the policy, the registry and the controller
object alone, whatever the surroundings do. `Aside` says more (one store only), but does not hold for the rotation.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- `v` differs from `w` in files and handles of endpoints only. -/
structure Alike (w v : World) : Prop where
  policy : v.policy = w.policy
  site : v.site = w.site
  ctl : v.ctl = w.ctl

theorem Alike.refl (w : World) : Alike w w := ⟨rfl, rfl, rfl⟩
theorem Alike.trans {w w1 w2 : World} (k : Alike w1 w2) (h : Alike w w1) : Alike w w2 :=
  ⟨k.policy.trans h.policy, k.site.trans h.site, k.ctl.trans h.ctl⟩
theorem OnlyAt.alike {r : Ref} {w w1 : World} (h : OnlyAt r w w1) : Alike w w1 := ⟨h.policy, h.site, h.ctl⟩

/-- `m` works on endpoints only. -/
def Indoor {α : Type} (m : M α) : Prop := ∀ w, Sat m w (fun _ v => Alike w v) (fun v => Alike w v)

namespace Indoor
variable {α β : Type}

theorem of {r : Ref} {m : M α} (h : Aside r m) : Indoor m := fun w => (h.at_ w).mono (fun _ _ x => x.alike) fun _ x => x.alike
theorem pure (a : α) : Indoor (pure a) := fun _ => sat_pure _ (.refl _)
theorem raise : Indoor (raise : M α) := fun _ => sat_raise (.refl _)
theorem bind {m : M α} {f : α → M β} (h : Indoor m) (k : ∀ a, Indoor (f a)) : Indoor (m >>= f) :=
  fun w => sat_bind ((h w).mono (fun a v x => (k a v).mono (fun _ _ y => y.trans x) fun _ y => y.trans x)
    fun _ x => x)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Indoor m) (k : Indoor n) :
    Indoor (if c then m else n) := fun w => sat_ite (fun _ => h w) fun _ => k w
theorem memory (f : World → α × World) (h : ∀ w, Alike w (f w).2) : Indoor (memory f) := fun w => sat_memory _ (h w)
theorem attr (r : Ref) (f : Handle → α) : Indoor (attr r f) := memory _ fun _ => .refl _
theorem setAttr (r : Ref) (f : Handle → Handle) : Indoor (setAttr r f) := memory _ fun _ => ⟨rfl, rfl, rfl⟩
theorem self (f : Control → α) : Indoor (self? f) := memory _ fun _ => .refl _
theorem access (f : World → Option (α × World)) (h : ∀ w a v, f w = some (a,v) → Alike w v) :
    Indoor (access f) := fun w => sat_access _ (fun a v e => h w a v e) (.refl _)
theorem look (f : World → α) : Indoor (look f) := access _ fun _ _ _ e => by cases e; exact .refl _
theorem find (f : World → Option α) : Indoor (find f) := access _ fun w a v e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨_,_,_,rfl⟩ := e; exact .refl _
theorem mayRefuse : Indoor mayRefuse := look _
theorem coin : Indoor coin := fun _ => sat_coin (fun _ => .refl _) (.refl _)
theorem token : Indoor token := fun _ => sat_token (fun _ => .refl _) (.refl _)
theorem choice : Indoor choice := fun _ => sat_choice fun _ => .refl _
theorem ticketTest (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) :
    Indoor (ticketTest me other old new count names text) := fun _ =>
  sat_ticketTest _ _ _ _ _ _ _ (fun _ => .refl _) (.refl _)
theorem need (x : Option α) : Indoor (need x) := fun _ => sat_need _ (fun _ _ => .refl _) (.refl _)
theorem xorB (x y : Bytes) : Indoor (xorB x y) := fun _ => sat_xorB _ _ (fun _ => .refl _) (.refl _)
theorem durable (f : World → World) (h : ∀ w, Alike w (f w)) : Indoor (durable f) := fun w =>
  sat_durable _ (h w) (.refl _) (h w)
theorem replace (f : World → World) (h : ∀ w, Alike w (f w)) : Indoor (replace f) := fun w =>
  sat_replace _ (h w) (.refl _) ⟨(h w).policy, (h w).site, (h w).ctl⟩
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Indoor (f s x)) (xs : List β) :
    ∀ s, Indoor (each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih
theorem mapEach (f : α → M β) (h : ∀ x, Indoor (f x)) (xs : List α) : Indoor (mapEach f xs) := by
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind (h x) fun _ => bind ih fun _ => pure _
theorem transaction (p : Part) {m : M α} (h : Indoor m) : Indoor (transaction p m) := fun w => by
  have back : ∀ v : World, Alike w v → Alike w (p.restore w v) := by
    intro v x; cases p
    · exact ⟨x.policy, x.site, x.ctl⟩
    · exact ⟨x.policy, x.site, x.ctl⟩
    · exact ⟨rfl, x.site, x.ctl⟩
    · exact ⟨x.policy, rfl, x.ctl⟩
  exact sat_transaction _ _ ((h w).mono (fun a v x => ⟨x,x,back _ x⟩) fun v x => back _ x) (.refl _)
theorem cleanup {m : M α} {n : M Unit} (h : Indoor m) (k : Indoor n) : Indoor (cleanup m n) := fun w =>
  sat_cleanup _ _ ((h w).mono (fun _ _ x => x) fun v x =>
    ⟨x,(k v).mono (fun _ _ y => y.trans x) fun _ y => y.trans x⟩)
theorem attempt {m : M Unit} (h : Indoor m) : Indoor (attempt m) := fun w =>
  sat_attempt _ ((h w).mono (fun _ _ x => x) fun _ x => ⟨x,x⟩)
theorem at_ {m : M α} (h : Indoor m) (w : World) : Sat m w (fun _ v => Alike w v) (fun v => Alike w v) := h w
end Indoor

attribute [irreducible] Indoor

/-- Structural rules. Nothing is unfolded. -/
macro "indoor_core" : tactic => `(tactic| with_reducible first
  | refine Indoor.bind ?_ ?_ | refine Indoor.ite ?_ ?_
  | exact Indoor.pure _ | exact Indoor.raise | exact Indoor.attr _ _ | exact Indoor.self _ | exact Indoor.setAttr _ _
  | exact Indoor.mayRefuse | exact Indoor.coin | exact Indoor.token | exact Indoor.choice | exact Indoor.need _ | exact Indoor.xorB _ _
  | exact Indoor.ticketTest _ _ _ _ _ _ _ | exact Indoor.look _ | exact Indoor.find _
  | intro _)
/-- The leaves and methods proved so far. Every lemma below adds itself. -/
syntax "indoor_leaf" : tactic
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible first
  | assumption
  | refine Indoor.transaction _ ?_ | refine Indoor.cleanup ?_ ?_ | refine Indoor.attempt ?_
  | refine Indoor.each _ ?_ _ _ | refine Indoor.mapEach _ ?_ _)
macro "indoor_rest" : tactic => `(tactic| first
  | exact Indoor.durable _ fun _ => ⟨rfl, rfl, rfl⟩
  | exact Indoor.replace _ fun _ => ⟨rfl, rfl, rfl⟩ | exact Indoor.of (by aside_leaf; done) | exact Indoor.of (r := ⟨.alice, 0⟩) (by aside_leaf; done) | split)
macro "indoors" : tactic => `(tactic| (repeat' first | indoor_core | indoor_leaf | indoor_rest))

namespace In
theorem step {α : Type} (r : Ref) {m : M α} (h : Indoor m) : Indoor (Endpoint.step r m) := by unfold Endpoint.step; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible refine In.step _ ?_)
theorem dropStaged (r : Ref) : Indoor (dropStaged r) := by unfold Host.dropStaged; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.dropStaged _)
theorem sweep (r : Ref) : Indoor (Endpoint.sweep r) := by unfold Endpoint.sweep; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.sweep _)
theorem moveStaged (r : Ref) : Indoor (moveStaged r) := by unfold Host.moveStaged; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.moveStaged _)
theorem finish_ (r : Ref) (x : Handover) : Indoor (Endpoint.finish r x) := by unfold Endpoint.finish; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.finish_ _ _)
theorem newCreate (s : Slot) : Indoor (New.create s) := by cases s <;> unfold New.create <;> indoors
theorem newTables (s : Slot) : Indoor (New.tables s) := by
  cases s <;> unfold New.tables <;> exact Indoor.access _ fun _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl⟩
theorem newInsert (s : Slot) (f : Store → Store) : Indoor (New.insert s f) := by
  cases s with
  | final r =>
    refine Indoor.access _ fun w _ _ e => ?_
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨_,_,_,rfl⟩ := e; exact ⟨rfl, rfl, rfl⟩
  | staged r =>
    refine Indoor.access _ fun w _ _ e => ?_
    split at e <;> cases e; exact ⟨rfl, rfl, rfl⟩
theorem newAnchor (s : Slot) (n : Nat) : Indoor (New.anchor s n) := by
  cases s <;> unfold New.anchor <;> indoors
theorem newRemove (s : Slot) : Indoor (New.remove s) := by cases s <;> unfold New.remove <;> indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible first
  | exact In.newCreate _ | exact In.newTables _ | exact In.newInsert _ _
  | exact In.newAnchor _ _ | exact In.newRemove _)
theorem provision (s : Slot) (r : Role) (x : Bytes) (a b c : Nat) (o : Option Opening) (d e f : Nat) :
    Indoor (provision s r x a b c o d e f) := by unfold Host.provision; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.provision _ _ _ _ _ _ _ _ _ _)
theorem newStore (r p : Ref) (x : Bytes) (n : Nat) (o : Option Opening) : Indoor (Endpoint.newStore r p x n o) := by
  unfold Endpoint.newStore; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.newStore _ _ _ _ _)
theorem paths (r p : Ref) : Indoor (Endpoint.paths r p) := by unfold Endpoint.paths; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.paths _ _)
theorem successor (r : Ref) : Indoor (Endpoint.successor r) := by unfold Endpoint.successor; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.successor _)
theorem samePlace (x : Handover) (p : Ref) : Indoor (Endpoint.samePlace x p) := by unfold Endpoint.samePlace; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.samePlace _ _)
set_option maxHeartbeats 1000000 in
theorem handOver (C : Crypto) (r p : Ref) : Indoor (Endpoint.handOver C r p) := by unfold Endpoint.handOver; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.handOver _ _ _)
set_option maxHeartbeats 1000000 in
theorem takeOver (C : Crypto) (r : Ref) (x : Bytes) (p : Ref) : Indoor (Endpoint.takeOver C r x p) := by
  unfold Endpoint.takeOver; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.takeOver _ _ _ _)
theorem openWithReceipt (C : Crypto) (r : Ref) (x : Bytes) (n : Nat) : Indoor (Endpoint.openWithReceipt C r x n) := by
  unfold Endpoint.openWithReceipt; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.openWithReceipt _ _ _ _)
theorem offerRotation (C : Crypto) (r p : Ref) : Indoor (Core.offerRotation C r p) := by unfold Core.offerRotation; indoors
theorem takeRotation (C : Crypto) (r : Ref) (x : Bytes) (p : Ref) : Indoor (Core.takeRotation C r x p) := by
  unfold Core.takeRotation; indoors
theorem activate (C : Crypto) (r : Ref) (x : Bytes) (n : Nat) : Indoor (Core.activate C r x n) := by unfold Core.activate; indoors
theorem closeHandle (r : Ref) : Indoor (closeHandle r) := by unfold Host.closeHandle; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.closeHandle _)
theorem reload (r : Ref) (n : Nat) (x : Nat × Bytes × Bytes) : Indoor (Endpoint.reload r n x) := by unfold Endpoint.reload; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.reload _ _ _)
theorem sessionLimits (r : Ref) : Indoor (Endpoint.sessionLimits r) := by unfold Endpoint.sessionLimits; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.sessionLimits _)
theorem endpointOpen (r : Ref) (n : Nat) : Indoor (Endpoint.open r n) := by unfold Endpoint.open; indoors
macro_rules | `(tactic| indoor_leaf) => `(tactic| with_reducible exact In.endpointOpen _ _)
theorem coreOpen (r : Ref) (n : Nat) : Indoor (Core.open r n) := by unfold Core.open; indoors
end In
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Indoor Alike Part)
/-- What a run of such a method leaves. -/
theorem Runs.alike {α : Type} {q : Prop} {t : HM α} {w w' : World} {u u' : Supply} {x : HRes α}
    (h : Runs q t w u x w' u') (a : Indoor t) : Alike w w' := by
  obtain ⟨p, c, h, _⟩ := h
  have k := a.at_ w ⟨p ++ [], u.1, u.2, c ++ []⟩
  rw [h [] []] at k
  rcases x with _ | _ | _ <;> exact k
theorem Ends.alike {α B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → B → St → World → Prop} {E : St → World → Prop} {out : Except V B × St}
    (h : Ends q txns t w u K E out) (a : Indoor t) :
    Ends q txns t w u (fun x v s w' => K x v s w' ∧ Alike w w') (fun s w' => E s w' ∧ Alike w w') out := by
  rcases out with ⟨v | v, s⟩
  · rcases h with ⟨m, qu, x, w1, r, e⟩ | h
    · exact .inl ⟨m, qu, x, w1, r, e, r.alike a⟩
    · exact .inr h
  · obtain ⟨m, qu, x, w1, r, e⟩ := h
    exact ⟨m, qu, x, w1, r, e, r.alike a⟩
theorem Sound.alike {w w' : World} (o : Alike w w') (x : Sound w) : Sound w' :=
  ⟨fun z e => x.1 z (by rw [← o.policy]; exact e), fun z e => x.2 z (by rw [← o.site]; exact e)⟩
/-- After a method of the first endpoint that also works on the files of the next epoch. -/
theorem PostM.inA {s s' : St} {w w' : World} {c : CAdr} {m na nb : Nat} (p : PostM m w.ctl.a c.a na s w s' w')
    (h : Ct s w c na nb) (o : Alike w w') : PostC m 0 c s w s' w' := p.withA h (Sound.alike o)
/-- After a method of the second endpoint that also works on the files of the next epoch. -/
theorem PostM.inB {s s' : St} {w w' : World} {c : CAdr} {m na nb : Nat} (p : PostM m w.ctl.b c.b nb s w s' w')
    (h : Ct s w c na nb) (o : Alike w w') : PostC 0 m c s w s' w' := p.withB h (Sound.alike o)
end BCRun
