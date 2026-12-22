import BCRun.Trans
import HostRotate

set_option autoImplicit false

/-!
A method of one endpoint works on the files of this endpoint only: the policy, the registry and every other store
are the same after it, whatever the surroundings do. The proofs follow `HostSteady`.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- `v` differs from `w` in nothing that belongs to the controller or to another store than that of `r`. -/
structure OnlyAt (r : Ref) (w v : World) : Prop where
  policy : v.policy = w.policy
  site : v.site = w.site
  store : ∀ r', r' ≠ r → v.store r' = w.store r'
  ctl : v.ctl = w.ctl

theorem OnlyAt.refl (r : Ref) (w : World) : OnlyAt r w w := ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
theorem OnlyAt.trans {r : Ref} {w w1 w2 : World} (k : OnlyAt r w1 w2) (h : OnlyAt r w w1) : OnlyAt r w w2 :=
  ⟨k.policy.trans h.policy, k.site.trans h.site, fun r' n => (k.store r' n).trans (h.store r' n), k.ctl.trans h.ctl⟩

/-- `m` works on the endpoint `r` only. -/
def Aside {α : Type} (r : Ref) (m : M α) : Prop := ∀ w, Sat m w (fun _ v => OnlyAt r w v) (fun v => OnlyAt r w v)

namespace Aside
variable {α β : Type} {r : Ref}

theorem pure (a : α) : Aside r (pure a) := fun _ => sat_pure _ (.refl _ _)
theorem raise : Aside r (raise : M α) := fun _ => sat_raise (.refl _ _)
theorem bind {m : M α} {f : α → M β} (h : Aside r m) (k : ∀ a, Aside r (f a)) : Aside r (m >>= f) :=
  fun w => sat_bind ((h w).mono (fun a v x => (k a v).mono (fun _ _ y => y.trans x) fun _ y => y.trans x)
    fun _ x => x)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Aside r m) (k : Aside r n) :
    Aside r (if c then m else n) := fun w => sat_ite (fun _ => h w) fun _ => k w
theorem memory (f : World → α × World) (h : ∀ w, OnlyAt r w (f w).2) : Aside r (memory f) := fun w => sat_memory _ (h w)
theorem attr (x : Ref) (f : Handle → α) : Aside r (attr x f) := memory _ fun _ => .refl _ _
theorem setAttr (x : Ref) (f : Handle → Handle) : Aside r (setAttr x f) := memory _ fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
theorem self (f : Control → α) : Aside r (self? f) := memory _ fun _ => .refl _ _
theorem access (f : World → Option (α × World)) (h : ∀ w a v, f w = some (a,v) → OnlyAt r w v) :
    Aside r (access f) := fun w => sat_access _ (fun a v e => h w a v e) (.refl _ _)
theorem look (f : World → α) : Aside r (look f) := access _ fun _ _ _ e => by cases e; exact .refl _ _
theorem find (f : World → Option α) : Aside r (find f) := access _ fun w a v e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨_,_,_,rfl⟩ := e; exact .refl _ _
theorem mayRefuse : Aside r mayRefuse := look _
theorem coin : Aside r coin := fun _ => sat_coin (fun _ => .refl _ _) (.refl _ _)
theorem token : Aside r token := fun _ => sat_token (fun _ => .refl _ _) (.refl _ _)
theorem choice : Aside r choice := fun _ => sat_choice fun _ => .refl _ _
theorem need (x : Option α) : Aside r (need x) := fun _ => sat_need _ (fun _ _ => .refl _ _) (.refl _ _)
theorem loose (x : Loose α) : Aside r x.need := by
  cases x
  · exact pure _
  · exact raise
theorem xorB (x y : Bytes) : Aside r (xorB x y) := fun _ => sat_xorB _ _ (fun _ => .refl _ _) (.refl _ _)
theorem durable (f : World → World) (h : ∀ w, OnlyAt r w (f w)) : Aside r (durable f) := fun w =>
  sat_durable _ (h w) (.refl _ _) (h w)
theorem replace (f : World → World) (h : ∀ w, OnlyAt r w (f w)) : Aside r (replace f) := fun w =>
  sat_replace _ (h w) (.refl _ _) ⟨(h w).policy, (h w).site, (h w).store, (h w).ctl⟩
theorem put_beside (w : World) (x : Option Store) : OnlyAt r w {w with store := put w.store r x} :=
  ⟨rfl, rfl, fun r' n => by simp [put, n], rfl⟩
theorem exec (f : Store → Option (α × Store)) : Aside r (Sql.exec r f) := access _ fun w a v e => by
  cases hs : w.store r with
  | none => simp [hs] at e
  | some s =>
    simp only [hs,Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨_,_,_,rfl⟩ := e; exact put_beside _ _
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Aside r (f s x)) (xs : List β) :
    ∀ s, Aside r (each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih
theorem mapEach (f : α → M β) (h : ∀ x, Aside r (f x)) (xs : List α) : Aside r (mapEach f xs) := by
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind (h x) fun _ => bind ih fun _ => pure _
theorem restore_beside (p : Part) {w v : World} (h : OnlyAt r w v) : OnlyAt r w (p.restore w v) := by
  cases p with
  | store x =>
    refine ⟨h.policy, h.site, fun r' n => ?_, h.ctl⟩
    show put v.store x (w.store x) r' = _
    unfold put
    split
    · next e => rw [e]
    · exact h.store r' n
  | staged x => exact ⟨h.policy, h.site, h.store, h.ctl⟩
  | policy => exact ⟨rfl, h.site, h.store, h.ctl⟩
  | site => exact ⟨h.policy, rfl, h.store, h.ctl⟩
theorem transaction (p : Part) {m : M α} (h : Aside r m) : Aside r (transaction p m) := fun w =>
  sat_transaction _ _ ((h w).mono (fun _ _ x => ⟨x,x,restore_beside p x⟩) fun _ x => restore_beside p x) (.refl _ _)
theorem cleanup {m : M α} {n : M Unit} (h : Aside r m) (k : Aside r n) : Aside r (cleanup m n) := fun w =>
  sat_cleanup _ _ ((h w).mono (fun _ _ x => x) fun v x =>
    ⟨x,(k v).mono (fun _ _ y => y.trans x) fun _ y => y.trans x⟩)
theorem attempt {m : M Unit} (h : Aside r m) : Aside r (attempt m) := fun w =>
  sat_attempt _ ((h w).mono (fun _ _ x => x) fun _ x => ⟨x,x⟩)
theorem addMasks (xs : List (Nat × Bytes)) : Aside r (Sql.addMasks r xs) := by
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind ih fun _ => exec _

theorem at_ {m : M α} (h : Aside r m) (w : World) : Sat m w (fun _ v => OnlyAt r w v) (fun v => OnlyAt r w v) := h w

end Aside

attribute [irreducible] Aside

/-- Structural rules. Nothing is unfolded. -/
macro "aside_core" : tactic => `(tactic| with_reducible first
  | refine Aside.bind ?_ ?_ | refine Aside.ite ?_ ?_
  | exact Aside.pure _ | exact Aside.raise | exact Aside.attr _ _ | exact Aside.self _
  | intro _)
/-- The leaves and methods proved so far. Every lemma below adds itself. -/
syntax "aside_leaf" : tactic
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible first
  | exact Aside.setAttr _ _ | exact Aside.mayRefuse | exact Aside.coin | exact Aside.token
  | exact Aside.choice | exact Aside.need _ | exact Aside.loose _ | exact Aside.xorB _ _
  | exact Aside.addMasks _ | exact Aside.exec _
  | exact Aside.look _ | exact Aside.find _ | assumption
  | refine Aside.transaction _ ?_ | refine Aside.cleanup ?_ ?_ | refine Aside.attempt ?_
  | refine Aside.each _ ?_ _ _ | refine Aside.mapEach _ ?_ _)
macro "aside_rest" : tactic => `(tactic| first
  | exact Aside.durable _ fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
  | exact Aside.replace _ fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩ | split)
macro "asidely" : tactic => `(tactic| (repeat' first | aside_leaf | aside_core | aside_rest))

namespace Own
theorem row (r : Ref) : Aside r (Sql.row r) := by unfold Sql.row; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.row _)
theorem dev {α : Type} (r : Ref) (f : Device → Option (α × Device)) : Aside r (Sql.dev r f) := by unfold Sql.dev; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.dev _ _)
theorem ask {α : Type} (r : Ref) (f : Device → α) : Aside r (Sql.ask r f) := by unfold Sql.ask; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.ask _ _)
theorem setDev (r : Ref) (f : Device → Device) : Aside r (Sql.setDev r f) := by unfold Sql.setDev; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.setDev _ _)
theorem guarded (r : Ref) (p : Device → Bool) (f : Device → Device) : Aside r (Sql.guarded r p f) := by unfold Sql.guarded; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.guarded _ _ _)
theorem generation (r : Ref) : Aside r (Sql.generation r) := by unfold Sql.generation; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.generation _)
theorem mark (r : Ref) : Aside r (Sql.mark r) := by unfold Sql.mark; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.mark _)
theorem setMark (r : Ref) (n : Nat) : Aside r (Sql.setMark r n) := by unfold Sql.setMark; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.setMark _ _)
theorem setGeneration (r : Ref) (n : Nat) : Aside r (Sql.setGeneration r n) := by unfold Sql.setGeneration; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.setGeneration _ _)
theorem changed (r : Ref) (s : Store) : Aside r (Sql.changed r s) := by unfold Sql.changed; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.changed _ _)
theorem mask (r : Ref) (n : Nat) : Aside r (Sql.mask r n) := by unfold Sql.mask; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.mask _ _)
theorem dropMask (r : Ref) (n : Nat) : Aside r (Sql.dropMask r n) := by unfold Sql.dropMask; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.dropMask _ _)
theorem chunk (r : Ref) (n : Nat) : Aside r (Sql.chunk r n) := by unfold Sql.chunk; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.chunk _ _)
theorem dropChunk (r : Ref) (n : Nat) : Aside r (Sql.dropChunk r n) := by unfold Sql.dropChunk; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.dropChunk _ _)
theorem addChunk (r : Ref) (n : Nat) (x : Bytes) : Aside r (Sql.addChunk r n x) := by unfold Sql.addChunk; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.addChunk _ _ _)
theorem addRecovery (r : Ref) (n : Nat) (x y : Bytes) : Aside r (Sql.addRecovery r n x y) := by unfold Sql.addRecovery; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.addRecovery _ _ _ _)
theorem addRecoveryPair (r : Ref) (n : Nat) (x : List Bytes) : Aside r (Sql.addRecoveryPair r n x) := by unfold Sql.addRecoveryPair; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.addRecoveryPair _ _ _)
theorem dropRecovery (r : Ref) (n : Nat) : Aside r (Sql.dropRecovery r n) := by unfold Sql.dropRecovery; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.dropRecovery _ _)
theorem recovery (r : Ref) (n : Nat) : Aside r (Sql.recovery r n) := by unfold Sql.recovery; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.recovery _ _)
theorem firstMask (r : Ref) : Aside r (Sql.firstMask r) := by unfold Sql.firstMask; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.firstMask _)
theorem setIntent (r : Ref) (p : Option Ref) : Aside r (Sql.setIntent r p) := by unfold Sql.setIntent; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.setIntent _ _)
theorem intent (r : Ref) : Aside r (Sql.intent r) := by unfold Sql.intent; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.intent _)
theorem heldSecret (r : Ref) : Aside r (Sql.heldSecret r) := by unfold Sql.heldSecret; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.heldSecret _)
theorem missing (r : Ref) (x : List Nat) : Aside r (Sql.missing r x) := by unfold Sql.missing; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.missing _ _)
theorem addRecord (r : Ref) (h : Handover) : Aside r (Sql.addRecord r h) := by unfold Sql.addRecord; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.addRecord _ _)
theorem remember (r : Ref) (b : Bool) (n : Nat) (x : Bytes) (p : Ref) : Aside r (Endpoint.remember r b n x p) := by unfold Endpoint.remember; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.remember _ _ _ _ _)
theorem readMark (r : Ref) : Aside r (readMark r) := by unfold Host.readMark; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.readMark _)
theorem publishMark (r : Ref) : Aside r (publishMark r) := by unfold Host.publishMark; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.publishMark _)
theorem peek (r : Ref) : Aside r (peek r) := by unfold Host.peek; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.peek _)
theorem anchored (r : Ref) : Aside r (Endpoint.anchored r) := by unfold Endpoint.anchored; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.anchored _)
theorem writeAnchor (r : Ref) : Aside r (Endpoint.writeAnchor r) := by unfold Endpoint.writeAnchor; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.writeAnchor _)
theorem wireId {r : Ref} (n : Nat) : Aside r (wireId n) := by unfold Host.wireId; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.wireId _)
theorem parseFrame {r : Ref} (x : Bytes) (n : Nat) : Aside r (parseFrame x n) := by unfold Host.parseFrame; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.parseFrame _ _)
theorem children {r : Ref} (n : Nat) : Aside r (children n) := by unfold Host.children; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.children _)
theorem fromRaw {r : Ref} (x : Bytes) (n m : Nat) : Aside r (fromRaw x n m) := by unfold Host.fromRaw; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.fromRaw _ _ _)
theorem nextLabel (r : Ref) : Aside r (nextLabel r) := by unfold Host.nextLabel; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.nextLabel _)
theorem twoFrames {r : Ref} (x : Loose (List (Loose Bytes))) : Aside r (twoFrames x) := by unfold Host.twoFrames; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.twoFrames _)
theorem blockNames {r : Ref} (x : Loose (List (Loose Int))) : Aside r (blockNames x) := by unfold Host.blockNames; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.blockNames _)
theorem samePosition {r : Ref} (x : Loose Position) (y : Option Spot) : Aside r (samePosition x y) := by unfold Host.samePosition; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.samePosition _ _)
theorem roundTag (C : Crypto) (r : Ref) (x y : Bytes) : Aside r (Endpoint.roundTag C r x y) := by unfold Endpoint.roundTag; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.roundTag _ _ _ _)
theorem verify (C : Crypto) (r : Ref) (x : Option Bytes) (y z : Bytes) : Aside r (Endpoint.verify C r x y z) := by unfold Endpoint.verify; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.verify _ _ _ _ _)
theorem kept (r : Ref) : Aside r (Endpoint.kept r) := by unfold Endpoint.kept; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.kept _)
theorem live (r : Ref) : Aside r (Endpoint.live r) := by unfold Endpoint.live; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.live _)
theorem takeMask (r : Ref) (n : Nat) : Aside r (Endpoint.takeMask r n) := by unfold Endpoint.takeMask; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.takeMask _ _)
theorem takeChunk (r : Ref) (n : Nat) (p : Purpose) : Aside r (Endpoint.takeChunk r n p) := by unfold Endpoint.takeChunk; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.takeChunk _ _ _)
theorem grant (r : Ref) (n : Nat) (m : Material) : Aside r (Endpoint.grant r n m) := by unfold Endpoint.grant; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.grant _ _ _)
theorem spendStart (r : Ref) : Aside r (Endpoint.spendStart r) := by unfold Endpoint.spendStart; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.spendStart _)
theorem released (r : Ref) (n : Nat) : Aside r (Endpoint.released r n) := by unfold Endpoint.released; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.released _ _)
theorem step {α : Type} (r : Ref) {m : M α} (h : Aside r m) : Aside r (Endpoint.step r m) := by unfold Endpoint.step; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible refine Own.step _ ?_)
theorem status (r : Ref) : Aside r (Core.status r) := by unfold Core.status; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.status _)
theorem side (r : Ref) (x : Role) : Aside r (Core.side r x) := by unfold Core.side; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.side _ _)
theorem bindSide {α : Type} (r : Ref) (x : Role) {f : Ref → M α} (h : Aside r (f r)) :
    Aside r (Core.side r x >>= f) := by
  have e : (Core.side r x >>= f) = (attr r Handle.role >>= fun a => if decide (a ≠ x) = true then raise else f r) := by
    simp only [Core.side, tr]
  rw [e]
  exact Aside.bind (Aside.attr _ _) fun _ => Aside.ite Aside.raise h
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible refine Own.bindSide _ _ ?_)
theorem stream (r : Ref) (x : Role) : Aside r (Core.stream r x) := by
  unfold Core.stream
  exact bindSide _ _ (Aside.bind (live _) fun _ => Aside.pure _)
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.stream _ _)
theorem bindStream {α : Type} (r : Ref) (x : Role) {f : Ref → M α} (h : Aside r (f r)) :
    Aside r (Core.stream r x >>= f) := by
  have e : (Core.stream r x >>= f) = (Core.side r x >>= fun y => Endpoint.live y >>= fun _ => f y) := by
    simp only [Core.stream, tr]
  rw [e]
  exact bindSide _ _ (Aside.bind (live _) fun _ => h)
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible refine Own.bindStream _ _ ?_)
theorem active (r : Ref) : Aside r (Core.active r) := by unfold Core.active; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.active _)
theorem settled (r : Ref) : Aside r (Core.settled r) := by unfold Core.settled; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.settled _)
theorem transition (r : Ref) : Aside r (Core.transition r) := by unfold Core.transition; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.transition _)
theorem rotationAllowed (r : Ref) : Aside r (Core.rotationAllowed r) := by unfold Core.rotationAllowed; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.rotationAllowed _)
theorem localBatch (r : Ref) (x : List Nat) : Aside r (localBatch r x) := by unfold Host.localBatch; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.localBatch _ _)
theorem issueLocal (r : Ref) (n : Nat) : Aside r (Core.issueLocal r n) := by unfold Core.issueLocal; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.issueLocal _ _)
theorem fetchLocal (r : Ref) (b : Batch) : Aside r (Core.fetchLocal r b) := by unfold Core.fetchLocal; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.fetchLocal _ _)
theorem nextParent (r : Ref) : Aside r (Endpoint.nextParent r) := by unfold Endpoint.nextParent; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.nextParent _)
theorem endpointStart (C : Crypto) (r : Ref) (n : Nat) : Aside r (Endpoint.start C r n) := by unfold Endpoint.start; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.endpointStart _ _ _)
theorem coreStart (C : Crypto) (r : Ref) : Aside r (Core.start C r) := by unfold Core.start; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.coreStart _ _)
theorem streamReceive (C : Crypto) (r : Ref) (n : Nat) (x : List (Nat × Bytes)) (y : Bytes) : Aside r (Endpoint.streamReceive C r n x y) := by unfold Endpoint.streamReceive; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.streamReceive _ _ _ _ _)
theorem receiveRound (C : Crypto) (r : Ref) (x : List Bytes) : Aside r (Endpoint.receiveRound C r x) := by unfold Endpoint.receiveRound; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.receiveRound _ _ _)
theorem coreReceive (C : Crypto) (r : Ref) (x : Loose (List (Loose Bytes))) : Aside r (Core.receive C r x) := by unfold Core.receive; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.coreReceive _ _ _)
theorem streamAnswer (r : Ref) (n : Nat) (x : Bytes) : Aside r (Endpoint.streamAnswer r n x) := by unfold Endpoint.streamAnswer; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.streamAnswer _ _ _)
theorem confirm (r : Ref) (x : Bytes) : Aside r (Endpoint.confirm r x) := by unfold Endpoint.confirm; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.confirm _ _)
theorem coreFinish (r : Ref) (x : Loose Bytes) : Aside r (Core.finish r x) := by unfold Core.finish; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.coreFinish _ _)
theorem fence (r : Ref) (x : Spot) : Aside r (Core.fence r x) := by unfold Core.fence; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.fence _ _)
theorem coreSettle (r : Ref) (x : Spot) : Aside r (Core.settle r x) := by unfold Core.settle; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.coreSettle _ _)
theorem prepare (r : Ref) : Aside r (Core.prepareRotation r) := by unfold Core.prepareRotation; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.prepare _)
theorem resume (r : Ref) (n m : Nat) : Aside r (Core.resume r n m) := by unfold Core.resume; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.resume _ _ _)

end Own

/-- `m` works on the endpoint `r` only, provided that it begins with the controller object `k`. -/
def AsideAt {α : Type} (k : Control) (r : Ref) (m : M α) : Prop :=
  ∀ w, w.ctl = k → Sat m w (fun _ v => OnlyAt r w v) (fun v => OnlyAt r w v)

namespace AsideAt
variable {α β : Type} {r : Ref} {k : Control}

theorem of {m : M α} (h : Aside r m) : AsideAt k r m := fun w _ => h.at_ w
theorem bind {m : M α} {f : α → M β} (h : AsideAt k r m) (g : ∀ a, AsideAt k r (f a)) : AsideAt k r (m >>= f) :=
  fun w e => sat_bind ((h w e).mono (fun a v x => (g a v (x.ctl.trans e)).mono (fun _ _ y => y.trans x) fun _ y => y.trans x)
    fun _ x => x)
theorem self {f : Control → β} {g : β → M α} (h : AsideAt k r (g (f k))) : AsideAt k r (self? f >>= g) := fun w e => by
  subst e
  exact sat_bind (sat_memory _ (h w rfl))
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : AsideAt k r m) (g : AsideAt k r n) :
    AsideAt k r (if c then m else n) := fun w e => sat_ite (fun _ => h w e) fun _ => g w e
theorem transaction (p : Part) {m : M α} (h : AsideAt k r m) : AsideAt k r (transaction p m) := fun w e =>
  sat_transaction _ _ ((h w e).mono (fun _ _ x => ⟨x,x,Aside.restore_beside p x⟩) fun _ x => Aside.restore_beside p x) (.refl _ _)
theorem cleanup {m : M α} {n : M Unit} (h : AsideAt k r m) (g : AsideAt k r n) : AsideAt k r (cleanup m n) := fun w e =>
  sat_cleanup _ _ ((h w e).mono (fun _ _ x => x) fun v x =>
    ⟨x,(g v (x.ctl.trans e)).mono (fun _ _ y => y.trans x) fun _ y => y.trans x⟩)
theorem at_ {m : M α} (h : AsideAt k r m) (w : World) (e : w.ctl = k) :
    Sat m w (fun _ v => OnlyAt r w v) (fun v => OnlyAt r w v) := h w e
end AsideAt

attribute [irreducible] AsideAt

theorem Own.stepAt {α : Type} {k : Control} (r : Ref) {m : M α} (h : AsideAt k r m) : AsideAt k r (Endpoint.step r m) := by
  unfold Endpoint.step
  repeat' first
    | exact h
    | with_reducible refine AsideAt.bind ?_ ?_
    | with_reducible refine AsideAt.ite ?_ ?_
    | with_reducible refine AsideAt.transaction _ ?_
    | intro _
    | (refine AsideAt.of ?_; aside_leaf; done)
    | (refine AsideAt.of ?_; aside_core; done)
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Aside OnlyAt)
/-- What a run of such a method leaves. -/
theorem Runs.onlyAt {α : Type} {q : Prop} {r : Ref} {t : HM α} {w w' : World} {u u' : Supply} {x : HRes α}
    (h : Runs q t w u x w' u') (a : Aside r t) : OnlyAt r w w' := by
  obtain ⟨p, c, h, _⟩ := h
  have k := a.at_ w ⟨p ++ [], u.1, u.2, c ++ []⟩
  rw [h [] []] at k
  rcases x with _ | _ | _ <;> exact k
theorem Runs.onlyFrom {α : Type} {q : Prop} {r : Ref} {t : HM α} {w w' : World} {u u' : Supply} {x : HRes α}
    (h : Runs q t w u x w' u') (a : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.AsideAt w.ctl r t) : OnlyAt r w w' := by
  obtain ⟨p, c, h, _⟩ := h
  have k := a.at_ w rfl ⟨p ++ [], u.1, u.2, c ++ []⟩
  rw [h [] []] at k
  rcases x with _ | _ | _ <;> exact k
end BCRun
