import HostRotate

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! No command after construction changes which handles the controller uses. -/

/-- The wiring of the controller object. -/
def Control.wires (c : Control) : Ref × Ref × Nat := (c.a,c.b,c.depth)

def Steady {α : Type} (m : M α) : Prop :=
  ∀ w, Sat m w (fun _ v => v.ctl.wires = w.ctl.wires) (fun v => v.ctl.wires = w.ctl.wires)

namespace Steady
variable {α β : Type}

theorem pure (a : α) : Steady (pure a) := fun _ => sat_pure _ rfl
theorem raise : Steady (raise : M α) := fun _ => sat_raise rfl
theorem bind {m : M α} {f : α → M β} (h : Steady m) (k : ∀ a, Steady (f a)) : Steady (m >>= f) :=
  fun w => sat_bind ((h w).mono (fun a v x => (k a v).mono (fun _ _ y => y.trans x) fun _ y => y.trans x)
    fun _ x => x)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Steady m) (k : Steady n) :
    Steady (if c then m else n) := fun w => sat_ite (fun _ => h w) fun _ => k w
theorem memory (f : World → α × World) (h : ∀ w, (f w).2.ctl.wires = w.ctl.wires) :
    Steady (memory f) := fun w => sat_memory _ (h w)
theorem attr (r : Ref) (f : Handle → α) : Steady (attr r f) := memory _ fun _ => rfl
theorem setAttr (r : Ref) (f : Handle → Handle) : Steady (setAttr r f) := memory _ fun _ => rfl
theorem self (f : Control → α) : Steady (self? f) := memory _ fun _ => rfl
theorem setSelf (f : Control → Control) (h : ∀ c, (f c).wires = c.wires) : Steady (setSelf f) :=
  memory _ fun w => h w.ctl
theorem access (f : World → Option (α × World)) (h : ∀ w a v, f w = some (a,v) → v.ctl = w.ctl) :
    Steady (access f) := fun w => sat_access _ (fun a v e => by rw [h w a v e]) rfl
theorem look (f : World → α) : Steady (look f) := access _ fun _ _ _ e => by cases e; rfl
theorem find (f : World → Option α) : Steady (find f) := access _ fun w a v e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨_,_,_,rfl⟩ := e; rfl
theorem mayRefuse : Steady mayRefuse := look _
theorem coin : Steady coin := fun _ => sat_coin (fun _ => rfl) rfl
theorem token : Steady token := fun _ => sat_token (fun _ => rfl) rfl
theorem choice : Steady choice := fun _ => sat_choice fun _ => rfl
theorem ticketTest (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) :
    Steady (ticketTest me other old new count names text) := fun _ =>
  sat_ticketTest _ _ _ _ _ _ _ (fun _ => rfl) rfl
theorem need (x : Option α) : Steady (need x) := fun _ => sat_need _ (fun _ _ => rfl) rfl
theorem loose (x : Loose α) : Steady x.need := by
  cases x
  · exact pure _
  · exact raise
theorem xorB (x y : Bytes) : Steady (xorB x y) := fun _ => sat_xorB _ _ (fun _ => rfl) rfl
theorem durable (f : World → World) (h : ∀ w, (f w).ctl = w.ctl) : Steady (durable f) := fun w =>
  sat_durable _ (by rw [h w]) rfl (by rw [h w])
theorem replace (f : World → World) (h : ∀ w, (f w).ctl = w.ctl) : Steady (replace f) := fun w =>
  sat_replace _ (by rw [h w]) rfl (by show (f w).ctl.wires = _; rw [h w])
theorem exec (r : Ref) (f : Store → Option (α × Store)) : Steady (Sql.exec r f) := access _ fun w a v e => by
  cases hs : w.store r with
  | none => simp [hs] at e
  | some s =>
    simp only [hs,Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨_,_,_,rfl⟩ := e; rfl
theorem edit (f : Policy → Policy) : Steady (Policy.edit f) := access _ fun w a v e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨_,_,_,rfl⟩ := e; rfl
theorem policyGuarded (p : Policy → Bool) (f : Policy → Policy) : Steady (Policy.guarded p f) :=
  access _ fun w a v e => by
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨q,_,e⟩ := e
    split at e <;> cases e <;> rfl
theorem siteEdit (n : Nat) (f : SiteRow → SiteRow) : Steady (Site.edit n f) := access _ fun w a v e => by
  cases e; rfl
theorem spend (n m : Nat) (xs : List Nat) : Steady (Site.spend n m xs) := access _ fun w a v e => by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨s,_,e⟩ := e
  split at e
  · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨_,_,_,rfl⟩ := e; rfl
  · cases e
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Steady (f s x)) (xs : List β) :
    ∀ s, Steady (each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih
theorem mapEach (f : α → M β) (h : ∀ x, Steady (f x)) (xs : List α) : Steady (mapEach f xs) := by
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind (h x) fun _ => bind ih fun _ => pure _
theorem transaction (p : Part) {m : M α} (h : Steady m) : Steady (transaction p m) := fun w => by
  have back : ∀ v : World, (p.restore w v).ctl = v.ctl := by intro v; cases p <;> rfl
  refine sat_transaction _ _ ((h w).mono (fun a v x => ⟨x,x,?_⟩) fun v x => ?_) rfl
  · rw [back]; exact x
  · show (p.restore w v).ctl.wires = _; rw [back]; exact x
theorem cleanup {m : M α} {n : M Unit} (h : Steady m) (k : Steady n) : Steady (cleanup m n) := fun w =>
  sat_cleanup _ _ ((h w).mono (fun _ _ x => x) fun v x =>
    ⟨x,(k v).mono (fun _ _ y => y.trans x) fun _ y => y.trans x⟩)
theorem attempt {m : M Unit} (h : Steady m) : Steady (attempt m) := fun w =>
  sat_attempt _ ((h w).mono (fun _ _ x => x) fun _ x => ⟨x,x⟩)
theorem addMasks (r : Ref) (xs : List (Nat × Bytes)) : Steady (Sql.addMasks r xs) := by
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind ih fun _ => exec _ _

theorem at_ {m : M α} (h : Steady m) (w : World) :
    Sat m w (fun _ v => v.ctl.wires = w.ctl.wires) (fun v => v.ctl.wires = w.ctl.wires) := h w

end Steady

attribute [irreducible] Steady

/-- Structural rules. Nothing is unfolded. -/
macro "steady_core" : tactic => `(tactic| with_reducible first
  | refine Steady.bind ?_ ?_ | refine Steady.ite ?_ ?_
  | exact Steady.pure _ | exact Steady.raise | exact Steady.attr _ _ | exact Steady.self _
  | intro _)
/-- The leaves and methods proved so far. Every lemma below adds itself. -/
syntax "steady_leaf" : tactic
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible first
  | exact Steady.setAttr _ _ | exact Steady.mayRefuse | exact Steady.coin | exact Steady.token
  | exact Steady.choice | exact Steady.ticketTest _ _ _ _ _ _ _ | exact Steady.need _ | exact Steady.loose _ | exact Steady.xorB _ _
  | exact Steady.addMasks _ _ | exact Steady.exec _ _ | exact Steady.edit _
  | exact Steady.policyGuarded _ _ | exact Steady.siteEdit _ _ | exact Steady.spend _ _ _
  | exact Steady.look _ | exact Steady.find _ | assumption
  | refine Steady.transaction _ ?_ | refine Steady.cleanup ?_ ?_ | refine Steady.attempt ?_
  | refine Steady.each _ ?_ _ _ | refine Steady.mapEach _ ?_ _)
macro "steady_rest" : tactic => `(tactic| first
  | exact Steady.setSelf _ fun _ => rfl | exact Steady.durable _ fun _ => rfl
  | exact Steady.replace _ fun _ => rfl | split)
macro "steadily" : tactic => `(tactic| (repeat' first | steady_core | steady_leaf | steady_rest))

namespace Wires
open Steady (bind self)
theorem row (r : Ref) : Steady (Sql.row r) := by unfold Sql.row; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.row _)
theorem dev {α : Type} (r : Ref) (f : Device → Option (α × Device)) : Steady (Sql.dev r f) := by unfold Sql.dev; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.dev _ _)
theorem ask {α : Type} (r : Ref) (f : Device → α) : Steady (Sql.ask r f) := by unfold Sql.ask; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.ask _ _)
theorem setDev (r : Ref) (f : Device → Device) : Steady (Sql.setDev r f) := by unfold Sql.setDev; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.setDev _ _)
theorem guarded (r : Ref) (p : Device → Bool) (f : Device → Device) : Steady (Sql.guarded r p f) := by unfold Sql.guarded; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.guarded _ _ _)
theorem generation (r : Ref) : Steady (Sql.generation r) := by unfold Sql.generation; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.generation _)
theorem mark (r : Ref) : Steady (Sql.mark r) := by unfold Sql.mark; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.mark _)
theorem setMark (r : Ref) (n : Nat) : Steady (Sql.setMark r n) := by unfold Sql.setMark; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.setMark _ _)
theorem setGeneration (r : Ref) (n : Nat) : Steady (Sql.setGeneration r n) := by unfold Sql.setGeneration; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.setGeneration _ _)
theorem changed (r : Ref) (s : Store) : Steady (Sql.changed r s) := by unfold Sql.changed; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.changed _ _)
theorem mask (r : Ref) (n : Nat) : Steady (Sql.mask r n) := by unfold Sql.mask; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.mask _ _)
theorem dropMask (r : Ref) (n : Nat) : Steady (Sql.dropMask r n) := by unfold Sql.dropMask; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.dropMask _ _)
theorem chunk (r : Ref) (n : Nat) : Steady (Sql.chunk r n) := by unfold Sql.chunk; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.chunk _ _)
theorem dropChunk (r : Ref) (n : Nat) : Steady (Sql.dropChunk r n) := by unfold Sql.dropChunk; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.dropChunk _ _)
theorem addChunk (r : Ref) (n : Nat) (x : Bytes) : Steady (Sql.addChunk r n x) := by unfold Sql.addChunk; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.addChunk _ _ _)
theorem addRecovery (r : Ref) (n : Nat) (x y : Bytes) : Steady (Sql.addRecovery r n x y) := by unfold Sql.addRecovery; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.addRecovery _ _ _ _)
theorem addRecoveryPair (r : Ref) (n : Nat) (x : List Bytes) : Steady (Sql.addRecoveryPair r n x) := by unfold Sql.addRecoveryPair; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.addRecoveryPair _ _ _)
theorem dropRecovery (r : Ref) (n : Nat) : Steady (Sql.dropRecovery r n) := by unfold Sql.dropRecovery; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.dropRecovery _ _)
theorem recovery (r : Ref) (n : Nat) : Steady (Sql.recovery r n) := by unfold Sql.recovery; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.recovery _ _)
theorem firstMask (r : Ref) : Steady (Sql.firstMask r) := by unfold Sql.firstMask; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.firstMask _)
theorem setIntent (r : Ref) (p : Option Ref) : Steady (Sql.setIntent r p) := by unfold Sql.setIntent; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.setIntent _ _)
theorem intent (r : Ref) : Steady (Sql.intent r) := by unfold Sql.intent; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.intent _)
theorem heldSecret (r : Ref) : Steady (Sql.heldSecret r) := by unfold Sql.heldSecret; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.heldSecret _)
theorem missing (r : Ref) (x : List Nat) : Steady (Sql.missing r x) := by unfold Sql.missing; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.missing _ _)
theorem addRecord (r : Ref) (h : Handover) : Steady (Sql.addRecord r h) := by unfold Sql.addRecord; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.addRecord _ _)
theorem remember (r : Ref) (b : Bool) (n : Nat) (x : Bytes) (p : Ref) : Steady (Endpoint.remember r b n x p) := by unfold Endpoint.remember; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.remember _ _ _ _ _)
theorem readMark (r : Ref) : Steady (readMark r) := by unfold Host.readMark; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.readMark _)
theorem publishMark (r : Ref) : Steady (publishMark r) := by unfold Host.publishMark; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.publishMark _)
theorem peek (r : Ref) : Steady (peek r) := by unfold Host.peek; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.peek _)
theorem anchored (r : Ref) : Steady (Endpoint.anchored r) := by unfold Endpoint.anchored; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.anchored _)
theorem writeAnchor (r : Ref) : Steady (Endpoint.writeAnchor r) := by unfold Endpoint.writeAnchor; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.writeAnchor _)
theorem policyRead  : Steady (Policy.read) := by unfold Policy.read; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.policyRead)
theorem siteRead (n : Nat) : Steady (Site.read n) := by unfold Site.read; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.siteRead _)
theorem wireId (n : Nat) : Steady (wireId n) := by unfold Host.wireId; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.wireId _)
theorem parseFrame (x : Bytes) (n : Nat) : Steady (parseFrame x n) := by unfold Host.parseFrame; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.parseFrame _ _)
theorem children (n : Nat) : Steady (children n) := by unfold Host.children; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.children _)
theorem fromRaw (x : Bytes) (n m : Nat) : Steady (fromRaw x n m) := by unfold Host.fromRaw; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.fromRaw _ _ _)
theorem nextLabel (r : Ref) : Steady (nextLabel r) := by unfold Host.nextLabel; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.nextLabel _)
theorem twoFrames (x : Loose (List (Loose Bytes))) : Steady (twoFrames x) := by unfold Host.twoFrames; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.twoFrames _)
theorem blockNames (x : Loose (List (Loose Int))) : Steady (blockNames x) := by unfold Host.blockNames; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.blockNames _)
theorem samePosition (x : Loose Position) (y : Option Spot) : Steady (samePosition x y) := by unfold Host.samePosition; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.samePosition _ _)
theorem roundTag (C : Crypto) (r : Ref) (x y : Bytes) : Steady (Endpoint.roundTag C r x y) := by unfold Endpoint.roundTag; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.roundTag _ _ _ _)
theorem verify (C : Crypto) (r : Ref) (x : Option Bytes) (y z : Bytes) : Steady (Endpoint.verify C r x y z) := by unfold Endpoint.verify; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.verify _ _ _ _ _)
theorem kept (r : Ref) : Steady (Endpoint.kept r) := by unfold Endpoint.kept; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.kept _)
theorem live (r : Ref) : Steady (Endpoint.live r) := by unfold Endpoint.live; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.live _)
theorem takeMask (r : Ref) (n : Nat) : Steady (Endpoint.takeMask r n) := by unfold Endpoint.takeMask; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.takeMask _ _)
theorem takeChunk (r : Ref) (n : Nat) (p : Purpose) : Steady (Endpoint.takeChunk r n p) := by unfold Endpoint.takeChunk; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.takeChunk _ _ _)
theorem grant (r : Ref) (n : Nat) (m : Material) : Steady (Endpoint.grant r n m) := by unfold Endpoint.grant; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.grant _ _ _)
theorem spendStart (r : Ref) : Steady (Endpoint.spendStart r) := by unfold Endpoint.spendStart; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.spendStart _)
theorem released (r : Ref) (n : Nat) : Steady (Endpoint.released r n) := by unfold Endpoint.released; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.released _ _)
theorem step {α : Type} (r : Ref) {m : M α} (h : Steady m) : Steady (Endpoint.step r m) := by unfold Endpoint.step; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible refine Wires.step _ ?_)
theorem status (r : Ref) : Steady (Core.status r) := by unfold Core.status; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.status _)
theorem side (r : Ref) (x : Role) : Steady (Core.side r x) := by unfold Core.side; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.side _ _)
theorem stream (r : Ref) (x : Role) : Steady (Core.stream r x) := by unfold Core.stream; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.stream _ _)
theorem active (r : Ref) : Steady (Core.active r) := by unfold Core.active; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.active _)
theorem settled (r : Ref) : Steady (Core.settled r) := by unfold Core.settled; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.settled _)
theorem transition (r : Ref) : Steady (Core.transition r) := by unfold Core.transition; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.transition _)
theorem rotationAllowed (r : Ref) : Steady (Core.rotationAllowed r) := by unfold Core.rotationAllowed; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.rotationAllowed _)
theorem localBatch (r : Ref) (x : List Nat) : Steady (localBatch r x) := by unfold Host.localBatch; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.localBatch _ _)
theorem issueLocal (r : Ref) (n : Nat) : Steady (Core.issueLocal r n) := by unfold Core.issueLocal; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.issueLocal _ _)
theorem fetchLocal (r : Ref) (b : Batch) : Steady (Core.fetchLocal r b) := by unfold Core.fetchLocal; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.fetchLocal _ _)
theorem nextParent (r : Ref) : Steady (Endpoint.nextParent r) := by unfold Endpoint.nextParent; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.nextParent _)
theorem endpointStart (C : Crypto) (r : Ref) (n : Nat) : Steady (Endpoint.start C r n) := by unfold Endpoint.start; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.endpointStart _ _ _)
theorem coreStart (C : Crypto) (r : Ref) : Steady (Core.start C r) := by unfold Core.start; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.coreStart _ _)
theorem streamReceive (C : Crypto) (r : Ref) (n : Nat) (x : List (Nat × Bytes)) (y : Bytes) : Steady (Endpoint.streamReceive C r n x y) := by unfold Endpoint.streamReceive; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.streamReceive _ _ _ _ _)
theorem receiveRound (C : Crypto) (r : Ref) (x : List Bytes) : Steady (Endpoint.receiveRound C r x) := by unfold Endpoint.receiveRound; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.receiveRound _ _ _)
theorem coreReceive (C : Crypto) (r : Ref) (x : Loose (List (Loose Bytes))) : Steady (Core.receive C r x) := by unfold Core.receive; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.coreReceive _ _ _)
theorem streamAnswer (r : Ref) (n : Nat) (x : Bytes) : Steady (Endpoint.streamAnswer r n x) := by unfold Endpoint.streamAnswer; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.streamAnswer _ _ _)
theorem confirm (r : Ref) (x : Bytes) : Steady (Endpoint.confirm r x) := by unfold Endpoint.confirm; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.confirm _ _)
theorem coreFinish (r : Ref) (x : Loose Bytes) : Steady (Core.finish r x) := by unfold Core.finish; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.coreFinish _ _)
theorem fence (r : Ref) (x : Spot) : Steady (Core.fence r x) := by unfold Core.fence; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.fence _ _)
theorem coreSettle (r : Ref) (x : Spot) : Steady (Core.settle r x) := by unfold Core.settle; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.coreSettle _ _)
theorem prepare (r : Ref) : Steady (Core.prepareRotation r) := by unfold Core.prepareRotation; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.prepare _)
theorem resume (r : Ref) (n m : Nat) : Steady (Core.resume r n m) := by unfold Core.resume; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.resume _ _ _)
theorem identities (a b : Ref) (n m : Nat) : Steady (identities a b n m) := by unfold Host.identities; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.identities _ _ _ _)
theorem marksOf (a b : Ref) : Steady (marksOf a b) := by unfold Host.marksOf; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.marksOf _ _)
theorem connection {α : Type} {m : M α} (h : Steady m) : Steady (connection m) :=
  bind Steady.mayRefuse fun _ => h
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible refine Wires.connection ?_)
theorem witness (a b c : Nat) (d : Nat × Nat) (e f : Bool) (g : Nat) (h : Bool) (i : List Nat) (j : Nat) (k : List Nat) (l : Option Nat) : Steady (witness a b c d e f g h i j k l) := by unfold Host.witness; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible refine Wires.witness _ _ _ _ _ _ _ _ _ _ _ ?_)
theorem floor  : Steady (Controller.floor) := by unfold Controller.floor; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.floor)
theorem history  : Steady (Controller.history) := by unfold Controller.history; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.history)
theorem stage  : Steady (Controller.stage) := by unfold Controller.stage; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.stage)
theorem commit (a b : Nat) (c : Nat × Nat) (d : Nat) (e : List Nat) : Steady (Controller.commit a b c d e) := by unfold Controller.commit; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.commit _ _ _ _ _)
theorem publish (n : Nat) (x : List Nat) : Steady (Controller.publish n x) := by unfold Controller.publish; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.publish _ _)
theorem revoke  : Steady (Controller.revoke) := by unfold Controller.revoke; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.revoke)
theorem fail {α : Type} : Steady ((Controller.fail : M α)) := by unfold Controller.fail; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.fail)
theorem guard {α : Type} (x : Loose Request) {m : M α} (h : Steady m) : Steady (Controller.guard x m) := by unfold Controller.guard; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible refine Wires.guard _ ?_)
theorem authorize (x : Loose Request) : Steady (Controller.authorize x) := by unfold Controller.authorize; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.authorize _)
theorem matches_ (x : Option Batch) (y : List Nat) : Steady (Controller.matches x y) := by unfold Controller.matches; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.matches_ _ _)
theorem agree (x y : Batch) : Steady (Controller.agree x y) := by unfold Controller.agree; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.agree _ _)
theorem select (x : Loose (List (Loose Int))) : Steady (Controller.select x) := by unfold Controller.select; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.select _)
theorem dropStaged (r : Ref) : Steady (dropStaged r) := by unfold Host.dropStaged; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.dropStaged _)
theorem sweep (r : Ref) : Steady (Endpoint.sweep r) := by unfold Endpoint.sweep; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.sweep _)
theorem moveStaged (r : Ref) : Steady (moveStaged r) := by unfold Host.moveStaged; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.moveStaged _)
theorem finish_ (r : Ref) (x : Handover) : Steady (Endpoint.finish r x) := by unfold Endpoint.finish; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.finish_ _ _)
theorem newCreate (s : Slot) : Steady (New.create s) := by cases s <;> unfold New.create <;> steadily
theorem newTables (s : Slot) : Steady (New.tables s) := by
  cases s <;> unfold New.tables <;> exact Steady.access _ fun _ _ _ e => by cases e; rfl
theorem newInsert (s : Slot) (f : Store → Store) : Steady (New.insert s f) := by
  cases s with
  | final r =>
    refine Steady.access _ fun w _ _ e => ?_
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨_,_,_,rfl⟩ := e; rfl
  | staged r =>
    refine Steady.access _ fun w _ _ e => ?_
    split at e <;> cases e; rfl
theorem newAnchor (s : Slot) (n : Nat) : Steady (New.anchor s n) := by
  cases s <;> unfold New.anchor <;> steadily
theorem newRemove (s : Slot) : Steady (New.remove s) := by cases s <;> unfold New.remove <;> steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible first
  | exact Wires.newCreate _ | exact Wires.newTables _ | exact Wires.newInsert _ _
  | exact Wires.newAnchor _ _ | exact Wires.newRemove _)
theorem provision (s : Slot) (r : Role) (x : Bytes) (a b c : Nat) (o : Option Opening) (d e f : Nat) :
    Steady (provision s r x a b c o d e f) := by unfold Host.provision; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.provision _ _ _ _ _ _ _ _ _ _)
theorem newStore (r p : Ref) (x : Bytes) (n : Nat) (o : Option Opening) : Steady (Endpoint.newStore r p x n o) := by unfold Endpoint.newStore; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.newStore _ _ _ _ _)
theorem paths (r p : Ref) : Steady (Endpoint.paths r p) := by unfold Endpoint.paths; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.paths _ _)
theorem successor (r : Ref) : Steady (Endpoint.successor r) := by unfold Endpoint.successor; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.successor _)
theorem samePlace (x : Handover) (p : Ref) : Steady (Endpoint.samePlace x p) := by unfold Endpoint.samePlace; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.samePlace _ _)
set_option maxHeartbeats 1000000 in
theorem handOver (C : Crypto) (r p : Ref) : Steady (Endpoint.handOver C r p) := by unfold Endpoint.handOver; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.handOver _ _ _)
set_option maxHeartbeats 1000000 in
theorem takeOver (C : Crypto) (r : Ref) (x : Bytes) (p : Ref) : Steady (Endpoint.takeOver C r x p) := by unfold Endpoint.takeOver; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.takeOver _ _ _ _)
theorem openWithReceipt (C : Crypto) (r : Ref) (x : Bytes) (n : Nat) : Steady (Endpoint.openWithReceipt C r x n) := by unfold Endpoint.openWithReceipt; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.openWithReceipt _ _ _ _)
theorem offerRotation (C : Crypto) (r p : Ref) : Steady (Core.offerRotation C r p) := by unfold Core.offerRotation; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.offerRotation _ _ _)
theorem takeRotation (C : Crypto) (r : Ref) (x : Bytes) (p : Ref) : Steady (Core.takeRotation C r x p) := by unfold Core.takeRotation; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.takeRotation _ _ _ _)
theorem activate (C : Crypto) (r : Ref) (x : Bytes) (n : Nat) : Steady (Core.activate C r x n) := by unfold Core.activate; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.activate _ _ _ _)
theorem closeHandle (r : Ref) : Steady (closeHandle r) := by unfold Host.closeHandle; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.closeHandle _)
theorem reload (r : Ref) (n : Nat) (x : Nat × Bytes × Bytes) : Steady (Endpoint.reload r n x) := by unfold Endpoint.reload; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.reload _ _ _)
theorem sessionLimits (r : Ref) : Steady (Endpoint.sessionLimits r) := by unfold Endpoint.sessionLimits; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.sessionLimits _)
theorem endpointOpen (r : Ref) (n : Nat) : Steady (Endpoint.open r n) := by unfold Endpoint.open; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.endpointOpen _ _)
theorem coreOpen (r : Ref) (n : Nat) : Steady (Core.open r n) := by unfold Core.open; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.coreOpen _ _)
theorem withCore {α : Type} (r : Ref) {f : Ref → M α} (h : ∀ r, Steady (f r)) : Steady (withCore r f) :=
  bind (coreOpen _ _) fun _ => bind (Steady.cleanup (h _) (closeHandle _)) fun _ =>
    bind (closeHandle _) fun _ => Steady.pure _
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible refine Wires.withCore _ ?_)
theorem start (C : Crypto) (x : Loose Request) : Steady (Controller.start C x) := by unfold Controller.start; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.start _ _)
theorem receive (C : Crypto) (x : Loose Request) (y : Loose (List (Loose Bytes))) : Steady (Controller.receive C x y) := by unfold Controller.receive; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.receive _ _ _)
theorem finish (x : Loose Request) (y : Loose Bytes) : Steady (Controller.finish x y) := by unfold Controller.finish; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.finish _ _)
theorem settle (x : Loose Request) (y : Loose Position) (z : Loose Bool) : Steady (Controller.settle x y z) := by unfold Controller.settle; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.settle _ _ _)
theorem recover (x : Loose Request) : Steady (Controller.recoverPrefix x) := by unfold Controller.recoverPrefix; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.recover _)
theorem release (x : Loose Request) (y : Loose (List (Loose Int))) : Steady (Controller.release x y) := by unfold Controller.release; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.release _ _)
theorem offer (C : Crypto) (x : Loose Request) : Steady (Controller.offer C x) := by unfold Controller.offer; steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.offer _ _)
set_option maxHeartbeats 1000000 in
theorem rotate (C : Crypto) (x : Loose Request) (y : Loose Bytes) : Steady (Controller.rotate C x y) := by
  unfold Controller.rotate
  refine bind (authorize _) fun _ => bind (self _) fun _ => bind (self _) fun _ => ?_
  dsimp only
  steadily
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible exact Wires.rotate _ _ _)

end Wires

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
