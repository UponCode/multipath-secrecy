import BCRun.Final.TightRules
import HostDevice

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Every function of the translated controller keeps `Tight` (`TightRules.lean`) in every outcome and from every
surroundings, and so does every history from `provision_pair` on (`next_tight`, `provision_tight`). The lemmas are in the
order of `HostSizes.lean`. A lemma that ends in `_ok` also says something about the returned value.
-/

/-- Structural rules. Nothing is unfolded. -/
macro "tight_core" : tactic => `(tactic| with_reducible first
  | refine Tightly.next ?_ ?_ | refine Tightly.ite ?_ ?_
  | exact Tightly.pure _ trivial | exact Tightly.raise | exact Tightly.attr _ _ fun _ _ _ _ => trivial
  | exact Tightly.self _ fun _ _ => trivial
  | intro _)
/-- The leaves and methods proved so far. The lemmas below add themselves. -/
syntax "tight_leaf" : tactic
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible first
  | exact Tightly.setAttr _ _ (fun _ h => h) (fun _ h => h) (fun _ _ h => h) | exact Tightly.look _ fun _ _ => trivial
  | exact Tightly.find _ fun _ _ _ _ => trivial | exact Tightly.coin
  | exact Tightly.token.stays | exact Tightly.choice | exact Tightly.ticketTest _ _ _ _ _ _ _
  | exact Tightly.need _ fun _ _ => trivial | exact Tightly.loose _
  | exact Tightly.xorB _ _
  | exact Tightly.spend _ _ _ | exact Tightly.row _ _ fun _ _ => trivial
  | exact Tightly.ask _ _ fun _ _ => trivial | refine Tightly.setDev _ _ ?_ | refine Tightly.guarded _ _ _ ?_
  | assumption
  | refine Tightly.transaction _ ?_ | refine Tightly.cleanup ?_ ?_ | refine Tightly.attempt ?_
  | refine Tightly.each (I := fun _ => True) _ _ ?_ _ trivial
  | refine Tightly.mapEach _ _ ?_)
macro "tight_rest" : tactic => `(tactic| first
  | exact Tightly.setAttr _ _ (fun _ h => h) (fun _ h => h) (fun _ _ h => h)
  | exact Tightly.setAttr _ _ (fun _ h => h) (fun _ h => h) (fun _ _ _ => Nat.succ_le_succ (Nat.zero_le _))
  | exact Tightly.edit _ fun _ h => h | exact Tightly.policyGuarded _ _ fun _ h => h
  | exact Tightly.siteEdit _ _ fun _ => rfl
  | (rename_i h; exact ⟨⟨h.names,h.floor,h.out,h.tries,h.place,h.phase,h.used,h.caps,h.old⟩,fun _ y => y⟩)
  | (rename_i h; exact ⟨⟨h.names,h.floor,h.out,nofun,h.place,h.phase,h.used,h.caps,fun _ => nofun⟩,fun _ y => y⟩)
  | exact Tightly.setSelf _ fun _ h => h
  | exact Tightly.durable _ (fun _ h => h.outer rfl rfl rfl rfl rfl rfl) fun _ => rfl
  | exact Tightly.replace _ (fun _ h => h.outer rfl rfl rfl rfl rfl rfl) fun _ => rfl
  | split)
macro "tighten" : tactic => `(tactic| (repeat' first | tight_core | tight_leaf | tight_rest))

namespace Solid
variable {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} {ρ : Ref → Prop}

theorem mayRefuse : Stays κ θ ρ mayRefuse := by unfold Host.mayRefuse; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.mayRefuse)
/-- A statement that touches neither the device part nor the intent. -/
theorem execSame (r : Ref) (f : Store → Store) (h : ∀ s, (f s).dev = s.dev ∧ (f s).intent = s.intent ∧ (f s).role = s.role ∧ (f s).generation = s.generation) :
    Stays κ θ ρ (Sql.exec r fun s => some ((),f s)) := Tightly.exec _ _ fun s _ _ k e => by
  cases e
  obtain ⟨a,b,c,d⟩ := h s
  exact ⟨⟨a ▸ k.dev,b ▸ k.aim,c ▸ k.role,by rw [d,a]; exact k.door⟩,trivial⟩

theorem generation (r : Ref) : Stays κ θ ρ (Sql.generation r) := by unfold Sql.generation; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.generation _)
theorem mark (r : Ref) : Stays κ θ ρ (Sql.mark r) := by unfold Sql.mark; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.mark _)
theorem setMark (r : Ref) (n : Nat) : Stays κ θ ρ (Sql.setMark r n) := execSame _ _ fun _ => ⟨rfl,rfl,rfl,rfl⟩
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.setMark _ _)
theorem setGeneration (r : Ref) (n : Nat) (h : (κ r).kind ≠ .door) : Stays κ θ ρ (Sql.setGeneration r n) := Tightly.exec _ _ fun s _ _ k e => by
  cases e
  exact ⟨⟨k.dev,k.aim,k.role,fun x => absurd x h⟩,trivial⟩
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.setGeneration _ _ (by assumption))
theorem changed (r : Ref) (s : Store) : Stays κ θ ρ (Sql.changed r s) := by unfold Sql.changed; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.changed _ _)
theorem mask (r : Ref) (n : Nat) : Stays κ θ ρ (Sql.mask r n) := by unfold Sql.mask; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.mask _ _)
theorem dropMask (r : Ref) (n : Nat) : Stays κ θ ρ (Sql.dropMask r n) := by unfold Sql.dropMask; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.dropMask _ _)
theorem chunk (r : Ref) (n : Nat) : Stays κ θ ρ (Sql.chunk r n) := by unfold Sql.chunk; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.chunk _ _)
theorem dropChunk (r : Ref) (n : Nat) : Stays κ θ ρ (Sql.dropChunk r n) := Tightly.setDev _ _ fun _ h =>
  ⟨⟨fun x k => h.names x (List.mem_filter.mp k).1,h.floor,h.out,h.tries,h.place,h.phase,h.used,h.caps,h.old⟩,fun _ y => y⟩
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.dropChunk _ _)
theorem addMasks (r : Ref) : ∀ xs : List (Nat × Bytes), Stays κ θ ρ (Sql.addMasks r xs)
  | [] => Tightly.pure _ trivial
  | (i,x)::xs => by
    unfold Sql.addMasks
    refine Tightly.next (addMasks r xs) fun _ => Tightly.dev _ _ fun d _ _ k e => ?_
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨u,_,_,rfl⟩ := e
    exact ⟨⟨⟨k.names,k.floor,k.out,k.tries,k.place,k.phase,k.used,k.caps,k.old⟩,fun _ y => y⟩,trivial⟩
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.addMasks _ _)
theorem addChunk (r : Ref) (n : Nat) (x : Bytes) (h : 8 ≤ n ∧ n < parentLimit) : Stays κ θ ρ (Sql.addChunk r n x) := by
  unfold Sql.addChunk
  refine Tightly.dev _ _ fun d _ _ k e => ?_
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨u,hu,_,rfl⟩ := e
  cases Sizes.insert_eq hu
  refine ⟨⟨⟨fun y hy => ?_,k.floor,k.out,k.tries,k.place,k.phase,k.used,k.caps,k.old⟩,fun _ y => y⟩,trivial⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact k.names y hy
theorem addRecovery (r : Ref) (n : Nat) (x y : Bytes) : Stays κ θ ρ (Sql.addRecovery r n x y) := by
  unfold Sql.addRecovery
  refine Tightly.dev _ _ fun d _ _ k e => ?_
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨u,_,_,rfl⟩ := e
  exact ⟨⟨⟨k.names,k.floor,k.out,k.tries,k.place,k.phase,k.used,k.caps,k.old⟩,fun _ y => y⟩,trivial⟩
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.addRecovery _ _ _ _)
theorem addRecoveryPair (r : Ref) (n : Nat) (x : List Bytes) : Stays κ θ ρ (Sql.addRecoveryPair r n x) := by
  unfold Sql.addRecoveryPair; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.addRecoveryPair _ _ _)
theorem dropRecovery (r : Ref) (n : Nat) : Stays κ θ ρ (Sql.dropRecovery r n) := by unfold Sql.dropRecovery; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.dropRecovery _ _)
theorem recovery (r : Ref) (n : Nat) : Stays κ θ ρ (Sql.recovery r n) := by unfold Sql.recovery; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.recovery _ _)
theorem firstMask (r : Ref) : Stays κ θ ρ (Sql.firstMask r) := by unfold Sql.firstMask; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.firstMask _)
/-- An intent names the next store of the device. -/
theorem setIntent (r : Ref) (p : Option Ref) (h : ∀ x, p = some x → x = r.next) : Stays κ θ ρ (Sql.setIntent r p) :=
  Tightly.exec _ _ fun s _ _ k e => by cases e; exact ⟨⟨k.dev,h,k.role,k.door⟩,trivial⟩
theorem noIntent (r : Ref) : Stays κ θ ρ (Sql.setIntent r none) := setIntent r none nofun
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.noIntent _)
theorem intent (r : Ref) : Stays κ θ ρ (Sql.intent r) := by unfold Sql.intent; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.intent _)
theorem heldSecret (r : Ref) : Stays κ θ ρ (Sql.heldSecret r) := by unfold Sql.heldSecret; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.heldSecret _)
theorem missing (r : Ref) (x : List Nat) : Stays κ θ ρ (Sql.missing r x) := by unfold Sql.missing; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.missing _ _)
theorem addRecord (r : Ref) (h : Handover) (k : h.place = r.next) : Stays κ θ ρ (Sql.addRecord r h) := by
  unfold Sql.addRecord
  refine Tightly.dev _ _ fun d _ _ x e => ?_
  split at e
  · cases e
    exact ⟨⟨⟨x.names,x.floor,x.out,x.tries,fun _ e => by cases e; exact k,x.phase,x.used,x.caps,x.old⟩,fun _ y => y⟩,trivial⟩
  · cases e
theorem remember (r : Ref) (b : Bool) (n : Nat) (x : Bytes) : Stays κ θ ρ (Endpoint.remember r b n x r.next) := by
  unfold Endpoint.remember
  refine Tightly.next (by tighten) fun _ => Tightly.next (addRecord r _ rfl) fun _ => ?_
  tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.remember _ _ _ _)
theorem readMark (r : Ref) : Stays κ θ ρ (readMark r) := by unfold Host.readMark; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.readMark _)
theorem publishMark (r : Ref) : Stays κ θ ρ (publishMark r) := by unfold Host.publishMark; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.publishMark _)
theorem peek (r : Ref) : Stays κ θ ρ (peek r) := by unfold Host.peek; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.peek _)
theorem anchored (r : Ref) : Stays κ θ ρ (Endpoint.anchored r) := by unfold Endpoint.anchored; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.anchored _)
theorem writeAnchor (r : Ref) : Stays κ θ ρ (Endpoint.writeAnchor r) := by unfold Endpoint.writeAnchor; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.writeAnchor _)
theorem policyRead : Stays κ θ ρ Policy.read := Tightly.policyRead.stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.policyRead)
theorem siteRead (n : Nat) : Stays κ θ ρ (Site.read n) := by unfold Site.read; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.siteRead _)
theorem wireId (n : Nat) : Stays κ θ ρ (wireId n) := by unfold Host.wireId; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.wireId _)
theorem parseFrame (x : Bytes) (n : Nat) : Stays κ θ ρ (parseFrame x n) := by unfold Host.parseFrame; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.parseFrame _ _)
theorem children_ok (n : Nat) : Tightly κ θ ρ (children n) fun _ => 8 ≤ n ∧ n < parentLimit := by
  unfold Host.children
  refine Tightly.ite (fun _ => Tightly.raise) fun h => Tightly.pure _ ?_
  simp only [Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h
theorem children (n : Nat) : Stays κ θ ρ (children n) := (children_ok n).stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.children _)
theorem fromRaw (x : Bytes) (n m : Nat) : Stays κ θ ρ (fromRaw x n m) := by unfold Host.fromRaw; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.fromRaw _ _ _)
/-- The label after the one of a handle whose numbers are held. -/
theorem nextLabel_ok (r : Ref) : Tightly κ θ ρ (nextLabel r) fun n => ∀ x, (κ r).kind = .held x → n = x.1 + 1 := by
  unfold Host.nextLabel
  exact Tightly.bind (P := fun n => ∀ x, (κ r).kind = .held x → n = x.1) (Tightly.attr _ _ fun h k _ _ x e => congrArg Prod.fst (k.2 x e))
    fun _ k => Tightly.ite (fun _ => Tightly.pure _ fun x e => congrArg (· + 1) (k x e)) fun _ => Tightly.raise
theorem nextLabel (r : Ref) : Stays κ θ ρ (nextLabel r) := (nextLabel_ok r).stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.nextLabel _)
theorem twoFrames (x : Loose (List (Loose Bytes))) : Stays κ θ ρ (twoFrames x) := by unfold Host.twoFrames; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.twoFrames _)
theorem blockNames (x : Loose (List (Loose Int))) : Stays κ θ ρ (blockNames x) := by unfold Host.blockNames; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.blockNames _)
theorem samePosition (x : Loose Position) (y : Option Spot) : Stays κ θ ρ (samePosition x y) := by unfold Host.samePosition; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.samePosition _ _)
theorem roundTag (C : Crypto) (r : Ref) (x y : Bytes) : Stays κ θ ρ (Endpoint.roundTag C r x y) := by unfold Endpoint.roundTag; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.roundTag _ _ _ _)
theorem verify (C : Crypto) (r : Ref) (x : Option Bytes) (y z : Bytes) : Stays κ θ ρ (Endpoint.verify C r x y z) := by unfold Endpoint.verify; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.verify _ _ _ _ _)
theorem kept (r : Ref) : Stays κ θ ρ (Endpoint.kept r) := by unfold Endpoint.kept; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.kept _)
theorem live (r : Ref) : Stays κ θ ρ (Endpoint.live r) := by unfold Endpoint.live; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.live _)
theorem takeMask (r : Ref) (n : Nat) : Stays κ θ ρ (Endpoint.takeMask r n) := by unfold Endpoint.takeMask; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.takeMask _ _)
theorem takeChunk (r : Ref) (n : Nat) (p : Purpose) : Stays κ θ ρ (Endpoint.takeChunk r n p) := by unfold Endpoint.takeChunk; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.takeChunk _ _ _)
theorem grant_ok (r : Ref) (n : Nat) (m : Material) :
    Tightly κ θ ρ (Endpoint.grant r n m) fun _ => 8 ≤ n ∧ n < parentLimit := by
  unfold Endpoint.grant
  refine Tightly.bind (children_ok n) ?_
  rintro ⟨left,right⟩ h
  exact Tightly.next (addMasks _ _) fun _ => Tightly.next (addChunk _ _ _ h) fun _ => Tightly.pure _ h
theorem grant (r : Ref) (n : Nat) (m : Material) : Stays κ θ ρ (Endpoint.grant r n m) := (grant_ok r n m).stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.grant _ _ _)
theorem spendStart (r : Ref) (n : (κ r).kind ≠ .door) : Stays κ θ ρ (Endpoint.spendStart r) := by
  unfold Endpoint.spendStart
  exact Tightly.next (by tighten) fun _ => Tightly.next (Tightly.guarded _ _ _ fun _ h =>
    ⟨⟨h.names,h.floor,h.out,h.tries,h.place,h.phase,h.used,h.caps,h.old⟩,fun y => absurd y n⟩) fun _ => by tighten
/-- A step on the store `r`. A body that raises may leave anything in that store. -/
theorem step_within {α : Type} {P : α → Prop} (r : Ref) {m : M α} (h : Within κ θ ρ r m P) :
    Tightly κ θ ρ (Endpoint.step r m) P := by
  unfold Endpoint.step
  dsimp only
  refine Tightly.bind (P := fun x => P x.2) (Within.transaction ?_) ?_
  · refine Within.next (generation _) fun _ => Within.next (by tighten) fun _ =>
      Within.ite (fun _ => Within.whole Tightly.raise) fun _ => Within.next (mark _) fun _ => Within.next (by tighten) fun _ =>
        Within.next (by tighten) fun _ => Within.ite (fun _ => Within.whole Tightly.raise) fun _ =>
          Within.next (by tighten) fun _ => Within.bind h fun a k => Within.next (changed _ _) fun _ =>
            Within.next (by tighten) fun _ => Within.whole (Tightly.pure _ k)
  · rintro ⟨c,a⟩ k
    exact Tightly.next (by tighten) fun _ => Tightly.pure _ k
theorem step {α : Type} {P : α → Prop} (r : Ref) {m : M α} (h : Tightly κ θ ρ m P) :
    Tightly κ θ ρ (Endpoint.step r m) P := step_within r (Within.whole h)
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible refine Solid.step _ ?_)
theorem status (r : Ref) : Stays κ θ ρ (Core.status r) := by unfold Core.status; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.status _)
theorem side_same (r : Ref) (x : Role) : Tightly κ θ ρ (Core.side r x) fun q => r = q := by
  unfold Core.side
  exact Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => Tightly.raise) fun _ => Tightly.pure _ rfl
theorem side (r : Ref) (x : Role) : Stays κ θ ρ (Core.side r x) := (side_same r x).stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.side _ _)
theorem stream_same (r : Ref) (x : Role) : Tightly κ θ ρ (Core.stream r x) fun q => r = q := by
  unfold Core.stream
  exact Tightly.bind (side_same r x) fun _ h => Tightly.next (live _) fun _ => Tightly.pure _ h
theorem stream (r : Ref) (x : Role) : Stays κ θ ρ (Core.stream r x) := (stream_same r x).stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.stream _ _)
theorem active (r : Ref) : Stays κ θ ρ (Core.active r) := by unfold Core.active; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.active _)
theorem settled (r : Ref) : Stays κ θ ρ (Core.settled r) := by unfold Core.settled; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.settled _)
theorem transition (r : Ref) : Stays κ θ ρ (Core.transition r) := by unfold Core.transition; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.transition _)
theorem rotationAllowed (r : Ref) : Stays κ θ ρ (Core.rotationAllowed r) := by unfold Core.rotationAllowed; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.rotationAllowed _)
/-- `with self._step():` around a body that releases keys. -/
theorem step_leads {α : Type} {P : α → Prop} (r : Ref) {m : M α} (h : Leads κ (bump κ) θ ρ m P) :
    Leads κ (bump κ) θ ρ (Endpoint.step r m) P := by
  have le := bump_le κ
  unfold Endpoint.step
  dsimp only
  refine Leads.after (P := fun x => P x.2) (Leads.transaction _ le ?_) ?_
  · refine Leads.next le (generation _) fun _ => Leads.next le (by tighten) fun _ => Leads.ite (fun _ => Leads.of le Tightly.raise) fun _ =>
      Leads.next le (mark _) fun _ => Leads.next le (by tighten) fun _ => Leads.next le (by tighten) fun _ =>
        Leads.ite (fun _ => Leads.of le Tightly.raise) fun _ => Leads.next le (by tighten) fun _ => Leads.after h fun a k => ?_
    exact Tightly.next (changed _ _) fun _ => Tightly.next (by tighten) fun _ => Tightly.pure _ k
  · rintro ⟨c,a⟩ k
    exact Tightly.next (by tighten) fun _ => Tightly.pure _ k
/-- 32 keys for each name. -/
theorem localBatch (r : Ref) (names : List Nat) (few : names.length ≤ 250) :
    Leads κ (bump κ) θ ρ (localBatch r names) fun b => ∀ n ∈ b.names, n < parentLimit := by
  have loop : ∀ (xs : List Nat) (keys : List Bytes), keys.length + 32 * xs.length ≤ 8000 →
      Tightly κ θ ρ (Host.each (fun (keys : List Bytes) name => do
        if (!(decide (12 ≤ name) && decide (name < parentLimit))) then do
          raise
        else do
          let chunk ← Endpoint.takeChunk r name .local
          match chunk with
          | none => do
            raise
          | some chunk => do
            if (decide (chunk.length ≠ (1024 + 16))) then do
              raise
            else do
              let keys := keys ++ pieces chunk
              pure keys) keys xs) fun keys => keys.length ≤ 8000 ∧ ∀ n ∈ xs, n < parentLimit := by
    intro xs
    induction xs with
    | nil => intro keys h; exact Tightly.pure _ ⟨by simpa using h,nofun⟩
    | cons x xs ih =>
      intro keys h
      refine Tightly.bind (P := fun k : List Bytes => k.length + 32 * xs.length ≤ 8000 ∧ x < parentLimit) ?_ fun k y =>
        (ih k y.1).mono fun _ z => ⟨z.1,fun n m => (List.mem_cons.1 m).elim (fun e => e ▸ y.2) (z.2 n)⟩
      refine Tightly.ite (fun _ => Tightly.raise) fun range => Tightly.next (takeChunk _ _ _) fun chunk => ?_
      cases chunk with
      | none => exact Tightly.raise
      | some chunk =>
        refine Tightly.ite (fun _ => Tightly.raise) fun _ => Tightly.pure _ ⟨?_,by simp at range; exact range.2⟩
        rw [List.length_append,pieces_length]
        rw [List.length_cons] at h
        omega
  unfold Host.localBatch
  refine Leads.before (bump_le κ) (loop names [] (by simp only [List.length_nil]; omega)) fun keys h => ?_
  unfold Endpoint.released
  exact Leads.after (P := fun _ => True) (Leads.after (Leads.count r _ h.1) fun _ _ => Tightly.pure (P := fun _ => True) () trivial) fun _ _ =>
    Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => Tightly.pure _ h.2
theorem issueLocal (r : Ref) (n : Nat) : Leads κ (bump κ) θ ρ (Core.issueLocal r n) fun b => ∀ n ∈ b.names, n < parentLimit := by
  have le := bump_le κ
  unfold Core.issueLocal
  refine Leads.before (P := fun _ => n ≤ 250) le (Tightly.ite (fun h => Tightly.pure _ h.2) fun _ => Tightly.raise) fun _ few => ?_
  refine Leads.next le (by tighten) fun _ => Leads.next le (by tighten) fun _ => step_leads _ ?_
  refine Leads.next le (by tighten) fun names => Leads.ite (fun _ => Leads.of le Tightly.raise) fun c => localBatch _ _ ?_
  have c : names.length = n := by simpa using c
  omega
theorem fetchLocal (r : Ref) (b : Batch) : Leads κ (bump κ) θ ρ (Core.fetchLocal r b) fun _ => True := by
  have le := bump_le κ
  unfold Core.fetchLocal
  refine Leads.next le (by tighten) fun _ => Leads.next le (by tighten) fun _ => Leads.next le (by tighten) fun _ =>
    Leads.next le (by tighten) fun _ => Leads.ite (fun _ => Leads.of le Tightly.raise) fun c => step_leads _ ?_
  have few : b.names.length ≤ 250 := by
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true',Bool.not_eq_true,Bool.not_eq_false,Bool.and_eq_true,decide_eq_true_eq] at c
    exact c.1.1.2.2
  refine Leads.next le (by tighten) fun _ => Leads.ite (fun _ => Leads.of le (Tightly.pure _ trivial)) fun _ => ?_
  exact Leads.after (localBatch _ _ few) fun _ _ => Tightly.pure _ trivial
theorem nextParent (r : Ref) : Stays κ θ ρ (Endpoint.nextParent r) := by unfold Endpoint.nextParent; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.nextParent _)
theorem endpointStart (C : Crypto) (r : Ref) (n : Nat) (al : r.role = .alice) (nd : (κ r).kind ≠ .door) :
    Stays κ θ ρ (Endpoint.start C r n) := by
  have sp := spendStart (θ := θ) (ρ := ρ) r nd
  unfold Endpoint.start
  refine Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => Tightly.raise) fun _ => ?_
  refine Tightly.next (live _) fun _ => Tightly.bind (children_ok n) ?_
  rintro ⟨left,right⟩ lim
  have k : ∀ p, Stays κ θ ρ (Sql.guarded r p fun d => {d with outstanding := n}) := fun p =>
    Tightly.guarded _ _ _ fun _ h => ⟨⟨h.names,h.floor,.inr ⟨al,lim⟩,h.tries,h.place,h.phase,h.used,h.caps,h.old⟩,fun _ y => y⟩
  dsimp only
  repeat' first | with_reducible exact k _ | tight_core | tight_leaf | tight_rest
theorem coreStart (C : Crypto) (r : Ref) (al : r.role = .alice) (nd : (κ r).kind ≠ .door) : Stays κ θ ρ (Core.start C r) := by
  have k := fun n => endpointStart (θ := θ) (ρ := ρ) C r n al nd
  unfold Core.start
  refine Tightly.bind (side_same r _) ?_
  rintro _ rfl
  repeat' first | with_reducible exact k _ | tight_core | tight_leaf | tight_rest
theorem streamReceive (C : Crypto) (r : Ref) (n : Nat) (x : List (Nat × Bytes)) (y : Bytes) :
    Stays κ θ ρ (Endpoint.streamReceive C r n x y) := by
  unfold Endpoint.streamReceive
  refine Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => ?_
  dsimp only
  refine Tightly.ite (fun _ => Tightly.raise) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.ite (fun _ => Tightly.pure _ trivial) fun _ => ?_
  refine Tightly.next (mask _ _) fun _ => Tightly.next (by tighten) fun raw => Tightly.next (verify _ _ _ _ _) fun _ =>
    Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => Tightly.pure _ trivial) fun _ => ?_
  refine Tightly.next (fromRaw _ _ _) fun m => Tightly.bind (grant_ok _ _ _) fun _ lim => ?_
  refine Tightly.next (Tightly.setDev _ _ fun _ h => ⟨⟨h.names,lim.2,h.out,h.tries,h.place,h.phase,h.used,h.caps,h.old⟩,fun _ y => y⟩) fun _ => ?_
  tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.streamReceive _ _ _ _ _)
theorem receiveRound (C : Crypto) (r : Ref) (x : List Bytes) : Stays κ θ ρ (Endpoint.receiveRound C r x) := by
  unfold Endpoint.receiveRound; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.receiveRound _ _ _)
theorem coreReceive (C : Crypto) (r : Ref) (x : Loose (List (Loose Bytes))) : Stays κ θ ρ (Core.receive C r x) := by unfold Core.receive; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.coreReceive _ _ _)
theorem streamAnswer (r : Ref) (n : Nat) (x : Bytes) : Stays κ θ ρ (Endpoint.streamAnswer r n x) := by
  unfold Endpoint.streamAnswer
  have k : ∀ p, Stays κ θ ρ (Sql.guarded r p fun d => {d with outstanding := 0}) := fun p =>
    Tightly.guarded _ _ _ fun _ h => ⟨⟨h.names,h.floor,.inl rfl,h.tries,h.place,h.phase,h.used,h.caps,h.old⟩,fun _ y => y⟩
  dsimp only
  repeat' first | with_reducible exact k _ | tight_core | tight_leaf | tight_rest
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.streamAnswer _ _ _)
theorem confirm (r : Ref) (x : Bytes) : Stays κ θ ρ (Endpoint.confirm r x) := by unfold Endpoint.confirm; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.confirm _ _)
theorem coreFinish (r : Ref) (x : Loose Bytes) : Stays κ θ ρ (Core.finish r x) := by unfold Core.finish; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.coreFinish _ _)
/-- The new floor is the old one or a name below `2^31`. -/
theorem fence (r : Ref) (x : Spot) : Stays κ θ ρ (Core.fence r x) := by
  unfold Core.fence
  refine Tightly.next (stream _ _) fun ep => Tightly.next (active _) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => Tightly.raise) fun c => ?_
  simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_true,Bool.not_eq_false,Bool.and_eq_true,
    decide_eq_true_eq] at c
  refine Tightly.next (step _ (Tightly.bind (Tightly.ask _ _ (P := fun n => n < parentLimit) fun _ h => h.floor)
    fun n h => Tightly.next (Tightly.setDev _ _ fun d k => ⟨⟨k.names,?_,k.out,k.tries,k.place,k.phase,k.used,k.caps,k.old⟩,fun _ y => y⟩)
      fun _ => Tightly.pure _ trivial)) fun _ => Tightly.pure _ trivial
  show rule Dispatch.fenceDecisionTree n x.name 0 0 0 < parentLimit
  rw [fence_rule]
  exact Nat.max_lt.mpr ⟨h,c.2.2⟩
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.fence _ _)
theorem coreSettle (r : Ref) (x : Spot) : Stays κ θ ρ (Core.settle r x) := by
  unfold Core.settle
  have k : ∀ r p, Stays κ θ ρ (Sql.guarded r p fun d => {d with outstanding := 0}) := fun r p =>
    Tightly.guarded _ _ _ fun _ h => ⟨⟨h.names,h.floor,.inl rfl,h.tries,h.place,h.phase,h.used,h.caps,h.old⟩,fun _ y => y⟩
  dsimp only
  repeat' first | with_reducible exact k _ _ | tight_core | tight_leaf | tight_rest
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.coreSettle _ _)
theorem prepare (r : Ref) (bob : r.role = .bob) : Stays κ θ ρ (Core.prepareRotation r) := by
  have k : ∀ p, Stays κ θ ρ (Sql.guarded r p fun d => {d with phase := 1}) := fun p => Tightly.guarded _ _ _ fun _ h =>
    ⟨⟨h.names,h.floor,h.out,h.tries,h.place,⟨(by decide : 1 ≤ 2),fun e => absurd (bob.symm.trans e) (by decide),fun e => by cases e⟩,h.used,h.caps,h.old⟩,
      fun _ y => y⟩
  unfold Core.prepareRotation
  refine Tightly.bind (stream_same r _) ?_
  rintro _ rfl
  repeat' first | with_reducible exact k _ | tight_core | tight_leaf | tight_rest
theorem resume (r : Ref) (n m : Nat) : Stays κ θ ρ (Core.resume r n m) := by
  have k : ∀ r p, Stays κ θ ρ (Sql.guarded r p fun d => {d with phase := 0}) := fun r p => Tightly.guarded _ _ _ fun _ h =>
    ⟨⟨h.names,h.floor,h.out,h.tries,h.place,⟨Nat.zero_le _,fun _ => rfl,fun e => by cases e⟩,h.used,h.caps,h.old⟩,fun _ y => y⟩
  unfold Core.resume
  repeat' first | with_reducible exact k _ _ | tight_core | tight_leaf | tight_rest
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.resume _ _ _)
theorem identities (a b : Ref) (n m : Nat) : Stays κ θ ρ (identities a b n m) := by unfold Host.identities; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.identities _ _ _ _)
/-- The marks of two open handles are positive. -/
theorem marksOf_ok (a b : Ref) : Tightly κ θ ρ (marksOf a b) fun m => (ρ a → 1 ≤ m.1) ∧ (ρ b → 1 ≤ m.2) := by
  unfold Host.marksOf
  exact Tightly.bind (P := fun n => ρ a → 1 ≤ n) (Tightly.attr _ _ fun _ _ _ h => h) fun _ x =>
    Tightly.bind (P := fun n => ρ b → 1 ≤ n) (Tightly.attr _ _ fun _ _ _ h => h) fun _ y => Tightly.pure _ ⟨x,y⟩
theorem marksOf (a b : Ref) : Stays κ θ ρ (marksOf a b) := (marksOf_ok a b).stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.marksOf _ _)
theorem connection {α : Type} {P : α → Prop} {m : M α} (h : Tightly κ θ ρ m P) : Tightly κ θ ρ (connection m) P :=
  Tightly.next mayRefuse fun _ => h
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible refine Solid.connection ?_)
theorem witness (a b c : Nat) (d : Nat × Nat) (e f : Bool) (g : Nat) (h : Bool) (i : List Nat) (j : Nat) (k : List Nat) (l : Option Nat) : Stays κ θ ρ (witness a b c d e f g h i j k l) := by unfold Host.witness; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible refine Solid.witness _ _ _ _ _ _ _ _ _ _ _ ?_)
theorem floor_ok : Tightly κ θ ρ Controller.floor fun m => 1 ≤ m.1 ∧ 1 ≤ m.2 := by
  unfold Controller.floor
  exact Tightly.next mayRefuse fun _ => Tightly.bind (Tightly.bind Tightly.policyRead fun _ h => Tightly.pure _ h.1)
    fun _ h => Tightly.next mayRefuse fun _ => Tightly.pure _ h
theorem floor : Stays κ θ ρ Controller.floor := floor_ok.stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.floor)
theorem history_ok : Tightly κ θ ρ Controller.history fun xs => ∀ x ∈ xs, x ≠ 0 := by
  unfold Controller.history
  refine Tightly.bind (Tightly.bind Tightly.policyRead fun p h => Tightly.pure _ ?_) fun _ h =>
    Tightly.next mayRefuse fun _ => Tightly.pure _ h
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h.2.1
  · exact List.mem_singleton.mp hx ▸ h.2.2
theorem history : Stays κ θ ρ Controller.history := history_ok.stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.history)
/-- The stamp that becomes `prior` is one of the two stamps of the row. -/
theorem stage : Stays κ θ ρ Controller.stage := by
  unfold Controller.stage
  refine Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => Tightly.raise) fun _ => ?_
  unfold Controller.history
  refine Tightly.of fun w h k => ?_
  refine sat_bind (sat_bind (sat_self _ ?_))
  refine sat_bind (sat_bind (sat_bind (sat_find _ (fun p hp => ?_) h.fallen)))
  refine sat_pure _ (sat_bind (sat_mayRefuse (sat_pure _ (sat_pure _ ?_)) h.fallen))
  refine sat_ite (fun _ => sat_raise h.fallen) fun c => ?_
  have stamps := h.policy p hp
  have c : w.ctl.stamp ≠ 0 := by
    have c : w.ctl.stamp = p.prior ∨ w.ctl.stamp = p.pending := Decidable.or_iff_not_imp_left.mpr (by simpa using c)
    rcases c with c | c
    · exact c ▸ stamps.2.1
    · exact c ▸ stamps.2.2
  refine sat_bind (sat_token (fun n => sat_bind (sat_self _ ?_)) h.fallen)
  exact (Tightly.next (Tightly.edit (fun p => {p with prior := w.ctl.stamp, pending := n + 1})
    fun _ q => ⟨q.1,c,Nat.succ_ne_zero n⟩) fun _ => Tightly.pure (n+1) trivial).at_ h k
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.stage)
theorem commit (a b : Nat) (c : Nat × Nat) (d : Nat) (e : List Nat) : Stays κ θ ρ (Controller.commit a b c d e) := by unfold Controller.commit; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.commit _ _ _ _ _)
theorem publish (n : Nat) (x : List Nat) : Stays κ θ ρ (Controller.publish n x) := by
  unfold Controller.publish
  refine Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => Tightly.next (marksOf _ _) fun marks =>
    Tightly.next (Tightly.transaction _ ?_) fun _ => by tighten
  refine Tightly.next policyRead fun row => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.bind floor_ok fun f hf => Tightly.ite (fun _ => Tightly.raise) fun c => ?_
  have c : 1 ≤ marks.1 ∧ 1 ≤ marks.2 := by
    simp only [not_or,Nat.not_lt] at c
    exact ⟨Nat.le_trans hf.1 c.2.2.2.2.1,Nat.le_trans hf.2 c.2.2.2.2.2⟩
  exact Tightly.next (Tightly.edit _ fun _ q => ⟨c,q.2⟩) fun _ => by tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.publish _ _)
theorem revoke : Stays (fall κ) θ Nil Controller.revoke := by unfold Controller.revoke; tighten
/-- `_fail` never returns. -/
theorem fail {α : Type} {P : α → Prop} : Tightly κ θ ρ (Controller.fail : M α) P := Tightly.of fun w h _ => by
  unfold Controller.fail
  exact sat_bind ((revoke.at_ h.fallen nofun).mono (fun _ _ x => sat_raise x.1) fun _ x => by rw [fall_fall] at x; exact x)
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.fail)
theorem guard {α : Type} (x : Loose Request) {m : M α} (h : Stays κ θ ρ m) : Stays κ θ ρ (Controller.guard x m) := by
  unfold Controller.guard; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible refine Solid.guard _ ?_)
theorem authorize (x : Loose Request) : Stays κ θ ρ (Controller.authorize x) := by unfold Controller.authorize; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.authorize _)
theorem matches_ (x : Option Batch) (y : List Nat) : Stays κ θ ρ (Controller.matches x y) := by unfold Controller.matches; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.matches_ _ _)
theorem agree (x y : Batch) : Stays κ θ ρ (Controller.agree x y) := by unfold Controller.agree; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.agree _ _)
theorem select (x : Loose (List (Loose Int))) : Stays κ θ ρ (Controller.select x) := by unfold Controller.select; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.select _)
theorem dropStaged (r : Ref) : Stays κ θ ρ (dropStaged r) := by
  unfold Host.dropStaged
  exact Tightly.next (Tightly.durable _ (fun _ h => h.put_staged r none nofun) fun _ => rfl) fun _ => by tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.dropStaged _)
theorem sweep (r : Ref) : Stays κ θ ρ (Endpoint.sweep r) := by unfold Endpoint.sweep; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.sweep _)
/-- A staged store that is moved into place is the store of the same device. -/
theorem moveStaged (r : Ref) : Stays κ θ ρ (moveStaged r) := by
  have a : ∀ s : Option (Option Store) × Option Store, (∀ t, s.1 = some (some t) → StoreTight (κ r) r t) →
      Stays κ θ ρ (durable fun w => {w with store := put w.store r (s.1.getD none)}) := fun s hs =>
    Tightly.durable _ (fun _ h => h.put_store r _ fun t e => hs t (by
      cases h : s.1 with
      | none => rw [h] at e; cases e
      | some o => rw [h] at e; exact congrArg some e)) fun _ => rfl
  have b : Stays κ θ ρ (durable fun w => {w with staged := put w.staged r none}) :=
    Tightly.durable _ (fun _ h => h.put_staged r none nofun) fun _ => rfl
  have c : ∀ {β : Type} {Q : β → Prop} {f : Option (Option Store) × Option Store → M β},
      (∀ s, (∀ t, s.1 = some (some t) → StoreTight (κ r) r t) → Tightly κ θ ρ (f s) Q) →
      Tightly κ θ ρ (look (fun w => (w.staged r,w.store r)) >>= f) Q := fun k =>
    Tightly.bind (Tightly.look _ fun w h t e => (h.staged r t e).1) k
  unfold Host.moveStaged
  dsimp only
  repeat' first
    | with_reducible refine c ?_ | with_reducible exact a _ (by assumption) | with_reducible exact b
    | tight_core | tight_leaf | tight_rest
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.moveStaged _)
theorem finish_ (r : Ref) (x : Handover) : Stays κ θ ρ (Endpoint.finish r x) := by unfold Endpoint.finish; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.finish_ _ _)
/-- What `provision` is given for the place `p`: the role of `p`, and good numbers if those of `p` are to be known. -/
structure Good (k : Lv) (p : Ref) (r : Role) (label checks answers depth starts cap : Nat) : Prop where
  role : r = .bob → p.role = .bob
  allot : k.known → Allot label depth starts cap
  caps : k.known → (1 ≤ checks ∧ checks < 9223372036854775808) ∧ 1 ≤ answers ∧ answers < 9223372036854775808
theorem provision (s : Slot) (r : Role) (x : Bytes) (a b c : Nat) (o : Option Opening) (d e f : Nat)
    (good : Good (κ (Sizes.place s)) (Sizes.place s) r a b c d e f) (tries : ∀ y, o = some y → 1 ≤ y.left ∧ y.left ≤ 8)
    (old : (κ (Sizes.place s)).known → ∀ y, o = some y → y.old < 18446744073709551616) :
    Stays κ θ ρ (provision s r x a b c o d e f) := by
  refine Tightly.of fun w h p => ?_
  have begun : Tight κ θ (s.begun w) ∧ Marks ρ (s.begun w) := by
    cases s with
    | final q => exact ⟨h,p⟩
    | staged q => exact ⟨h.put_staged q _ nofun,p⟩
  have erased : ∀ v, Tight κ θ v → Tight κ θ (s.erased v) := by
    intro v k
    cases s with
    | final q => exact k.put_store q _ nofun
    | staged q => exact k.put_staged q _ nofun
  have marked : ∀ v m, Tight κ θ v → Tight κ θ (s.marked v m) := by
    intro v m k
    cases s <;> exact k.outer rfl rfl rfl rfl rfl rfl
  have held : ∀ v m, Marks ρ v → Marks ρ (s.marked v m) := by
    intro v m k
    cases s <;> exact k
  have phase : (madeStore r x a b c o d e f 0).dev.phase ≤ 2 ∧
      ((Sizes.place s).role = .alice → (madeStore r x a b c o d e f 0).dev.phase = 0) ∧
      ((madeStore r x a b c o d e f 0).dev.phase = 2 → d ≠ 0) := by
    show (if d ≠ 0 ∧ r = .bob then 2 else 0) ≤ 2 ∧ ((Sizes.place s).role = .alice → (if d ≠ 0 ∧ r = .bob then 2 else 0) = 0) ∧
      ((if d ≠ 0 ∧ r = .bob then 2 else 0) = 2 → d ≠ 0)
    by_cases h : d ≠ 0 ∧ r = .bob
    · simp only [h.1,h.2,ne_eq,not_false_eq_true,and_self,ite_true]
      exact ⟨by decide,fun k => absurd ((good.role h.2).symm.trans k) (by decide),fun _ => trivial⟩
    · simp only [h,ite_false]
      exact ⟨by decide,fun _ => trivial,fun k => by cases k⟩
  have fill : ∀ i, Tight κ θ (s.fill (s.begun w) (madeStore r x a b c o d e f i)) ∧
      Marks ρ (s.fill (s.begun w) (madeStore r x a b c o d e f i)) := by
    intro i
    have k : StoreTight (κ (Sizes.place s)) (Sizes.place s) (madeStore r x a b c o d e f i) :=
      ⟨⟨nofun,(by decide : 0 < parentLimit),.inl rfl,tries,nofun,phase,Nat.zero_le _,fun k => ⟨good.allot k,good.caps k⟩,old⟩,nofun,good.role,
        fun _ => ⟨(by decide : 0 + 1 < 9223372036854775808),Nat.zero_le _⟩⟩
    cases s with
    | final q => exact ⟨begun.1.put_store q _ fun t e => by cases e; exact k,begun.2⟩
    | staged q => exact ⟨begun.1.put_staged q _ fun t e => by cases e; exact ⟨k,rfl,rfl⟩,begun.2⟩
  exact provision_run _ _ _ _ _ _ _ _ _ _ h.fallen begun.1.fallen (erased _ begun.1).fallen
    (fun i => ⟨(fill _).1.fallen,(erased _ (fill _).1).fallen,fun m => ⟨(marked _ m (fill _).1).fallen,(erased _ (marked _ m (fill _).1)).fallen⟩,
      fun m n => ⟨(marked _ n (marked _ m (fill _).1)).fallen,(erased _ (marked _ n (marked _ m (fill _).1))).fallen⟩⟩)
    fun _ i => ⟨marked _ _ (marked _ _ (fill _).1),held _ _ (held _ _ (fill _).2),trivial⟩
/-- The numbers of a next epoch are known only if the handle of the present one is held. -/
def Up (κ : Ref → Lv) (r : Ref) : Prop :=
  (κ r.next).known → ∃ x : Nat × Nat × Nat × Nat, (κ r).kind = .held x ∧ Allot x.1 x.2.1 x.2.2.1 x.2.2.2
/-- What `_successor` has checked. -/
def Later (κ : Ref → Lv) (r : Ref) (n : Nat) : Prop := ∀ x, (κ r).kind = .held x → n = x.1 + 1 ∧ x.2.1 + 1 < x.2.2.2
/-- The next store copies the two limits and the numbers of the handle. -/
theorem newStore (r : Ref) (x : Bytes) (n : Nat) (o : Option Opening) (up : Up κ r) (label : Later κ r n)
    (tries : ∀ y, o = some y → 1 ≤ y.left ∧ y.left ≤ 8)
    (old : (κ r.next).known → ∀ y, o = some y → y.old < 18446744073709551616) : Stays κ θ ρ (Endpoint.newStore r r.next x n o) := by
  unfold Endpoint.newStore
  refine Tightly.bind (Tightly.ask _ _ (P := fun l => (κ r).known → (1 ≤ l.1 ∧ l.1 < 9223372036854775808) ∧
    1 ≤ l.2 ∧ l.2 < 9223372036854775808) fun _ h k => (h.caps k).2) fun l hl => ?_
  refine Tightly.next ?_ fun _ => Tightly.pure _ trivial
  refine Tightly.bind (P := fun z => z = .bob → r.role = .bob)
    (Tightly.attr _ _ fun _ _ k _ => k) fun role hr => ?_
  refine Tightly.bind (P := fun z => ∀ x, (κ r).kind = .held x → z = x.2.1)
    (Tightly.attr _ _ fun _ h _ _ x e => congrArg (fun x => x.2.1) (h.2 x e)) fun depth hd => ?_
  refine Tightly.bind (P := fun z => ∀ x, (κ r).kind = .held x → z = x.2.2.1)
    (Tightly.attr _ _ fun _ h _ _ x e => congrArg (fun x => x.2.2.1) (h.2 x e)) fun starts hs => ?_
  refine Tightly.bind (P := fun z => ∀ x, (κ r).kind = .held x → z = x.2.2.2)
    (Tightly.attr _ _ fun _ h _ _ x e => congrArg (fun x => x.2.2.2) (h.2 x e)) fun cap hc => ?_
  refine provision _ _ _ _ _ _ _ _ _ _ ⟨hr,fun k => ?_,fun k => ?_⟩ tries old
  · obtain ⟨x,e,a⟩ := up k
    rw [(label x e).1,hd x e,hs x e,hc x e]
    exact a.next (label x e).2
  · obtain ⟨x,e,_⟩ := up k
    exact hl (by unfold Lv.known; rw [e]; trivial)
theorem paths_same (r : Ref) : Tightly κ θ ρ (Endpoint.paths r r.next) fun q => q = r.next := by
  unfold Endpoint.paths
  refine Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.next (by tighten) fun _ => Tightly.next (step _ (Tightly.next (setIntent _ _ fun _ e => by
      cases e; rfl) fun _ => by tighten)) fun _ => Tightly.pure _ rfl
theorem successor_ok (r : Ref) : Tightly κ θ ρ (Endpoint.successor r) (Later κ r) := by
  unfold Endpoint.successor
  refine Tightly.bind (P := fun z => ∀ x, (κ r).kind = .held x → z = x.2.1)
    (Tightly.attr _ _ fun _ h _ _ x e => congrArg (fun x => x.2.1) (h.2 x e)) fun depth hd => ?_
  refine Tightly.bind (P := fun z => ∀ x, (κ r).kind = .held x → z = x.2.2.2)
    (Tightly.attr _ _ fun _ h _ _ x e => congrArg (fun x => x.2.2.2) (h.2 x e)) fun cap hc => ?_
  refine Tightly.ite (fun _ => Tightly.raise) fun c => (nextLabel_ok _).mono fun n h x e => ⟨h x e,?_⟩
  have c : depth + 1 < cap := Nat.lt_of_not_le (by simpa using c)
  rw [hd x e,hc x e] at c
  exact c
theorem successor (r : Ref) : Stays κ θ ρ (Endpoint.successor r) := (successor_ok r).stays
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.successor _)
theorem samePlace (x : Handover) (p : Ref) : Stays κ θ ρ (Endpoint.samePlace x p) := by unfold Endpoint.samePlace; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.samePlace _ _)
theorem handOver (C : Crypto) (r : Ref) (up : Up κ r) : Stays κ θ ρ (Endpoint.handOver C r r.next) := by
  unfold Endpoint.handOver
  refine Tightly.next (by tighten) fun record => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.ite (fun _ => Tightly.raise) fun _ => Tightly.next (by tighten) fun _ => ?_
  cases record with
  | some record => tighten
  | none =>
  refine Tightly.next (by tighten) fun _ => Tightly.next (live _) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => Tightly.pure _ trivial) fun _ => ?_
  refine Tightly.bind (paths_same r) ?_
  rintro _ rfl
  refine Tightly.next (Tightly.cleanup (step r ?_) (by tighten)) fun _ => by tighten
  refine Tightly.next (by tighten) fun rows => Tightly.ite (fun _ => by tighten) fun _ => ?_
  dsimp only
  refine Tightly.ite (fun _ => Tightly.raise) fun _ => Tightly.next (by tighten) ?_
  rintro ⟨carrier,key⟩
  dsimp only
  refine Tightly.ite (fun _ => Tightly.raise) fun _ => Tightly.bind (successor_ok _) fun label hl => ?_
  refine Tightly.next (by tighten) fun ticket => ?_
  refine Tightly.next (Tightly.bind (Tightly.attr _ _ (P := fun n => (κ r).known → n < 18446744073709551616) fun _ h _ _ => h.1)
    fun old ho => newStore r _ _ _ up hl (fun y e => by cases e; exact (by decide : 1 ≤ 8 ∧ 8 ≤ 8)) fun k y e => by
      cases e; obtain ⟨x,e,_⟩ := up k; exact ho (by unfold Lv.known; rw [e]; trivial)) fun _ => ?_
  exact Tightly.next (by tighten) fun _ => Tightly.next (remember _ _ _ _) fun _ => Tightly.pure _ trivial
theorem takeOver (C : Crypto) (r : Ref) (x : Bytes) (up : Up κ r) :
    Stays κ θ ρ (Endpoint.takeOver C r x r.next) := by
  unfold Endpoint.takeOver
  refine Tightly.next (by tighten) fun record => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.ite (fun _ => Tightly.raise) fun _ => Tightly.next (by tighten) fun _ => ?_
  cases record with
  | some record => tighten
  | none =>
  refine Tightly.next (live _) fun _ => Tightly.next (by tighten) fun _ => ?_
  dsimp only
  refine Tightly.next (parseFrame _ _) ?_
  rintro ⟨carrier,payload⟩
  refine Tightly.next mayRefuse fun _ => Tightly.bind (paths_same r) ?_
  rintro _ rfl
  refine Tightly.next (by tighten) fun other => ?_
  refine Tightly.next (Tightly.cleanup (step r ?_) (by tighten)) fun _ => by tighten
  refine Tightly.ite (fun _ => by tighten) fun _ => Tightly.ite (fun _ => by tighten) fun _ => ?_
  refine Tightly.next (takeChunk _ _ _) fun chunk => ?_
  cases chunk with
  | none => tighten
  | some chunk =>
  dsimp only
  refine Tightly.next (successor _) fun _ => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.ite (fun _ => by tighten) fun _ => Tightly.bind (successor_ok _) fun label hl =>
      Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => by tighten) fun _ =>
        Tightly.ite (fun _ => by tighten) fun _ => ?_
  refine Tightly.next (by tighten) fun chunks => Tightly.ite (fun _ => by tighten) fun _ => ?_
  exact Tightly.next (newStore r _ _ _ up hl nofun fun _ => nofun) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.next (remember _ _ _ _) fun _ => Tightly.pure _ trivial
theorem hm_assoc {α β γ : Type} (m : M α) (f : α → M β) (g : β → M γ) :
    ((m >>= f) >>= g) = m >>= fun a => f a >>= g := by
  funext e w
  show (match (match m e w with
    | (.ok a,e,w) => f a e w | (.raised,e,w) => (.raised,e,w) | (.died,e,w) => (.died,e,w)) with
    | (.ok a,e,w) => g a e w | (.raised,e,w) => (.raised,e,w) | (.died,e,w) => (.died,e,w)) = _
  show _ = (match m e w with
    | (.ok a,e,w) => (f a >>= g) e w | (.raised,e,w) => (.raised,e,w) | (.died,e,w) => (.died,e,w))
  rcases m e w with ⟨r,e',v⟩
  cases r <;> rfl
/-- The last try is taken off in one statement and the row is deleted in the next one, so an opening row that stays has a
try left. -/
theorem openWithReceipt (C : Crypto) (r : Ref) (x : Bytes) (n : Nat) :
    Stays κ θ ρ (Endpoint.openWithReceipt C r x n) := by
  unfold Endpoint.openWithReceipt
  refine Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => Tightly.pure _ trivial) fun _ =>
    Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => Tightly.raise) fun _ =>
      Tightly.next (step_within r ?_) fun _ => by tighten
  refine Within.next mayRefuse fun _ => Within.next mayRefuse fun _ => Within.bind (P := fun row => ∀ o, row = some o → o.left ≤ 8)
    (Within.whole (Tightly.ask _ _ fun _ h o e => (h.tries o e).2)) fun row hrow => ?_
  cases row with
  | none => exact Within.whole (by tighten)
  | some o =>
  dsimp only
  refine Within.ite (fun _ => Within.whole Tightly.raise) fun _ => Within.ite (fun _ => Within.whole Tightly.raise) fun _ => ?_
  refine Within.next (heldSecret _) fun _ => Within.next (by tighten) fun _ => Within.next (by tighten) fun _ => ?_
  refine Within.bind (P := fun _ => True) (Within.ite (fun _ => Within.whole (by tighten)) fun _ => ?_) fun _ _ =>
    Within.whole (by tighten)
  by_cases c : o.left - 1 ≤ 0
  · simp only [c,decide_true,ite_true,hm_assoc]
    refine Within.twice _ _ (fun d h => ⟨⟨h.names,h.floor,h.out,nofun,h.place,h.phase,h.used,h.caps,fun _ => nofun⟩,fun _ y => y⟩) fun _ =>
      Within.whole (by tighten)
  · refine Within.whole (Tightly.next (Tightly.setDev _ _ fun d h => ⟨⟨h.names,h.floor,h.out,?_,h.place,h.phase,h.used,h.caps,?_⟩,fun _ y => y⟩) fun _ =>
      by tighten)
    · intro y e
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨Nat.lt_of_not_le c,Nat.le_trans (Nat.sub_le _ _) (hrow o rfl)⟩
    · intro k y e
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
      exact h.old k z hz
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.openWithReceipt _ _ _ _)
theorem offerRotation (C : Crypto) (r : Ref) (up : Up κ r) : Stays κ θ ρ (Core.offerRotation C r r.next) := by
  unfold Core.offerRotation
  refine Tightly.bind (side_same _ _) ?_
  rintro _ rfl
  have k := handOver (κ := κ) (θ := θ) (ρ := ρ) C r up
  tighten
theorem takeRotation (C : Crypto) (r : Ref) (x : Bytes) (up : Up κ r) :
    Stays κ θ ρ (Core.takeRotation C r x r.next) := by
  unfold Core.takeRotation
  refine Tightly.next (by tighten) fun _ => Tightly.bind (side_same _ _) ?_
  rintro _ rfl
  have k := takeOver (κ := κ) (θ := θ) (ρ := ρ) C r x up
  tighten
theorem activate (C : Crypto) (r : Ref) (x : Bytes) (n : Nat) : Stays κ θ ρ (Core.activate C r x n) := by unfold Core.activate; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.activate _ _ _ _)
theorem closeHandle (r : Ref) (n : ¬ρ r) (f : ∀ x, (κ r).kind ≠ .held x) : Stays κ θ ρ (closeHandle r) :=
  Tightly.setAttr _ _ (fun _ _ => Num.blank f) (fun _ _ e => by cases e) fun k => absurd k n
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible
  first | exact Solid.closeHandle _ (fun h => h) (fall_free _ _) | exact Solid.closeHandle _ (fun h => h) (Zero.free _))
/-- A handle that a function may write in any order, and a store that need not be opened once more. -/
def Low (k : Lv) : Prop := k.kind = .wild ∨ k.kind = .small
theorem Low.free {k : Lv} (h : Low k) (x : Nat × Nat × Nat × Nat) : k.kind ≠ .held x := by rcases h with e | e <;> rw [e] <;> exact nofun
theorem Low.door {k : Lv} (h : Low k) : k.kind ≠ .door := by rcases h with e | e <;> rw [e] <;> exact nofun
theorem reload (r : Ref) (n : Nat) (x : Nat × Bytes × Bytes) : Stays κ θ ρ (Endpoint.reload r n x) := by
  unfold Endpoint.reload; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.reload _ _ _)
theorem sessionLimits (r : Ref) : Stays κ θ ρ (Endpoint.sessionLimits r) := by unfold Endpoint.sessionLimits; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.sessionLimits _)
/-- An opened handle has made its first step. -/
theorem endpointOpen (r : Ref) (n : Nat) (low : Low (κ r)) : Marking κ θ ρ r (Endpoint.open r n) := by
  have g := low.door
  unfold Endpoint.open
  refine Marking.after (P := fun _ => True) mayRefuse fun _ _ => Marking.after (P := fun _ => True) (by tighten) fun _ _ =>
    Marking.cleanup ?_ (by tighten)
  refine Marking.after (P := fun _ => True) mayRefuse fun _ _ => Marking.before (Marking.transaction _ ?_) fun _ => by tighten
  refine Marking.after (Tightly.row _ (fun s => ((κ r).known → s.dev.label < 18446744073709551616) ∧ (s.role = .bob → r.role = .bob))
    fun s h => ⟨fun k => (h.dev.caps k).1.1,h.role⟩)
    fun row hr => Marking.after (P := fun _ => True) mayRefuse fun _ _ =>
      Marking.after (P := fun _ => True) (Tightly.setAttr _ _ (fun _ _ => ⟨hr.1,fun x e => absurd e (low.free x)⟩)
        (fun _ _ => hr.2) fun _ _ h => h) fun _ _ => ?_
  repeat' first
    | exact Marking.before (Marking.set _ (fun _ h => h) (fun _ => rfl) fun _ => Nat.succ_le_succ (Nat.zero_le _)) fun _ => by tighten
    | refine Marking.after (P := fun _ => True) (Tightly.setAttr _ _ (fun _ h => ⟨h.1,fun x e => absurd e (low.free x)⟩)
        (fun _ h => h) fun _ _ h => h) fun _ _ => ?_
    | refine Marking.after (P := fun _ => True) (by tighten) fun _ _ => ?_
    | exact Marking.raise
    | refine Marking.ite (fun _ => ?_) fun _ => ?_
theorem coreOpen (r : Ref) (n : Nat) (low : Low (κ r)) : Marking κ θ ρ r (Core.open r n) := by
  unfold Core.open
  exact Marking.before (endpointOpen r n low) fun _ => by tighten
/-- A handle that is open for the length of a block. -/
theorem withCore_ok {α : Type} {P : α → Prop} (r : Ref) {f : Ref → M α} (low : Low (κ r)) (n : ¬ρ r) (h : Tightly κ θ (pin ρ r) (f r) P) :
    Tightly κ θ ρ (withCore r f) P := Tightly.of fun w x y => by
  unfold Host.withCore
  refine sat_bind (((coreOpen (κ := κ) (θ := θ) (ρ := ρ) r 0 low).at_ x y).mono (fun _ v z => ?_) fun _ z => z)
  refine sat_bind (((Tightly.cleanup h (closeHandle r (fun h => h) (fall_free κ r))).at_ z.1 z.2).mono (fun a u q => ?_) fun _ z => z)
  exact ((Tightly.next (closeHandle r n low.free) fun _ => Tightly.pure a q.2.2).at_ q.1 fun r e => q.2.1 r (.inr e))

/-! The commands, for histories: nothing is known about the numbers. -/

variable {u : Ref → Nat}
theorem low0 (r : Ref) : Low (Zero u r) := .inl rfl
theorem up0 (r : Ref) : Up (Zero u) r := fun k => k.elim
theorem revoke0 : Stays (Zero u) θ Nil Controller.revoke := revoke (κ := Zero u)
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.revoke0)
/-- The wiring of a live controller: both devices are at the depth `D`. -/
def At (D : Nat) : Ref × Ref × Nat → Prop := fun x => x = (⟨.alice,D⟩,⟨.bob,D⟩,D)
theorem getA {D : Nat} : Tightly κ (At D) ρ (self? Control.a) fun r => r = ⟨.alice,D⟩ :=
  Tightly.self _ fun _ h => congrArg Prod.fst h
theorem getB {D : Nat} : Tightly κ (At D) ρ (self? Control.b) fun r => r = ⟨.bob,D⟩ :=
  Tightly.self _ fun _ h => congrArg (fun x => x.2.1) h
theorem getDepth {D : Nat} : Tightly κ (At D) ρ (self? Control.depth) fun n => n = D :=
  Tightly.self _ fun _ h => congrArg (fun x => x.2.2) h
theorem start (C : Crypto) (x : Loose Request) {D : Nat} : Stays (Zero u) (At D) Nil (Controller.start C x) := by
  unfold Controller.start
  refine guard x (Tightly.next (authorize _) fun _ => Tightly.bind getA ?_)
  rintro _ rfl
  exact coreStart C _ rfl nofun
theorem receive (C : Crypto) (x : Loose Request) (y : Loose (List (Loose Bytes))) : Stays (Zero u) θ Nil (Controller.receive C x y) := by unfold Controller.receive; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.receive _ _ _)
theorem finish (x : Loose Request) (y : Loose Bytes) : Stays (Zero u) θ Nil (Controller.finish x y) := by unfold Controller.finish; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.finish _ _)
theorem settle (x : Loose Request) (y : Loose Position) (z : Loose Bool) : Stays (Zero u) θ Nil (Controller.settle x y z) := by unfold Controller.settle; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.settle _ _ _)
theorem recover (x : Loose Request) : Stays (Zero u) θ Nil (Controller.recoverPrefix x) := by unfold Controller.recoverPrefix; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.recover _)
/-- Two batches of at most 8000 keys. -/
def more (u : Ref → Nat) : Ref → Nat := fun r => u r + 8000
theorem more_le (u : Ref → Nat) (r : Ref) : Lv.le (Zero (more u) r) (Zero u r) := bump_le (Zero u) r
theorem release (x : Loose Request) (y : Loose (List (Loose Int))) :
    Leads (Zero u) (Zero (more (more u))) θ Nil (Controller.release x y) fun b => ∀ n ∈ b.names, n < parentLimit := by
  have l1 := more_le u
  have l2 := more_le (more u)
  have l3 : ∀ r, Lv.le (Zero (more (more u)) r) (Zero u r) := fun r =>
    ⟨.inl rfl,Nat.le_trans (l1 r).2 (l2 r).2⟩
  unfold Controller.release
  refine Leads.next l3 (by tighten) fun _ => Leads.next l3 (by tighten) fun names => Leads.next l3 (by tighten) fun a => ?_
  refine Leads.bind (κ' := Zero (more u)) l2 (issueLocal (κ := Zero u) _ _) fun issued range => ?_
  refine Leads.next l2 (by tighten) fun _ => Leads.next l2 (by tighten) fun _ => Leads.next l2 (by tighten) fun b => ?_
  refine Leads.after (fetchLocal (κ := Zero (more u)) _ _) fun _ _ => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => Tightly.pure _ range
theorem offer (C : Crypto) (x : Loose Request) {D : Nat} :
    Stays (Zero u) (At D) Nil (Controller.offer C x) := by
  unfold Controller.offer
  refine guard x (Tightly.next (authorize _) fun _ => Tightly.next (Tightly.bind getA ?_) fun _ => by tighten)
  rintro _ rfl
  refine Tightly.bind getDepth ?_
  rintro _ rfl
  exact offerRotation C _ (up0 _)
theorem rotate (C : Crypto) (x : Loose Request) (y : Loose Bytes) {D : Nat} : Stays (Zero u) (At D) Nil (Controller.rotate C x y) := by
  unfold Controller.rotate
  refine Tightly.next (authorize _) fun _ => Tightly.bind getA ?_
  rintro _ rfl
  refine Tightly.bind getB ?_
  rintro _ rfl
  dsimp only
  refine Tightly.next (by tighten) fun record => ?_
  cases record with
  | none => exact Tightly.raise
  | some record =>
  refine Tightly.ite (fun _ => Tightly.raise) fun _ => Tightly.bind getDepth ?_
  rintro depth rfl
  refine Tightly.next (Tightly.next (offerRotation C _ (up0 _)) fun _ => by tighten) fun _ =>
    Tightly.ite (fun _ => Tightly.raise) fun _ => ?_
  have pre := prepare (κ := Zero u) (θ := At depth) (ρ := Nil) ⟨.bob,depth⟩ rfl
  refine Tightly.next (status _) fun _ => Tightly.next (by tighten) fun _ => ?_
  refine Tightly.next (Tightly.next (by tighten) fun _ => takeRotation C _ _ (up0 _)) fun taken => ?_
  refine Tightly.next (by tighten) fun _ => Tightly.bind (nextLabel_ok _) fun label _ => ?_
  refine Tightly.next (withCore_ok _ (low0 _) (fun h => h) (withCore_ok _ (low0 _) (fun h => h.elim nofun fun h => h) ?_)) fun _ => by tighten
  refine Tightly.next (by tighten) fun pins => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => ?_
  refine Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ =>
    Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => ?_
  refine Tightly.next (Tightly.transaction _ ?_) fun _ => by tighten
  refine Tightly.next (by tighten) fun _ => Tightly.next (by tighten) fun _ => Tightly.ite (fun _ => Tightly.raise) fun _ => ?_
  refine Tightly.bind (marksOf_ok _ _) fun marks lo => ?_
  exact Tightly.next (Tightly.edit _ fun _ q => ⟨⟨lo.1 (.inr (.inl rfl)),lo.2 (.inl rfl)⟩,q.2⟩) fun _ => by tighten

/-! Provisioning, the controller object and the commands. -/

theorem reserve (a b c : Nat) : Stays κ θ ρ (reserve a b c) := by
  unfold Host.reserve
  dsimp only
  refine Tightly.next mayRefuse fun _ => Tightly.ite (fun _ => Tightly.raise) fun h => ?_
  exact connection (Tightly.transaction _ (Tightly.next mayRefuse fun _ =>
    Tightly.next (Tightly.addRange _ (Nat.lt_of_not_le (by simpa using h))) fun _ => Tightly.pure _ trivial))
theorem create (r : Ref) (role : Role) (x : Bytes) (a b c d : Nat) (e : role = r.role) :
    Stays (Zero u) θ ρ (create r role x a b c d) := by
  unfold Host.create
  exact Tightly.next mayRefuse fun _ => Tightly.next mayRefuse fun _ => Tightly.next mayRefuse fun _ =>
    Tightly.next mayRefuse fun _ => Tightly.next (provision (.final r) role x a b b none 0 c d ⟨fun h => e ▸ h,fun k => k.elim,fun k => k.elim⟩ nofun fun _ => nofun)
      fun _ => Tightly.pure _ trivial
/-- The first row of the policy: the change counts are the marks of two open stores, the stamps are the pair number and a
fresh token. -/
theorem policyCreate (a b c d : Nat) (e f : Nat × Nat) (pair : a ≠ 0) (marks : 1 ≤ f.1 ∧ 1 ≤ f.2) :
    Stays κ θ ρ (Policy.create a b c d e f) := by
  unfold Policy.create
  refine Tightly.transaction _ (Tightly.bind Tightly.token fun n hn => Tightly.next (Tightly.access _ fun w _ v x e => ?_)
    fun _ => Tightly.pure _ trivial)
  split at e
  · cases e
    exact ⟨x.put_policy _ fun p e => by cases e; exact ⟨marks,pair,hn⟩,rfl,trivial⟩
  · cases e
theorem provisionPair (a b c d e f : Nat) :
    Stays (Zero u) θ Nil (provisionPair a b c d e f) := by
  unfold Host.provisionPair
  refine Tightly.next mayRefuse fun _ => Tightly.next mayRefuse fun _ => Tightly.bind Tightly.token fun pair hp => ?_
  refine Tightly.next mayRefuse fun _ => Tightly.next (reserve _ _ _) fun _ => Tightly.next Tightly.coin fun seed => ?_
  refine Tightly.next (Tightly.each (I := fun _ => True) _ _ (fun _ role _ _ =>
    Tightly.next (create _ _ _ _ _ _ _ rfl) fun _ => Tightly.pure _ trivial) _ trivial) fun _ => ?_
  refine Tightly.bind (P := fun x => 1 ≤ x.2.1 ∧ 1 ≤ x.2.2) (withCore_ok _ (low0 _) (fun h => h) (withCore_ok _ (low0 _)
    (fun h => h.elim nofun fun h => h) (Tightly.next (by tighten) fun _ => Tightly.bind (marksOf_ok _ _) fun marks lo =>
      Tightly.pure _ ⟨lo.1 (.inr (.inl rfl)),lo.2 (.inl rfl)⟩))) ?_
  rintro ⟨pins,marks⟩ lo
  refine Tightly.next mayRefuse fun _ => Tightly.next mayRefuse fun _ => Tightly.next (policyCreate _ _ _ _ _ _ hp lo) fun _ => ?_
  tighten
theorem close : Stays (Zero u) θ Nil Controller.close := by unfold Controller.close clearControl; tighten
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.close)
theorem close0 : Stays (fall (Zero u)) θ Nil Controller.close := close
macro_rules | `(tactic| tight_leaf) => `(tactic| with_reducible exact Solid.close0)
theorem controllerOpen (x : Loose Nat) : Stays (Zero u) Wild Nil (Controller.open x) := by
  unfold Controller.open
  have o : ∀ r n, Stays (Zero u) Wild Nil (Core.open r n) := fun r n => Tightly.of fun w x y =>
    ((coreOpen (κ := Zero u) (θ := Wild) (ρ := Nil) r n (low0 r)).at_ x y).mono (fun _ _ z => ⟨z.1,nofun,trivial⟩) fun _ z => z
  dsimp only
  repeat' first
    | with_reducible exact o _ _ | tight_core | tight_leaf
    | exact Tightly.setSelf _ fun _ _ => trivial | tight_rest

/-- Each of the ten commands of a live controller, in every outcome and from every surroundings. -/
theorem command (C : Crypto) (c : Command) (plain : ∀ p, c ≠ .construct p) {D : Nat} :
    Leads (Zero u) (Zero (more (more u))) (At D) Nil (c.run C) fun _ => True := by
  have k0 := fun x => start (u := u) C x (D := D)
  have k1 := fun x => offer (u := u) C x (D := D)
  have k2 := fun x y => rotate (u := u) C x y (D := D)
  have le : ∀ r, Lv.le (Zero (more (more u)) r) (Zero u r) := fun r =>
    ⟨.inl rfl,Nat.le_trans (more_le u r).2 (more_le (more u) r).2⟩
  cases c
  case release => exact Leads.after (release _ _) fun _ _ => Tightly.pure _ trivial
  all_goals refine Leads.of le ?_
  all_goals unfold Command.run
  case construct p => exact absurd rfl (plain p)
  case start => exact Tightly.next (k0 _) fun _ => Tightly.pure _ trivial
  case offer => exact Tightly.next (k1 _) fun _ => Tightly.pure _ trivial
  case rotate => exact Tightly.next (k2 _ _) fun _ => Tightly.pure _ trivial
  all_goals tighten

end Solid

/-- A live controller has the wiring `At` of its own depth. -/
theorem At.of {w : World} (h : Wired w) : Solid.At w.ctl.depth w.ctl.wires := by
  unfold Solid.At Control.wires; rw [h.a,h.b]

/-- One command with its surroundings, also when the process is lost. A store has released at most 16000 keys more. -/
theorem next_tight {C : Crypto} {m : Process} {u : Ref → Nat}
    (h : Tight (Zero u) Wild m.world) (wi : m.live = true → Wired m.world) (c : Command) (e : Env) :
    Tight (Zero (Solid.more (Solid.more u))) Wild (m.next C c e).1.world := by
  have le : ∀ r, Lv.le (Zero (Solid.more (Solid.more u)) r) (Zero u r) := fun r =>
    ⟨.inl rfl,Nat.le_trans (Solid.more_le u r).2 (Solid.more_le (Solid.more u) r).2⟩
  have h' := h.loose le (θ' := Wild) fun x => x
  have cmd := fun plain => Solid.command (u := u) C c plain (D := m.world.ctl.depth)
  generalize Solid.more (Solid.more u) = u' at *
  have built : ∀ p, Sat (Command.run C (.construct p)) m.world.lost (fun _ => Tight (Zero u') Wild) (Tight (Zero u') Wild) := fun p =>
    ((Tightly.next (Solid.controllerOpen p) fun _ =>
      Tightly.pure (P := fun _ => True) (none : Option Shown) trivial).at_ (h'.lost Zero.free) nofun).mono (fun _ _ x => x.1) fun _ x => x
  have go : (∀ p, c ≠ .construct p) → m.live = true → Sat (c.run C) m.world (fun _ => Tight (Zero u') Wild) (Tight (Zero u') Wild) :=
    fun plain l => ((cmd plain).at_ (h.loose (fun _ => Lv.le.refl _) fun _ => At.of (wi l)) nofun).mono
      (fun _ _ x => x.1.loose (fun _ => Lv.le.refl _) fun _ => trivial) fun _ x => x.loose (fun _ => Lv.le.refl _) fun _ => trivial
  unfold Process.next
  split
  · exact (h'.lost Zero.free)
  · rename_i p
    have k1 := built p e
    revert k1
    rcases Command.run C (.construct p) e m.world.lost with ⟨r,e',v⟩
    cases r <;> intro k1
    · exact k1
    · exact k1.lost Zero.free
    · exact k1.lost Zero.free
  · rename_i a b
    split
    · rename_i l
      have k0 := go b l e
      revert k0
      rcases Command.run C c e m.world with ⟨r,e',v⟩
      cases r <;> intro k0
      · exact k0
      · exact k0
      · exact k0.lost Zero.free
    · exact h'

/-- The files that `provision_pair` leaves, however it ends: no key has been released. -/
theorem provision_tight (client purpose label limit starts sessions : Nat) (e : Env) :
    Tight (Zero fun _ => 0) Wild (provisioned client purpose label limit starts sessions e).world := by
  have empty : Tight (Zero fun _ => 0) Wild World.empty :=
    ⟨fun _ _ e => (by cases e),fun _ _ e => (by cases e),fun r => Num.blank nofun,fun _ e => (by cases e),nofun,nofun,trivial⟩
  have k := (Solid.provisionPair (θ := Wild) client purpose label limit starts sessions).at_ empty nofun e
  unfold provisioned
  revert k
  rcases provisionPair client purpose label limit starts sessions e .empty with ⟨r,e',v⟩
  cases r <;> intro k
  · exact k.1.lost Zero.free
  · exact k.lost Zero.free
  · exact k.lost Zero.free
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
