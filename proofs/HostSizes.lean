import HostWidth

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Every function of the translated controller keeps the widths of `HostWidth.lean`, in every outcome and
from every environment (`Sizes.*`), and so does every history from `provision_pair` on
(`history_sized`). Lemmas about one function are in the order of `HostSteady.lean`. A lemma that ends in
`_width` also states the width of the returned value.
-/

/-- The two handles of the controller belong to Alice and to Bob. -/
theorem Yields.next_a {C : Crypto} {ρ : Option Ref} {β : Type} {Q : β → Prop} {f : Ref → M β}
    (k : ∀ a : Ref, a.role = .alice → Yields C ρ (f a) Q) : Yields C ρ (self? Control.a >>= f) Q :=
  Yields.bind (Yields.self (P := fun q => q.role = .alice) _ fun _ h _ => h) k
theorem Yields.next_b {C : Crypto} {ρ : Option Ref} {β : Type} {Q : β → Prop} {f : Ref → M β}
    (k : ∀ a : Ref, a.role = .bob → Yields C ρ (f a) Q) : Yields C ρ (self? Control.b >>= f) Q :=
  Yields.bind (Yields.self (P := fun q => q.role = .bob) _ fun _ _ h => h) k

macro "role_fact" : tactic => `(tactic| first | assumption | rfl)

/-- Structural rules. Nothing is unfolded. -/
macro "sized_core" : tactic => `(tactic| with_reducible first
  | refine Yields.next_a ?_ | refine Yields.next_b ?_
  | refine Yields.next ?_ ?_ | refine Yields.ite ?_ ?_
  | exact Yields.pure _ trivial | exact Yields.raise | exact Yields.attr _ _ fun _ _ _ => trivial
  | exact Yields.self _ fun _ _ _ => trivial
  | intro _)
/-- The leaves and methods proved so far. The lemmas below add themselves. -/
syntax "sized_leaf" : tactic
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible first
  | refine Yields.setAttr _ _ ?_ (fun _ => rfl) | exact Yields.look _ fun _ _ => trivial
  | exact Yields.find _ fun _ _ _ _ => trivial | exact Yields.coin _ fun _ => trivial
  | exact Yields.token | exact Yields.choice | exact Yields.ticketTest _ _ _ _ _ _ _
  | exact Yields.need _ fun _ _ => trivial | exact Yields.loose _
  | exact Yields.xorB _ _ _ fun _ => trivial | exact Yields.edit _ | exact Yields.policyGuarded _ _
  | exact Yields.siteEdit _ _ | exact Yields.spend _ _ _ | exact Yields.row _ _ fun _ _ => trivial
  | exact Yields.ask _ _ fun _ _ => trivial | refine Yields.setDev _ _ ?_ | refine Yields.guarded _ _ _ ?_
  | assumption
  | refine Yields.transaction _ ?_ | refine Yields.cleanup ?_ ?_ | refine Yields.attempt ?_
  | refine Yields.each (I := fun _ => True) _ _ ?_ _ trivial
  | refine (Yields.mapEach (Q := fun _ => True) _ _ ?_).keeps)
macro "sized_rest" : tactic => `(tactic| first
  | (rename_i h; exact ⟨h.roundKey,h.dataKey,h.masks,h.chunks,h.recovery,h.tries,h.opening,h.record⟩)
  | (rename_i h; exact ⟨h.roundKey,h.dataKey,h.masks,h.chunks,h.recovery,nofun,fun _ => nofun,h.record⟩)
  | (rename_i h; exact ⟨h.role,h.keys,h.pending⟩)
  | (rename_i h; exact ⟨h.role,h.keys,fun _ k => absurd k List.not_mem_nil⟩)
  | exact Yields.setSelf _ fun _ a b => ⟨a,b⟩
  | exact Yields.durable _ (fun _ h => h.outer rfl rfl rfl rfl) fun _ => rfl
  | exact Yields.replace _ (fun _ h => h.outer rfl rfl rfl rfl) fun _ => rfl
  | split)
macro "sizely" : tactic => `(tactic| (repeat' first | sized_core | sized_leaf | sized_rest))

namespace Sizes
variable {C : Crypto} {ρ : Option Ref}

theorem mayRefuse : Keeps C ρ mayRefuse := by unfold Host.mayRefuse; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.mayRefuse)
/-- A statement that touches neither the role nor the device part of the store. -/
theorem execSame (r : Ref) (f : Store → Store) (h : ∀ s, (f s).role = s.role ∧ (f s).dev = s.dev) :
    Keeps C ρ (Sql.exec r fun s => some ((),f s)) := Yields.exec _ _ fun s _ _ k e => by
  cases e
  exact ⟨⟨(h s).1.trans k.role,(h s).2 ▸ k.dev⟩,trivial⟩
theorem insert_eq {β : Type} {t : List (Nat × β)} {i : Nat} {x : β} {u : List (Nat × β)}
    (h : Sql.insertRow t i x = some u) : u = (i,x)::t := by
  unfold Sql.insertRow at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

theorem generation (r : Ref) : Keeps C ρ (Sql.generation r) := by unfold Sql.generation; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.generation _)
theorem mark (r : Ref) : Keeps C ρ (Sql.mark r) := by unfold Sql.mark; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.mark _)
theorem setMark (r : Ref) (n : Nat) : Keeps C ρ (Sql.setMark r n) := execSame _ _ fun _ => ⟨rfl,rfl⟩
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.setMark _ _)
theorem setGeneration (r : Ref) (n : Nat) : Keeps C ρ (Sql.setGeneration r n) := execSame _ _ fun _ => ⟨rfl,rfl⟩
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.setGeneration _ _)
theorem changed (r : Ref) (s : Store) : Keeps C ρ (Sql.changed r s) := by unfold Sql.changed; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.changed _ _)
theorem mask (r : Ref) (n : Nat) : Keeps C ρ (Sql.mask r n) := by unfold Sql.mask; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.mask _ _)
theorem dropMask (r : Ref) (n : Nat) : Keeps C ρ (Sql.dropMask r n) := Yields.setDev _ _ fun _ h =>
  ⟨h.roundKey,h.dataKey,fun x k => h.masks x (List.mem_filter.mp k).1,h.chunks,h.recovery,h.tries,h.opening,
    h.record⟩
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.dropMask _ _)
theorem chunk_width (r : Ref) (n : Nat) :
    Yields C ρ (Sql.chunk r n) fun a => ∀ x, a = some x → x.length = 1040 :=
  Yields.ask _ _ fun _ h _ e => value_sized h.chunks e
theorem chunk (r : Ref) (n : Nat) : Keeps C ρ (Sql.chunk r n) := (chunk_width r n).keeps
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.chunk _ _)
theorem dropChunk (r : Ref) (n : Nat) : Keeps C ρ (Sql.dropChunk r n) := Yields.setDev _ _ fun _ h =>
  ⟨h.roundKey,h.dataKey,h.masks,fun x k => h.chunks x (List.mem_filter.mp k).1,h.recovery,h.tries,h.opening,
    h.record⟩
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.dropChunk _ _)
theorem addMasks (r : Ref) : ∀ xs : List (Nat × Bytes), (∀ x ∈ xs, x.2.length = 16) →
    Keeps C ρ (Sql.addMasks r xs)
  | [], _ => Yields.pure _ trivial
  | (i,x)::xs, h => by
    unfold Sql.addMasks
    refine Yields.next (addMasks r xs fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ => ?_
    refine Yields.dev _ _ fun d _ _ k e => ?_
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨u,hu,_,rfl⟩ := e
    cases insert_eq hu
    refine ⟨⟨k.roundKey,k.dataKey,fun y hy => ?_,k.chunks,k.recovery,k.tries,k.opening,k.record⟩,trivial⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h _ (List.mem_cons_self ..)
    · exact k.masks y hy
theorem addChunk (r : Ref) (n : Nat) (x : Bytes) (h : x.length = 1040) : Keeps C ρ (Sql.addChunk r n x) := by
  unfold Sql.addChunk
  refine Yields.dev _ _ fun d _ _ k e => ?_
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨u,hu,_,rfl⟩ := e
  cases insert_eq hu
  refine ⟨⟨k.roundKey,k.dataKey,k.masks,fun y hy => ?_,k.recovery,k.tries,k.opening,k.record⟩,trivial⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact k.chunks y hy
theorem addRecovery (r : Ref) (n : Nat) (x y : Bytes) (h : RowSized r.role (n,x,y)) :
    Keeps C ρ (Sql.addRecovery r n x y) := by
  unfold Sql.addRecovery
  refine Yields.dev _ _ fun d _ _ k e => ?_
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨u,hu,_,rfl⟩ := e
  cases insert_eq hu
  refine ⟨⟨k.roundKey,k.dataKey,k.masks,k.chunks,fun z hz => ?_,k.tries,k.opening,k.record⟩,trivial⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact h
  · exact k.recovery z hz

theorem dropRecovery (r : Ref) (n : Nat) : Keeps C ρ (Sql.dropRecovery r n) := Yields.setDev _ _ fun _ h =>
  ⟨h.roundKey,h.dataKey,h.masks,h.chunks,fun x k => h.recovery x (List.mem_filter.mp k).1,h.tries,h.opening,
    h.record⟩
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.dropRecovery _ _)
theorem recovery (r : Ref) (n : Nat) : Keeps C ρ (Sql.recovery r n) := by unfold Sql.recovery; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.recovery _ _)
theorem firstMask (r : Ref) : Keeps C ρ (Sql.firstMask r) := by unfold Sql.firstMask; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.firstMask _)
theorem setIntent (r : Ref) (p : Option Ref) : Keeps C ρ (Sql.setIntent r p) := execSame _ _ fun _ => ⟨rfl,rfl⟩
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.setIntent _ _)
theorem intent (r : Ref) : Keeps C ρ (Sql.intent r) := by unfold Sql.intent; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.intent _)
theorem heldSecret (r : Ref) : Keeps C ρ (Sql.heldSecret r) := by unfold Sql.heldSecret; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.heldSecret _)
theorem missing (r : Ref) (x : List Nat) : Keeps C ρ (Sql.missing r x) := by unfold Sql.missing; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.missing _ _)
theorem addRecord (r : Ref) (h : Handover)
    (k : Shapes C → h.document.length = if h.issuer then 1044 else 64) : Keeps C ρ (Sql.addRecord r h) := by
  unfold Sql.addRecord
  refine Yields.dev _ _ fun d _ _ x e => ?_
  split at e
  · cases e
    exact ⟨⟨x.roundKey,x.dataKey,x.masks,x.chunks,x.recovery,x.tries,x.opening,fun s _ e => by
      cases e; exact k s⟩,trivial⟩
  · cases e
theorem remember (r : Ref) (b : Bool) (n : Nat) (x : Bytes) (p : Ref)
    (k : Shapes C → x.length = if b then 1044 else 64) : Keeps C ρ (Endpoint.remember r b n x p) := by
  unfold Endpoint.remember
  refine Yields.next (Yields.setDev _ _ fun _ h => ⟨h.roundKey,h.dataKey,h.masks,h.chunks,
    fun _ k => absurd k List.not_mem_nil,h.tries,h.opening,h.record⟩) fun _ => ?_
  refine Yields.next (addRecord r _ k) fun _ => ?_
  sizely
theorem readMark (r : Ref) : Keeps C ρ (readMark r) := by unfold Host.readMark; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.readMark _)
theorem publishMark (r : Ref) : Keeps C ρ (publishMark r) := by unfold Host.publishMark; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.publishMark _)
theorem peek (r : Ref) : Keeps C ρ (peek r) := by unfold Host.peek; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.peek _)
theorem anchored (r : Ref) : Keeps C ρ (Endpoint.anchored r) := by unfold Endpoint.anchored; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.anchored _)
theorem writeAnchor (r : Ref) : Keeps C ρ (Endpoint.writeAnchor r) := by unfold Endpoint.writeAnchor; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.writeAnchor _)
theorem policyRead  : Keeps C ρ (Policy.read) := by unfold Policy.read; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.policyRead)
theorem siteRead (n : Nat) : Keeps C ρ (Site.read n) := by unfold Site.read; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.siteRead _)
theorem wireId_width (n : Nat) : Yields C ρ (wireId n) fun x => x = word n := by
  unfold Host.wireId
  exact Yields.ite (fun _ => Yields.raise) fun _ => Yields.pure _ rfl
theorem wireId (n : Nat) : Keeps C ρ (wireId n) := (wireId_width n).keeps
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.wireId _)
theorem parseFrame_width (x : Bytes) (n : Nat) :
    Yields C ρ (parseFrame x n) fun a => a.2.length = n ∧ 8 ≤ a.1 := by
  unfold Host.parseFrame
  refine Yields.ite (fun _ => Yields.raise) fun h => ?_
  have h : x.length = 4 + n := by simpa using h
  dsimp only
  refine Yields.ite (fun _ => Yields.raise) fun k => Yields.pure _ ⟨?_,by simpa using k⟩
  simp only [List.length_drop,h]
  omega
theorem parseFrame (x : Bytes) (n : Nat) : Keeps C ρ (parseFrame x n) := (parseFrame_width x n).keeps
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.parseFrame _ _)
theorem children_width (n : Nat) :
    Yields C ρ (children n) fun x => 8 ≤ n ∧ n < parentLimit ∧ x = (2*n,2*n+1) := by
  unfold Host.children
  refine Yields.ite (fun _ => Yields.raise) fun h => Yields.pure _ ?_
  simp only [Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,h.2,rfl⟩
theorem children (n : Nat) : Keeps C ρ (children n) := (children_width n).keeps
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.children _)
theorem fromRaw_width (x : Bytes) : Yields C ρ (fromRaw x 1024 16) MaterialSized := by
  unfold Host.fromRaw
  exact Yields.ite (fun _ => Yields.raise) fun h => Yields.pure _ (cut_sized (by simpa using h))
theorem fromRaw (x : Bytes) (n m : Nat) : Keeps C ρ (fromRaw x n m) := by unfold Host.fromRaw; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.fromRaw _ _ _)
theorem nextLabel (r : Ref) : Keeps C ρ (nextLabel r) := by unfold Host.nextLabel; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.nextLabel _)
theorem twoFrames (x : Loose (List (Loose Bytes))) : Keeps C ρ (twoFrames x) := by unfold Host.twoFrames; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.twoFrames _)
theorem blockNames (x : Loose (List (Loose Int))) : Keeps C ρ (blockNames x) := by unfold Host.blockNames; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.blockNames _)
theorem samePosition (x : Loose Position) (y : Option Spot) : Keeps C ρ (samePosition x y) := by unfold Host.samePosition; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.samePosition _ _)
theorem roundTag (C : Crypto) (r : Ref) (x y : Bytes) : Keeps C ρ (Endpoint.roundTag C r x y) := by unfold Endpoint.roundTag; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.roundTag _ _ _ _)
theorem verify (C : Crypto) (r : Ref) (x : Option Bytes) (y z : Bytes) : Keeps C ρ (Endpoint.verify C r x y z) := by unfold Endpoint.verify; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.verify _ _ _ _ _)
theorem kept (r : Ref) : Keeps C ρ (Endpoint.kept r) := by unfold Endpoint.kept; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.kept _)
theorem live (r : Ref) : Keeps C ρ (Endpoint.live r) := by unfold Endpoint.live; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.live _)
theorem takeMask (r : Ref) (n : Nat) : Keeps C ρ (Endpoint.takeMask r n) := by unfold Endpoint.takeMask; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.takeMask _ _)
theorem takeChunk_width (r : Ref) (n : Nat) (p : Purpose) :
    Yields C ρ (Endpoint.takeChunk r n p) fun a => ∀ x, a = some x → x.length = 1040 := by
  unfold Endpoint.takeChunk
  refine Yields.ite (fun _ => Yields.raise) fun _ => Yields.bind (chunk_width r n) fun a h => ?_
  cases a with
  | none => exact Yields.pure _ nofun
  | some x => exact Yields.next (dropChunk _ _) fun _ => Yields.pure _ h
theorem takeChunk (r : Ref) (n : Nat) (p : Purpose) : Keeps C ρ (Endpoint.takeChunk r n p) :=
  (takeChunk_width r n p).keeps
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.takeChunk _ _ _)
/-- The three rows of a round are cut from a material of full width. -/
theorem grant (r : Ref) (n : Nat) (m : Material) (h : MaterialSized m) :
    Yields C ρ (Endpoint.grant r n m) fun _ => 8 ≤ n := by
  unfold Endpoint.grant
  refine Yields.bind (children_width n) ?_
  rintro _ ⟨lo,_,rfl⟩
  dsimp only
  refine Yields.next (addMasks _ _ ?_) fun _ => Yields.next (addChunk _ _ _ h.chunk) fun _ =>
    Yields.pure _ lo
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact h.first
  · exact h.second
theorem spendStart (r : Ref) : Keeps C ρ (Endpoint.spendStart r) := by unfold Endpoint.spendStart; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.spendStart _)
theorem released (r : Ref) (n : Nat) : Keeps C ρ (Endpoint.released r n) := by unfold Endpoint.released; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.released _ _)
theorem step {α : Type} {P : α → Prop} (r : Ref) {m : M α} (h : Yields C ρ m P) :
    Yields C ρ (Endpoint.step r m) P := by
  unfold Endpoint.step
  dsimp only
  refine Yields.bind (P := fun x => P x.2) (Yields.transaction _ ?_) ?_
  · refine Yields.next (generation _) fun _ => Yields.next (by sizely) fun _ =>
      Yields.ite (fun _ => Yields.raise) fun _ => Yields.next (mark _) fun _ => Yields.next (by sizely) fun _ =>
        Yields.next (by sizely) fun _ => Yields.ite (fun _ => Yields.raise) fun _ =>
          Yields.next (by sizely) fun _ => Yields.bind h fun a k => Yields.next (changed _ _) fun _ =>
            Yields.next (by sizely) fun _ => Yields.pure _ k
  · rintro ⟨c,a⟩ k
    exact Yields.next (by sizely) fun _ => Yields.pure _ k
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible refine Sizes.step _ ?_)
theorem status (r : Ref) : Keeps C ρ (Core.status r) := by unfold Core.status; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.status _)
theorem side_same (r : Ref) (x : Role) : Yields C ρ (Core.side r x) fun q => r = q := by
  unfold Core.side
  exact Yields.next (by sizely) fun _ => Yields.ite (fun _ => Yields.raise) fun _ => Yields.pure _ rfl
theorem side (r : Ref) (x : Role) : Keeps C ρ (Core.side r x) := (side_same r x).keeps
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.side _ _)
theorem stream (r : Ref) (x : Role) : Keeps C ρ (Core.stream r x) := by unfold Core.stream; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.stream _ _)
theorem active (r : Ref) : Keeps C ρ (Core.active r) := by unfold Core.active; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.active _)
theorem settled (r : Ref) : Keeps C ρ (Core.settled r) := by unfold Core.settled; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.settled _)
theorem transition (r : Ref) : Keeps C ρ (Core.transition r) := by unfold Core.transition; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.transition _)
theorem rotationAllowed (r : Ref) : Keeps C ρ (Core.rotationAllowed r) := by unfold Core.rotationAllowed; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.rotationAllowed _)
theorem localBatch (r : Ref) (x : List Nat) : Keeps C ρ (localBatch r x) := by unfold Host.localBatch; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.localBatch _ _)
theorem issueLocal (r : Ref) (n : Nat) : Keeps C ρ (Core.issueLocal r n) := by unfold Core.issueLocal; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.issueLocal _ _)
theorem fetchLocal (r : Ref) (b : Batch) : Keeps C ρ (Core.fetchLocal r b) := by unfold Core.fetchLocal; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.fetchLocal _ _)
theorem nextParent (r : Ref) : Keeps C ρ (Endpoint.nextParent r) := by unfold Endpoint.nextParent; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.nextParent _)
/-- The sample has 2192 bytes, or the method raises; the two frames and the material that it
stores have full width whatever the tag function gives. -/
theorem endpointStart (C : Crypto) (r : Ref) (n : Nat) (al : r.role = .alice) :
    Keeps C ρ (Endpoint.start C r n) := by
  unfold Endpoint.start
  refine Yields.next (by sizely) fun _ => Yields.ite (fun _ => Yields.raise) fun _ => ?_
  refine Yields.next (live _) fun _ => Yields.bind (children_width n) fun _ lim => ?_
  refine Yields.bind (wireId_width n) ?_
  rintro _ rfl
  dsimp only
  refine Yields.bind (P := fun t => ∀ f m, t = .inr (f,m) → MaterialSized m) (step r ?_) ?_
  · refine Yields.next (takeMask _ _) fun pad => ?_
    cases pad with
    | none => exact Yields.pure _ nofun
    | some pad =>
    refine Yields.next (spendStart _) fun _ => Yields.next (by sizely) fun _ =>
      Yields.ite (fun _ => Yields.raise) fun _ => ?_
    refine Yields.next (by sizely) fun sample => Yields.ite (fun _ => Yields.raise) fun size => ?_
    have size : sample.length = 2192 := by simpa using size
    have e1 : List.map (fun index => slice sample (index * 1088) ((index + 1) * 1088))
        (List.range' 1 (2 - 1)) = [slice sample 1088 2176] := rfl
    have e2 : List.map (fun index => slice sample (2 * 1088 + index * 16) (2 * 1088 + (index + 1) * 16))
        (List.range (2 - 1)) = [slice sample 2176 2192] := rfl
    rw [e1,e2]
    have raw : (slice sample 0 1088).length = 1088 := slice_length _ _ _ (by omega)
    have share : (slice sample 1088 2176).length = 1088 := slice_length _ _ _ (by omega)
    have part : (slice sample 2176 2192).length = 16 := slice_length _ _ _ (by omega)
    refine Yields.bind (P := fun x => x.length = 1088) (Yields.each_one _ _ _ ?_) fun last hl => ?_
    · exact Yields.xorB _ _ (fun x => x.length = 1088) fun e => (xor_length _ _ e).trans raw
    refine Yields.next (roundTag _ _ _ _) fun tag => ?_
    refine Yields.bind (P := fun x => x.length = 16) (Yields.each_one _ _ _ ?_) fun rest hr => ?_
    · exact Yields.xorB _ _ (fun x => x.length = 16) fun e => (xor_length _ _ e).trans (e.trans part)
    refine Yields.bind (fromRaw_width _) fun m hm => ?_
    refine Yields.next (Yields.ite (fun c => ?_) fun _ => Yields.pure _ trivial) fun _ =>
      Yields.pure _ fun _ _ e => by cases e; exact hm
    have c : n < 12 := by simpa using c
    have four := word_four n
    refine Yields.next (addRecovery r n (word n ++ slice sample 1088 2176 ++ slice sample 2176 2192)
      (word n ++ last ++ rest) ?_) fun _ => Yields.pure _ trivial
    rw [al]
    refine ⟨lim.1,c,?_,?_,?_,?_⟩ <;>
      simp only [List.length_append,List.append_assoc,List.take_append_of_le_length (Nat.le_of_eq four.symm),
        List.take_of_length_le (Nat.le_of_eq four),four,share,part,hl,hr]
  · intro t h
    split
    · exact Yields.pure _ trivial
    · rename_i f m
      refine Yields.next (Yields.setAttr _ _ (fun x k => ⟨k.role,k.keys,fun y hy => ?_⟩) fun _ => rfl)
        fun _ => Yields.pure _ trivial
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h _ _ rfl
      · exact k.pending y (List.mem_filter.mp hy).1
theorem coreStart (C : Crypto) (r : Ref) (al : r.role = .alice) : Keeps C ρ (Core.start C r) := by
  unfold Core.start
  refine Yields.bind (side_same _ _) ?_
  rintro _ rfl
  have k := fun n => endpointStart (ρ := ρ) C r n al
  sizely
  exact k _
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.coreStart _ _ (by role_fact))
theorem streamReceive (C : Crypto) (r : Ref) (n : Nat) (x : List (Nat × Bytes)) (y : Bytes)
    (bo : r.role = .bob) : Keeps C ρ (Endpoint.streamReceive C r n x y) := by
  unfold Endpoint.streamReceive
  refine Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ => ?_
  dsimp only
  refine Yields.ite (fun _ => Yields.raise) fun _ => Yields.next (by sizely) fun _ =>
    Yields.ite (fun _ => Yields.pure _ trivial) fun _ => ?_
  refine Yields.next (mask _ _) fun _ => Yields.next (by sizely) fun raw => Yields.next (verify _ _ _ _ _) fun _ =>
    Yields.next (by sizely) fun _ => Yields.ite (fun _ => Yields.pure _ trivial) fun _ => ?_
  refine Yields.bind (fromRaw_width _) fun m hm => Yields.bind (grant _ _ _ hm) fun _ lo => ?_
  refine Yields.next (by sizely) fun _ => ?_
  refine Yields.bind (P := fun a => a = word n ++ m.ack) (Yields.bind (wireId_width _) fun _ e =>
    Yields.pure _ (by rw [e])) ?_
  rintro _ rfl
  refine Yields.next (Yields.ite (fun c => ?_) fun _ => Yields.pure _ trivial) fun _ => Yields.pure _ trivial
  have c : n < 12 := by simpa using c
  have four := word_four n
  refine Yields.next (addRecovery _ _ _ _ ?_) fun _ => Yields.pure _ trivial
  rw [bo]
  refine ⟨lo,c,?_,?_,rfl⟩
  · simp only [List.take_append_of_le_length (Nat.le_of_eq four.symm),List.take_of_length_le (Nat.le_of_eq four)]
  · simp only [List.length_append,four,hm.ack]
theorem receiveRound (C : Crypto) (r : Ref) (x : List Bytes) : Keeps C ρ (Endpoint.receiveRound C r x) := by
  unfold Endpoint.receiveRound
  refine Yields.bind (Yields.attr _ _ (P := fun q => q = .bob → r.role = .bob) fun _ h _ => h.role) fun q hq => ?_
  refine Yields.ite (fun _ => Yields.raise) fun c => ?_
  have bo : r.role = .bob := hq (by simpa using c)
  have k := fun n x y => streamReceive (ρ := ρ) C r n x y bo
  sizely
  all_goals exact k _ _ _
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.receiveRound _ _ _)
theorem coreReceive (C : Crypto) (r : Ref) (x : Loose (List (Loose Bytes))) : Keeps C ρ (Core.receive C r x) := by unfold Core.receive; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.coreReceive _ _ _)
theorem streamAnswer (r : Ref) (n : Nat) (x : Bytes) : Keeps C ρ (Endpoint.streamAnswer r n x) := by
  unfold Endpoint.streamAnswer
  refine Yields.next (by sizely) fun _ => Yields.ite (fun _ => Yields.raise) fun _ =>
    Yields.next (by sizely) fun _ => ?_
  refine Yields.bind (Yields.attr _ _ (P := fun a => ∀ m, a = some m → MaterialSized m) fun _ h _ _ e =>
    h.pending _ (dictGet_mem e)) fun a ha => ?_
  dsimp only
  refine Yields.next (Yields.ite (fun _ => Yields.next (Yields.setAttr _ _ (fun _ k =>
    ⟨k.role,k.keys,fun y hy => k.pending y (List.mem_filter.mp hy).1⟩) fun _ => rfl) fun _ => by sizely)
      fun _ => by sizely) fun _ => ?_
  refine Yields.ite (fun _ => Yields.pure _ trivial) fun _ => Yields.next (by sizely) fun _ =>
    Yields.ite (fun _ => Yields.raise) fun _ => ?_
  refine Yields.next (Yields.bind (Yields.need _ ha) fun m hm => (grant _ _ _ hm).keeps) fun _ =>
    Yields.pure _ trivial
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.streamAnswer _ _ _)
theorem confirm (r : Ref) (x : Bytes) : Keeps C ρ (Endpoint.confirm r x) := by unfold Endpoint.confirm; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.confirm _ _)
theorem coreFinish (r : Ref) (x : Loose Bytes) : Keeps C ρ (Core.finish r x) := by unfold Core.finish; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.coreFinish _ _)
theorem fence (r : Ref) (x : Spot) : Keeps C ρ (Core.fence r x) := by unfold Core.fence; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.fence _ _)
theorem coreSettle (r : Ref) (x : Spot) : Keeps C ρ (Core.settle r x) := by unfold Core.settle; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.coreSettle _ _)
theorem prepare (r : Ref) : Keeps C ρ (Core.prepareRotation r) := by unfold Core.prepareRotation; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.prepare _)
theorem resume (r : Ref) (n m : Nat) : Keeps C ρ (Core.resume r n m) := by unfold Core.resume; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.resume _ _ _)
theorem identities (a b : Ref) (n m : Nat) : Keeps C ρ (identities a b n m) := by unfold Host.identities; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.identities _ _ _ _)
theorem marksOf (a b : Ref) : Keeps C ρ (marksOf a b) := by unfold Host.marksOf; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.marksOf _ _)
theorem connection {α : Type} {P : α → Prop} {m : M α} (h : Yields C ρ m P) : Yields C ρ (connection m) P :=
  Yields.next mayRefuse fun _ => h
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible refine Sizes.connection ?_)
theorem witness (a b c : Nat) (d : Nat × Nat) (e f : Bool) (g : Nat) (h : Bool) (i : List Nat) (j : Nat) (k : List Nat) (l : Option Nat) : Keeps C ρ (witness a b c d e f g h i j k l) := by unfold Host.witness; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible refine Sizes.witness _ _ _ _ _ _ _ _ _ _ _ ?_)
theorem floor  : Keeps C ρ (Controller.floor) := by unfold Controller.floor; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.floor)
theorem history  : Keeps C ρ (Controller.history) := by unfold Controller.history; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.history)
theorem stage  : Keeps C ρ (Controller.stage) := by unfold Controller.stage; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.stage)
theorem commit (a b : Nat) (c : Nat × Nat) (d : Nat) (e : List Nat) : Keeps C ρ (Controller.commit a b c d e) := by unfold Controller.commit; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.commit _ _ _ _ _)
theorem publish (n : Nat) (x : List Nat) : Keeps C ρ (Controller.publish n x) := by unfold Controller.publish; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.publish _ _)
theorem revoke  : Keeps C none (Controller.revoke) := by unfold Controller.revoke; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.revoke)
theorem fail {α : Type} : Keeps C none ((Controller.fail : M α)) := by unfold Controller.fail; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.fail)
theorem guard {α : Type} (x : Loose Request) {m : M α} (h : Keeps C ρ m) : Keeps C ρ (Controller.guard x m) := by unfold Controller.guard; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible refine Sizes.guard _ ?_)
theorem authorize (x : Loose Request) : Keeps C ρ (Controller.authorize x) := by unfold Controller.authorize; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.authorize _)
theorem matches_ (x : Option Batch) (y : List Nat) : Keeps C ρ (Controller.matches x y) := by unfold Controller.matches; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.matches_ _ _)
theorem agree (x y : Batch) : Keeps C ρ (Controller.agree x y) := by unfold Controller.agree; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.agree _ _)
theorem select (x : Loose (List (Loose Int))) : Keeps C ρ (Controller.select x) := by unfold Controller.select; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.select _)
theorem dropStaged (r : Ref) : Keeps C ρ (dropStaged r) := by
  unfold Host.dropStaged
  exact Yields.next (Yields.durable _ (fun _ h => h.put_staged r none nofun) fun _ => rfl) fun _ => by sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.dropStaged _)
theorem sweep (r : Ref) : Keeps C ρ (Endpoint.sweep r) := by unfold Endpoint.sweep; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.sweep _)
/-- A staged store that is moved into place keeps its widths. -/
theorem moveStaged (r : Ref) : Keeps C ρ (moveStaged r) := by
  have a : ∀ s : Option (Option Store) × Option Store, (∀ t, s.1 = some (some t) → StoreSized C r t) →
      Keeps C ρ (durable fun w => {w with store := put w.store r (s.1.getD none)}) := fun s hs =>
    Yields.durable _ (fun _ h => h.put_store r _ fun t e => hs t (by
      cases h : s.1 with
      | none => rw [h] at e; cases e
      | some o => rw [h] at e; exact congrArg some e)) fun _ => rfl
  have b : Keeps C ρ (durable fun w => {w with staged := put w.staged r none}) :=
    Yields.durable _ (fun _ h => h.put_staged r none nofun) fun _ => rfl
  have c : ∀ {β : Type} {Q : β → Prop} {f : Option (Option Store) × Option Store → M β},
      (∀ s, (∀ t, s.1 = some (some t) → StoreSized C r t) → Yields C ρ (f s) Q) →
      Yields C ρ (look (fun w => (w.staged r,w.store r)) >>= f) Q := fun k =>
    Yields.bind (Yields.look _ fun w h t e => h.staged r t e) k
  unfold Host.moveStaged
  dsimp only
  repeat' first
    | with_reducible refine c ?_ | with_reducible exact a _ (by assumption) | with_reducible exact b
    | sized_core | sized_leaf | sized_rest
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.moveStaged _)
theorem finish_ (r : Ref) (x : Handover) : Keeps C ρ (Endpoint.finish r x) := by unfold Endpoint.finish; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.finish_ _ _)

/-- The file that a slot stands for. -/
def place : Slot → Ref
  | .final r | .staged r => r
/-- `provision` returns only for a seed of 2272 bytes; the store it writes then has full width. -/
theorem provision (s : Slot) (r : Role) (x : Bytes) (a b c : Nat) (o : Option Opening) (d e f : Nat)
    (hr : r = (place s).role) (tries : ∀ y, o = some y → y.left ≤ 8)
    (parts : Shapes C → ∀ y, o = some y → y.key.length = 736 ∧ y.masks.length = 64) :
    Yields C ρ (provision s r x a b c o d e f) fun _ => x.length = 2272 := by
  refine Yields.of fun w h p => ?_
  by_cases len : x.length = 2272
  case neg =>
    unfold Host.provision
    refine sat_bind (sat_mayRefuse ?_ h)
    dsimp only
    exact sat_ite (fun _ => sat_bind (sat_raise h)) fun c => absurd (Decidable.not_not.mp c) len
  have begun : Sized C (s.begun w) ∧ Pins ρ (s.begun w) := by
    cases s with
    | final q => exact ⟨h,p⟩
    | staged q => exact ⟨h.put_staged q _ nofun,p⟩
  have erased : ∀ v, Sized C v → Sized C (s.erased v) := by
    intro v k
    cases s with
    | final q => exact k.put_store q _ nofun
    | staged q => exact k.put_staged q _ nofun
  have marked : ∀ v m, Sized C v → Sized C (s.marked v m) := by
    intro v m k
    cases s <;> exact k.outer rfl rfl rfl rfl
  have held : ∀ v m, Pins ρ v → Pins ρ (s.marked v m) := by
    intro v m k
    cases s <;> exact k
  have fill : ∀ i, Sized C (s.fill (s.begun w) (madeStore r x a b c o d e f i)) ∧
      Pins ρ (s.fill (s.begun w) (madeStore r x a b c o d e f i)) := by
    intro i
    have k : StoreSized C (place s) (madeStore r x a b c o d e f i) :=
      ⟨hr,by rw [← hr]; exact fresh_sized _ _ _ _ _ _ _ _ _ len tries parts⟩
    cases s with
    | final q => exact ⟨begun.1.put_store q _ fun t e => by cases e; exact k,begun.2⟩
    | staged q => exact ⟨begun.1.put_staged q _ fun t e => by cases e; exact k,begun.2⟩
  exact provision_run _ _ _ _ _ _ _ _ _ _ h begun.1 (erased _ begun.1)
    (fun i => ⟨(fill _).1,erased _ (fill _).1,fun m => ⟨marked _ m (fill _).1,erased _ (marked _ m (fill _).1)⟩,
      fun m n => ⟨marked _ n (marked _ m (fill _).1),erased _ (marked _ n (marked _ m (fill _).1))⟩⟩)
    fun _ i => ⟨marked _ _ (marked _ _ (fill _).1),held _ _ (held _ _ (fill _).2),len⟩
theorem newStore (r p : Ref) (x : Bytes) (n : Nat) (o : Option Opening)
    (role : ∀ h, HandleSized r h → (ρ = some r → h.role = r.role) → h.role = p.role)
    (tries : ∀ y, o = some y → y.left ≤ 8)
    (parts : Shapes C → ∀ y, o = some y → y.key.length = 736 ∧ y.masks.length = 64) :
    Yields C ρ (Endpoint.newStore r p x n o) fun _ => x.length = 2272 := by
  unfold Endpoint.newStore
  refine Yields.next (by sizely) fun _ => ?_
  refine Yields.bind (P := fun _ => x.length = 2272) (Yields.bind (Yields.attr _ _ role) fun q hq =>
    Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ =>
      provision _ _ _ _ _ _ _ _ _ _ hq tries parts) fun _ h => Yields.pure _ h
theorem paths_same (r p : Ref) : Yields C ρ (Endpoint.paths r p) fun q => q = p := by
  unfold Endpoint.paths
  refine Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ =>
    Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ => Yields.pure _ rfl
theorem paths (r p : Ref) : Keeps C ρ (Endpoint.paths r p) := (paths_same r p).keeps
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.paths _ _)
theorem successor (r : Ref) : Keeps C ρ (Endpoint.successor r) := by unfold Endpoint.successor; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.successor _)
theorem samePlace (x : Handover) (p : Ref) : Keeps C ρ (Endpoint.samePlace x p) := by unfold Endpoint.samePlace; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.samePlace _ _)
theorem handOver (C : Crypto) (r p : Ref) (al : r.role = .alice) (hp : p.role = .alice) :
    Keeps C ρ (Endpoint.handOver C r p) := by
  unfold Endpoint.handOver
  refine Yields.next (by sizely) fun record => Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ =>
    Yields.ite (fun _ => Yields.raise) fun _ => Yields.next (by sizely) fun _ => ?_
  cases record with
  | some record => sizely
  | none =>
  refine Yields.next (by sizely) fun _ => Yields.next (live _) fun _ => ?_
  refine Yields.bind (P := fun n => n = 3) (Yields.next (by sizely) fun _ => Yields.ite (fun _ =>
    Yields.pure _ rfl) fun _ => Yields.raise) ?_
  rintro _ rfl
  refine Yields.next (by sizely) fun _ => Yields.ite (fun _ => Yields.pure _ trivial) fun _ => ?_
  refine Yields.bind (paths_same r p) ?_
  rintro _ rfl
  refine Yields.next (Yields.cleanup (step r ?_) (by sizely)) fun _ => by sizely
  refine Yields.bind (Yields.ask _ _ (P := fun rows => ∀ x ∈ rows, x.2.length = 1040) fun _ h =>
    whole_sized h.chunks) fun rows wide => ?_
  refine Yields.ite (fun _ => by sizely) fun many => ?_
  have many : 4 ≤ rows.length := by simpa using many
  dsimp only
  refine Yields.ite (fun _ => Yields.raise) fun names => ?_
  have names : (rows.take 3).map (·.1) = [8,9,10] := by simpa using names
  refine Yields.bind (Yields.need _ (P := fun x => x.2.length = 1040) fun x e =>
    wide x (List.mem_of_getElem? e)) ?_
  rintro ⟨carrier,key⟩ hk
  dsimp only at hk ⊢
  refine Yields.ite (fun _ => Yields.raise) fun c => ?_
  have c : carrier = 11 := by simpa using c
  subst c
  rw [names]
  refine Yields.next (successor _) fun label => ?_
  refine Yields.bind (P := fun t => Shapes C → t.length = 1044) (Yields.next (by sizely) fun _ =>
    Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ =>
      Yields.pure _ fun s => s.ticket _ _ _ _ _ hk) fun ticket ht => ?_
  have pads : (((rows.take 3).map fun x => x.2.take 1024).flatten).length = 3072 := by
    have k := pads_length ((rows.take 3).map (·.2)) (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact wide y (List.mem_of_mem_take hy))
    rw [List.map_map,List.length_map,List.length_take,Nat.min_eq_left (by omega)] at k
    exact k
  refine Yields.next (Yields.next (by sizely) fun old => (newStore r _ _ _ _ (fun h k _ => ?_) ?_ ?_).keeps)
    fun _ => ?_
  · rw [hp]
    cases e : h.role with
    | alice => rfl
    | bob => exact absurd (al.symm.trans (k.role e)) (by decide)
  · intro y e; cases e; exact Nat.le_refl 8
  · intro s y e; cases e; exact ⟨s.receiptKey _ pads,s.receiptMasks _ pads⟩
  refine Yields.next (by sizely) fun _ => Yields.next (remember _ _ _ _ _ ht) fun _ => Yields.pure _ trivial
/-- Rows that are all there are the rows themselves. -/
theorem chunks_some : ∀ xs : List (Option Bytes), (∀ x ∈ xs, x ≠ none) → ∃ ys : List Bytes, xs = ys.map some
  | [], _ => ⟨[],rfl⟩
  | none :: _, h => absurd rfl (h none (List.mem_cons_self ..))
  | some x :: xs, h => by
    obtain ⟨ys,e⟩ := chunks_some xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨x::ys,by rw [e]; rfl⟩
/-- The pads of three rows that are all there have 3072 bytes, whatever a missing row would read. -/
theorem chunks_pads {chunks : List (Option Bytes)} (d : Bytes) (three : chunks.length = 3)
    (wide : ∀ a ∈ chunks, ∀ x, a = some x → x.length = 1040) (all : ∀ x ∈ chunks, x ≠ none) :
    ((chunks.map fun x => (x.getD d).take 1024).flatten).length = 3072 := by
  obtain ⟨ys,rfl⟩ := chunks_some _ all
  have k := pads_length ys fun y hy => wide _ (List.mem_map_of_mem hy) y rfl
  rw [List.map_map]
  rw [List.length_map] at three
  rw [three] at k
  exact k
theorem takeOver (C : Crypto) (r : Ref) (x : Bytes) (p : Ref) (hp : p.role = .bob) :
    Keeps C none (Endpoint.takeOver C r x p) := by
  unfold Endpoint.takeOver
  refine Yields.next (by sizely) fun record => Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ =>
    Yields.ite (fun _ => Yields.raise) fun _ => Yields.next (by sizely) fun _ => ?_
  cases record with
  | some record => sizely
  | none =>
  refine Yields.next (live _) fun _ => Yields.of fun w h _ => ?_
  refine sat_bind (sat_bind (sat_attr _ _ (sat_ite (fun c => sat_pure _ ?_) fun _ => sat_raise h)))
  have bo : r.role = .bob := (h.handle r).role c
  refine Yields.pinned (r := r) ?_ h (c.trans bo.symm)
  dsimp only
  refine Yields.next (parseFrame _ _) ?_
  rintro ⟨carrier,payload⟩
  refine Yields.next mayRefuse fun _ => Yields.bind (paths_same r p) ?_
  rintro _ rfl
  refine Yields.next (by sizely) fun other => ?_
  refine Yields.next (Yields.cleanup (step r ?_) (by sizely)) fun _ => by sizely
  refine Yields.ite (fun _ => by sizely) fun _ => Yields.ite (fun _ => by sizely) fun _ => ?_
  refine Yields.next (takeChunk _ _ _) fun chunk => ?_
  cases chunk with
  | none => sizely
  | some chunk =>
  dsimp only
  refine Yields.next (successor _) fun _ => Yields.next (by sizely) fun _ => Yields.next (by sizely) fun _ =>
    Yields.ite (fun _ => by sizely) fun _ => Yields.next (successor _) fun label =>
      Yields.next (by sizely) fun _ => Yields.ite (fun _ => by sizely) fun _ =>
        Yields.ite (fun _ => by sizely) fun _ => ?_
  refine Yields.bind (Yields.mapEach (Q := fun a => ∀ x, a = some x → x.length = 1040) _ _ fun n _ =>
    chunk_width r n) ?_
  rintro chunks ⟨three,wide⟩
  refine Yields.ite (fun _ => by sizely) fun all => ?_
  have pads := chunks_pads [] three wide fun x hx e => all (List.any_eq_true.mpr ⟨x,hx,by rw [e]; rfl⟩)
  refine Yields.bind (newStore r _ _ _ _ (fun h _ k => (k rfl).trans (bo.trans hp.symm)) nofun
    fun _ => nofun) fun _ seed => ?_
  refine Yields.next (by sizely) fun _ => Yields.next (remember _ _ _ _ _ fun s => ?_) fun _ =>
    Yields.pure _ trivial
  exact s.receipt _ _ _ _ _ _ (s.receiptKey _ pads) (s.receiptMasks _ pads) seed
theorem openWithReceipt (C : Crypto) (r : Ref) (x : Bytes) (n : Nat) :
    Keeps C ρ (Endpoint.openWithReceipt C r x n) := by
  unfold Endpoint.openWithReceipt
  refine Yields.next (by sizely) fun _ => Yields.ite (fun _ => Yields.pure _ trivial) fun _ =>
    Yields.next (by sizely) fun _ => Yields.ite (fun _ => Yields.raise) fun _ =>
      Yields.next (step r ?_) fun _ => by sizely
  refine Yields.next mayRefuse fun _ => Yields.next mayRefuse fun _ => ?_
  refine Yields.bind (Yields.ask _ _ (P := fun a => ∀ o, a = some o → o.left ≤ 8) fun _ h => h.tries) ?_
  rintro (_ | o) ho
  · sizely
  have small : o.left - 1 ≤ 8 := Nat.le_trans (Nat.sub_le ..) (ho o rfl)
  have k : Keeps C ρ (Sql.setDev r fun d => {d with opening := d.opening.map fun y => {y with left := o.left - 1}}) :=
    Yields.setDev _ _ fun d h => ⟨h.roundKey,h.dataKey,h.masks,h.chunks,h.recovery,fun y e => by
      obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp e
      exact small,fun s y e => by
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
      exact h.opening s z hz,h.record⟩
  dsimp only
  repeat' first | with_reducible exact k | sized_core | sized_leaf | sized_rest
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.openWithReceipt _ _ _ _)
theorem offerRotation (C : Crypto) (r p : Ref) (al : r.role = .alice) (hp : p.role = .alice) :
    Keeps C ρ (Core.offerRotation C r p) := by
  unfold Core.offerRotation
  refine Yields.bind (side_same _ _) ?_
  rintro _ rfl
  have k := handOver (ρ := ρ) C r p al hp
  sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.offerRotation _ _ _ (by role_fact) (by role_fact))
theorem takeRotation (C : Crypto) (r : Ref) (x : Bytes) (p : Ref) (hp : p.role = .bob) :
    Keeps C none (Core.takeRotation C r x p) := by
  unfold Core.takeRotation
  have k := fun r => takeOver C r x p hp
  sizely
  exact k _
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.takeRotation _ _ _ _ (by role_fact))
theorem activate (C : Crypto) (r : Ref) (x : Bytes) (n : Nat) : Keeps C ρ (Core.activate C r x n) := by unfold Core.activate; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.activate _ _ _ _)
theorem closeHandle (r : Ref) : Keeps C none (closeHandle r) := by
  unfold Host.closeHandle setAttr
  exact Yields.memory _ fun _ x _ => ⟨x.put_handle r _ (blank_sized r),(fun _ e => by cases e),trivial⟩
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.closeHandle _)
theorem reload (r : Ref) (n : Nat) (x : Nat × Bytes × Bytes) : Keeps C ρ (Endpoint.reload r n x) := by
  have k : ∀ raw, Keeps C ρ (do
      let m ← Host.fromRaw raw 1024 16
      setAttr r fun h => {h with pending := dictSet h.pending x.1 m}) := fun raw => by
    refine Yields.bind (fromRaw_width _) fun m hm => Yields.setAttr _ _ (fun _ k => ⟨k.role,k.keys,fun y hy => ?_⟩)
      fun _ => rfl
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hm
    · exact k.pending y (List.mem_filter.mp hy).1
  unfold Endpoint.reload
  dsimp only
  repeat' first | with_reducible exact k _ | sized_core | sized_leaf | sized_rest
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.reload _ _ _)
theorem sessionLimits (r : Ref) : Keeps C ρ (Endpoint.sessionLimits r) := by unfold Endpoint.sessionLimits; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.sessionLimits _)
/-- The keys are copied from the store before the identity is, so an opened handle has keys of full
width in every outcome. -/
theorem endpointOpen (r : Ref) (n : Nat) : Keeps C none (Endpoint.open r n) := by
  unfold Endpoint.open
  refine Yields.next mayRefuse fun _ => Yields.next (by sizely) fun _ => Yields.cleanup ?_ (by sizely)
  refine Yields.next mayRefuse fun _ => Yields.next (Yields.transaction _ ?_) fun _ => by sizely
  refine Yields.of fun w h _ => ?_
  refine sat_bind (sat_row _ (fun s hs => ?_) h)
  refine sat_bind (sat_mayRefuse (sat_bind (sat_setAttr _ _ ?_)) h)
  have sz := h.store _ _ hs
  refine (fun h1 => ?_) (h.put_handle r {w.handle r with
    role := s.role, generation := s.generation + 1, roundKey := s.dev.roundKey, dataKey := s.dev.dataKey,
    label := s.dev.label} ⟨fun e => sz.role.symm.trans e,.inl ⟨sz.dev.roundKey,sz.dev.dataKey⟩,
      (h.handle r).pending⟩)
  refine sat_bind (sat_row _ (fun t _ => sat_bind (sat_setAttr _ _ ?_)) h1)
  refine Yields.at_ (ρ := none) ?_ (h1.put_handle r _ ⟨(h1.handle r).role,.inl ?_,(h1.handle r).pending⟩)
    (fun _ e => by cases e)
  · sizely
  · simp only [put_same]
    exact ⟨sz.dev.roundKey,sz.dev.dataKey⟩
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.endpointOpen _ _)
theorem coreOpen (r : Ref) (n : Nat) : Keeps C none (Core.open r n) := by unfold Core.open; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.coreOpen _ _)
theorem withCore {α : Type} (r : Ref) {f : Ref → M α} (h : ∀ r, Keeps C none (f r)) :
    Keeps C none (withCore r f) :=
  Yields.next (coreOpen _ _) fun _ => Yields.next (Yields.cleanup (h _) (closeHandle _)) fun _ =>
    Yields.next (closeHandle _) fun _ => Yields.pure _ trivial
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible refine Sizes.withCore _ ?_)
theorem start (C : Crypto) (x : Loose Request) : Keeps C none (Controller.start C x) := by unfold Controller.start; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.start _ _)
theorem receive (C : Crypto) (x : Loose Request) (y : Loose (List (Loose Bytes))) : Keeps C none (Controller.receive C x y) := by unfold Controller.receive; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.receive _ _ _)
theorem finish (x : Loose Request) (y : Loose Bytes) : Keeps C none (Controller.finish x y) := by unfold Controller.finish; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.finish _ _)
theorem settle (x : Loose Request) (y : Loose Position) (z : Loose Bool) : Keeps C none (Controller.settle x y z) := by unfold Controller.settle; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.settle _ _ _)
theorem recover (x : Loose Request) : Keeps C none (Controller.recoverPrefix x) := by unfold Controller.recoverPrefix; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.recover _)
theorem release (x : Loose Request) (y : Loose (List (Loose Int))) : Keeps C none (Controller.release x y) := by unfold Controller.release; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.release _ _)
theorem offer (C : Crypto) (x : Loose Request) : Keeps C none (Controller.offer C x) := by unfold Controller.offer; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.offer _ _)
set_option maxHeartbeats 1000000 in
theorem rotate (C : Crypto) (x : Loose Request) (y : Loose Bytes) : Keeps C none (Controller.rotate C x y) := by
  unfold Controller.rotate
  refine Yields.next (authorize _) fun _ => Yields.next_a fun _ _ => Yields.next_b fun _ _ => ?_
  dsimp only
  sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.rotate _ _ _)

/-! Provisioning, the controller object and the commands. -/

theorem create (r : Ref) (role : Role) (x : Bytes) (a b c d : Nat) (h : role = r.role) :
    Keeps C ρ (create r role x a b c d) := by
  unfold Host.create
  refine Yields.next mayRefuse fun _ => Yields.next mayRefuse fun _ => Yields.next mayRefuse fun _ =>
    Yields.next mayRefuse fun _ => Yields.next (provision (.final r) role x a b b none 0 c d h
      nofun fun _ => nofun).keeps fun _ => Yields.pure _ trivial
theorem reserve (a b c : Nat) : Keeps C ρ (reserve a b c) := by
  unfold Host.reserve
  have k := fun x => Yields.addRange (C := C) (ρ := ρ) x
  dsimp only
  repeat' first | with_reducible exact k _ | sized_core | sized_leaf | sized_rest
theorem policyCreate (a b c d : Nat) (e f : Nat × Nat) : Keeps C ρ (Policy.create a b c d e f) := by
  unfold Policy.create
  refine Yields.transaction _ (Yields.next Yields.token fun _ => Yields.next (Yields.outer _ fun w _ v e => ?_)
    fun _ => Yields.pure _ trivial)
  split at e
  · cases e; exact ⟨rfl,rfl,rfl,rfl⟩
  · cases e
theorem provisionPair (a b c d e f : Nat) : Keeps C none (provisionPair a b c d e f) := by
  unfold Host.provisionPair
  have k1 := fun a b c => reserve (C := C) (ρ := none) a b c
  have k2 := fun a b c d e f => policyCreate (C := C) (ρ := none) a b c d e f
  have k3 := fun i role x a b c d => create (C := C) (ρ := none) ⟨role,i⟩ role x a b c d rfl
  repeat' first
    | with_reducible exact k1 _ _ _ | with_reducible exact k2 _ _ _ _ _ _
    | with_reducible exact k3 _ _ _ _ _ _ _ | sized_core | sized_leaf | sized_rest
theorem close : Keeps C none Controller.close := by unfold Controller.close clearControl; sizely
macro_rules | `(tactic| sized_leaf) => `(tactic| with_reducible exact Sizes.close)
theorem controllerOpen (x : Loose Nat) : Keeps C none (Controller.open x) := by
  unfold Controller.open
  have k : ∀ {β : Type} {Q : β → Prop} (q : Ref) (n : Nat) (f : Ref → M β), Yields C none (f q) Q →
      Yields C none ((do Core.open q n; pure q) >>= f) Q := fun q n f h =>
    Yields.bind (P := fun a => q = a) (Yields.next (coreOpen _ _) fun _ => Yields.pure _ rfl) fun _ e => e ▸ h
  have a : ∀ i, Keeps C none (setSelf fun c => {c with a := ⟨.alice,i⟩}) := fun i =>
    Yields.setSelf _ fun _ _ h => ⟨rfl,h⟩
  have b : ∀ i, Keeps C none (setSelf fun c => {c with b := ⟨.bob,i⟩}) := fun i =>
    Yields.setSelf _ fun _ h _ => ⟨h,rfl⟩
  dsimp only
  repeat' first
    | with_reducible refine k _ _ _ ?_ | with_reducible exact a _ | with_reducible exact b _
    | sized_core | sized_leaf | sized_rest

/-- Each of the eleven commands, in every outcome and from every environment. -/
theorem command (C : Crypto) (c : Command) : Keeps C none (c.run C) := by
  cases c <;> unfold Command.run
  case construct p => exact Yields.next (controllerOpen p) fun _ => Yields.pure _ trivial
  all_goals sizely

end Sizes

/-- One command with its surroundings keeps the widths, also when the process is lost. -/
theorem next_sized {C : Crypto} {m : Process} (h : Sized C m.world) (c : Command) (e : Env) :
    Sized C (m.next C c e).1.world := by
  have go : ∀ {w : World}, Sized C w → Sat (c.run C) w (fun _ => Sized C) (Sized C) := fun h =>
    ((Sizes.command C c).at_ h fun _ e => by cases e).mono (fun _ _ x => x.1) fun _ x => x
  have k0 := go h e
  have k1 := go h.lost e
  unfold Process.next
  split
  · exact h.lost
  · revert k1
    rcases Command.run C (.construct _) e m.world.lost with ⟨r,e',v⟩
    cases r <;> intro k1
    · exact k1
    · exact k1.lost
    · exact k1.lost
  · split
    · revert k0
      rcases Command.run C c e m.world with ⟨r,e',v⟩
      cases r <;> intro k0
      · exact k0
      · exact k0
      · exact k0.lost
    · exact h

theorem process_sized {C : Crypto} (cs : List (Command × Env)) : ∀ {m : Process}, Sized C m.world →
    Sized C (m.history C cs).1.world := by
  induction cs with
  | nil => exact fun h => h
  | cons c cs ih => exact fun h => ih (next_sized h c.1 c.2)

/-- The files that `provision_pair` leaves, however it ends, have full width. -/
theorem provision_sized (C : Crypto) (client purpose label limit starts sessions : Nat) (e : Env) :
    Sized C (provisioned client purpose label limit starts sessions e).world := by
  have k := (Sizes.provisionPair (C := C) client purpose label limit starts sessions).at_ (empty_sized C)
    (fun _ e => by cases e) e
  unfold provisioned
  revert k
  rcases provisionPair client purpose label limit starts sessions e .empty with ⟨r,e',v⟩
  cases r <;> intro k
  · exact k.1.lost
  · exact k.lost
  · exact k.lost

/-- In the files and the process memory after any list of commands of the translated controller, for any
samples, tokens, faults, caller behaviour and restarts, all key material has the widths of profile 6.
Since `history` of a list is the run after exactly those commands, this holds at every point of every
run. There is no condition on the provisioning parameters or on the environment. -/
theorem history_sized (C : Crypto) (client purpose label limit starts sessions : Nat) (e : Env)
    (cs : List (Command × Env)) :
    Sized C ((provisioned client purpose label limit starts sessions e).history C cs).1.world :=
  process_sized cs (provision_sized C client purpose label limit starts sessions e)

/-! Samples of a wrong width. In CPython `secrets.token_bytes(n)` has `n` bytes. The model lets the
environment give any bytes, and the code refuses the wrong widths: `Endpoint.start` and `provision_pair`
return only when the first unused sample has the width that they ask for. -/

/-- A completed run of `m` that ends with `P` used the first sample of the environment, which has `n`
bytes. -/
def Draws {α : Type} (n : Nat) (m : M α) (P : α → Prop) : Prop :=
  ∀ e w a e' v, m e w = (.ok a,e',v) → P a → ∃ c cs, e.coins = c :: cs ∧ c.length = n

/-- A completed run of `m` uses no sample. -/
def Dry {α : Type} (m : M α) : Prop := ∀ e w a e' v, m e w = (.ok a,e',v) → e'.coins = e.coins

section Samples
variable {α β : Type} {n : Nat} {P : α → Prop} {Q : β → Prop}

theorem fault_coins (e : Env) : e.fault.2.coins = e.coins := rfl

theorem bind_ok {m : M α} {f : α → M β} {e e' : Env} {w v : World} {b : β}
    (h : (m >>= f) e w = (.ok b,e',v)) : ∃ a e1 u, m e w = (.ok a,e1,u) ∧ f a e1 u = (.ok b,e',v) := by
  change (match m e w with
    | (.ok a,e,w) => f a e w | (.raised,e,w) => (.raised,e,w) | (.died,e,w) => (.died,e,w)) = _ at h
  revert h
  rcases m e w with ⟨r,e1,u⟩
  intro h
  cases r with
  | ok a => exact ⟨a,e1,u,rfl,h⟩
  | raised => cases h
  | died => cases h

theorem Dry.pure (a : α) : Dry (Pure.pure a) := fun _ _ _ _ _ h => by cases h; rfl
theorem Dry.raise : Dry (Host.raise : M α) := fun _ _ _ _ _ h => by cases h
theorem Dry.bind {m : M α} {f : α → M β} (h : Dry m) (k : ∀ a, Dry (f a)) : Dry (m >>= f) :=
  fun _ _ _ _ _ r => by
    obtain ⟨a,_,_,x,y⟩ := bind_ok r
    exact (k a _ _ _ _ _ y).trans (h _ _ _ _ _ x)
theorem Dry.ite {c : Prop} [Decidable c] {m k : M α} (h : Dry m) (g : Dry k) :
    Dry (if c then m else k) := by split <;> assumption
theorem Dry.memory (f : World → α × World) : Dry (Host.memory f) := fun _ _ _ _ _ h => by
  unfold Host.memory at h; cases h; rfl
theorem Dry.access (f : World → Option (α × World)) : Dry (Host.access f) := fun e w _ _ _ h => by
  have c := fault_coins e
  unfold Host.access at h
  revert h c
  rcases e.fault with ⟨k,e1⟩
  intro h c
  cases k <;> simp only at h
  · split at h <;> cases h
    exact c
  all_goals cases h
theorem Dry.token : Dry Host.token := fun e _ _ _ _ h => by
  unfold Host.token at h
  split at h <;> cases h
  rfl
theorem Dry.transaction (p : Part) {m : M α} (k : Dry m) : Dry (Host.transaction p m) :=
  fun e w _ _ _ h => by
    have c := fault_coins e
    unfold Host.transaction at h
    revert h c
    rcases e.fault with ⟨f,e1⟩
    intro h c
    cases f <;> simp only at h
    · have k := k e1 w
      revert h k
      rcases m e1 w with ⟨r,e2,v⟩
      intro h k
      cases r with
      | raised | died => cases h
      | ok a =>
        have d := fault_coins e2
        dsimp only at h
        revert h d
        rcases e2.fault with ⟨g,e3⟩
        intro h d
        cases g <;> cases h
        exact d.trans ((k _ _ _ rfl).trans c)
    all_goals cases h

theorem Draws.pure (a : α) (h : ¬P a) : Draws n (Pure.pure a) P := fun _ _ _ _ _ r k => by
  cases r; exact absurd k h
theorem Draws.raise : Draws n (Host.raise : M α) P := fun _ _ _ _ _ h => by cases h
theorem Draws.after {m : M α} {f : α → M β} (h : Dry m) (k : ∀ a, Draws n (f a) Q) :
    Draws n (m >>= f) Q := fun _ _ _ _ _ r q => by
  obtain ⟨a,_,_,x,y⟩ := bind_ok r
  have z := k a _ _ _ _ _ y q
  rwa [h _ _ _ _ _ x] at z
/-- What follows cannot turn a run without a sample into one with `Q`. -/
theorem Draws.before {m : M α} {f : α → M β} (h : Draws n m P)
    (k : ∀ a, ¬P a → ∀ e w b e' v, f a e w = (.ok b,e',v) → ¬Q b) : Draws n (m >>= f) Q :=
  fun _ _ _ _ _ r q => by
    obtain ⟨a,_,_,x,y⟩ := bind_ok r
    by_cases c : P a
    · exact h _ _ _ _ _ x c
    · exact absurd q (k a c _ _ _ _ _ y)
theorem Draws.ite {c : Prop} [Decidable c] {m k : M α} (h : Draws n m P) (g : Draws n k P) :
    Draws n (if c then m else k) P := by split <;> assumption
/-- The rest refuses a sample of another width. -/
theorem Draws.coin {f : Bytes → M β} (h : ∀ c e w b e' v, f c e w = (.ok b,e',v) → c.length = n) :
    Draws n (Host.coin >>= f) Q := fun e _ _ _ _ r _ => by
  obtain ⟨a,_,_,x,y⟩ := bind_ok r
  unfold Host.coin at x
  split at x <;> cases x
  rename_i cs e
  exact ⟨a,cs,e,h _ _ _ _ _ _ y⟩
theorem Draws.transaction (p : Part) {m : M α} (k : Draws n m P) : Draws n (Host.transaction p m) P :=
  fun e w _ _ _ h q => by
    have c := fault_coins e
    unfold Host.transaction at h
    revert h c
    rcases e.fault with ⟨f,e1⟩
    intro h c
    cases f <;> simp only at h
    · have k := k e1 w
      revert h k
      rcases m e1 w with ⟨r,e2,v⟩
      intro h k
      cases r with
      | raised | died => cases h
      | ok a =>
        dsimp only at h
        revert h
        rcases e2.fault with ⟨g,e3⟩
        intro h
        cases g <;> cases h
        have z := k _ _ _ rfl q
        rwa [c] at z
    all_goals cases h

attribute [irreducible] Dry

macro "dryly" : tactic => `(tactic| (repeat' first
  | with_reducible exact Dry.pure _ | with_reducible exact Dry.raise
  | with_reducible exact Dry.token
  | with_reducible refine Dry.bind ?_ ?_ | with_reducible refine Dry.ite ?_ ?_
  | with_reducible refine Dry.transaction _ ?_
  | with_reducible exact Dry.memory _ | with_reducible exact Dry.access _ | with_reducible intro _
  | exact Dry.memory _ | exact Dry.access _ | split))

/-- `provision` returns only for a seed of 2272 bytes. -/
theorem provision_seed (s : Slot) (r : Role) (x : Bytes) (a b c : Nat) (o : Option Opening) (d f g : Nat)
    {e e' : Env} {w v : World} {u : Unit}
    (h : provision s r x a b c o d f g e w = (.ok u,e',v)) : x.length = 2272 := by
  apply Classical.byContradiction
  intro len
  unfold provision at h
  obtain ⟨_,_,_,_,h⟩ := bind_ok h
  dsimp only at h
  rw [ite_eq_left len] at h
  obtain ⟨_,_,_,h,_⟩ := bind_ok h
  cases h

/-- **The seed.** `provision_pair` returns only when the first sample of the environment, the one it asks
`secrets.token_bytes` for, has the 2272 bytes it asks for. -/
theorem pair_sample (client purpose label limit starts sessions : Nat) :
    Draws 2272 (provisionPair client purpose label limit starts sessions) fun _ => True := by
  unfold provisionPair mayRefuse
  refine .after (.access _) fun _ => .after (.access _) fun _ => .after .token fun _ => .after (.access _) fun _ => ?_
  refine .after ?_ fun _ => .coin fun c e w b e' v h => ?_
  · unfold reserve connection mayRefuse Site.addRange
    dsimp only
    dryly
  · obtain ⟨_,_,_,h,_⟩ := bind_ok h
    unfold each at h
    obtain ⟨_,_,_,h,_⟩ := bind_ok h
    obtain ⟨_,_,_,h,_⟩ := bind_ok h
    unfold create at h
    obtain ⟨_,_,_,_,h⟩ := bind_ok h
    obtain ⟨_,_,_,_,h⟩ := bind_ok h
    obtain ⟨_,_,_,_,h⟩ := bind_ok h
    obtain ⟨_,_,_,_,h⟩ := bind_ok h
    obtain ⟨_,_,_,h,_⟩ := bind_ok h
    exact provision_seed _ _ _ _ _ _ _ _ _ _ h

/-- **The sample of a round.** `Endpoint.start` returns frames only when the first sample of the
environment has the 2192 bytes that it asks `random_bytes` for. -/
theorem start_sample (C : Crypto) (r : Ref) (n : Nat) :
    Draws 2192 (Endpoint.start C r n) fun a => a ≠ none := by
  unfold Endpoint.start
  refine .after (.memory _) fun _ => .ite .raise (.after ?_ fun _ => .after ?_ fun _ => .after ?_ fun _ => ?_)
  · unfold Endpoint.live Endpoint.kept mayRefuse; dryly
  · unfold children; dryly
  · unfold wireId; dryly
  dsimp only
  refine Draws.before (P := fun a => a ≠ .inl none) ?_ fun a c e w b e' v h => ?_
  · unfold Endpoint.step
    dsimp only
    refine Draws.before (P := fun a => a.2 ≠ .inl none) (Draws.transaction _ ?_) fun a c e w b e' v h => ?_
    · refine .after ?_ fun _ => .after (.memory _) fun _ => .ite .raise (.after ?_ fun _ => .after (.memory _)
        fun _ => .after ?_ fun _ => .ite .raise (.after (.access _) fun _ => ?_))
      · unfold Sql.generation Sql.row find; dryly
      · unfold Sql.mark Sql.row find; dryly
      · unfold Endpoint.anchored readMark find; dryly
      refine Draws.before (P := fun a => a ≠ .inl none) ?_ fun a c e w b e' v h => ?_
      · refine .after ?_ fun pad => ?_
        · unfold Endpoint.takeMask Sql.mask Sql.ask Sql.dropMask Sql.setDev Sql.row find Sql.dev Sql.exec; dryly
        cases pad with
        | none => exact .pure _ fun h => h rfl
        | some pad =>
        refine .after ?_ fun _ => .after ?_ fun _ => .ite .raise ?_
        · unfold Endpoint.spendStart Sql.guarded Sql.dev Sql.exec; dryly
        · unfold Sql.guarded Sql.dev Sql.exec; dryly
        refine .coin fun c e w b e' v h => ?_
        apply Classical.byContradiction
        intro len
        rw [ite_eq_left (by simpa using len)] at h
        cases h
      · have c : a = .inl none := Decidable.not_not.mp c
        subst c
        obtain ⟨_,_,_,_,h⟩ := bind_ok h
        obtain ⟨_,_,_,_,h⟩ := bind_ok h
        cases h
        exact fun k => k rfl
    · have c : a.2 = .inl none := Decidable.not_not.mp c
      obtain ⟨_,_,_,_,h⟩ := bind_ok h
      cases h
      exact fun k => k c
  · have c : a = .inl none := Decidable.not_not.mp c
    subst c
    cases h
    exact fun k => k rfl

end Samples

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
