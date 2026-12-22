import BCRun.Growth

set_option autoImplicit false

/-! What `Growth` says about one operation, for the methods that `offer` and `rotate` call, and for the pieces of `Came`. -/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace Slow
variable {α β : Type} {S : List Ref} {k : Nat}
theorem dev {r : Ref} (f : Device → Option (α × Device)) (m : r ∈ S) : Slow S k (Sql.dev r f) :=
  exec _ _ m fun s a t e => by
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, rfl⟩ := e; rfl
/-- A method of known cost, and the rest. -/
theorem bind_sub {j n : Nat} {m : M α} {f : α → M β} (h : Slow S j m) (l : j ≤ n) (g : ∀ a, Slow S (n - j) (f a)) : Slow S n (m >>= f) :=
  (bind_add h g).mono (by omega)
end Slow

/-- The leaves and methods proved so far. Every lemma below adds itself. -/
syntax "slow_leaf" : tactic
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible first
  | exact Slow.pure _ | exact Slow.raise | exact Slow.attr _ _ | exact Slow.self _ | exact Slow.mayRefuse | exact Slow.look _ | exact Slow.find _
  | exact Slow.coin | exact Slow.token | exact Slow.choice | exact Slow.need _ | exact Slow.xorB _ _ | exact Slow.ticketTest _ _ _ _ _ _ _
  | exact Slow.dev _ (by assumption) | assumption)
macro "slow_rest" : tactic => `(tactic| first
  | exact Slow.setAttr _ _ (by assumption) fun _ => Nat.le_refl _ | exact Slow.setAttr _ _ (by assumption) fun _ => Nat.zero_le _
  | exact Slow.exec _ _ (by assumption) fun _ _ _ e => by cases e; rfl
  | exact Slow.access _ fun _ _ _ e => by cases e; exact .of_same rfl rfl rfl rfl
  | exact Slow.durable _ fun _ => .of_same rfl rfl rfl rfl
  | split)
/-- Structural rules for parts that raise nothing. -/
macro "quietly" : tactic => `(tactic| (repeat' first
  | slow_leaf
  | with_reducible refine Slow.bind ?_ ?_ | with_reducible refine Slow.ite ?_ ?_
  | with_reducible refine Slow.transaction _ ?_ | with_reducible refine Slow.cleanup ?_ ?_
  | with_reducible refine Slow.each _ ?_ _ _ | with_reducible refine Slow.mapEach _ ?_ _
  | intro _ | slow_rest))
/-- The same with a cost for the methods that have one. -/
syntax "slow_cost" : tactic
macro_rules | `(tactic| slow_cost) => `(tactic| with_reducible refine Slow.step _ (by assumption) (k := 0) ?_)
macro "slowly" : tactic => `(tactic| (repeat' first
  | slow_leaf
  | (with_reducible refine Slow.bind ?_ ?_; (· quietly; done)) | with_reducible refine Slow.bind_sub (by slow_cost <;> (quietly; done)) (by decide) ?_
  | with_reducible refine Slow.mono (by slow_cost <;> (quietly; done)) (by decide)
  | with_reducible refine Slow.ite ?_ ?_ | with_reducible refine Slow.transaction _ ?_ | with_reducible refine Slow.cleanup ?_ ?_
  | intro _ | slow_rest))

namespace Pace
variable {S : List Ref} {k : Nat}
theorem row (r : Ref) : Slow S k (Sql.row r) := by unfold Sql.row; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.row _)
theorem ask {α : Type} (r : Ref) (f : Device → α) : Slow S k (Sql.ask r f) := by unfold Sql.ask; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.ask _ _)
theorem setDev {r : Ref} (f : Device → Device) (i : r ∈ S) : Slow S k (Sql.setDev r f) := by unfold Sql.setDev; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.setDev _ (by assumption))
theorem guarded {r : Ref} (p : Device → Bool) (f : Device → Device) (i : r ∈ S) : Slow S k (Sql.guarded r p f) := by unfold Sql.guarded; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.guarded _ _ (by assumption))
theorem setIntent {r : Ref} (p : Option Ref) (i : r ∈ S) : Slow S k (Sql.setIntent r p) := by unfold Sql.setIntent; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.setIntent _ (by assumption))
theorem intent (r : Ref) : Slow S k (Sql.intent r) := by unfold Sql.intent; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.intent _)
theorem chunk (r : Ref) (n : Nat) : Slow S k (Sql.chunk r n) := by unfold Sql.chunk; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.chunk _ _)
theorem dropChunk {r : Ref} (n : Nat) (i : r ∈ S) : Slow S k (Sql.dropChunk r n) := by unfold Sql.dropChunk; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.dropChunk _ (by assumption))
theorem heldSecret (r : Ref) : Slow S k (Sql.heldSecret r) := by unfold Sql.heldSecret; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.heldSecret _)
theorem addRecord {r : Ref} (h : Handover) (i : r ∈ S) : Slow S k (Sql.addRecord r h) := by unfold Sql.addRecord; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.addRecord _ (by assumption))
theorem remember {r : Ref} (b : Bool) (n : Nat) (x : Bytes) (p : Ref) (i : r ∈ S) : Slow S k (Endpoint.remember r b n x p) := by unfold Endpoint.remember; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.remember _ _ _ _ (by assumption))
theorem readMark (r : Ref) : Slow S k (readMark r) := by unfold Host.readMark; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.readMark _)
theorem anchored (r : Ref) : Slow S k (Endpoint.anchored r) := by unfold Endpoint.anchored; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.anchored _)
theorem peek (r : Ref) : Slow S k (peek r) := by unfold Host.peek; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.peek _)
theorem parseFrame (x : Bytes) (n : Nat) : Slow S k (parseFrame x n) := by unfold Host.parseFrame; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.parseFrame _ _)
theorem fromRaw (x : Bytes) (n m : Nat) : Slow S k (fromRaw x n m) := by unfold Host.fromRaw; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.fromRaw _ _ _)
theorem nextLabel (r : Ref) : Slow S k (nextLabel r) := by unfold Host.nextLabel; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.nextLabel _)
theorem kept (r : Ref) : Slow S k (Endpoint.kept r) := by unfold Endpoint.kept; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.kept _)
theorem live (r : Ref) : Slow S k (Endpoint.live r) := by unfold Endpoint.live; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.live _)
theorem takeChunk {r : Ref} (n : Nat) (p : Purpose) (i : r ∈ S) : Slow S k (Endpoint.takeChunk r n p) := by unfold Endpoint.takeChunk; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.takeChunk _ _ (by assumption))
theorem successor (r : Ref) : Slow S k (Endpoint.successor r) := by unfold Endpoint.successor; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.successor _)
theorem samePlace (x : Handover) (p : Ref) : Slow S k (Endpoint.samePlace x p) := by unfold Endpoint.samePlace; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.samePlace _ _)
theorem closeHandle {r : Ref} (i : r ∈ S) : Slow S k (closeHandle r) := by unfold Host.closeHandle; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.closeHandle (by assumption))
theorem reload {r : Ref} (n : Nat) (x : Nat × Bytes × Bytes) (i : r ∈ S) : Slow S k (Endpoint.reload r n x) := by unfold Endpoint.reload; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.reload _ _ (by assumption))
theorem transition (r : Ref) : Slow S k (Core.transition r) := by unfold Core.transition; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.transition _)
theorem rotationAllowed (r : Ref) : Slow S k (Core.rotationAllowed r) := by unfold Core.rotationAllowed; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.rotationAllowed _)
theorem identities (a b : Ref) (n m : Nat) : Slow S k (identities a b n m) := by unfold Host.identities; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.identities _ _ _ _)
theorem policyRead : Slow S k (Policy.read) := by unfold Policy.read; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.policyRead)
theorem floor : Slow S k (Controller.floor) := by unfold Controller.floor; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.floor)
theorem siteRead (n : Nat) : Slow S k (Site.read n) := by unfold Site.read; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.siteRead _)
theorem siteEdit (n : Nat) (f : SiteRow → SiteRow) : Slow S k (Site.edit n f) :=
  Slow.access _ fun _ _ _ e => by cases e; exact .of_same rfl rfl rfl rfl
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.siteEdit _ _)
theorem siteSpend (n m : Nat) (xs : List Nat) : Slow S k (Site.spend n m xs) := Slow.access _ fun w a v e => by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨s,_,e⟩ := e
  split at e
  · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨_,_,_,rfl⟩ := e; exact .of_same rfl rfl rfl rfl
  · cases e
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.siteSpend _ _ _)
theorem policyEdit (f : Policy → Policy) : Slow S k (Policy.edit f) := Slow.access _ fun w a v e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨_,_,_,rfl⟩ := e; exact .of_same rfl rfl rfl rfl
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.policyEdit _)
theorem connection {α : Type} {m : M α} (h : Slow S k m) : Slow S k (connection m) := by unfold Host.connection; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible refine Pace.connection ?_)
theorem witness (pair epoch serial : Nat) (marks : Nat × Nat) (publish revoke : Bool) (owner : Nat) (claim : Bool)
    (expected : List Nat) (successor : Nat) (names : List Nat) (label : Option Nat) :
    Slow S k (witness pair epoch serial marks publish revoke owner claim expected successor names label) := by
  unfold Host.witness; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.witness _ _ _ _ _ _ _ _ _ _ _ _)

theorem publishMark (r : Ref) : Slow S k (publishMark r) := by
  unfold Host.publishMark; exact Slow.replace _ fun _ => .of_same rfl rfl rfl rfl
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.publishMark _)
theorem writeAnchor (r : Ref) : Slow S k (Endpoint.writeAnchor r) := by unfold Endpoint.writeAnchor; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.writeAnchor _)

/-! ### New stores and the staged files -/
theorem dropStaged (p : Ref) : Slow S k (dropStaged p) := by
  unfold Host.dropStaged
  exact Slow.bind (Slow.durable _ fun w => .staged w p none (Nat.zero_le _)) fun _ => Slow.durable _ fun _ => .of_same rfl rfl rfl rfl
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.dropStaged _)
theorem newCreate (p : Ref) : Slow S k (New.create (.staged p)) := by
  unfold New.create
  exact Slow.bind (Slow.look _) fun _ => Slow.ite Slow.raise (Slow.durable _ fun w => .staged w p _ (Nat.zero_le _))
theorem newTables (p : Ref) : Slow S k (New.tables (.staged p)) := by
  unfold New.tables
  exact Slow.access _ fun w _ _ e => by cases e; exact .staged w p _ (Nat.zero_le _)
theorem newInsert (p : Ref) (f : Store → Store) (h : ∀ s, (f s).mark ≤ s.mark) : Slow S k (New.insert (.staged p) f) := by
  unfold New.insert
  refine Slow.access _ fun w _ _ e => ?_
  split at e
  · next x hx =>
    cases e
    refine .staged w p _ ?_
    have : stagedMark w p = x.mark := by simp [stagedMark, hx]
    have := h x
    show (f x).mark ≤ _; omega
  · cases e
theorem newAnchor (p : Ref) (n : Nat) : Slow S k (New.anchor (.staged p) n) := by unfold New.anchor; quietly
theorem newRemove (p : Ref) : Slow S k (New.remove (.staged p)) := by
  unfold New.remove; exact Slow.durable _ fun w => .staged w p none (Nat.zero_le _)
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible first
  | exact Pace.newCreate _ | exact Pace.newTables _ | exact Pace.newAnchor _ _ | exact Pace.newRemove _
  | exact Pace.newInsert _ _ fun _ => Nat.le_refl _ | exact Pace.newInsert _ _ fun _ => Nat.zero_le _)
theorem provision (p : Ref) (r : Role) (x : Bytes) (a b c : Nat) (o : Option Opening) (d e f : Nat) :
    Slow S k (provision (.staged p) r x a b c o d e f) := by unfold Host.provision; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.provision _ _ _ _ _ _ _ _ _ _)
theorem newStore (r p : Ref) (x : Bytes) (n : Nat) (o : Option Opening) : Slow S k (Endpoint.newStore r p x n o) := by unfold Endpoint.newStore; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.newStore _ _ _ _ _)

theorem moveStore (p : Ref) : Slow S k (do
    let s ← look fun w => (w.staged p,w.store p)
    if s.1 = some none then raise
    if s.1.isSome then
      if s.2.isNone then durable fun w => {w with store := put w.store p (s.1.getD none)}
      else mayRefuse
      durable fun w => {w with staged := put w.staged p none}) := by
  dsimp only
  have drop : Slow S k (durable fun w => {w with staged := put w.staged p none}) :=
    Slow.durable _ fun w => .staged w p none (Nat.zero_le _)
  refine Slow.mk fun w c => ?_
  have rf : Grew S k w w := .refl _ _ _
  refine sat_bind (sat_look _ (sat_ite (fun _ => sat_bind (sat_raise rf)) fun _ => sat_ite (fun _ => ?_) fun _ => sat_pure _ rf) rf)
  refine sat_ite (fun hn => ?_) fun _ => sat_bind (sat_mayRefuse (drop.at_ w c) rf)
  have hn : w.store p = none := by simpa using hn
  have mv : Grew S 0 w {w with store := put w.store p ((w.staged p).getD none)} := by
    have l : ∀ x, level {w with store := put w.store p ((w.staged p).getD none)} x ≤ level w x := by
      intro x
      unfold level storeMark stagedMark
      by_cases e : x = p
      · subst e; simp only [put_same]; omega
      · simp only [put_other _ _ _ _ e]; omega
    refine ⟨l, fun _ => Nat.le_max_left _ _, fun x _ => l x, fun _ _ => .inl rfl, fun x _ z e => ?_, rfl, fun _ => Nat.le_refl _⟩
    have ne : x ≠ p := fun q => by rw [q, hn] at e; cases e
    show put w.store p _ x = _; rw [put_other _ _ _ _ ne]; exact e
  refine sat_bind (sat_durable _ ?_ rf (mv.mono (Nat.zero_le _)))
  have le : 0 + k ≤ k := Nat.le_of_eq (Nat.zero_add k)
  exact (drop.at_ {w with store := put w.store p ((w.staged p).getD none)} c).mono (fun _ _ x => (mv.trans x).mono le) fun _ x => (mv.trans x).mono le
/-- The staged store takes the place of the missing one: no level grows, whoever the endpoint is. -/
theorem moveStaged (p : Ref) : Slow S k (moveStaged p) := by
  unfold Host.moveStaged
  dsimp only
  refine Slow.bind (Slow.look _) fun a => Slow.ite (Slow.ite ?_ ?_) (moveStore p)
  · exact Slow.bind (by quietly) fun _ => Slow.bind (by quietly) fun _ => moveStore p
  · exact Slow.bind (by quietly) fun _ => Slow.bind (by quietly) fun _ => moveStore p
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.moveStaged _)
theorem finish (r : Ref) (x : Handover) : Slow S k (Endpoint.finish r x) := by unfold Endpoint.finish; quietly
macro_rules | `(tactic| slow_leaf) => `(tactic| with_reducible exact Pace.finish _ _)

/-! ### Methods with steps -/
theorem status {r : Ref} (i : r ∈ S) : Slow S 1 (Core.status r) := by unfold Core.status; slowly
macro_rules | `(tactic| slow_cost) => `(tactic| with_reducible exact Pace.status (by assumption))
theorem settled {r : Ref} (i : r ∈ S) : Slow S 1 (Core.settled r) := by
  unfold Core.settled; simp only [tr]; slowly
macro_rules | `(tactic| slow_cost) => `(tactic| with_reducible exact Pace.settled (by assumption))
theorem sessionLimits {r : Ref} (i : r ∈ S) : Slow S 1 (Endpoint.sessionLimits r) := by unfold Endpoint.sessionLimits; slowly
macro_rules | `(tactic| slow_cost) => `(tactic| with_reducible exact Pace.sessionLimits (by assumption))
theorem paths {r : Ref} (p : Ref) (i : r ∈ S) : Slow S 1 (Endpoint.paths r p) := by unfold Endpoint.paths; slowly
macro_rules | `(tactic| slow_cost) => `(tactic| with_reducible exact Pace.paths _ (by assumption))
theorem sweep {r : Ref} (i : r ∈ S) : Slow S 2 (Endpoint.sweep r) := by unfold Endpoint.sweep; slowly
macro_rules | `(tactic| slow_cost) => `(tactic| with_reducible exact Pace.sweep (by assumption))
/-- `m`, run after parts that raised nothing since `w0`, raises marks by one at most over `w0`. -/
def From {α : Type} (S : List Ref) (w0 : World) (m : M α) : Prop :=
  ∀ v, Grew S 0 w0 v → Sat m v (fun _ u => Grew S 1 w0 u) (fun u => Grew S 1 w0 u)
theorem From.bind {α β : Type} {w0 : World} (c : w0.ctl.a ∈ S ∧ w0.ctl.b ∈ S) {m : M α} {f : α → M β} (h : Slow S 0 m)
    (g : ∀ a, From S w0 (f a)) : From S w0 (m >>= f) := fun v x =>
  sat_bind ((h.at_ v (by rw [x.ctl]; exact c)).mono (fun a u y => g a u (x.trans y)) fun _ y => (x.trans y).mono (by omega))
theorem From.of {α : Type} {w0 : World} (c : w0.ctl.a ∈ S ∧ w0.ctl.b ∈ S) {m : M α} (h : Slow S 0 m) : From S w0 m := fun v x =>
  (h.at_ v (by rw [x.ctl]; exact c)).mono (fun _ _ y => (x.trans y).mono (by omega)) fun _ y => (x.trans y).mono (by omega)
theorem From.ite {α : Type} {w0 : World} {c : Prop} [Decidable c] {m n : M α} (h : From S w0 m) (g : From S w0 n) :
    From S w0 (if c then m else n) := fun v x => sat_ite (fun _ => h v x) fun _ => g v x
/-- The end of `Endpoint.__init__`: the handle and the store get the mark that has been read, plus one. -/
theorem From.marks {r : Ref} {w0 : World} (c : w0.ctl.a ∈ S ∧ w0.ctl.b ∈ S) (i : r ∈ S) {n : Nat} (l : n ≤ level w0 r) : From S w0 (do
    setAttr r fun h => {h with mark := (n + 1)}
    let t6 ← attr r Handle.mark
    let _ ← Sql.setMark r t6
    let t8 ← attr r Handle.generation
    let _ ← Sql.setGeneration r t8
    pure ()) := by
  intro v x
  have e1 : Grew S 1 w0 {v with handle := put v.handle r {v.handle r with mark := n + 1}} := by
    refine ⟨fun y => by have := x.level y; exact Nat.le_succ_of_le this, fun y => ?_, x.still, fun y m => ?_, x.store, x.ctl, x.stage⟩
    · show (put v.handle r _ y).mark ≤ _
      by_cases e : y = r
      · subst e; rw [put_same]; show n + 1 ≤ _; omega
      · rw [put_other _ _ _ _ e]; have := x.handle y; omega
    · show put v.handle r _ y = _ ∨ put v.handle r _ y = _
      rw [put_other _ _ _ _ fun e : y = r => m (e ▸ i)]; exact x.kept y m
  refine sat_bind (sat_setAttr _ _ (sat_bind (sat_attr _ _ (sat_bind ?_))))
  unfold Sql.setMark
  refine sat_exec r _ (fun s a t hs e => ?_) e1
  cases e
  simp only [put_same]
  have e2 : Grew S 1 w0 {v with handle := put v.handle r {v.handle r with mark := n + 1}, store := put v.store r (some {s with mark := n + 1})} := by
    refine ⟨fun y => ?_, e1.handle, fun y m => ?_, e1.kept, fun y m z e => ?_, e1.ctl, e1.stage⟩
    · have q := x.level y
      by_cases e : y = r
      · subst e
        unfold level storeMark stagedMark at *
        simp only [put_same, Option.map_some, Option.getD_some]; omega
      · unfold level storeMark stagedMark at *
        simp only [put_other _ _ _ _ e]; omega
    · have q := x.still y m
      unfold level storeMark stagedMark at *
      simp only [put_other _ _ _ _ fun e : y = r => m (e ▸ i)]; exact q
    · show put v.store r _ y = _
      rw [put_other _ _ _ _ fun e : y = r => m (e ▸ i)]; exact x.store y m z e
  have rest : Slow S 0 (do
      let t8 ← attr r Handle.generation
      let _ ← Sql.setGeneration r t8
      pure ()) := by unfold Sql.setGeneration; quietly
  exact (rest.at_ _ (by rw [e2.ctl]; exact c)).mono (fun _ _ y => e2.trans y) fun _ y => e2.trans y
theorem From.row {α : Type} {r : Ref} {w0 : World} {f : Store → M α} (g : ∀ s, s.mark ≤ level w0 r → From S w0 (f s)) :
    From S w0 (Sql.row r >>= f) := fun v x =>
  sat_bind (sat_row r (fun s hs => g s (by have := le_level hs; have := x.level r; omega) v x) (x.mono (by omega)))
theorem open_ {r : Ref} (n : Nat) (i : r ∈ S) : Slow S 3 (Endpoint.open r n) := by
  unfold Endpoint.open
  refine Slow.bind (by quietly) fun _ => Slow.bind (by quietly) fun _ => Slow.cleanup ?_ (by quietly)
  refine Slow.bind (by quietly) fun _ => Slow.bind_sub (j := 1) (Slow.transaction _ ?_) (by decide) fun _ => ?_
  · refine Slow.mk fun w c => ?_
    dsimp only
    refine From.bind c (by quietly) (fun row => ?_) w (.refl _ _ _)
    refine From.bind c (by quietly) fun _ => From.bind c (by quietly) fun _ => From.row fun options l => ?_
    repeat' first
      | exact From.marks c i l
      | with_reducible refine From.ite ?_ ?_
      | (with_reducible refine From.bind c ?_ fun _ => ?_; (· quietly; done))
      | exact From.of c (by quietly)
  · refine Slow.bind (by quietly) fun _ => ?_
    slowly
macro_rules | `(tactic| slow_cost) => `(tactic| with_reducible exact Pace.open_ _ (by assumption))
theorem coreOpen {r : Ref} (n : Nat) (i : r ∈ S) : Slow S 4 (Core.open r n) := by unfold Core.open; slowly
theorem openWithReceipt (C : Crypto) {r : Ref} (x : Bytes) (n : Nat) (i : r ∈ S) : Slow S 1 (Endpoint.openWithReceipt C r x n) := by
  unfold Endpoint.openWithReceipt; slowly
/-- What a handler of `handOver` and `takeOver` does. -/
theorem swept {r : Ref} (i : r ∈ S) : Slow S 2 (do let _ ← Endpoint.sweep r; pure ()) :=
  Slow.bind_sub (sweep i) (by decide) fun _ => Slow.pure _
macro_rules | `(tactic| slow_cost) => `(tactic| with_reducible refine Slow.cleanup_add (Slow.step _ (by assumption) (k := 0) ?_) (Pace.swept (by assumption)))
theorem handOver (C : Crypto) {r : Ref} (p : Ref) (i : r ∈ S) : Slow S 9 (Endpoint.handOver C r p) := by
  unfold Endpoint.handOver; slowly
theorem takeOver (C : Crypto) {r : Ref} (x : Bytes) (p : Ref) (i : r ∈ S) : Slow S 9 (Endpoint.takeOver C r x p) := by
  unfold Endpoint.takeOver; slowly
/-- `_side` gives the endpoint of the core back. -/
theorem side_bind {β : Type} {n : Nat} {r : Ref} (o : Role) {f : Ref → M β} (h : Slow S n (f r)) : Slow S n (Core.side r o >>= f) :=
  Slow.mk fun w c => by
    unfold Core.side
    refine sat_bind (sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise (.refl _ _ _)) fun _ => sat_pure _ (h.at_ w c))))
theorem stream_bind {β : Type} {n : Nat} {r : Ref} (o : Role) {f : Ref → M β} (h : Slow S n (f r)) : Slow S n (Core.stream r o >>= f) := by
  unfold Core.stream
  rw [BCRun.hm_bind_assoc]
  refine side_bind o ?_
  rw [BCRun.hm_bind_assoc]
  refine Slow.bind (by quietly) fun _ => ?_
  rw [BCRun.hm_pure_bind]
  exact h
theorem offerRotation (C : Crypto) {r : Ref} (p : Ref) (i : r ∈ S) : Slow S 10 (Core.offerRotation C r p) := by
  unfold Core.offerRotation
  refine side_bind _ ?_
  refine Slow.bind (by quietly) fun _ => Slow.ite Slow.raise ?_
  exact Slow.bind (by quietly) fun _ => Slow.bind_sub (settled i) (by decide) fun _ => handOver C p i
theorem takeRotation (C : Crypto) {r : Ref} (x : Bytes) (p : Ref) (i : r ∈ S) : Slow S 10 (Core.takeRotation C r x p) := by
  unfold Core.takeRotation
  refine Slow.bind (by quietly) fun _ => side_bind _ ?_
  exact Slow.bind_sub (j := 1) (by slowly) (by decide) fun _ => Slow.ite Slow.raise (takeOver C x p i)
theorem activate (C : Crypto) {r : Ref} (x : Bytes) (n : Nat) (i : r ∈ S) : Slow S 1 (Core.activate C r x n) :=
  side_bind _ (openWithReceipt C x n i)
theorem prepareRotation {r : Ref} (i : r ∈ S) : Slow S 1 (Core.prepareRotation r) := by
  unfold Core.prepareRotation
  refine stream_bind _ ?_
  slowly
theorem resume {r : Ref} (m n : Nat) (i : r ∈ S) : Slow S 1 (Core.resume r m n) := by
  unfold Core.resume
  refine stream_bind _ ?_
  slowly
theorem selfA {β : Type} {n : Nat} {f : Ref → M β} (h : ∀ x, x ∈ S → Slow S n (f x)) : Slow S n (self? Control.a >>= f) :=
  Slow.mk fun w c => sat_bind (sat_memory _ ((h _ c.1).at_ w c))
theorem selfB {β : Type} {n : Nat} {f : Ref → M β} (h : ∀ x, x ∈ S → Slow S n (f x)) : Slow S n (self? Control.b >>= f) :=
  Slow.mk fun w c => sat_bind (sat_memory _ ((h _ c.2).at_ w c))
theorem authorize (req : Loose Request) : Slow S 2 (Controller.authorize req) := by
  unfold Controller.authorize
  refine Slow.bind (by quietly) fun _ => Slow.ite Slow.raise (Slow.transaction _ ?_)
  refine Slow.bind (by quietly) fun _ => ?_
  dsimp only
  refine Slow.bind (by quietly) fun _ => Slow.bind (by quietly) fun _ => Slow.bind (by quietly) fun _ => Slow.ite Slow.raise ?_
  refine Slow.bind (by quietly) fun _ => selfA fun x hx => ?_
  refine Slow.bind_sub (status hx) (by decide) fun _ => selfB fun y hy => ?_
  exact Slow.bind_sub (status hy) (by decide) fun _ => by quietly
end Pace
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
