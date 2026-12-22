import BCRun.Final.Fits
import BCRun.Final.Known
import HostRotate

set_option autoImplicit false

/-!
The place of the next store during `offer` and `rotate`.

`Vacant r w`: the store of `r` is there, and what lies at the next place agrees with its record: no record and no file, or a record and
files of one rollover. This is `NextFree` for a store that exists. `Holds k r m`: a run of `m` that returns keeps `Vacant r`, where the
controller object is `k`. The programs are those that `offer` and `rotate` run before they ask for the place: `authorize`, the look at the
record, `status`, `prepareRotation`, and for Bob's place the rollover of Alice. Runs that raise are of no interest here: the command ends then.
The proofs follow Aside.lean.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open BCRun (FreePlace OneFile)

/-- The store of `r` is there, and the files at its next place agree with its record. -/
def Vacant (r : Ref) (w : World) : Prop := ∃ s, w.store r = some s ∧
  (s.dev.record = none → FreePlace w r.next ∧ s.intent ≠ some r.next) ∧ (s.dev.record ≠ none → OneFile w r.next)

/-- The files that `Vacant r` speaks about are the same. -/
theorem Vacant.same {r : Ref} {w v : World} (h : Vacant r w) (h1 : v.store r = w.store r) (h2 : v.store r.next = w.store r.next)
    (h3 : v.staged r.next = w.staged r.next) (h4 : v.anchor r.next = w.anchor r.next) (h5 : v.stagedAnchor r.next = w.stagedAnchor r.next) :
    Vacant r v := by
  obtain ⟨s, hs, a, b⟩ := h
  exact ⟨s, h1.trans hs, fun n => ⟨⟨h2.trans (a n).1.store, h3.trans (a n).1.staged, h4.trans (a n).1.anchor, h5.trans (a n).1.stagedAnchor⟩,
    (a n).2⟩, fun n => ⟨by rw [h4, h5]; exact (b n).anchor, by rw [h2, h3]; exact (b n).store⟩⟩

/-- A run of `m` that returns keeps `Vacant r`. The controller object is `k` and stays. -/
def Holds {α : Type} (k : Control) (r : Ref) (m : M α) : Prop :=
  ∀ w, w.ctl = k → Vacant r w → Sat m w (fun _ v => v.ctl = k ∧ Vacant r v) Any

namespace Holds
variable {α β : Type} {k : Control} {r : Ref}

theorem pure (a : α) : Holds k r (pure a) := fun _ e h => sat_pure _ ⟨e, h⟩
theorem raise : Holds k r (raise : M α) := fun _ _ _ => sat_raise trivial
theorem bind {m : M α} {f : α → M β} (h : Holds k r m) (g : ∀ a, Holds k r (f a)) : Holds k r (m >>= f) :=
  fun w e x => sat_bind ((h w e x).mono (fun a v y => g a v y.1 y.2) fun _ y => y)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Holds k r m) (g : Holds k r n) : Holds k r (if c then m else n) :=
  fun w e x => sat_ite (fun _ => h w e x) fun _ => g w e x
theorem memory (f : World → α × World) (h : ∀ w, (f w).2.ctl = w.ctl ∧ (f w).2.store = w.store ∧ (f w).2.staged = w.staged ∧
    (f w).2.anchor = w.anchor ∧ (f w).2.stagedAnchor = w.stagedAnchor) : Holds k r (memory f) := fun w e x => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h w
  exact sat_memory _ ⟨h1.trans e, x.same (by rw [h2]) (by rw [h2]) (by rw [h3]) (by rw [h4]) (by rw [h5])⟩
theorem attr (x : Ref) (f : Handle → α) : Holds k r (attr x f) := memory _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem setAttr (x : Ref) (f : Handle → Handle) : Holds k r (setAttr x f) := memory _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- The program reads an attribute of the controller object. -/
theorem self {f : Control → β} {g : β → M α} (h : Holds k r (g (f k))) : Holds k r (self? f >>= g) := fun w e x => by
  subst e; exact sat_bind (sat_memory _ (h w rfl x))
theorem read (f : Control → α) : Holds k r (self? f) := memory _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem access (f : World → Option (α × World)) (h : ∀ w a v, f w = some (a, v) → v.ctl = w.ctl ∧ v.store = w.store ∧ v.staged = w.staged ∧
    v.anchor = w.anchor ∧ v.stagedAnchor = w.stagedAnchor) : Holds k r (access f) := fun w e x => by
  refine sat_access _ (fun a v g => ?_) trivial
  obtain ⟨h1, h2, h3, h4, h5⟩ := h w a v g
  exact ⟨h1.trans e, x.same (by rw [h2]) (by rw [h2]) (by rw [h3]) (by rw [h4]) (by rw [h5])⟩
theorem look (f : World → α) : Holds k r (look f) := access _ fun _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem find (f : World → Option α) : Holds k r (find f) := access _ fun w a v e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem mayRefuse : Holds k r mayRefuse := look _
theorem coin : Holds k r coin := fun _ e x => sat_coin (fun _ => ⟨e, x⟩) trivial
theorem token : Holds k r token := fun _ e x => sat_token (fun _ => ⟨e, x⟩) trivial
theorem choice : Holds k r choice := fun _ e x => sat_choice fun _ => ⟨e, x⟩
theorem need (x : Option α) : Holds k r (need x) := fun _ e y => sat_need _ (fun _ _ => ⟨e, y⟩) trivial
theorem transaction (p : Part) {m : M α} (h : Holds k r m) : Holds k r (transaction p m) := fun w e x =>
  sat_transaction _ _ ((h w e x).mono (fun _ _ y => ⟨y, trivial, trivial⟩) fun _ _ => trivial) trivial
theorem cleanup {m : M α} (n : M Unit) (h : Holds k r m) : Holds k r (cleanup m n) := fun w e x =>
  sat_cleanup _ _ ((h w e x).mono (fun _ _ y => y) fun v _ => ⟨trivial, fun e => by split <;> trivial⟩)
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Holds k r (f s x)) (xs : List β) : ∀ s, Holds k r (each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih

/-- A statement on another store that is not the next one either. -/
theorem other {x : Ref} (h1 : x ≠ r) (h2 : x ≠ r.next) (f : Store → Option (α × Store)) : Holds k r (Sql.exec x f) := fun _ e y =>
  sat_exec _ _ (fun _ _ _ _ _ => ⟨e, y.same (put_other _ _ _ _ (Ne.symm h1)) (put_other _ _ _ _ (Ne.symm h2)) rfl rfl rfl⟩) trivial
/-- A statement that keeps the record and the intent. -/
theorem quiet {x : Ref} (h2 : x ≠ r.next) (f : Store → Option (α × Store))
    (h : ∀ s a t, f s = some (a, t) → t.dev.record = s.dev.record ∧ t.intent = s.intent) : Holds k r (Sql.exec x f) := fun w e y => by
  by_cases h1 : x = r
  · subst h1
    refine sat_exec _ _ (fun s a t hs hf => ⟨e, ?_⟩) trivial
    obtain ⟨z, hz, c, d⟩ := y
    rw [hs] at hz; cases hz
    obtain ⟨g1, g2⟩ := h s a t hf
    refine ⟨t, put_same _ _ _, fun n => ⟨⟨?_, (c (g1 ▸ n)).1.staged, (c (g1 ▸ n)).1.anchor, (c (g1 ▸ n)).1.stagedAnchor⟩,
      by rw [g2]; exact (c (g1 ▸ n)).2⟩, fun n => ⟨(d (g1 ▸ n)).anchor, ?_⟩⟩
    · show put _ _ _ _ = _
      rw [put_other _ _ _ _ (Ne.symm h2)]; exact (c (g1 ▸ n)).1.store
    · show _ ∨ put _ _ _ _ = _ ∨ _ = some (put _ _ _ _)
      rw [put_other _ _ _ _ (Ne.symm h2)]; exact (d (g1 ▸ n)).store
  · exact other h1 h2 f w e y
/-- A write of a file that is not one of those, or that changes nothing of what they say. -/
theorem durable (f : World → World) (h : ∀ w, Vacant r w → (f w).ctl = w.ctl ∧ Vacant r (f w)) : Holds k r (durable f) := fun w e x =>
  sat_durable _ ⟨(h w x).1.trans e, (h w x).2⟩ trivial trivial
/-- The new anchor of an endpoint whose place is not the next one of `r`. -/
theorem publishMark {x : Ref} (h : x ≠ r.next) : Holds k r (publishMark x) := fun _ e y =>
  sat_replace _ ⟨e, y.same rfl rfl rfl (put_other _ _ _ _ (Ne.symm h)) rfl⟩ trivial trivial

/-- The files of any place get their final names. -/
theorem moveStaged (p : Ref) : Holds k r (moveStaged p) := by
  have half : ∀ w, w.ctl = k → Vacant r w → Sat (BCRun.moveAnchor p) w (fun _ v => v.ctl = k ∧ Vacant r v) Any := by
    intro w e y
    unfold BCRun.moveAnchor
    refine sat_bind (sat_look _ ?_ trivial)
    dsimp only
    refine sat_ite (fun h1 => ?_) fun _ => sat_pure _ ⟨e, y⟩
    have last : ∀ v : World, v.ctl = k → Vacant r v → Sat (Host.durable fun w => {w with stagedAnchor := put w.stagedAnchor p none}) v
        (fun _ v => v.ctl = k ∧ Vacant r v) Any := by
      intro v e y
      refine sat_durable _ ⟨e, ?_⟩ trivial trivial
      obtain ⟨s, hs, a, b⟩ := y
      by_cases hp : r.next = p
      · subst hp
        exact ⟨s, hs, fun n => ⟨⟨(a n).1.store, (a n).1.staged, (a n).1.anchor, put_same _ _ _⟩, (a n).2⟩,
          fun n => ⟨.inl (put_same _ _ _), (b n).store⟩⟩
      · exact Vacant.same ⟨s, hs, a, b⟩ rfl rfl rfl rfl (put_other _ _ _ _ hp)
    by_cases h2 : (w.anchor p).isNone = true
    · simp only [h2, ite_true]
      refine sat_bind (sat_durable _ ?_ trivial trivial)
      refine last _ e ?_
      obtain ⟨s, hs, a, b⟩ := y
      by_cases hp : r.next = p
      · subst hp
        refine ⟨s, hs, fun n => ?_, fun n => ⟨.inr (.inr (put_same _ _ _).symm), (b n).store⟩⟩
        rw [(a n).1.stagedAnchor] at h1; exact absurd h1 nofun
      · exact Vacant.same ⟨s, hs, a, b⟩ rfl rfl rfl (put_other _ _ _ _ hp) rfl
    · simp only [h2, Bool.false_eq_true, ite_false]
      exact sat_bind (sat_look _ (last w e y) trivial)
  have rest : ∀ w, w.ctl = k → Vacant r w → Sat (BCRun.moveStore p) w (fun _ v => v.ctl = k ∧ Vacant r v) Any := by
    intro w e y
    unfold BCRun.moveStore
    refine sat_bind (sat_look _ ?_ trivial)
    dsimp only
    refine sat_ite (fun _ => sat_bind (sat_raise trivial)) fun _ => ?_
    refine sat_ite (fun h1 => ?_) fun _ => sat_pure _ ⟨e, y⟩
    have last : ∀ v : World, v.ctl = k → Vacant r v → Sat (Host.durable fun w => {w with staged := put w.staged p none}) v
        (fun _ v => v.ctl = k ∧ Vacant r v) Any := by
      intro v e y
      refine sat_durable _ ⟨e, ?_⟩ trivial trivial
      obtain ⟨s, hs, a, b⟩ := y
      by_cases hp : r.next = p
      · subst hp
        exact ⟨s, hs, fun n => ⟨⟨(a n).1.store, put_same _ _ _, (a n).1.anchor, (a n).1.stagedAnchor⟩, (a n).2⟩,
          fun n => ⟨(b n).anchor, .inl (put_same _ _ _)⟩⟩
      · exact Vacant.same ⟨s, hs, a, b⟩ rfl rfl (put_other _ _ _ _ hp) rfl rfl
    by_cases h2 : (w.store p).isNone = true
    · simp only [h2, ite_true]
      refine sat_bind (sat_durable _ ?_ trivial trivial)
      refine last _ e ?_
      obtain ⟨s, hs, a, b⟩ := y
      have h3 : r ≠ p := fun h => by subst h; rw [hs] at h2; exact absurd h2 nofun
      by_cases hp : r.next = p
      · subst hp
        refine ⟨s, (put_other _ _ _ _ h3).trans hs, fun n => ?_, fun n => ⟨(b n).anchor, .inr (.inr ?_)⟩⟩
        · rw [(a n).1.staged] at h1; exact absurd h1 nofun
        · show w.staged r.next = some (put _ _ _ _)
          rw [put_same]
          cases h4 : w.staged r.next with
          | none => rw [h4] at h1; exact absurd h1 nofun
          | some z => rfl
      · exact Vacant.same ⟨s, hs, a, b⟩ (put_other _ _ _ _ h3) (put_other _ _ _ _ hp) rfl rfl rfl
    · simp only [h2, Bool.false_eq_true, ite_false]
      exact sat_bind (sat_look _ (last w e y) trivial)
  have e : Host.moveStaged p = BCRun.moveAnchor p >>= fun _ => BCRun.moveStore p := by
    unfold Host.moveStaged BCRun.moveAnchor BCRun.moveStore
    simp only [tr]
  rw [e]
  exact fun w e y => sat_bind ((half w e y).mono (fun _ v z => rest v z.1 z.2) fun _ z => z)
/-! The new store of an endpoint, under a staging name that is not the next place of `r`. -/
section
variable {p : Ref} (h : p ≠ r.next)
include h
theorem newCreate : Holds k r (New.create (.staged p)) := by
  unfold New.create
  refine bind (look _) fun _ => ite raise ?_
  exact durable _ fun _ y => ⟨rfl, y.same rfl rfl (put_other _ _ _ _ (Ne.symm h)) rfl rfl⟩
theorem write (f : World → Option (Option Store)) :
    Holds k r (Host.access fun w => (f w).map fun x => ((), {w with staged := put w.staged p (some x)})) := fun w e y => by
  refine sat_access _ (fun a v g => ?_) trivial
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at g
  obtain ⟨_, _, _, rfl⟩ := g
  exact ⟨e, y.same rfl rfl (put_other _ _ _ _ (Ne.symm h)) rfl rfl⟩
theorem newTables : Holds k r (New.tables (.staged p)) := write h fun _ => some (some New.blank)
theorem newInsert (f : Store → Store) : Holds k r (New.insert (.staged p) f) := by
  have e : New.insert (.staged p) f = Host.access fun w => (match w.staged p with | some (some x) => some (some (f x)) | _ => none).map
      fun x => ((), {w with staged := put w.staged p (some x)}) := by
    unfold New.insert
    dsimp only
    congr 1; funext w
    rcases w.staged p with _ | _ | _ <;> rfl
  rw [e]; exact write h _
theorem newAnchor (i : Nat) : Holds k r (New.anchor (.staged p) i) := by
  unfold New.anchor
  exact bind (durable _ fun _ y => ⟨rfl, y.same rfl rfl rfl rfl (put_other _ _ _ _ (Ne.symm h))⟩) fun _ =>
    durable _ fun _ y => ⟨rfl, y.same rfl rfl rfl rfl (put_other _ _ _ _ (Ne.symm h))⟩
end
end Holds

attribute [irreducible] Holds

/-- Structural rules. Nothing is unfolded. -/
macro "holds_core" : tactic => `(tactic| with_reducible first
  | refine Holds.self ?_ | refine Holds.bind ?_ ?_ | refine Holds.ite ?_ ?_
  | exact Holds.pure _ | exact Holds.raise | exact Holds.attr _ _ | exact Holds.read _ | intro _)
/-- The leaves and methods proved so far. Every lemma below adds itself. -/
syntax "holds_leaf" : tactic
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible first
  | exact Holds.setAttr _ _ | exact Holds.mayRefuse | exact Holds.coin | exact Holds.token | exact Holds.choice | exact Holds.need _
  | exact Holds.look _ | exact Holds.find _ | exact Holds.moveStaged _ | assumption
  | refine Holds.transaction _ ?_ | refine Holds.cleanup _ ?_ | refine Holds.each _ ?_ _ _
  | exact Holds.publishMark (by assumption) | exact Holds.other (by assumption) (by assumption) _
  | exact Holds.newCreate (by assumption) | exact Holds.newTables (by assumption) | exact Holds.newInsert (by assumption) _
  | exact Holds.newAnchor (by assumption) _)
macro "holding" : tactic => `(tactic| (repeat' first | holds_leaf | holds_core | split))

/-! ### The programs. `h2`: the endpoint is not the next one; `h1`: it is not `r` itself. -/
namespace Kept
variable {k : Control} {r x : Ref}

theorem row : Holds k r (Sql.row x) := by unfold Sql.row; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.row)
theorem ask {α : Type} (f : Device → α) : Holds k r (Sql.ask x f) := by unfold Sql.ask; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.ask _)
theorem generation : Holds k r (Sql.generation x) := by unfold Sql.generation; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.generation)
theorem mark : Holds k r (Sql.mark x) := by unfold Sql.mark; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.mark)
theorem intent : Holds k r (Sql.intent x) := by unfold Sql.intent; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.intent)
theorem changed (s : Store) : Holds k r (Sql.changed x s) := by unfold Sql.changed; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.changed _)
theorem peek : Holds k r (peek x) := by unfold Host.peek; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.peek)
theorem anchored : Holds k r (Endpoint.anchored x) := by unfold Endpoint.anchored Host.readMark; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.anchored)

section
variable (h2 : x ≠ r.next)
include h2
theorem setMark (n : Nat) : Holds k r (Sql.setMark x n) := by
  unfold Sql.setMark; exact Holds.quiet h2 _ fun _ _ _ e => by cases e; exact ⟨rfl, rfl⟩
theorem writeAnchor : Holds k r (Endpoint.writeAnchor x) := by unfold Endpoint.writeAnchor; holding
theorem step {α : Type} {m : M α} (h : Holds k r m) : Holds k r (Endpoint.step x m) := by
  have a := writeAnchor (k := k) h2
  have b := fun n => setMark (k := k) h2 n
  unfold Endpoint.step
  repeat' first | (with_reducible first | exact b _) | holds_core | holds_leaf | split
theorem status : Holds k r (Core.status x) := by
  unfold Core.status
  refine Holds.bind (step h2 ?_) ?_ <;> holding
/-- A freeze changes the phase only. -/
theorem freeze (p : Device → Bool) : Holds k r (Sql.guarded x p fun d => {d with phase := 1}) := by
  unfold Sql.guarded Sql.dev
  refine Holds.quiet h2 _ fun s a t e => ?_
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨⟨_, d⟩, hf, _, rfl⟩ := e
  split at hf <;> cases hf <;> exact ⟨rfl, rfl⟩
end
theorem live : Holds k r (Endpoint.live x) := by unfold Endpoint.live Endpoint.kept; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.live)
theorem side (o : Role) : Holds k r (Core.side x o) := by unfold Core.side; holding
theorem bindSide {α : Type} (o : Role) {f : Ref → M α} (h : Holds k r (f x)) : Holds k r (Core.side x o >>= f) := by
  have e : (Core.side x o >>= f) = (attr x Handle.role >>= fun a => if decide (a ≠ o) = true then raise else f x) := by
    simp only [Core.side, tr]
  rw [e]
  exact Holds.bind (Holds.attr _ _) fun _ => Holds.ite Holds.raise h
theorem bindStream {α : Type} (o : Role) {f : Ref → M α} (h : Holds k r (f x)) : Holds k r (Core.stream x o >>= f) := by
  have e : (Core.stream x o >>= f) = (Core.side x o >>= fun y => Endpoint.live y >>= fun _ => f y) := by
    simp only [Core.stream, tr]
  rw [e]
  exact bindSide _ (Holds.bind live fun _ => h)
theorem rotationAllowed : Holds k r (Core.rotationAllowed x) := by unfold Core.rotationAllowed Core.transition; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.rotationAllowed)
theorem prepare (h2 : x ≠ r.next) : Holds k r (Core.prepareRotation x) := by
  unfold Core.prepareRotation
  refine bindStream _ (Holds.bind rotationAllowed fun _ => step h2 (Holds.bind (freeze h2 _) fun _ => ?_))
  holding

/-! `authorize`. -/
theorem policyRead : Holds k r Policy.read := by unfold Policy.read; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.policyRead)
theorem policyEdit (f : Policy → Policy) : Holds k r (Policy.edit f) := by
  unfold Policy.edit
  refine Holds.access _ fun w a v e => ?_
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.policyEdit _)
theorem siteRead (n : Nat) : Holds k r (Site.read n) := by unfold Site.read; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.siteRead _)
theorem siteEdit (n : Nat) (f : SiteRow → SiteRow) : Holds k r (Site.edit n f) := by
  unfold Site.edit
  exact Holds.access _ fun w a v e => by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.siteEdit _ _)
theorem siteSpend (n m : Nat) (l : List Nat) : Holds k r (Site.spend n m l) := by
  unfold Site.spend
  refine Holds.access _ fun w a v e => ?_
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨s, _, e⟩ := e
  split at e
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases e
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.siteSpend _ _ _)
theorem connection {α : Type} {m : M α} (h : Holds k r m) : Holds k r (connection m) := by unfold Host.connection; holding
theorem witness (a b c : Nat) (d : Nat × Nat) (e f : Bool) (g : Nat) (h : Bool) (i : List Nat) (j : Nat) (l : List Nat) (m : Option Nat) :
    Holds k r (witness a b c d e f g h i j l m) := by
  unfold Host.witness; refine connection ?_; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.witness _ _ _ _ _ _ _ _ _ _ _ _)
theorem identities (a b : Ref) (n m : Nat) : Holds k r (identities a b n m) := by unfold Host.identities; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.identities _ _ _ _)
theorem marksOf (a b : Ref) : Holds k r (marksOf a b) := by unfold Host.marksOf; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.marksOf _ _)
theorem floor : Holds k r Controller.floor := by unfold Controller.floor; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.floor)
theorem authorize (h1 : k.a ≠ r.next) (h2 : k.b ≠ r.next) (req : Loose Request) : Holds k r (Controller.authorize req) := by
  have a := status (k := k) h1
  have b := status (k := k) h2
  unfold Controller.authorize
  holding

/-! `offerRotation`, of another endpoint. -/
section
variable (h1 : x ≠ r) (h2 : x ≠ r.next)
include h1 h2
theorem dev {α : Type} (f : Device → Option (α × Device)) : Holds k r (Sql.dev x f) := by unfold Sql.dev; holding
theorem setDev (f : Device → Device) : Holds k r (Sql.setDev x f) := by unfold Sql.setDev; exact dev h1 h2 _
theorem setIntent (p : Option Ref) : Holds k r (Sql.setIntent x p) := by unfold Sql.setIntent; holding
theorem remember (o : Bool) (n : Nat) (t : Bytes) (p : Ref) : Holds k r (Endpoint.remember x o n t p) := by
  have a := fun f => setDev (k := k) h1 h2 f
  have b := fun f => setIntent (k := k) h1 h2 f
  unfold Endpoint.remember Sql.addRecord
  repeat' first | (with_reducible first | exact a _ | exact b _ | exact dev h1 h2 _) | holds_core | holds_leaf
theorem takeChunk (n : Nat) (p : Purpose) : Holds k r (Endpoint.takeChunk x n p) := by
  have a := fun f => setDev (k := k) h1 h2 f
  unfold Endpoint.takeChunk Sql.chunk Sql.dropChunk
  repeat' first | (with_reducible first | exact a _) | holds_core | holds_leaf | split
theorem paths (p : Ref) : Holds k r (Endpoint.paths x p) := by
  have b := fun f => setIntent (k := k) h1 h2 f
  unfold Endpoint.paths
  repeat' first | (with_reducible first | exact b _ | refine step h2 ?_) | holds_core | holds_leaf
end
/-- `_paths` returns the place that it was given. -/
theorem bindPaths {α : Type} (h1 : x ≠ r) (h2 : x ≠ r.next) (p : Ref) {f : Ref → M α} (h : Holds k r (f p)) :
    Holds k r (Endpoint.paths x p >>= f) := by
  have e : (Endpoint.paths x p >>= f) = (Endpoint.paths x p >>= fun _ => f p) := by
    unfold Endpoint.paths; simp only [tr]
  rw [e]; exact Holds.bind (paths h1 h2 p) fun _ => h
theorem provision {p : Ref} (h : p ≠ r.next) (o : Role) (x : Bytes) (a b c : Nat) (e : Option Opening) (d f g : Nat) :
    Holds k r (provision (.staged p) o x a b c e d f g) := by
  unfold Host.provision
  holding
theorem newStore {p : Ref} (h : p ≠ r.next) (y : Bytes) (n : Nat) (e : Option Opening) : Holds k r (Endpoint.newStore x p y n e) := by
  have a := fun o y a b c e d f g => provision (k := k) h o y a b c e d f g
  unfold Endpoint.newStore
  repeat' first | (with_reducible first | exact a _ _ _ _ _ _ _ _ _) | holds_core | holds_leaf
theorem successor : Holds k r (Endpoint.successor x) := by unfold Endpoint.successor Host.nextLabel; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.successor)
theorem samePlace (o : Handover) (p : Ref) : Holds k r (Endpoint.samePlace o p) := by unfold Endpoint.samePlace; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.samePlace _ _)
theorem finish (o : Handover) : Holds k r (Endpoint.finish x o) := by unfold Endpoint.finish; holding
macro_rules | `(tactic| holds_leaf) => `(tactic| with_reducible exact Kept.finish _)
theorem handOver (C : Crypto) (h1 : x ≠ r) (h2 : x ≠ r.next) {p : Ref} (h : p ≠ r.next) : Holds k r (Endpoint.handOver C x p) := by
  have a := fun f => setIntent (k := k) h1 h2 f
  have b := fun o n t p => remember (k := k) h1 h2 o n t p
  have c := fun n p => takeChunk (k := k) h1 h2 n p
  have e := fun y n o => newStore (k := k) (x := x) h y n o
  unfold Endpoint.handOver
  repeat' first
    | with_reducible first | exact a _ | exact b _ _ _ _ | exact c _ _ | refine bindPaths h1 h2 p ?_ | exact e _ _ _ | refine step h2 ?_
    | holds_core | holds_leaf | split
theorem offerRotation (C : Crypto) (h1 : x ≠ r) (h2 : x ≠ r.next) {p : Ref} (h : p ≠ r.next) : Holds k r (Core.offerRotation C x p) := by
  have a := status (k := k) h2
  unfold Core.offerRotation Core.settled
  refine bindSide _ ?_
  repeat' first | (with_reducible first | exact handOver C h1 h2 h) | holds_core | holds_leaf
end Kept
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Bytes Crypto Loose Request Vacant)
namespace Final
variable {q : Prop} {C : Crypto} {req : Loose Request} {w w1 : World}

theorem _root_.BCRun.Gave.vacant {α : Type} {m : HM α} {x : α} {r : Ref} (g : Gave q m x w w1) (h : Host.Holds w.ctl r m) (v : Vacant r w) :
    Vacant r w1 := by
  unfold Host.Holds at h
  exact (Gave.sat g (h w rfl v)).2

/-- Endpoints of one epoch are not the next place of one another. -/
theorem far {x y : Ref} (e : x.index = y.index) : x ≠ y.next := fun h => by
  have := congrArg Ref.index h
  exact absurd (e.symm.trans this) (Nat.succ_ne_self _).symm
theorem next_inj {x y : Ref} (n : x ≠ y) : x.next ≠ y.next := fun h => n (by
  obtain ⟨x, k⟩ := x; obtain ⟨y, l⟩ := y
  injection h with h1 h2; injection h2 with h2; subst h1 h2; rfl)

section
variable {a b : Ref} {p : Stage}
/-- Alice's next place is as it was until her record has been read: that is when she is asked for it. -/
theorem _root_.BCRun.Turn.vacant_a (t : Turn q C req a b a.next b.next w p w1) (ha : w.ctl.a = a) (hb : w.ctl.b = b) (i : a.index = b.index)
    (v : Vacant a w) (s : p = .asked ∨ ∃ t, p = .read t) : Vacant a w1 := by
  induction t with
  | asked k => exact k.vacant (Host.Kept.authorize (ha ▸ far rfl) (hb ▸ far i.symm) req) v
  | read _ k _ ih => exact k.vacant (Host.Kept.step (far rfl) (Host.Kept.ask _)) (ih (.inl rfl))
  | _ => rcases s with s | ⟨_, s⟩ <;> cases s
/-- Bob's next place is as it was until he is asked for it; Alice's rollover goes to another one. -/
theorem _root_.BCRun.Turn.vacant_b (t : Turn q C req a b a.next b.next w p w1) (ha : w.ctl.a = a) (hb : w.ctl.b = b) (i : a.index = b.index)
    (n : a ≠ b) (v : Vacant b w) (s : p ≠ .taken) : Vacant b w1 := by
  induction t with
  | asked k => exact k.vacant (Host.Kept.authorize (ha ▸ far i) (hb ▸ far rfl) req) v
  | read _ k _ ih => exact k.vacant (Host.Kept.step (far i) (Host.Kept.ask _)) (ih nofun)
  | offered _ k _ ih => exact k.vacant (Host.Kept.offerRotation C n (far i) (next_inj n)) (ih nofun)
  | waits _ k _ ih => exact k.vacant (Host.Kept.status (far rfl)) (ih nofun)
  | freezes _ k _ k' ih => exact k'.vacant (Host.Kept.prepare (far rfl)) (k.vacant (Host.Kept.status (far rfl)) (ih nofun))
  | taken => exact absurd rfl s
end

/-- The two endpoints of a controller whose request is accepted have their stores: the handles are open. -/
theorem granted_stores (C : Crypto) {s : Host.State} (r : Host.Rep w s) (g : Gave q (Host.Controller.authorize req) () w w1) :
    (w.store w.ctl.a).isSome ∧ (w.store w.ctl.b).isSome := by
  have k := Gave.sat g (Host.authorize_sat (C := C) (Q := fun _ v => Host.Granted w v req s) r req fun _ h => h)
  have one : ∀ x, (w1.handle x).identity ≠ 0 → (w.store x).isSome := fun x h => by
    have a := k.rep.opened x h
    have b := (r.dev x).symm.trans (k.rep.dev x)
    rw [← Option.isSome_map (f := fun z : Host.Store => z.dev), b, Option.isSome_map]; exact a
  exact ⟨one _ k.a, one _ k.b⟩
theorem _root_.BCRun.Final.NextFree.vacant {r : Ref} (h : NextFree w r) (s : (w.store r).isSome) : Vacant r w := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp s
  exact ⟨x, hx, Each.at_ h hx⟩
theorem _root_.Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Vacant.free {r : Ref} (h : Vacant r w) : NextFree w r := by
  obtain ⟨x, hx, a⟩ := h
  unfold NextFree; rw [hx]; exact a

/-- **The place is free when Python asks for it, if it is free when the command begins.** For `offer`, and for the two rollovers of `rotate`. -/
theorem offer_place {D : Nat} (r : Reached C ⟨w, true⟩) (e : w.ctl.depth = D) (f : NextFree w ⟨.alice, D⟩)
    (g : Gave q (Host.Controller.authorize req) () w w1) : NextFree w1 ⟨.alice, D⟩ := by
  subst e
  have i := r.wired
  obtain ⟨st, k⟩ := r.bounds
  have s := granted_stores C k.rep.1 g
  rw [i.a] at s
  exact (g.vacant (Host.Kept.authorize (i.a ▸ far rfl) (i.b ▸ far rfl) req) (f.vacant s.1)).free
theorem Turn.first {a b l r : Ref} {p : Stage} (t : Turn q C req a b l r w p w1) : ∃ v, Gave q (Host.Controller.authorize req) () w v := by
  induction t with
  | asked k => exact ⟨_, k⟩
  | _ => assumption
theorem hand_place {D : Nat} {t : Bytes} (r : Reached C ⟨w, true⟩) (e : w.ctl.depth = D) (f : NextFree w ⟨.alice, D⟩)
    (g : Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w (.read t) w1) : NextFree w1 ⟨.alice, D⟩ := by
  subst e
  have i := r.wired
  obtain ⟨st, k⟩ := r.bounds
  obtain ⟨_, g0⟩ := Turn.first g
  have s := granted_stores C k.rep.1 g0
  rw [i.a] at s
  exact (Turn.vacant_a (a := ⟨.alice, w.ctl.depth⟩) (b := ⟨.bob, w.ctl.depth⟩) g i.a i.b rfl (f.vacant s.1) (.inr ⟨_, rfl⟩)).free
theorem take_place {D : Nat} {t : Bytes} (r : Reached C ⟨w, true⟩) (e : w.ctl.depth = D) (f : NextFree w ⟨.bob, D⟩)
    (g : Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w (.ready t) w1) : NextFree w1 ⟨.bob, D⟩ := by
  subst e
  have i := r.wired
  obtain ⟨st, k⟩ := r.bounds
  obtain ⟨_, g0⟩ := Turn.first g
  have s := granted_stores C k.rep.1 g0
  rw [i.b] at s
  exact (Turn.vacant_b (a := ⟨.alice, w.ctl.depth⟩) (b := ⟨.bob, w.ctl.depth⟩) g i.a i.b rfl (by simp) (f.vacant s.2) nofun).free
end Final
end BCRun
