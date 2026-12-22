import BCRun.Final.Pad
import HostRotate
import JournalGame
import Lean

set_option autoImplicit false

/-!
A handle that has a label has the label of its store (`Labelled`). This holds in every process that the translation reaches, whatever the
surroundings do (`Labelled.reached`): a store never changes its label and is never removed, and only `Endpoint.__init__` writes the label of a handle.

`Calls m`: `m` keeps `Labelled` and the labels of all stores. It holds for every function but those that give a new store its final name
(`_finish` and its callers); for these `Moves m`: `m` keeps `Labelled`.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- The label in the store of `r`. -/
def storeLabel (w : World) (r : Ref) : Option Nat := (w.store r).map (·.dev.label)
/-- Every handle is blank or has the label of its store. -/
def Labelled (w : World) : Prop := ∀ r, (w.handle r).label = 0 ∨ storeLabel w r = some (w.handle r).label
/-- `v` is named, and no store of `w` has got another label, has come or has gone. -/
structure SameLabels (w v : World) : Prop where
  named : Labelled v
  same : ∀ r, storeLabel v r = storeLabel w r

theorem Labelled.lost {w : World} : Labelled w.lost := fun _ => .inl rfl
theorem SameLabels.files {w v : World} (c : Labelled w) (h : v.store = w.store) (k : ∀ r, (v.handle r).label = 0 ∨ (v.handle r).label = (w.handle r).label) :
    SameLabels w v := by
  have s : ∀ r, storeLabel v r = storeLabel w r := fun r => by unfold storeLabel; rw [h]
  refine ⟨fun r => ?_, s⟩
  rcases k r with e | e
  · exact .inl e
  · rw [s, e]; exact c r
theorem SameLabels.outer {w v : World} (c : Labelled w) (h : v.store = w.store) (k : v.handle = w.handle) : SameLabels w v :=
  .files c h fun _ => .inr (by rw [k])
theorem SameLabels.refl {w : World} (c : Labelled w) : SameLabels w w := .outer c rfl rfl
theorem SameLabels.trans {w w1 w2 : World} (h : SameLabels w w1) (k : SameLabels w1 w2) : SameLabels w w2 := ⟨k.named, fun r => (k.same r).trans (h.same r)⟩

/-- `m` keeps the labels, whatever the surroundings do. -/
def Calls {α : Type} (m : M α) : Prop := ∀ w, Labelled w → Sat m w (fun _ v => SameLabels w v) (SameLabels w)

namespace Calls
variable {α β : Type}

theorem pure (a : α) : Calls (pure a) := fun _ c => sat_pure _ (.refl c)
theorem raise : Calls (raise : M α) := fun _ c => sat_raise (.refl c)
theorem bind {m : M α} {f : α → M β} (h : Calls m) (k : ∀ a, Calls (f a)) : Calls (m >>= f) :=
  fun w c => sat_bind ((h w c).mono (fun a v x => (k a v x.named).mono (fun _ _ y => x.trans y) fun _ y => x.trans y) fun _ x => x)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Calls m) (k : Calls n) : Calls (if c then m else n) :=
  fun w c => sat_ite (fun _ => h w c) fun _ => k w c
theorem attr (r : Ref) (f : Handle → α) : Calls (attr r f) := fun _ c => sat_memory _ (.refl c)
theorem setAttr (r : Ref) (f : Handle → Handle) (h : ∀ x, (f x).label = 0 ∨ (f x).label = x.label) : Calls (setAttr r f) := fun w c =>
  sat_memory _ (.files c rfl fun q => by
    show (put w.handle r _ q).label = 0 ∨ (put w.handle r _ q).label = _
    by_cases hq : q = r
    · subst hq; rw [put_same]; exact h _
    · rw [put_other _ _ _ _ hq]; exact .inr rfl)
theorem self (f : Control → α) : Calls (self? f) := fun _ c => sat_memory _ (.refl c)
theorem setSelf (f : Control → Control) : Calls (setSelf f) := fun _ c => sat_memory _ (.outer c rfl rfl)
theorem access (f : World → Option (α × World)) (h : ∀ w a v, Labelled w → f w = some (a,v) → SameLabels w v) : Calls (access f) :=
  fun w c => sat_access _ (fun a v e => h w a v c e) (.refl c)
/-- A statement on the policy, on the registry or on a staged file. -/
theorem outer (f : World → Option (α × World)) (h : ∀ w a v, f w = some (a,v) → v.store = w.store ∧ v.handle = w.handle) : Calls (Host.access f) :=
  .access _ fun w a v c e => .outer c (h w a v e).1 (h w a v e).2
theorem look (f : World → α) : Calls (look f) := outer _ fun _ _ _ e => by cases e; exact ⟨rfl, rfl⟩
theorem find (f : World → Option α) : Calls (find f) := outer _ fun w a v e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl⟩
theorem mayRefuse : Calls mayRefuse := look _
theorem coin : Calls coin := fun _ c => sat_coin (fun _ => .refl c) (.refl c)
theorem token : Calls token := fun _ c => sat_token (fun _ => .refl c) (.refl c)
theorem choice : Calls choice := fun _ c => sat_choice fun _ => .refl c
theorem ticketTest (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) :
    Calls (ticketTest me other old new count names text) := fun _ c =>
  sat_ticketTest _ _ _ _ _ _ _ (fun _ => .refl c) (.refl c)
theorem need (x : Option α) : Calls (need x) := by cases x <;> first | exact pure _ | exact raise
theorem looseNeed (x : Loose α) : Calls (Loose.need x) := by cases x <;> first | exact pure _ | exact raise
theorem exec (r : Ref) (f : Store → Option (α × Store)) (h : ∀ s a t, f s = some (a,t) → t.dev.label = s.dev.label) : Calls (Sql.exec r f) :=
  fun w c => sat_exec _ _ (fun s a t hs e => by
    have k : ∀ q, storeLabel {w with store := put w.store r (some t)} q = storeLabel w q := fun q => by
      unfold storeLabel
      by_cases hq : q = r
      · subst hq; simp only [put_same, hs, Option.map_some, h _ _ _ e]
      · simp only [put_other _ _ _ _ hq]
    exact ⟨fun q => by rw [k]; exact c q, k⟩) (.refl c)
theorem dev (r : Ref) (f : Device → Option (α × Device)) (h : ∀ d a d', f d = some (a,d') → d'.label = d.label) : Calls (Sql.dev r f) :=
  exec _ _ fun s a t e => by
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨⟨_, d⟩, hf, _, rfl⟩ := e
    exact h _ _ _ hf
theorem setDev (r : Ref) (f : Device → Device) (h : ∀ d, (f d).label = d.label) : Calls (Sql.setDev r f) :=
  dev _ _ fun d _ _ e => by cases e; exact h d
theorem guarded (r : Ref) (p : Device → Bool) (f : Device → Device) (h : ∀ d, (f d).label = d.label) : Calls (Sql.guarded r p f) :=
  dev _ _ fun d _ _ e => by
    split at e <;> cases e
    · exact h d
    · rfl
theorem durable (f : World → World) (h : ∀ w, (f w).store = w.store ∧ (f w).handle = w.handle) : Calls (durable f) := fun w c =>
  sat_durable _ (.outer c (h w).1 (h w).2) (.refl c) (.outer c (h w).1 (h w).2)
theorem publishMark (r : Ref) : Calls (publishMark r) := fun _ c =>
  sat_replace _ (.outer c rfl rfl) (.refl c) (.files c rfl fun _ => .inl rfl)
theorem transaction (p : Part) {m : M α} (h : Calls m) : Calls (transaction p m) := fun w c => by
  have back : ∀ v : World, SameLabels w v → SameLabels w (p.restore w v) := by
    intro v x
    cases p with
    | store r =>
      have k : ∀ q, storeLabel ((Part.store r).restore w v) q = storeLabel v q := fun q => by
        unfold storeLabel
        by_cases hq : q = r
        · subst hq
          show (put v.store q (w.store q) q).map _ = _
          rw [put_same]; exact (x.same q).symm
        · show (put v.store r (w.store r) q).map _ = _
          rw [put_other _ _ _ _ hq]
      exact ⟨fun q => by rw [k]; exact x.named q, fun q => (k q).trans (x.same q)⟩
    | staged r => exact ⟨x.named, x.same⟩
    | policy => exact ⟨x.named, x.same⟩
    | site => exact ⟨x.named, x.same⟩
  exact sat_transaction _ _ ((h w c).mono (fun a v x => ⟨x, x, back _ x⟩) fun v x => back _ x) (.refl c)
theorem cleanup {m : M α} {n : M Unit} (h : Calls m) (k : Calls n) : Calls (cleanup m n) := fun w c =>
  sat_cleanup _ _ ((h w c).mono (fun _ _ x => x) fun v x => ⟨x, (k v x.named).mono (fun _ _ y => x.trans y) fun _ y => x.trans y⟩)
theorem attempt {m : M Unit} (h : Calls m) : Calls (attempt m) := fun w c =>
  sat_attempt _ ((h w c).mono (fun _ _ x => x) fun _ x => ⟨x, x⟩)
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Calls (f s x)) (xs : List β) : ∀ s, Calls (each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih
theorem mapEach (f : α → M β) (h : ∀ x, Calls (f x)) (xs : List α) : Calls (mapEach f xs) := by
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind (h x) fun _ => bind ih fun _ => pure _
theorem at_ {m : M α} (h : Calls m) {w : World} (c : Labelled w) : Sat m w (fun _ v => SameLabels w v) (SameLabels w) := h w c
end Calls

/-- `Calls` where the store of `r` has the label `l`. -/
def CallsAt {α : Type} (r : Ref) (l : Nat) (m : M α) : Prop := ∀ w, Labelled w → storeLabel w r = some l → Sat m w (fun _ v => SameLabels w v) (SameLabels w)
namespace CallsAt
variable {α β : Type} {r : Ref} {l : Nat}
theorem of {m : M α} (h : Calls m) : CallsAt r l m := fun _ c _ => h.at_ c
theorem bind {m : M α} {f : α → M β} (h : CallsAt r l m) (k : ∀ a, CallsAt r l (f a)) : CallsAt r l (m >>= f) := fun w c x =>
  sat_bind ((h w c x).mono (fun a v y => (k a v y.named ((y.same r).trans x)).mono (fun _ _ z => y.trans z) fun _ z => y.trans z) fun _ y => y)
/-- The label of the store goes to the handle. -/
theorem setAttr (f : Handle → Handle) (h : ∀ x, (f x).label = l) : CallsAt r l (setAttr r f) := fun w c x =>
  sat_memory _ ⟨fun q => by
    show (put w.handle r _ q).label = 0 ∨ storeLabel w q = some (put w.handle r _ q).label
    by_cases hq : q = r
    · subst hq; rw [put_same, h]; exact .inr x
    · rw [put_other _ _ _ _ hq]; exact c q, fun _ => rfl⟩
theorem row {f : Store → M α} (h : ∀ s : Store, CallsAt r s.dev.label (f s)) : Calls (Sql.row r >>= f) := fun _ c =>
  sat_bind (sat_row _ (fun s hs => h s _ c (by unfold storeLabel; rw [hs]; rfl)) (.refl c))
end CallsAt

/-- `m` keeps `Labelled`, whatever the surroundings do. -/
def Moves {α : Type} (m : M α) : Prop := ∀ w, Labelled w → Sat m w (fun _ v => Labelled v) Labelled
namespace Moves
variable {α β : Type}
theorem of {m : M α} (h : Calls m) : Moves m := fun _ c => (h.at_ c).mono (fun _ _ x => x.named) fun _ x => x.named
theorem bind {m : M α} {f : α → M β} (h : Moves m) (k : ∀ a, Moves (f a)) : Moves (m >>= f) := fun w c =>
  sat_bind ((h w c).mono (fun a v x => k a v x) fun _ x => x)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Moves m) (k : Moves n) : Moves (if c then m else n) :=
  fun w c => sat_ite (fun _ => h w c) fun _ => k w c
theorem at_ {m : M α} (h : Moves m) {w : World} (c : Labelled w) : Sat m w (fun _ v => Labelled v) Labelled := h w c
/-- A staged store gets its final name only where no store is: the handle of that place is blank. -/
theorem moveStaged (p : Ref) : Moves (moveStaged p) := by
  unfold Host.moveStaged
  have a : ∀ x, Moves (Host.durable fun w => {w with stagedAnchor := put w.stagedAnchor p x}) := fun _ => of (.durable _ fun _ => ⟨rfl, rfl⟩)
  have b : ∀ x, Moves (Host.durable fun w => {w with staged := put w.staged p x}) := fun _ => of (.durable _ fun _ => ⟨rfl, rfl⟩)
  refine bind (of (.look _)) fun x => ?_
  have rest : Moves (do
      let s ← Host.look fun w => (w.staged p,w.store p)
      if s.1 = some none then Host.raise
      if s.1.isSome then
        if s.2.isNone then Host.durable fun w => {w with store := put w.store p (s.1.getD none)}
        else Host.mayRefuse
        Host.durable fun w => {w with staged := put w.staged p none}) := by
    refine fun w c => sat_bind (sat_look _ ?_ c)
    dsimp only
    split
    · exact sat_bind (sat_raise c)
    split
    · split
      · rename_i n
        have e : w.store p = none := by simpa using n
        have k : Labelled {w with store := put w.store p ((w.staged p).getD none)} := fun q => by
          by_cases hq : q = p
          · subst hq
            rcases c q with h | h
            · exact .inl h
            · unfold storeLabel at h; rw [e] at h; cases h
          · have := c q
            unfold storeLabel at this ⊢
            show _ ∨ (put w.store p _ q).map _ = _
            rw [put_other _ _ _ _ hq]; exact this
        exact sat_bind (sat_durable _ (b _ _ k) c k)
      · exact bind (of .mayRefuse) (fun _ => b _) _ c
    · exact sat_pure _ c
  split
  · split
    · exact bind (of (.durable _ fun _ => ⟨rfl, rfl⟩)) fun _ => bind (a _) fun _ => rest
    · exact bind (of .mayRefuse) fun _ => bind (a _) fun _ => rest
  · exact rest
end Moves

attribute [irreducible] Calls Moves

namespace CallsOf
theorem Sql.setMark (r : Ref) (n : Nat) : Calls (Host.Sql.setMark r n) := .exec _ _ fun _ _ _ e => by cases e; rfl
theorem Sql.setGeneration (r : Ref) (n : Nat) : Calls (Host.Sql.setGeneration r n) := .exec _ _ fun _ _ _ e => by cases e; rfl
theorem Sql.setIntent (r : Ref) (p : Option Ref) : Calls (Host.Sql.setIntent r p) := .exec _ _ fun _ _ _ e => by cases e; rfl
end CallsOf
open Lean Elab Tactic Meta in
/-- The lemma `CallsOf.f` for a program that begins with the function `f`. -/
elab "calls_leaf" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some m := t.getAppArgs.back? | throwError "no program"
  let some f := m.getAppFn.constName? | throwError "no function"
  let base := `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  let n := base ++ `CallsOf ++ f.replacePrefix base .anonymous
  unless (← getEnv).contains n do throwError "no lemma {n}"
  let gs ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels n)
  replaceMainGoal gs

/-- One step of the proof that a program keeps the labels: a structural rule, a lemma, or a case distinction. -/
macro "calls_step" : tactic => `(tactic| first
  | intro _
  | assumption
  | with_reducible first
    | exact Calls.pure _ | exact Calls.raise | exact Calls.mayRefuse | exact Calls.coin | exact Calls.token | exact Calls.choice
    | exact Calls.attr _ _ | exact Calls.self _ | exact Calls.setSelf _
    | exact Calls.need _ | exact Calls.looseNeed _ | exact Calls.ticketTest _ _ _ _ _ _ _
    | exact Calls.look _ | exact Calls.find _ | exact Calls.publishMark _
    | refine Calls.bind ?_ ?_ | refine Calls.ite ?_ ?_ | refine Calls.transaction _ ?_ | refine Calls.cleanup ?_ ?_
    | refine Calls.attempt ?_ | refine Calls.each _ ?_ _ _ | refine Calls.mapEach _ ?_ _
  | calls_leaf
  | with_reducible first
    | exact Calls.setAttr _ _ fun _ => .inr rfl | exact Calls.setAttr _ _ fun _ => .inl rfl
    | exact Calls.setDev _ _ fun _ => rfl | exact Calls.guarded _ _ _ fun _ => rfl
    | exact Calls.durable _ fun _ => ⟨rfl, rfl⟩
  | dsimp only
  | apply_assumption
  | split)
macro "calling" : tactic => `(tactic| repeat' calls_step)

open Lean Elab Command Term Meta in
/-- `calls_of f` proves `CallsOf.f`: `f` keeps the labels if the programs among its arguments do. -/
elab "calls_of" fs:ident+ : command => do
  for f in fs do
    let base := `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
    let thm := base ++ `CallsOf ++ n.replacePrefix base .anonymous
    let stx ← liftTermElabM do
      let c ← mkConstWithLevelParams n
      let isM (t : Expr) : Bool := t.getForallBody.isAppOf ``M
      let ty ← forallTelescope (← inferType c) fun xs _ => do
        let mut body ← mkAppM ``Calls #[mkAppN c xs]
        for x in xs.reverse do
          if isM (← inferType x) then
            let h ← forallTelescope (← inferType x) fun ys _ => do
              mkForallFVars ys (← mkAppM ``Calls #[mkAppN x ys])
            body := mkForall `h .default h body
        mkForallFVars xs body
      pure ty
    let val ← liftTermElabM do
      let v ← Term.elabTermEnsuringType (← `(by intros; unfold $(mkIdent n):ident; calling)) stx
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v
    liftCoreM <| addDecl (.thmDecl {name := thm, levelParams := [], type := stx, value := val})

calls_of byteAt orTest xorB connection Sql.row Sql.ask Sql.generation Sql.mark
  Sql.changed Sql.mask Sql.dropMask Sql.chunk Sql.dropChunk
  Sql.dropRecovery Sql.recovery Sql.firstMask Sql.intent Sql.heldSecret readMark
namespace CallsOf
theorem Sql.addChunk (r : Ref) (i : Nat) (x : Bytes) : Calls (Host.Sql.addChunk r i x) := .dev _ _ fun d a d' e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; rfl
theorem Sql.addRecovery (r : Ref) (i : Nat) (x y : Bytes) : Calls (Host.Sql.addRecovery r i x y) := .dev _ _ fun d a d' e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; rfl
theorem Sql.addMasks (r : Ref) : ∀ xs, Calls (Host.Sql.addMasks r xs)
  | [] => by unfold Host.Sql.addMasks; calling
  | _ :: xs => by
    unfold Host.Sql.addMasks
    exact .bind (Sql.addMasks r xs) fun _ => .dev _ _ fun d a d' e => by
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨_, _, _, rfl⟩ := e; rfl
theorem Sql.addRecoveryPair (r : Ref) (i : Nat) (xs : List Bytes) : Calls (Host.Sql.addRecoveryPair r i xs) := by
  unfold Host.Sql.addRecoveryPair
  split
  · exact Sql.addRecovery ..
  · exact Calls.raise
theorem Policy.edit (f : Host.Policy → Host.Policy) : Calls (Host.Policy.edit f) := .outer _ fun w a v e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl⟩
theorem Policy.guarded (p : Host.Policy → Bool) (f : Host.Policy → Host.Policy) : Calls (Host.Policy.guarded p f) := .outer _ fun w a v e => by
  simp only [Option.map_eq_some_iff] at e
  obtain ⟨_, _, e⟩ := e
  split at e <;> cases e <;> exact ⟨rfl, rfl⟩
theorem Site.edit (n : Nat) (f : SiteRow → SiteRow) : Calls (Host.Site.edit n f) := .outer _ fun w a v e => by cases e; exact ⟨rfl, rfl⟩
theorem Site.spend (n e : Nat) (xs : List Nat) : Calls (Host.Site.spend n e xs) := .outer _ fun w a v e => by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨_, _, e⟩ := e
  split at e
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl⟩
  · cases e
end CallsOf

calls_of peek Policy.read Site.read Endpoint.roundTag Endpoint.verify
  Sql.missing twoFrames blockNames samePosition nextLabel closeHandle clearControl wireId parseFrame children fromRaw Endpoint.reload
  Endpoint.anchored Endpoint.kept Endpoint.live Endpoint.takeMask Endpoint.takeChunk Endpoint.grant
  Endpoint.writeAnchor Endpoint.step
  Endpoint.spendStart Endpoint.released Endpoint.nextParent Endpoint.start Endpoint.streamReceive Endpoint.receiveRound
  Endpoint.streamAnswer Endpoint.confirm Core.side Core.transition Core.rotationAllowed Core.stream Core.status Core.active
  Core.settled Core.fence Core.settle localBatch Core.issueLocal Core.fetchLocal Core.prepareRotation Core.resume Core.start
  Core.receive Core.finish witness identities marksOf Controller.close Controller.floor Controller.history Controller.stage
  Controller.commit Controller.publish Controller.guard Controller.revoke Controller.fail Controller.authorize Controller.start
  Controller.receive Controller.finish Controller.settle Controller.recoverPrefix Controller.select Controller.matches
  Controller.agree Controller.release dropStaged Endpoint.sweep Endpoint.sessionLimits

/-- `Endpoint.__init__` writes the label of the handle, and takes it from the store. -/
theorem CallsOf.Endpoint.open (r : Ref) (n : Nat) : Calls (Endpoint.open r n) := by
  unfold Host.Endpoint.open
  refine .bind .mayRefuse fun _ => .bind (.setAttr _ _ fun _ => .inr rfl) fun _ => .cleanup (.bind .mayRefuse fun _ => ?_) (by calling)
  refine .bind (.transaction _ (CallsAt.row fun s => ?_)) fun _ => by calling
  exact .bind (.of .mayRefuse) fun _ => .bind (.setAttr _ fun _ => rfl) fun _ => .of (by calling)
theorem CallsOf.Sql.addRecord (r : Ref) (h : Handover) : Calls (Sql.addRecord r h) := .dev _ _ fun d a d' e => by
  split at e <;> cases e; rfl
calls_of Core.open withCore Controller.open Endpoint.successor Endpoint.samePlace Endpoint.openWithReceipt Core.activate
  Endpoint.paths Endpoint.remember

/-! The next store is written under its staging name: no store and no handle changes. -/
namespace CallsOf
variable {p : Ref}
theorem write (f : World → Option (Option Store)) :
    Calls (Host.access fun w => (f w).map fun x => ((), {w with staged := put w.staged p (some x)})) := .outer _ fun w a v e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl⟩
theorem create : Calls (New.create (.staged p)) := by
  unfold New.create
  exact .bind (.look _) fun _ => .ite .raise (.durable _ fun _ => ⟨rfl, rfl⟩)
theorem tables : Calls (New.tables (.staged p)) := write fun _ => some (some New.blank)
theorem insert (f : Store → Store) : Calls (New.insert (.staged p) f) := by
  have e : New.insert (.staged p) f = Host.access fun w => (match w.staged p with | some (some x) => some (some (f x)) | _ => none).map
      fun x => ((), {w with staged := put w.staged p (some x)}) := by
    unfold New.insert
    dsimp only
    congr 1; funext w
    rcases w.staged p with _ | _ | _ <;> rfl
  rw [e]; exact write _
theorem anchor (i : Nat) : Calls (New.anchor (.staged p) i) := by
  unfold New.anchor
  exact .bind (.durable _ fun _ => ⟨rfl, rfl⟩) fun _ => .durable _ fun _ => ⟨rfl, rfl⟩
theorem remove : Calls (New.remove (.staged p)) := by unfold New.remove; calling
theorem provision (o : Role) (x : Bytes) (a b c : Nat) (e : Option Opening) (d f g : Nat) :
    Calls (Host.provision (.staged p) o x a b c e d f g) := by
  have h1 := create (p := p)
  have h2 := tables (p := p)
  have h3 := fun f => insert (p := p) f
  have h4 := fun i => anchor (p := p) i
  have h5 := remove (p := p)
  unfold Host.provision
  repeat' first
    | with_reducible first | exact h1 | exact h2 | exact h3 _ | exact h4 _ | exact h5
    | calls_step
theorem Endpoint.newStore (r p : Ref) (y : Bytes) (n : Nat) (e : Option Opening) : Calls (Endpoint.newStore r p y n e) := by
  have h := fun o x a b c e d f g => provision (p := p) o x a b c e d f g
  unfold Host.Endpoint.newStore
  repeat' first | with_reducible exact h _ _ _ _ _ _ _ _ _ | calls_step
end CallsOf

/-- One step of the proof that a program keeps `Labelled`. What keeps the labels is taken whole. -/
macro "moves_step" : tactic => `(tactic| first
  | intro _
  | assumption
  | with_reducible first | exact Moves.moveStaged _ | refine Moves.bind ?_ ?_ | refine Moves.ite ?_ ?_
  | (refine Moves.of ?_; calling; done)
  | apply_assumption
  | dsimp only
  | split)
theorem MovesOf.finish (r : Ref) (x : Handover) : Moves (Endpoint.finish r x) := by unfold Endpoint.finish; repeat' moves_step
theorem MovesOf.handOver (C : Crypto) (r p : Ref) : Moves (Endpoint.handOver C r p) := by
  have h := fun x => MovesOf.finish r x
  unfold Endpoint.handOver; repeat' moves_step
theorem MovesOf.takeOver (C : Crypto) (r : Ref) (t : Bytes) (p : Ref) : Moves (Endpoint.takeOver C r t p) := by
  have h := fun x => MovesOf.finish r x
  unfold Endpoint.takeOver; repeat' moves_step
theorem MovesOf.offerRotation (C : Crypto) (r p : Ref) : Moves (Core.offerRotation C r p) := by
  have h := fun r => MovesOf.handOver C r p
  unfold Core.offerRotation; repeat' moves_step
theorem MovesOf.takeRotation (C : Crypto) (r : Ref) (t : Bytes) (p : Ref) : Moves (Core.takeRotation C r t p) := by
  have h := fun r => MovesOf.takeOver C r t p
  unfold Core.takeRotation; repeat' moves_step
theorem MovesOf.guard {α : Type} (req : Loose Request) {m : M α} (h : Moves m) : Moves (Controller.guard req m) := by
  unfold Controller.guard; repeat' moves_step
theorem MovesOf.offer (C : Crypto) (req : Loose Request) : Moves (Controller.offer C req) := by
  have h := fun r p => MovesOf.offerRotation C r p
  unfold Controller.offer
  refine MovesOf.guard _ ?_
  repeat' moves_step
theorem MovesOf.rotate (C : Crypto) (req : Loose Request) (t : Loose Bytes) : Moves (Controller.rotate C req t) := by
  have h := fun r p => MovesOf.offerRotation C r p
  have k := fun r t p => MovesOf.takeRotation C r t p
  unfold Controller.rotate
  repeat' moves_step
theorem MovesOf.command (C : Crypto) (c : Command) : Moves (c.run C) := by
  have h := MovesOf.offer C
  have k := MovesOf.rotate C
  cases c <;> unfold Command.run <;> dsimp only <;> repeat' moves_step

/-- Every command keeps `Labelled`, whatever its surroundings do. -/
theorem Labelled.next (C : Crypto) {p : Process} (h : Labelled p.world) (c : Command) (e : Env) : Labelled (p.next C c e).1.world := by
  have go : Labelled (if p.live then
        match c.run C e p.world with
        | (.ok x,_,v) => ((⟨v,true⟩, x) : Process × Option Shown)
        | (.raised,_,v) => (⟨v,true⟩,none)
        | (.died,_,v) => (⟨v.lost,false⟩,none)
      else (p,none)).1.world := by
    cases p.live with
    | false => exact h
    | true =>
      have k := (MovesOf.command C c).at_ h e
      revert k
      simp only [ite_true]
      rcases c.run C e p.world with ⟨_ | _ | _, e', v⟩ <;> dsimp only
      · exact id
      · exact id
      · exact fun _ => Labelled.lost
  cases c with
  | close => exact Labelled.lost
  | construct n =>
    have k := (MovesOf.command C (.construct n)).at_ (Labelled.lost (w := p.world)) e
    revert k
    unfold Process.next
    dsimp only
    rcases Command.run C (.construct n) e p.world.lost with ⟨_ | _ | _, e', v⟩ <;> dsimp only
    · exact id
    · exact fun _ => Labelled.lost
    · exact fun _ => Labelled.lost
  | _ => exact go
theorem Labelled.trace (C : Crypto) (cs : List Execution.Call) : ∀ {p : Process}, Labelled p.world → Labelled (Execution.trace C p cs).1.world := by
  induction cs with
  | nil => exact id
  | cons x cs ih => exact fun h => ih (h.next C x.1 x.2)
/-- **In every process of every history each handle is blank or has the label of its store.** No condition on the surroundings. -/
theorem Labelled.reached (C : Crypto) (b : Execution.Boot) (cs : List Execution.Call) : Labelled (Execution.trace C b.process cs).1.world :=
  .trace C cs Labelled.lost
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
