import BCRun.Final.Pad
import HostRotate
import Lean

set_option autoImplicit false

/-!
Functions of the translation that begin no rollover. `Inert m`: where no file has a staging name, `m` brings no store, no record and
no intent, an anchor only for a store that is there, and no staged file, whatever the surroundings do. It holds for every function
but those that write the next store (`provision`, `_new_store`, `_paths`, `_remember`, `hand_over`, `take_over`) and their callers.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- No file has a staging name. -/
structure Clear (w : World) : Prop where
  store : ∀ r, w.staged r = none
  anchor : ∀ r, w.stagedAnchor r = none

/-- From `w` to `v` no store, no record and no intent has come, and an anchor only for a store. -/
structure Tame (w v : World) : Prop where
  clear : Clear v
  store : ∀ r, (v.store r).map (·.dev.record) = (w.store r).map (·.dev.record)
  intent : ∀ r t p, v.store r = some t → t.intent = some p → ∃ s, w.store r = some s ∧ s.intent = some p
  kept : ∀ r, w.anchor r ≠ none → v.anchor r ≠ none
  anchor : ∀ r, v.anchor r ≠ none → w.anchor r ≠ none ∨ w.store r ≠ none

theorem Tame.files {w v : World} (c : Clear w) (h1 : v.store = w.store) (h2 : v.anchor = w.anchor) (h3 : v.staged = w.staged)
    (h4 : v.stagedAnchor = w.stagedAnchor) : Tame w v :=
  ⟨⟨by rw [h3]; exact c.store, by rw [h4]; exact c.anchor⟩, fun _ => by rw [h1], fun r t p h k => ⟨t, by rw [← h1]; exact h, k⟩,
    fun _ => by rw [h2]; exact id, fun _ h => .inl (by rw [← h2]; exact h)⟩
theorem Tame.refl {w : World} (c : Clear w) : Tame w w := .files c rfl rfl rfl rfl
theorem Tame.isSome {w v : World} (h : Tame w v) (r : Ref) : (v.store r).isSome = (w.store r).isSome := by
  have := congrArg Option.isSome (h.store r)
  simpa only [Option.isSome_map] using this
theorem Tame.exists {w v : World} (h : Tame w v) {r : Ref} : v.store r ≠ none ↔ w.store r ≠ none := by
  have := h.isSome r
  cases hv : v.store r <;> cases hw : w.store r <;> simp_all
theorem Tame.trans {w w1 w2 : World} (h : Tame w w1) (k : Tame w1 w2) : Tame w w2 :=
  ⟨k.clear, fun r => (k.store r).trans (h.store r), fun r t p a b => by
      obtain ⟨s, c, d⟩ := k.intent r t p a b
      exact h.intent r s p c d,
    fun r a => k.kept r (h.kept r a), fun r a => by
      rcases k.anchor r a with b | b
      · exact h.anchor r b
      · exact .inr (h.exists.mp b)⟩

/-- `m` begins no rollover, whatever the surroundings do. -/
def Inert {α : Type} (m : M α) : Prop := ∀ w, Clear w → Sat m w (fun _ v => Tame w v) (Tame w)

namespace Inert
variable {α β : Type}

theorem pure (a : α) : Inert (pure a) := fun _ c => sat_pure _ (.refl c)
theorem raise : Inert (raise : M α) := fun _ c => sat_raise (.refl c)
theorem bind {m : M α} {f : α → M β} (h : Inert m) (k : ∀ a, Inert (f a)) : Inert (m >>= f) :=
  fun w c => sat_bind ((h w c).mono (fun a v x => (k a v x.clear).mono (fun _ _ y => x.trans y) fun _ y => x.trans y)
    fun _ x => x)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Inert m) (k : Inert n) : Inert (if c then m else n) :=
  fun w c => sat_ite (fun _ => h w c) fun _ => k w c
theorem memory (f : World → α × World) (h : ∀ w, (f w).2.store = w.store ∧ (f w).2.anchor = w.anchor ∧ (f w).2.staged = w.staged ∧
    (f w).2.stagedAnchor = w.stagedAnchor) : Inert (memory f) := fun w c =>
  sat_memory _ (.files c (h w).1 (h w).2.1 (h w).2.2.1 (h w).2.2.2)
theorem attr (r : Ref) (f : Handle → α) : Inert (attr r f) := memory _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem setAttr (r : Ref) (f : Handle → Handle) : Inert (setAttr r f) := memory _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem self (f : Control → α) : Inert (self? f) := memory _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem setSelf (f : Control → Control) : Inert (setSelf f) := memory _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem access (f : World → Option (α × World)) (h : ∀ w a v, Clear w → f w = some (a,v) → Tame w v) : Inert (access f) :=
  fun w c => sat_access _ (fun a v e => h w a v c e) (.refl c)
theorem look (f : World → α) : Inert (look f) := access _ fun _ _ _ c e => by cases e; exact .refl c
theorem find (f : World → Option α) : Inert (find f) := access _ fun w a v c e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; exact .refl c
theorem mayRefuse : Inert mayRefuse := look _
theorem coin : Inert coin := fun _ c => sat_coin (fun _ => .refl c) (.refl c)
theorem token : Inert token := fun _ c => sat_token (fun _ => .refl c) (.refl c)
theorem choice : Inert choice := fun _ c => sat_choice fun _ => .refl c
theorem ticketTest (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) :
    Inert (ticketTest me other old new count names text) := fun _ c =>
  sat_ticketTest _ _ _ _ _ _ _ (fun _ => .refl c) (.refl c)
theorem need (x : Option α) : Inert (need x) := by cases x <;> first | exact pure _ | exact raise
theorem looseNeed (x : Loose α) : Inert (Loose.need x) := by cases x <;> first | exact pure _ | exact raise
theorem exec (r : Ref) (f : Store → Option (α × Store)) (h : ∀ s a t, f s = some (a,t) →
    t.dev.record = s.dev.record ∧ (t.intent = s.intent ∨ t.intent = none)) : Inert (Sql.exec r f) :=
  fun w c => sat_exec _ _ (fun s a t hs e => by
    obtain ⟨h1, h2⟩ := h s a t e
    refine ⟨⟨c.store, c.anchor⟩, fun q => ?_, fun q u p hu hp => ?_, fun _ => id, fun _ => .inl⟩
    · by_cases hq : q = r
      · subst hq; simp only [put_same, hs, Option.map_some, h1]
      · simp only [put_other _ _ _ _ hq]
    · by_cases hq : q = r
      · subst hq
        simp only [put_same, Option.some.injEq] at hu
        subst hu
        rcases h2 with h2 | h2
        · exact ⟨s, hs, h2.symm.trans hp⟩
        · exact absurd (h2.symm.trans hp) nofun
      · simp only [put_other _ _ _ _ hq] at hu
        exact ⟨u, hu, hp⟩) (.refl c)
theorem dev (r : Ref) (f : Device → Option (α × Device)) (h : ∀ d a d', f d = some (a,d') → d'.record = d.record) :
    Inert (Sql.dev r f) := exec _ _ fun s a t e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨⟨_, d⟩, hf, _, rfl⟩ := e
  exact ⟨h _ _ _ hf, .inl rfl⟩
theorem setDev (r : Ref) (f : Device → Device) (h : ∀ d, (f d).record = d.record) : Inert (Sql.setDev r f) :=
  dev _ _ fun d _ _ e => by cases e; exact h d
theorem guarded (r : Ref) (p : Device → Bool) (f : Device → Device) (h : ∀ d, (f d).record = d.record) : Inert (Sql.guarded r p f) :=
  dev _ _ fun d _ _ e => by
    split at e <;> cases e
    · exact h d
    · rfl
theorem transaction (p : Part) {m : M α} (h : Inert m) : Inert (transaction p m) := fun w c => by
  have back : ∀ v : World, Tame w v → Tame w (p.restore w v) := by
    intro v x
    cases p with
    | store r =>
      have same : ∀ q, q ≠ r → ((Part.store r).restore w v).store q = v.store q := fun q hq => put_other _ _ _ _ hq
      have own : ((Part.store r).restore w v).store r = w.store r := put_same _ _ _
      refine ⟨⟨x.clear.store, x.clear.anchor⟩, fun q => ?_, fun q u p hu hp => ?_, x.kept, x.anchor⟩
      · by_cases hq : q = r
        · subst hq; rw [own]
        · rw [same q hq]; exact x.store q
      · by_cases hq : q = r
        · subst hq; rw [own] at hu; exact ⟨u, hu, hp⟩
        · rw [same q hq] at hu; exact x.intent q u p hu hp
    | staged r =>
      refine ⟨⟨fun q => ?_, x.clear.anchor⟩, x.store, x.intent, x.kept, x.anchor⟩
      show put v.staged r (w.staged r) q = none
      rw [c.store r]
      by_cases hq : q = r
      · subst hq; exact put_same _ _ _
      · rw [put_other _ _ _ _ hq]; exact x.clear.store q
    | policy => exact ⟨⟨x.clear.store, x.clear.anchor⟩, x.store, x.intent, x.kept, x.anchor⟩
    | site => exact ⟨⟨x.clear.store, x.clear.anchor⟩, x.store, x.intent, x.kept, x.anchor⟩
  exact sat_transaction _ _ ((h w c).mono (fun a v x => ⟨x, x, back _ x⟩) fun v x => back _ x) (.refl c)
theorem cleanup {m : M α} {n : M Unit} (h : Inert m) (k : Inert n) : Inert (cleanup m n) := fun w c =>
  sat_cleanup _ _ ((h w c).mono (fun _ _ x => x) fun v x =>
    ⟨x, (k v x.clear).mono (fun _ _ y => x.trans y) fun _ y => x.trans y⟩)
theorem attempt {m : M Unit} (h : Inert m) : Inert (attempt m) := fun w c =>
  sat_attempt _ ((h w c).mono (fun _ _ x => x) fun _ x => ⟨x, x⟩)
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Inert (f s x)) (xs : List β) : ∀ s, Inert (each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih
theorem mapEach (f : α → M β) (h : ∀ x, Inert (f x)) (xs : List α) : Inert (mapEach f xs) := by
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind (h x) fun _ => bind ih fun _ => pure _
/-- `_write_anchor` and what follows it, where the store is known to exist. -/
theorem publish {r : Ref} {w : World} (c : Clear w) (h : w.store r ≠ none) : Sat (publishMark r) w (fun _ v => Tame w v) (Tame w) := by
  have k : ∀ v : World, v.store = w.store → v.anchor = put w.anchor r (some ((w.handle r).identity,(w.handle r).mark)) → v.staged = w.staged →
      v.stagedAnchor = w.stagedAnchor → Tame w v := fun v h1 h2 h3 h4 =>
    ⟨⟨by rw [h3]; exact c.store, by rw [h4]; exact c.anchor⟩, fun _ => by rw [h1], fun q t p a b => ⟨t, by rw [← h1]; exact a, b⟩,
      fun q a => by
        rw [h2]
        by_cases hq : q = r
        · subst hq; rw [put_same]; nofun
        · rw [put_other _ _ _ _ hq]; exact a,
      fun q a => by
        rw [h2] at a
        by_cases hq : q = r
        · subst hq; exact .inr h
        · rw [put_other _ _ _ _ hq] at a; exact .inl a⟩
  exact sat_replace _ (k _ rfl rfl rfl rfl) (.refl c) (k _ rfl rfl rfl rfl)
theorem at_ {m : M α} (h : Inert m) {w : World} (c : Clear w) : Sat m w (fun _ v => Tame w v) (Tame w) := h w c
end Inert

attribute [irreducible] Inert

/-- Nothing is said about the result. -/
theorem Sat.any {α : Type} (m : M α) (w : World) : Sat m w (fun _ _ => True) (fun _ => True) := by
  intro e; rcases m e w with ⟨_ | _ | _, _, _⟩ <;> trivial

/-- The intent is taken back. -/
theorem InertOf.Sql.dropIntent (r : Ref) : Inert (Sql.setIntent r none) :=
  .exec _ _ fun _ _ _ e => by cases e; exact ⟨rfl, .inr rfl⟩

open Lean Elab Tactic Meta in
/-- The lemma `InertOf.f` for a program that begins with the function `f`. -/
elab "inert_leaf" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some m := t.getAppArgs.back? | throwError "no program"
  let some f := m.getAppFn.constName? | throwError "no function"
  let base := `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  let n := base ++ `InertOf ++ f.replacePrefix base .anonymous
  unless (← getEnv).contains n do throwError "no lemma {n}"
  let gs ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels n)
  replaceMainGoal gs

/-- One step of the proof that a program is inert: a structural rule, a lemma, or a case distinction. -/
macro "inert_step" : tactic => `(tactic| first
  | intro _
  | assumption
  | with_reducible first
    | exact Inert.pure _ | exact Inert.raise | exact Inert.mayRefuse | exact Inert.coin | exact Inert.token | exact Inert.choice
    | exact Inert.attr _ _ | exact Inert.setAttr _ _ | exact Inert.self _ | exact Inert.setSelf _
    | exact Inert.need _ | exact Inert.looseNeed _ | exact Inert.ticketTest _ _ _ _ _ _ _
    | exact Inert.look _ | exact Inert.find _
    | refine Inert.bind ?_ ?_ | refine Inert.ite ?_ ?_ | refine Inert.transaction _ ?_ | refine Inert.cleanup ?_ ?_
    | refine Inert.attempt ?_ | refine Inert.each _ ?_ _ _ | refine Inert.mapEach _ ?_ _
  | inert_leaf
  | with_reducible first
    | exact InertOf.Sql.dropIntent _
    | exact Inert.setDev _ _ fun _ => rfl | exact Inert.guarded _ _ _ fun _ => rfl
  | dsimp only
  | apply_assumption
  | split)
macro "inerts" : tactic => `(tactic| repeat' inert_step)

open Lean Elab Command Term Meta in
/-- `inert_of f` proves `InertOf.f`: `f` is inert if the programs among its arguments are. -/
elab "inert_of" fs:ident+ : command => do
  for f in fs do
    let base := `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
    let thm := base ++ `InertOf ++ n.replacePrefix base .anonymous
    let stx ← liftTermElabM do
      let c ← mkConstWithLevelParams n
      let isM (t : Expr) : Bool := t.getForallBody.isAppOf ``M
      let ty ← forallTelescope (← inferType c) fun xs _ => do
        let mut body ← mkAppM ``Inert #[mkAppN c xs]
        for x in xs.reverse do
          if isM (← inferType x) then
            let h ← forallTelescope (← inferType x) fun ys _ => do
              mkForallFVars ys (← mkAppM ``Inert #[mkAppN x ys])
            body := mkForall `h .default h body
        mkForallFVars xs body
      pure ty
    let val ← liftTermElabM do
      let v ← Term.elabTermEnsuringType (← `(by intros; unfold $(mkIdent n):ident; inerts)) stx
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v
    liftCoreM <| addDecl (.thmDecl {name := thm, levelParams := [], type := stx, value := val})

namespace InertOf
theorem Sql.setMark (r : Ref) (n : Nat) : Inert (Host.Sql.setMark r n) := .exec _ _ fun _ _ _ e => by cases e; exact ⟨rfl, .inl rfl⟩
theorem Sql.setGeneration (r : Ref) (n : Nat) : Inert (Host.Sql.setGeneration r n) := .exec _ _ fun _ _ _ e => by
  cases e; exact ⟨rfl, .inl rfl⟩
theorem Sql.addChunk (r : Ref) (i : Nat) (x : Bytes) : Inert (Host.Sql.addChunk r i x) := .dev _ _ fun d a d' e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; rfl
theorem Sql.addRecovery (r : Ref) (i : Nat) (x y : Bytes) : Inert (Host.Sql.addRecovery r i x y) := .dev _ _ fun d a d' e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; rfl
end InertOf

inert_of byteAt orTest xorB connection Sql.row Sql.ask Sql.generation Sql.mark
  Sql.changed Sql.mask Sql.dropMask Sql.chunk Sql.dropChunk
  Sql.dropRecovery Sql.recovery Sql.firstMask Sql.intent Sql.heldSecret
theorem InertOf.Sql.addMasks (r : Ref) : ∀ xs, Inert (Host.Sql.addMasks r xs)
  | [] => by unfold Host.Sql.addMasks; inerts
  | _ :: xs => by
    unfold Host.Sql.addMasks
    exact .bind (InertOf.Sql.addMasks r xs) fun _ => .dev _ _ fun d a d' e => by
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨_, _, _, rfl⟩ := e; rfl
theorem InertOf.Sql.addRecoveryPair (r : Ref) (i : Nat) (xs : List Bytes) : Inert (Host.Sql.addRecoveryPair r i xs) := by
  unfold Host.Sql.addRecoveryPair
  split
  · exact InertOf.Sql.addRecovery ..
  · exact Inert.raise
inert_of readMark

/-- `m` is inert where the store of `r` exists. -/
def InertAt {α : Type} (r : Ref) (m : M α) : Prop := ∀ w, Clear w → w.store r ≠ none → Sat m w (fun _ v => Tame w v) (Tame w)

namespace InertAt
variable {α β : Type} {r : Ref}
theorem of {m : M α} (h : Inert m) : InertAt r m := fun _ c _ => h.at_ c
theorem bind {m : M α} {f : α → M β} (h : InertAt r m) (k : ∀ a, InertAt r (f a)) : InertAt r (m >>= f) := fun w c x =>
  sat_bind ((h w c x).mono (fun a v y => (k a v y.clear (y.exists.mpr x)).mono (fun _ _ z => y.trans z) fun _ z => y.trans z) fun _ y => y)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : InertAt r m) (k : InertAt r n) : InertAt r (if c then m else n) :=
  fun w c x => sat_ite (fun _ => h w c x) fun _ => k w c x
theorem writeAnchor : InertAt r (Endpoint.writeAnchor r) := by
  unfold Endpoint.writeAnchor
  exact bind (fun _ c x => Inert.publish c x) fun _ => of (.pure _)
/-- What follows a block that has read the store. -/
theorem after {m : M α} {f : α → M β} (h : Inert m) (known : ∀ w, Sat m w (fun _ _ => w.store r ≠ none) Any)
    (k : ∀ a, InertAt r (f a)) : Inert (m >>= f) := by
  unfold Inert
  exact fun w c => sat_bind (((h.at_ c).both (known w)).mono (fun a v y => (k a v y.1.clear (y.1.exists.mpr y.2)).mono
    (fun _ _ z => y.1.trans z) fun _ z => y.1.trans z) fun _ y => y.1)
theorem known_row {f : Store → M α} (p : Part) (w : World) :
    Sat (Host.transaction p (Sql.row r >>= f)) w (fun _ _ => w.store r ≠ none) Any :=
  sat_transaction _ _ (sat_bind (sat_row _ (fun s hs => (Sat.any _ _).mono (fun _ _ _ => ⟨by rw [hs]; nofun, trivial, trivial⟩)
    fun _ _ => trivial) trivial)) trivial
end InertAt

theorem M.assoc {α β γ : Type} (m : M α) (f : α → M β) (g : β → M γ) : (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext e w
  simp only [Bind.bind]
  rcases m e w with ⟨_ | _ | _, _, _⟩ <;> rfl

/-- **`_step`** around an inert block. The anchor is written only after the transaction, which has read the store. -/
theorem InertOf.Endpoint.step {α : Type} (r : Ref) {m : M α} (h : Inert m) : Inert (Endpoint.step r m) := by
  unfold Host.Endpoint.step
  dsimp only
  refine InertAt.after (r := r) (.transaction _ ?_) (fun w => ?_) fun a => ?_
  · unfold Host.Endpoint.anchored; inerts
  · unfold Host.Sql.generation; rw [M.assoc]; exact InertAt.known_row _ _
  · exact .bind (.ite (.bind (.of (.setAttr _ _)) fun _ => .bind .writeAnchor fun _ => .of (.pure _)) (.of (.pure _))) fun _ => .of (.pure _)

theorem Inert.durable (f : World → World) (h : ∀ w, Clear w → Tame w (f w)) : Inert (durable f) := by
  unfold Inert; exact fun w c => sat_durable _ (h w c) (.refl c) (h w c)
/-- Where no file is staged, there is nothing to remove. -/
theorem InertOf.dropStaged (r : Ref) : Inert (dropStaged r) := by
  have gone : ∀ {β : Type} (f : Ref → Option β) (r q : Ref), (∀ q, f q = none) → put f r none q = none := fun f r q h => by
    by_cases hq : q = r
    · subst hq; exact put_same _ _ _
    · rw [put_other _ _ _ _ hq]; exact h q
  unfold Host.dropStaged
  exact .bind (.durable _ fun w c => ⟨⟨fun q => gone _ _ _ c.store, c.anchor⟩, fun _ => rfl, fun _ t _ a b => ⟨t, a, b⟩, fun _ => id, fun _ => .inl⟩)
    fun _ => .durable _ fun w c => ⟨⟨c.store, fun q => gone _ _ _ c.anchor⟩, fun _ => rfl, fun _ t _ a b => ⟨t, a, b⟩, fun _ => id, fun _ => .inl⟩
/-- .. and nothing to move. -/
theorem InertOf.moveStaged (r : Ref) : Inert (moveStaged r) := by
  unfold Inert Host.moveStaged
  intro w c
  refine sat_bind (sat_look _ ?_ (.refl c))
  simp only [c.anchor r, Option.isSome_none, Bool.false_eq_true, ite_false]
  refine sat_bind (sat_look _ ?_ (.refl c))
  simp only [c.store r, Option.isSome_none, Bool.false_eq_true, ite_false, reduceCtorEq]
  exact sat_pure _ (.refl c)

/-- A statement on the policy or on the registry. -/
theorem Inert.outer {α : Type} (f : World → Option (α × World)) (h : ∀ w a v, f w = some (a,v) → v.store = w.store ∧
    v.anchor = w.anchor ∧ v.staged = w.staged ∧ v.stagedAnchor = w.stagedAnchor) : Inert (Host.access f) :=
  .access _ fun w a v c e => .files c (h w a v e).1 (h w a v e).2.1 (h w a v e).2.2.1 (h w a v e).2.2.2
namespace InertOf
theorem Policy.edit (f : Host.Policy → Host.Policy) : Inert (Host.Policy.edit f) := .outer _ fun w a v e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl, rfl⟩
theorem Policy.guarded (p : Host.Policy → Bool) (f : Host.Policy → Host.Policy) : Inert (Host.Policy.guarded p f) := .outer _ fun w a v e => by
  simp only [Option.map_eq_some_iff] at e
  obtain ⟨_, _, e⟩ := e
  split at e <;> cases e <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem Site.edit (n : Nat) (f : SiteRow → SiteRow) : Inert (Host.Site.edit n f) := .outer _ fun w a v e => by
  cases e; exact ⟨rfl, rfl, rfl, rfl⟩
theorem Site.spend (n e : Nat) (xs : List Nat) : Inert (Host.Site.spend n e xs) := .outer _ fun w a v e => by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨_, _, e⟩ := e
  split at e
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases e
theorem Site.addRange (x : SiteRow) : Inert (Host.Site.addRange x) := .outer _ fun w a v e => by
  split at e <;> cases e; exact ⟨rfl, rfl, rfl, rfl⟩
theorem Policy.create (a b c d : Nat) (x y : Nat × Nat) : Inert (Host.Policy.create a b c d x y) := by
  unfold Host.Policy.create
  exact .transaction _ (.bind .token fun _ => .bind (.outer _ fun w a v e => by
    split at e <;> cases e; exact ⟨rfl, rfl, rfl, rfl⟩) fun _ => .pure _)
end InertOf

inert_of peek Policy.read Site.read Endpoint.roundTag Endpoint.verify
  Sql.missing twoFrames blockNames samePosition nextLabel closeHandle clearControl wireId parseFrame children fromRaw Endpoint.reload
  Endpoint.anchored Endpoint.kept Endpoint.live Endpoint.takeMask Endpoint.takeChunk Endpoint.grant
  Endpoint.spendStart Endpoint.released Endpoint.nextParent Endpoint.start Endpoint.streamReceive Endpoint.receiveRound
  Endpoint.streamAnswer Endpoint.confirm Core.side Core.transition Core.rotationAllowed Core.stream Core.status Core.active
  Core.settled Core.fence Core.settle localBatch Core.issueLocal Core.fetchLocal Core.prepareRotation Core.resume Core.start
  Core.receive Core.finish witness identities marksOf Controller.close Controller.floor Controller.history Controller.stage
  Controller.commit Controller.publish Controller.guard Controller.revoke Controller.fail Controller.authorize Controller.start
  Controller.receive Controller.finish Controller.settle Controller.recoverPrefix Controller.select Controller.matches
  Controller.agree Controller.release reserve Endpoint.sweep Endpoint.sessionLimits

/-- `Endpoint.__init__`: the anchor is written after the transaction, which has read the store. -/
theorem InertOf.Endpoint.open (r : Ref) (n : Nat) : Inert (Endpoint.open r n) := by
  unfold Host.Endpoint.open
  refine .bind .mayRefuse fun _ => .bind (.setAttr _ _) fun _ => .cleanup (.bind .mayRefuse fun _ => ?_) (by inerts)
  refine InertAt.after (r := r) (.transaction _ (by inerts)) (fun w => ?_) fun _ => ?_
  · exact InertAt.known_row _ _
  · exact .bind .writeAnchor fun _ => .of (by inerts)

inert_of Core.open withCore Controller.open Endpoint.finish Endpoint.successor
  Endpoint.samePlace Endpoint.openWithReceipt Core.activate
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
