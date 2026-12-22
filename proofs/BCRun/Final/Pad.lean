import HostHistory
import Lean

set_option autoImplicit false

/-!
Undisturbed surroundings. A list of decisions that is too short is read as "nothing happens", so lists of any length that
say "nothing happens" everywhere mean the same. Here this is proved for every function of the translation: two undisturbed
surroundings with the same samples and tokens give the same result and the same world, and stay such a pair.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- Nothing happens: no storage operation fails or ends the process, and no free test is true. The samples and tokens are
arbitrary. -/
def Undisturbed (e : Env) : Prop := (∀ f ∈ e.faults, f = .none) ∧ ∀ c ∈ e.choices, c = false

/-- Both undisturbed, with the same samples and tokens. -/
structure Twin (e e' : Env) : Prop where
  left : Undisturbed e
  right : Undisturbed e'
  coins : e.coins = e'.coins
  tokens : e.tokens = e'.tokens

/-- `m` does not tell undisturbed surroundings apart. -/
def Even {α : Type} (m : M α) : Prop := ∀ e e' w, Twin e e' →
  (m e w).1 = (m e' w).1 ∧ (m e w).2.2 = (m e' w).2.2 ∧ Twin (m e w).2.1 (m e' w).2.1

theorem Undisturbed.fault {e : Env} (h : Undisturbed e) : e.fault.1 = .none ∧ Undisturbed e.fault.2 := by
  obtain ⟨fs, cs, ts, bs⟩ := e
  cases fs with
  | nil => exact ⟨rfl, h⟩
  | cons f fs => exact ⟨h.1 f (by simp), fun g hg => h.1 g (List.mem_cons_of_mem _ hg), h.2⟩

theorem Twin.fault {e e' : Env} (h : Twin e e') :
    ∃ v v', e.fault = (.none, v) ∧ e'.fault = (.none, v') ∧ Twin v v' :=
  ⟨_, _, Prod.ext h.left.fault.1 rfl, Prod.ext h.right.fault.1 rfl, h.left.fault.2, h.right.fault.2, h.coins, h.tokens⟩

namespace Even
variable {α β : Type}

theorem pure (a : α) : Even (pure a : M α) := fun _ _ _ h => ⟨rfl, rfl, h⟩
theorem raise : Even (raise : M α) := fun _ _ _ h => ⟨rfl, rfl, h⟩
theorem bind {m : M α} {f : α → M β} (h : Even m) (k : ∀ a, Even (f a)) : Even (m >>= f) := by
  intro e e' w t
  have := h e e' w t
  show (match m e w with
    | (.ok a, e, w) => f a e w | (.raised, e, w) => (.raised, e, w) | (.died, e, w) => (.died, e, w)).1 = (match m e' w with
    | (.ok a, e, w) => f a e w | (.raised, e, w) => (.raised, e, w) | (.died, e, w) => (.died, e, w)).1 ∧ (match m e w with
    | (.ok a, e, w) => f a e w | (.raised, e, w) => (.raised, e, w) | (.died, e, w) => (.died, e, w)).2.2 = (match m e' w with
    | (.ok a, e, w) => f a e w | (.raised, e, w) => (.raised, e, w) | (.died, e, w) => (.died, e, w)).2.2 ∧ Twin (match m e w with
    | (.ok a, e, w) => f a e w | (.raised, e, w) => (.raised, e, w) | (.died, e, w) => (.died, e, w)).2.1 (match m e' w with
    | (.ok a, e, w) => f a e w | (.raised, e, w) => (.raised, e, w) | (.died, e, w) => (.died, e, w)).2.1
  rcases hx : m e w with ⟨r, e1, w1⟩
  rcases hy : m e' w with ⟨r', e2, w2⟩
  rw [hx, hy] at this
  obtain ⟨rfl, rfl, t2⟩ := this
  cases r with
  | ok a => exact k a e1 e2 w1 t2
  | raised => exact ⟨rfl, rfl, t2⟩
  | died => exact ⟨rfl, rfl, t2⟩
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Even m) (k : Even n) : Even (if c then m else n) := by
  split <;> assumption
theorem access (f : World → Option (α × World)) : Even (access f) := by
  intro e e' w t
  obtain ⟨v, v', h, h', t⟩ := t.fault
  unfold Host.access
  rw [h, h']
  dsimp only
  cases f w <;> exact ⟨rfl, rfl, t⟩
theorem look (f : World → α) : Even (look f) := access _
theorem find (f : World → Option α) : Even (find f) := access _
theorem mayRefuse : Even mayRefuse := look _
theorem durable (f : World → World) : Even (durable f) := by
  intro e e' w t
  obtain ⟨v, v', h, h', t⟩ := t.fault
  unfold Host.durable
  rw [h, h']
  exact ⟨rfl, rfl, t⟩
theorem replace (f : World → World) : Even (replace f) := by
  intro e e' w t
  obtain ⟨v, v', h, h', t⟩ := t.fault
  unfold Host.replace
  rw [h, h']
  exact ⟨rfl, rfl, t⟩
theorem memory (f : World → α × World) : Even (memory f) := fun _ _ _ t => ⟨rfl, rfl, t⟩
theorem attr (r : Ref) (f : Handle → α) : Even (attr r f) := memory _
theorem setAttr (r : Ref) (f : Handle → Handle) : Even (setAttr r f) := memory _
theorem self (f : Control → α) : Even (self? f) := memory _
theorem setSelf (f : Control → Control) : Even (setSelf f) := memory _
theorem coin : Even coin := by
  intro e e' w t
  unfold Host.coin
  rw [← t.coins]
  cases e.coins
  · exact ⟨rfl, rfl, t⟩
  · exact ⟨rfl, rfl, t.left, t.right, rfl, t.tokens⟩
theorem token : Even token := by
  intro e e' w t
  unfold Host.token
  rw [← t.tokens]
  cases e.tokens
  · exact ⟨rfl, rfl, t⟩
  · exact ⟨rfl, rfl, t.left, t.right, t.coins, rfl⟩
theorem choice : Even choice := by
  intro e e' w t
  have k : ∀ v : Env, Undisturbed v → v.choices.headD false = false ∧ Undisturbed {v with choices := v.choices.tail} := by
    rintro ⟨fs, cs, ts, bs⟩ h
    cases bs with
    | nil => exact ⟨rfl, h⟩
    | cons b bs => exact ⟨h.2 b (by simp), h.1, fun c hc => h.2 c (List.mem_cons_of_mem _ hc)⟩
  unfold Host.choice
  dsimp only
  rw [(k e t.left).1, (k e' t.right).1]
  exact ⟨rfl, rfl, (k e t.left).2, (k e' t.right).2, t.coins, t.tokens⟩
theorem transaction (p : Part) {m : M α} (h : Even m) : Even (transaction p m) := by
  intro e e' w t
  obtain ⟨v, v', a, b, t⟩ := t.fault
  have k := h v v' w t
  unfold Host.transaction
  rw [a, b]
  dsimp only
  rcases hx : m v w with ⟨r, e1, w1⟩
  rcases hy : m v' w with ⟨r', e2, w2⟩
  rw [hx, hy] at k
  obtain ⟨rfl, rfl, t⟩ := k
  cases r with
  | ok a =>
    dsimp only at t ⊢
    obtain ⟨_, _, a, b, t⟩ := t.fault
    rw [a, b]
    exact ⟨rfl, rfl, t⟩
  | raised => exact ⟨rfl, rfl, t⟩
  | died => exact ⟨rfl, rfl, t⟩
theorem cleanup {m : M α} {n : M Unit} (h : Even m) (k : Even n) : Even (cleanup m n) := by
  intro e e' w t
  have a := h e e' w t
  unfold Host.cleanup
  rcases hx : m e w with ⟨r, e1, w1⟩
  rcases hy : m e' w with ⟨r', e2, w2⟩
  rw [hx, hy] at a
  obtain ⟨rfl, rfl, t⟩ := a
  cases r with
  | ok a => exact ⟨rfl, rfl, t⟩
  | died => exact ⟨rfl, rfl, t⟩
  | raised =>
    dsimp only at t ⊢
    have b := k e1 e2 w1 t
    rcases hx : n e1 w1 with ⟨r, e3, w3⟩
    rcases hy : n e2 w1 with ⟨r', e4, w4⟩
    rw [hx, hy] at b
    obtain ⟨rfl, rfl, t⟩ := b
    cases r <;> exact ⟨rfl, rfl, t⟩
theorem attempt {m : M Unit} (h : Even m) : Even (attempt m) := by
  intro e e' w t
  have a := h e e' w t
  unfold Host.attempt
  rcases hx : m e w with ⟨r, e1, w1⟩
  rcases hy : m e' w with ⟨r', e2, w2⟩
  rw [hx, hy] at a
  obtain ⟨rfl, rfl, t⟩ := a
  cases r <;> exact ⟨rfl, rfl, t⟩
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Even (f s x)) (xs : List β) : ∀ s, Even (each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih
theorem mapEach (f : α → M β) (h : ∀ x, Even (f x)) (xs : List α) : Even (mapEach f xs) := by
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind (h x) fun _ => bind ih fun _ => pure _
theorem need (x : Option α) : Even (need x) := by cases x <;> first | exact pure _ | exact raise
theorem looseNeed (x : Loose α) : Even (Loose.need x) := by cases x <;> first | exact pure _ | exact raise
end Even

theorem Even.run {α : Type} {m : M α} (h : Even m) {e e' : Env} (t : Twin e e') (w : World) :
    (m e w).1 = (m e' w).1 ∧ (m e w).2.2 = (m e' w).2.2 := ⟨(h e e' w t).1, (h e e' w t).2.1⟩

attribute [irreducible] Even

open Lean Elab Tactic Meta in
/-- The lemma `EvenOf.f` for a program that begins with the function `f`. -/
elab "even_leaf" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some m := t.getAppArgs.back? | throwError "no program"
  let some f := m.getAppFn.constName? | throwError "no function"
  let base := `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  let n := base ++ `EvenOf ++ f.replacePrefix base .anonymous
  unless (← getEnv).contains n do throwError "no lemma {n}"
  let gs ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels n)
  replaceMainGoal gs

/-- One step of the proof that a program is even: a structural rule, a lemma, or a case distinction. -/
macro "even_step" : tactic => `(tactic| first
  | intro _
  | assumption
  | with_reducible first
    | exact Even.pure _ | exact Even.raise | exact Even.mayRefuse | exact Even.coin | exact Even.token | exact Even.choice
    | exact Even.attr _ _ | exact Even.setAttr _ _ | exact Even.self _ | exact Even.setSelf _ | exact Even.memory _
    | exact Even.need _ | exact Even.looseNeed _
    | exact Even.look _ | exact Even.find _ | exact Even.access _ | exact Even.durable _ | exact Even.replace _
    | refine Even.bind ?_ ?_ | refine Even.ite ?_ ?_ | refine Even.transaction _ ?_ | refine Even.cleanup ?_ ?_
    | refine Even.attempt ?_ | refine Even.each _ ?_ _ _ | refine Even.mapEach _ ?_ _
  | even_leaf
  | dsimp only
  | apply_assumption
  | split)
macro "evens" : tactic => `(tactic| repeat' even_step)

open Lean Elab Command Term Meta in
/-- `even_of f` proves `EvenOf.f`: `f` is even if the programs among its arguments are. -/
elab "even_of" fs:ident+ : command => do
  for f in fs do
    let base := `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
    let thm := base ++ `EvenOf ++ n.replacePrefix base .anonymous
    let stx ← liftTermElabM do
      let c ← mkConstWithLevelParams n
      let isM (t : Expr) : Bool := t.getForallBody.isAppOf ``M
      let ty ← forallTelescope (← inferType c) fun xs _ => do
        let mut body ← mkAppM ``Even #[mkAppN c xs]
        for x in xs.reverse do
          if isM (← inferType x) then
            let h ← forallTelescope (← inferType x) fun ys _ => do
              mkForallFVars ys (← mkAppM ``Even #[mkAppN x ys])
            body := mkForall `h .default h body
        mkForallFVars xs body
      pure ty
    let val ← liftTermElabM do
      let v ← Term.elabTermEnsuringType (← `(by intros; unfold $(mkIdent n):ident; evens)) stx
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v
    liftCoreM <| addDecl (.thmDecl {name := thm, levelParams := [], type := stx, value := val})

even_of byteAt orTest xorB connection ticketTest Sql.row Sql.exec Sql.dev Sql.ask Sql.setDev Sql.guarded Sql.generation Sql.mark
  Sql.setMark Sql.setGeneration Sql.changed Sql.mask Sql.dropMask Sql.chunk Sql.dropChunk Sql.addChunk Sql.addRecovery
  Sql.dropRecovery Sql.recovery Sql.firstMask Sql.addRecord Sql.setIntent Sql.intent Sql.heldSecret

theorem EvenOf.Sql.addMasks (r : Ref) : ∀ xs, Even (Host.Sql.addMasks r xs)
  | [] => by unfold Host.Sql.addMasks; evens
  | _ :: xs => by unfold Host.Sql.addMasks; exact .bind (EvenOf.Sql.addMasks r xs) fun _ => EvenOf.Sql.dev _ _
theorem EvenOf.Sql.addRecoveryPair (r : Ref) (i : Nat) (xs : List Bytes) : Even (Host.Sql.addRecoveryPair r i xs) := by
  unfold Host.Sql.addRecoveryPair
  split
  · exact EvenOf.Sql.addRecovery ..
  · exact Even.raise

even_of readMark publishMark peek moveStaged dropStaged New.create New.tables New.insert New.anchor New.remove Policy.read
  Policy.edit Policy.guarded Site.read Site.edit Site.spend Site.addRange Policy.create Endpoint.roundTag Endpoint.verify Sql.missing
  twoFrames blockNames samePosition nextLabel closeHandle clearControl wireId parseFrame children fromRaw Endpoint.reload
  Endpoint.anchored Endpoint.writeAnchor Endpoint.step Endpoint.kept Endpoint.live Endpoint.takeMask Endpoint.takeChunk Endpoint.grant
  Endpoint.spendStart Endpoint.released Endpoint.nextParent Endpoint.start Endpoint.streamReceive Endpoint.receiveRound
  Endpoint.streamAnswer Endpoint.confirm Core.side Core.transition Core.rotationAllowed Core.stream Core.status Core.active
  Core.settled Core.fence Core.settle localBatch Core.issueLocal Core.fetchLocal Core.prepareRotation Core.resume Core.start
  Core.receive Core.finish witness identities marksOf Controller.close Controller.floor Controller.history Controller.stage
  Controller.commit Controller.publish Controller.guard Controller.revoke Controller.fail Controller.authorize Controller.start
  Controller.receive Controller.finish Controller.settle Controller.recoverPrefix Controller.select Controller.matches
  Controller.agree Controller.release reserve provision create Endpoint.remember Endpoint.sweep Endpoint.sessionLimits Endpoint.open
  Core.open withCore Controller.open provisionPair Endpoint.paths Endpoint.newStore Endpoint.finish Endpoint.successor
  Endpoint.samePlace Endpoint.handOver Endpoint.takeOver Endpoint.openWithReceipt Core.offerRotation Core.takeRotation Core.activate
  Controller.offer Controller.rotate Command.run
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
