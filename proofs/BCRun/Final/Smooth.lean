import BCRun.Final.Pad
import HostRotate
import Lean

set_option autoImplicit false

/-!
Runs of the translation in undisturbed surroundings. `Alive m`: such a run of `m` is not lost, and its surroundings stay undisturbed.
It holds for every function (`AliveOf`). `Smooth m w Q E`: a run of `m` from `w` gives a result and a world with `Q`, or raises in a world with `E`.
Other than `Sat`, this says nothing about storage failures, so an exception is always one that the program raises itself.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- Where nothing fails, `m` is not lost. -/
def Alive {α : Type} (m : M α) : Prop := ∀ e w, Undisturbed e → (m e w).1 ≠ .died ∧ Undisturbed (m e w).2.1

/-- In undisturbed surroundings `m` returns with `Q` or raises with `E`. -/
def Smooth {α : Type} (m : M α) (w : World) (Q : α → World → Prop) (E : World → Prop) : Prop := ∀ e, Undisturbed e →
  match m e w with
  | (.ok a,e',v) => Undisturbed e' ∧ Q a v
  | (.raised,e',v) => Undisturbed e' ∧ E v
  | (.died,_,_) => False

theorem Undisturbed.choice {e : Env} (h : Undisturbed e) :
    e.choices.headD false = false ∧ Undisturbed {e with choices := e.choices.tail} := by
  obtain ⟨fs, cs, ts, bs⟩ := e
  cases bs with
  | nil => exact ⟨rfl, h⟩
  | cons b bs => exact ⟨h.2 b (by simp), h.1, fun c hc => h.2 c (List.mem_cons_of_mem _ hc)⟩

namespace Smooth
variable {α β : Type} {w : World} {Q : α → World → Prop} {E : World → Prop}

theorem mono {m : M α} {P : α → World → Prop} {F : World → Prop} (h : Smooth m w P F) (q : ∀ a v, P a v → Q a v)
    (x : ∀ v, F v → E v) : Smooth m w Q E := by
  intro e u
  have := h e u
  revert this
  rcases m e w with ⟨_ | _ | _, e', v⟩ <;> dsimp only
  · exact fun k => ⟨k.1, q _ _ k.2⟩
  · exact fun k => ⟨k.1, x _ k.2⟩
  · exact id
theorem of {m : M α} (h : Sat m w Q E) (a : Alive m) : Smooth m w Q E := by
  intro e u
  have h := h e
  have a := a e w u
  revert h a
  rcases m e w with ⟨_ | _ | _, e', v⟩ <;> dsimp only
  · exact fun h a => ⟨a.2, h⟩
  · exact fun h a => ⟨a.2, h⟩
  · exact fun _ a => a.1 rfl
theorem both {m : M α} {P : α → World → Prop} {F : World → Prop} (h : Smooth m w P F) (g : Smooth m w Q E) :
    Smooth m w (fun a v => P a v ∧ Q a v) (fun v => F v ∧ E v) := by
  intro e u
  have a := h e u
  have b := g e u
  revert a b
  rcases m e w with ⟨_ | _ | _, e', v⟩ <;> dsimp only
  · exact fun a b => ⟨a.1, a.2, b.2⟩
  · exact fun a b => ⟨a.1, a.2, b.2⟩
  · exact fun a _ => a
theorem pure (a : α) (h : Q a w) : Smooth (pure a) w Q E := fun _ u => ⟨u, h⟩
theorem raise (h : E w) : Smooth (raise : M α) w Q E := fun _ u => ⟨u, h⟩
theorem bind {m : M β} {f : β → M α} (h : Smooth m w (fun b v => Smooth (f b) v Q E) E) : Smooth (m >>= f) w Q E := by
  intro e u
  have := h e u
  revert this
  simp only [Bind.bind]
  rcases m e w with ⟨_ | _ | _, e', v⟩ <;> dsimp only
  · exact fun k => k.2 e' k.1
  · exact id
  · exact id
theorem ite {c : Prop} [Decidable c] {m n : M α} (t : c → Smooth m w Q E) (f : ¬c → Smooth n w Q E) :
    Smooth (if c then m else n) w Q E := by
  by_cases h : c
  · rw [ite_eq_left h]; exact t h
  · rw [ite_eq_right h]; exact f h
theorem access (f : World → Option (α × World)) (h : ∀ a v, f w = some (a,v) → Q a v) (x : f w = none → E w) :
    Smooth (access f) w Q E := by
  intro e u
  obtain ⟨h0, u'⟩ := u.fault
  unfold Host.access
  rcases hf : e.fault with ⟨k, e'⟩
  rw [hf] at h0 u'
  dsimp only at h0 u'
  subst h0
  dsimp only
  cases hw : f w with
  | none => exact ⟨u', x hw⟩
  | some z => exact ⟨u', h _ _ hw⟩
theorem look (f : World → α) (h : Q (f w) w) : Smooth (look f) w Q E :=
  access _ (fun a v e => by cases e; exact h) nofun
theorem mayRefuse {Q : Unit → World → Prop} (h : Q () w) : Smooth mayRefuse w Q E := look _ h
theorem find (f : World → Option α) (h : ∀ a, f w = some a → Q a w) (x : f w = none → E w) : Smooth (find f) w Q E :=
  access _ (fun a v e => by
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨b, hb, rfl, rfl⟩ := e
    exact h _ hb) fun e => x (by simpa only [Option.map_eq_none_iff] using e)
theorem durable {Q : Unit → World → Prop} (f : World → World) (h : Q () (f w)) : Smooth (durable f) w Q E := by
  intro e u
  obtain ⟨h0, u'⟩ := u.fault
  unfold Host.durable
  rcases hf : e.fault with ⟨k, e'⟩
  rw [hf] at h0 u'
  dsimp only at h0 u'
  subst h0
  exact ⟨u', h⟩
theorem replace {Q : Unit → World → Prop} (f : World → World) (h : Q () (f w)) : Smooth (replace f) w Q E := by
  intro e u
  obtain ⟨h0, u'⟩ := u.fault
  unfold Host.replace
  rcases hf : e.fault with ⟨k, e'⟩
  rw [hf] at h0 u'
  dsimp only at h0 u'
  subst h0
  exact ⟨u', h⟩
theorem memory (f : World → α × World) (h : Q (f w).1 (f w).2) : Smooth (memory f) w Q E := fun _ u => ⟨u, h⟩
theorem attr (r : Ref) (f : Handle → α) (h : Q (f (w.handle r)) w) : Smooth (attr r f) w Q E := memory _ h
theorem self (f : Control → α) (h : Q (f w.ctl) w) : Smooth (self? f) w Q E := memory _ h
theorem setAttr {Q : Unit → World → Prop} (r : Ref) (f : Handle → Handle)
    (h : Q () {w with handle := put w.handle r (f (w.handle r))}) : Smooth (setAttr r f) w Q E := memory _ h
theorem choice {Q : Bool → World → Prop} (h : Q false w) : Smooth choice w Q E := by
  intro e u
  obtain ⟨h0, u'⟩ := u.choice
  unfold Host.choice
  rw [h0]
  exact ⟨u', h⟩
theorem need (x : Option α) (h : ∀ a, x = some a → Q a w) (y : x = none → E w) : Smooth (need x) w Q E := by
  cases x with
  | none => exact raise (y rfl)
  | some a => exact pure _ (h a rfl)
theorem transaction (p : Part) {m : M α} (h : Smooth m w Q (fun v => E (p.restore w v))) : Smooth (transaction p m) w Q E := by
  intro e u
  obtain ⟨h0, u'⟩ := u.fault
  unfold Host.transaction
  rcases hf : e.fault with ⟨k, e'⟩
  rw [hf] at h0 u'
  dsimp only at h0 u'
  subst h0
  dsimp only
  have := h e' u'
  revert this
  rcases m e' w with ⟨_ | _ | _, e2, v⟩ <;> dsimp only
  · intro k
    obtain ⟨h1, u2⟩ := k.1.fault
    rcases hg : e2.fault with ⟨j, e3⟩
    rw [hg] at h1 u2
    dsimp only at h1 u2
    subst h1
    exact ⟨u2, k.2⟩
  · exact id
  · exact id
theorem cleanup {m : M α} {n : M Unit} (h : Smooth m w Q (fun v => Smooth n v (fun _ => E) E)) : Smooth (cleanup m n) w Q E := by
  intro e u
  have := h e u
  revert this
  unfold Host.cleanup
  rcases m e w with ⟨_ | _ | _, e1, v⟩ <;> dsimp only
  · exact id
  · intro k
    have := k.2 e1 k.1
    revert this
    rcases n e1 v with ⟨_ | _ | _, e2, v2⟩ <;> dsimp only <;> exact id
  · exact id
/-- One of two outcomes, with the surroundings that are left. -/
theorem outcome {m : M α} (h : Smooth m w Q E) {e : Env} (u : Undisturbed e) :
    (∃ a e' v, m e w = (.ok a,e',v) ∧ Undisturbed e' ∧ Q a v) ∨ ∃ e' v, m e w = (.raised,e',v) ∧ Undisturbed e' ∧ E v := by
  have := h e u
  revert this
  rcases m e w with ⟨_ | _ | _, e', v⟩ <;> dsimp only
  · exact fun k => .inl ⟨_, _, _, rfl, k.1, k.2⟩
  · exact fun k => .inr ⟨_, _, rfl, k.1, k.2⟩
  · exact False.elim
end Smooth

theorem Alive.of {α : Type} {m : M α} (h : ∀ w, Smooth m w (fun _ _ => True) (fun _ => True)) : Alive m := by
  intro e w u
  have := h w e u
  revert this
  rcases m e w with ⟨_ | _ | _, e', v⟩ <;> dsimp only
  · exact fun k => ⟨nofun, k.1⟩
  · exact fun k => ⟨nofun, k.1⟩
  · exact False.elim
theorem Alive.smooth {α : Type} {m : M α} (h : Alive m) (w : World) : Smooth m w (fun _ _ => True) (fun _ => True) := by
  intro e u
  have := h e w u
  revert this
  rcases m e w with ⟨_ | _ | _, e', v⟩ <;> dsimp only
  · exact fun k => ⟨k.2, trivial⟩
  · exact fun k => ⟨k.2, trivial⟩
  · exact fun k => k.1 rfl

namespace Alive
variable {α β : Type}
theorem pure (a : α) : Alive (pure a) := .of fun _ => .pure _ trivial
theorem raise : Alive (raise : M α) := .of fun _ => .raise trivial
theorem bind {m : M α} {f : α → M β} (h : Alive m) (k : ∀ a, Alive (f a)) : Alive (m >>= f) :=
  .of fun w => .bind ((h.smooth w).mono (fun a v _ => (k a).smooth v) fun _ _ => trivial)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Alive m) (k : Alive n) : Alive (if c then m else n) := by split <;> assumption
theorem access (f : World → Option (α × World)) : Alive (access f) := .of fun _ => .access _ (fun _ _ _ => trivial) fun _ => trivial
theorem look (f : World → α) : Alive (look f) := access _
theorem find (f : World → Option α) : Alive (find f) := access _
theorem mayRefuse : Alive mayRefuse := look _
theorem durable (f : World → World) : Alive (durable f) := .of fun _ => .durable _ trivial
theorem replace (f : World → World) : Alive (replace f) := .of fun _ => .replace _ trivial
theorem memory (f : World → α × World) : Alive (memory f) := .of fun _ => .memory _ trivial
theorem attr (r : Ref) (f : Handle → α) : Alive (attr r f) := memory _
theorem setAttr (r : Ref) (f : Handle → Handle) : Alive (setAttr r f) := memory _
theorem self (f : Control → α) : Alive (self? f) := memory _
theorem setSelf (f : Control → Control) : Alive (setSelf f) := memory _
theorem coin : Alive coin := by
  intro e w u
  unfold Host.coin
  cases e.coins
  · exact ⟨nofun, u⟩
  · exact ⟨nofun, u⟩
theorem token : Alive token := by
  intro e w u
  unfold Host.token
  cases e.tokens
  · exact ⟨nofun, u⟩
  · exact ⟨nofun, u⟩
theorem choice : Alive choice := .of fun _ => .choice trivial
theorem transaction (p : Part) {m : M α} (h : Alive m) : Alive (transaction p m) := .of fun w => .transaction _ (h.smooth w)
theorem cleanup {m : M α} {n : M Unit} (h : Alive m) (k : Alive n) : Alive (cleanup m n) :=
  .of fun w => .cleanup ((h.smooth w).mono (fun _ _ x => x) fun v _ => k.smooth v)
theorem attempt {m : M Unit} (h : Alive m) : Alive (attempt m) := by
  intro e w u
  have := h e w u
  unfold Host.attempt
  revert this
  rcases m e w with ⟨_ | _ | _, e', v⟩ <;> dsimp only
  · exact fun k => ⟨nofun, k.2⟩
  · exact fun k => ⟨nofun, k.2⟩
  · exact fun k => absurd rfl k.1
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Alive (f s x)) (xs : List β) : ∀ s, Alive (each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih
theorem mapEach (f : α → M β) (h : ∀ x, Alive (f x)) (xs : List α) : Alive (mapEach f xs) := by
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind (h x) fun _ => bind ih fun _ => pure _
theorem need (x : Option α) : Alive (need x) := by cases x <;> first | exact pure _ | exact raise
theorem looseNeed (x : Loose α) : Alive (Loose.need x) := by cases x <;> first | exact pure _ | exact raise
end Alive

attribute [irreducible] Alive Smooth

open Lean Elab Tactic Meta in
/-- The lemma `AliveOf.f` for a program that begins with the function `f`. -/
elab "alive_leaf" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some m := t.getAppArgs.back? | throwError "no program"
  let some f := m.getAppFn.constName? | throwError "no function"
  let base := `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  let n := base ++ `AliveOf ++ f.replacePrefix base .anonymous
  unless (← getEnv).contains n do throwError "no lemma {n}"
  let gs ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels n)
  replaceMainGoal gs

/-- One step of the proof that a program is not lost: a structural rule, a lemma, or a case distinction. -/
macro "alive_step" : tactic => `(tactic| first
  | intro _
  | assumption
  | with_reducible first
    | exact Alive.pure _ | exact Alive.raise | exact Alive.mayRefuse | exact Alive.coin | exact Alive.token | exact Alive.choice
    | exact Alive.attr _ _ | exact Alive.setAttr _ _ | exact Alive.self _ | exact Alive.setSelf _ | exact Alive.memory _
    | exact Alive.need _ | exact Alive.looseNeed _
    | exact Alive.look _ | exact Alive.find _ | exact Alive.access _ | exact Alive.durable _ | exact Alive.replace _
    | refine Alive.bind ?_ ?_ | refine Alive.ite ?_ ?_ | refine Alive.transaction _ ?_ | refine Alive.cleanup ?_ ?_
    | refine Alive.attempt ?_ | refine Alive.each _ ?_ _ _ | refine Alive.mapEach _ ?_ _
  | alive_leaf
  | dsimp only
  | apply_assumption
  | split)
macro "alives" : tactic => `(tactic| repeat' alive_step)

open Lean Elab Command Term Meta in
/-- `alive_of f` proves `AliveOf.f`: `f` is not lost if the programs among its arguments are not. -/
elab "alive_of" fs:ident+ : command => do
  for f in fs do
    let base := `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
    let thm := base ++ `AliveOf ++ n.replacePrefix base .anonymous
    let stx ← liftTermElabM do
      let c ← mkConstWithLevelParams n
      let isM (t : Expr) : Bool := t.getForallBody.isAppOf ``M
      let ty ← forallTelescope (← inferType c) fun xs _ => do
        let mut body ← mkAppM ``Alive #[mkAppN c xs]
        for x in xs.reverse do
          if isM (← inferType x) then
            let h ← forallTelescope (← inferType x) fun ys _ => do
              mkForallFVars ys (← mkAppM ``Alive #[mkAppN x ys])
            body := mkForall `h .default h body
        mkForallFVars xs body
      pure ty
    let val ← liftTermElabM do
      let v ← Term.elabTermEnsuringType (← `(by intros; unfold $(mkIdent n):ident; alives)) stx
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v
    liftCoreM <| addDecl (.thmDecl {name := thm, levelParams := [], type := stx, value := val})

alive_of byteAt orTest xorB connection ticketTest Sql.row Sql.exec Sql.dev Sql.ask Sql.setDev Sql.guarded Sql.generation Sql.mark
  Sql.setMark Sql.setGeneration Sql.changed Sql.mask Sql.dropMask Sql.chunk Sql.dropChunk Sql.addChunk Sql.addRecovery
  Sql.dropRecovery Sql.recovery Sql.firstMask Sql.addRecord Sql.setIntent Sql.intent Sql.heldSecret
theorem AliveOf.Sql.addMasks (r : Ref) : ∀ xs, Alive (Host.Sql.addMasks r xs)
  | [] => by unfold Host.Sql.addMasks; alives
  | _ :: xs => by unfold Host.Sql.addMasks; exact .bind (AliveOf.Sql.addMasks r xs) fun _ => AliveOf.Sql.dev _ _
theorem AliveOf.Sql.addRecoveryPair (r : Ref) (i : Nat) (xs : List Bytes) : Alive (Host.Sql.addRecoveryPair r i xs) := by
  unfold Host.Sql.addRecoveryPair
  split
  · exact AliveOf.Sql.addRecovery ..
  · exact Alive.raise
alive_of readMark publishMark peek moveStaged dropStaged New.create New.tables New.insert New.anchor New.remove Policy.read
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
