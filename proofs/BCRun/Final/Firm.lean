import BCRun.Trans
import HostRotate

set_option autoImplicit false

/-!
A handle that has made a step keeps its mark: no method that `rotate` calls between the opening of the two endpoints of the next
epoch and the reading of their marks sets one back, whatever the surroundings do. A lost process has no handles, so nothing is
said about a run that ends in one.
-/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Role Store Part Handle Bytes Crypto Control Sat access find raise memory attr
  setAttr transaction mayRefuse replace durable look each)

/-- After `t`, unless the process is lost, the handle of `x` has a mark from 1 on, if it had one before. -/
def Firm {α : Type} (x : Ref) (t : HM α) : Prop :=
  ∀ e w, (t e w).1 ≠ .died → 1 ≤ (w.handle x).mark → 1 ≤ ((t e w).2.2.handle x).mark

namespace Firm
variable {α β : Type} {x : Ref} {t : HM α}

theorem run {q : Prop} {w w1 : World} {u u1 : Supply} {r : HRes α} (h : Firm x t) (k : Runs q t w u r w1 u1) (hr : r ≠ .died)
    (g : 1 ≤ (w.handle x).mark) : 1 ≤ (w1.handle x).mark := by
  obtain ⟨p, c, k, _⟩ := k
  have := h ⟨p ++ [], u.1, u.2, c ++ []⟩ w
  rw [k] at this; exact this hr g
theorem sat (h : Firm x t) {w : World} (g : 1 ≤ (w.handle x).mark) : Sat t w (fun _ v => 1 ≤ (v.handle x).mark) (fun _ => True) := by
  intro e
  have := h e w
  rcases ht : t e w with ⟨a | _ | _, e1, w1⟩ <;> rw [ht] at this
  · exact this nofun g
  · trivial
  · trivial
protected theorem pure (a : α) : Firm x (Pure.pure a : HM α) := fun _ _ _ g => g
protected theorem raise : Firm x (raise : HM α) := fun _ _ _ g => g
protected theorem bind {f : α → HM β} (h : Firm x t) (k : ∀ a, Firm x (f a)) : Firm x (t >>= f) := by
  intro e w i g
  have j := h e w
  simp only [Bind.bind] at i ⊢
  rcases ht : t e w with ⟨a | _ | _, e1, w1⟩ <;> rw [ht] at i j
  · exact k a e1 w1 i (j nofun g)
  · exact j nofun g
  · exact absurd rfl i
protected theorem ite {c : Prop} [Decidable c] {a b : HM α} (h : Firm x a) (k : Firm x b) : Firm x (if c then a else b) := by
  split <;> assumption
protected theorem access (f : World → Option (α × World)) (h : ∀ w a w1, f w = some (a, w1) → w1.handle = w.handle) : Firm x (access f) := by
  intro e w i g
  unfold access at i ⊢
  generalize e.fault = z at i ⊢
  obtain ⟨y, e1⟩ := z
  cases y <;> dsimp only at i ⊢ <;> try first | exact g | exact absurd rfl i
  rcases hf : f w with _ | ⟨a, w1⟩
  · exact g
  · dsimp only; rw [h w a w1 hf]; exact g
protected theorem look (f : World → α) : Firm x (look f) := .access _ fun _ _ _ e => by cases e; rfl
protected theorem find (f : World → Option α) : Firm x (find f) := .access _ fun w a w1 e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; rfl
protected theorem mayRefuse : Firm x mayRefuse := .look _
protected theorem choice : Firm x Host.choice := fun _ _ _ g => g
protected theorem attr (r : Ref) (f : Handle → α) : Firm x (attr r f) := fun _ _ _ g => g
protected theorem setAttr (r : Ref) (f : Handle → Handle) (h : ∀ y, y.mark ≤ (f y).mark) : Firm x (setAttr r f) := by
  intro e w _ g
  show 1 ≤ (Host.put w.handle r (f (w.handle r)) x).mark
  by_cases hx : x = r
  · subst hx; rw [Host.put_same]; exact Nat.le_trans g (h _)
  · rw [Host.put_other _ _ _ _ hx]; exact g
protected theorem exec (r : Ref) (f : Store → Option (α × Store)) : Firm x (Host.Sql.exec r f) := .access _ fun w a v e => by
  cases hs : w.store r with
  | none => simp [hs] at e
  | some s =>
    simp only [hs, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, rfl⟩ := e; rfl
protected theorem durable (f : World → World) (h : ∀ w, (f w).handle = w.handle) : Firm x (durable f) := by
  intro e w i g
  unfold durable at i ⊢
  generalize e.fault = z at i ⊢
  obtain ⟨y, e1⟩ := z
  cases y <;> dsimp only at i ⊢ <;> first | exact g | (rw [h]; exact g) | exact absurd rfl i
protected theorem replace (f : World → World) (h : ∀ w, (f w).handle = w.handle) : Firm x (replace f) := by
  intro e w i g
  unfold replace at i ⊢
  generalize e.fault = z at i ⊢
  obtain ⟨y, e1⟩ := z
  cases y <;> dsimp only at i ⊢ <;> first | exact g | (rw [h]; exact g) | exact absurd rfl i
protected theorem each {σ : Type} (f : σ → β → HM σ) (h : ∀ s y, Firm x (f s y)) (ys : List β) : ∀ s, Firm x (each f s ys) := by
  induction ys with
  | nil => exact fun s => .pure _
  | cons y ys ih => exact fun s => .bind (h s y) ih
protected theorem transaction (p : Part) (h : Firm x t) : Firm x (transaction p t) := by
  intro e w i g
  have back : ∀ v : World, (p.restore w v).handle = v.handle := by intro v; cases p <;> rfl
  unfold transaction at i ⊢
  generalize e.fault = z at i ⊢
  obtain ⟨y, e1⟩ := z
  cases y <;> dsimp only at i ⊢ <;> try first | exact g | exact absurd rfl i
  have j := h e1 w
  rcases ht : t e1 w with ⟨a | _ | _, e2, v⟩ <;> rw [ht] at i j <;> dsimp only at i j ⊢
  · generalize e2.fault = z at i ⊢
    obtain ⟨y, e3⟩ := z
    cases y <;> dsimp only at i ⊢ <;> first | exact j nofun g | (rw [back]; exact j nofun g) | exact absurd rfl i
  · rw [back]; exact j nofun g
  · exact absurd rfl i

end Firm

/-- The parts of a method that sets no mark back. -/
macro "firmly" : tactic => `(tactic| (repeat' first
  | with_reducible first
    | exact Firm.pure _ | exact Firm.raise | exact Firm.attr _ _ | exact Firm.mayRefuse | exact Firm.look _
    | exact Firm.find _ | exact Firm.choice | exact Firm.exec _ _ | assumption
    | refine Firm.bind ?_ ?_ | refine Firm.ite ?_ ?_ | refine Firm.transaction _ ?_ | refine Firm.each _ ?_ _ _
    | intro _
  | exact Firm.setAttr _ _ fun _ => Nat.le_refl _ | exact Firm.setAttr _ _ fun _ => Nat.le_succ _
  | exact Firm.durable _ fun _ => rfl | exact Firm.replace _ fun _ => rfl | split))

namespace Firm
variable {α : Type} {x : Ref}
theorem step (r : Ref) {t : HM α} (h : Firm x t) : Firm x (Host.Endpoint.step r t) := by
  unfold Host.Endpoint.step Host.Endpoint.anchored Host.Endpoint.writeAnchor Host.readMark Host.publishMark Host.Sql.generation Host.Sql.mark
    Host.Sql.changed Host.Sql.setMark Host.Sql.row
  firmly
theorem status (r : Ref) : Firm x (Host.Core.status r) := by
  unfold Host.Core.status
  refine .bind (step r ?_) fun _ => ?_
  · unfold Host.Sql.ask Host.Sql.row; firmly
  · firmly
theorem side (r : Ref) (y : Role) : Firm x (Host.Core.side r y) := by unfold Host.Core.side; firmly
theorem stream (r : Ref) (y : Role) : Firm x (Host.Core.stream r y) := by
  have := side (x := x) r y
  unfold Host.Core.stream Host.Endpoint.live Host.Endpoint.kept; firmly
theorem resume (r : Ref) (n m : Nat) : Firm x (Host.Core.resume r n m) := by
  have a := stream (x := x) r .bob
  have h : ∀ ep, Firm x (Host.Endpoint.step ep (do
      let cur ← Host.Sql.guarded ep (fun d => decide (d.phase = 2)) fun d => {d with phase := 0}
      if (decide (cur ≠ 1)) then raise else pure ())) := fun ep => step ep (by unfold Host.Sql.guarded Host.Sql.dev; firmly)
  unfold Host.Core.resume
  firmly
  exact h _
theorem prepareRotation (r : Ref) : Firm x (Host.Core.prepareRotation r) := by
  unfold Host.Core.prepareRotation Host.Core.rotationAllowed Host.Core.transition
  exact .bind (stream _ _) fun ep => .bind (by firmly) fun _ => step ep (by unfold Host.Sql.guarded Host.Sql.dev; firmly)
theorem identities (a b : Ref) (n m : Nat) : Firm x (Host.identities a b n m) := by unfold Host.identities; firmly
theorem openWithReceipt (C : Crypto) (r : Ref) (t : Bytes) (n : Nat) : Firm x (Host.Endpoint.openWithReceipt C r t n) := by
  unfold Host.Endpoint.openWithReceipt
  refine .bind (.attr _ _) fun _ => .ite (.pure _) (.bind (.attr _ _) fun _ => .ite .raise (.bind (step r ?_) fun _ => ?_))
  · unfold Host.Sql.heldSecret Host.Sql.setDev Host.Sql.dev Host.Sql.ask Host.Sql.row; firmly
  · firmly
theorem activate (C : Crypto) (r : Ref) (t : Bytes) (n : Nat) : Firm x (Host.Core.activate C r t n) :=
  .bind (side _ _) fun _ => openWithReceipt C _ t n
theorem sweep (r : Ref) : Firm x (Host.Endpoint.sweep r) := by
  have h : Firm x (Host.Endpoint.step r (do let _ ← Host.Sql.setIntent r none; pure ())) := step r (by unfold Host.Sql.setIntent; firmly)
  unfold Host.Endpoint.sweep
  refine .bind (step r ?_) fun _ => ?_
  · unfold Host.Sql.intent Host.Sql.ask Host.Sql.row; firmly
  · unfold Host.dropStaged
    firmly
theorem skip {β : Type} {t : HM β} {f : β → HM α} {w : World} {Q : α → World → Prop} (h : ∀ a v, Sat (f a) v Q (fun _ => True)) :
    Sat (t >>= f) w Q (fun _ => True) :=
  Host.sat_bind (fun e => by rcases t e w with ⟨a | _ | _, _, v⟩ <;> first | exact h a v | trivial)
theorem marks (r : Ref) (n : Nat) (w : World) : Sat (do
    setAttr r fun h => {h with mark := (n + 1)}
    let t6 ← attr r Handle.mark
    let _ ← Host.Sql.setMark r t6
    let t8 ← attr r Handle.generation
    let _ ← Host.Sql.setGeneration r t8
    pure ()) w (fun _ v => 1 ≤ (v.handle r).mark) (fun _ => True) := by
  refine Host.sat_bind (Host.sat_setAttr _ _ (Firm.sat ?_ ?_))
  · unfold Host.Sql.setMark Host.Sql.setGeneration; firmly
  · show 1 ≤ (Host.put w.handle r _ r).mark
    rw [Host.put_same]; exact Nat.le_add_left 1 n
/-- The constructor itself leaves a mark from 1 on. -/
theorem opened (r : Ref) (n : Nat) (w : World) : Sat (Host.Core.open r n) w (fun _ v => 1 ≤ (v.handle r).mark) (fun _ => True) := by
  have limits : Firm r (Host.Endpoint.sessionLimits r) := by
    unfold Host.Endpoint.sessionLimits; exact step r (by unfold Host.Sql.ask Host.Sql.row; firmly)
  have ends : ∀ {β : Type} {t : HM β} {h : HM Unit} {v : World} {Q : β → World → Prop}, Sat t v Q (fun _ => True) → Sat (Host.cleanup t h) v Q (fun _ => True) :=
    fun {_ _ h _ _} k => Host.sat_cleanup _ _ (k.mono (fun _ _ x => x) fun v _ => ⟨trivial, fun e => by rcases h e v with ⟨_ | _ | _, _, _⟩ <;> trivial⟩)
  unfold Host.Core.open
  refine Host.sat_bind (Sat.mono (P := fun _ v => 1 ≤ (v.handle r).mark) ?_ (fun _ v g => ends (Firm.sat (by firmly) g)) fun _ x => x)
  unfold Host.Endpoint.open
  refine skip fun _ v => skip fun _ v => ends (skip fun _ v => Host.sat_bind (Sat.mono (P := fun _ v => 1 ≤ (v.handle r).mark)
    (Host.sat_transaction _ _ (Sat.mono (F := fun _ => True) ?_ (fun _ _ x => ⟨x, trivial, trivial⟩) fun _ _ => trivial) trivial)
    (fun _ _ g => Firm.sat ?_ g) fun _ x => x))
  · dsimp only
    repeat' first
      | exact marks _ _ _
      | exact Host.sat_raise trivial
      | with_reducible refine Host.sat_ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine skip fun _ _ => ?_
  · have := sweep (x := r) r
    unfold Host.Endpoint.writeAnchor Host.publishMark
    firmly
end Firm

section
variable {α : Type} {q : Prop} {w w' : World} {u u' : Supply}
theorem open_marked {r : Ref} {n : Nat} {x : Unit} (h : Runs q (Host.Core.open r n) w u (.ok x) w' u') : 1 ≤ (w'.handle r).mark := by
  obtain ⟨p, c, h, _⟩ := h
  have k := Firm.opened r n w ⟨p ++ [], u.1, u.2, c ++ []⟩
  rw [h] at k; exact k
theorem marked_activate {C : Crypto} {r : Ref} {t : Bytes} {n : Nat} {res : HRes Host.Word} (h : Runs q (Host.Core.activate C r t n) w u res w' u')
    (live : res ≠ .died) (x : Ref) (g : 1 ≤ (w.handle x).mark) : 1 ≤ (w'.handle x).mark := (Firm.activate C r t n).run h live g
theorem marked_status {r : Ref} {res : HRes Host.Status} (h : Runs q (Host.Core.status r) w u res w' u')
    (live : res ≠ .died) (x : Ref) (g : 1 ≤ (w.handle x).mark) : 1 ≤ (w'.handle x).mark := (Firm.status r).run h live g
theorem marked_resume {r : Ref} {n m : Nat} {res : HRes Unit} (h : Runs q (Host.Core.resume r n m) w u res w' u')
    (live : res ≠ .died) (x : Ref) (g : 1 ≤ (w.handle x).mark) : 1 ≤ (w'.handle x).mark := (Firm.resume r n m).run h live g
theorem marked_prepareRotation {r : Ref} {res : HRes Unit} (h : Runs q (Host.Core.prepareRotation r) w u res w' u')
    (live : res ≠ .died) (x : Ref) (g : 1 ≤ (w.handle x).mark) : 1 ≤ (w'.handle x).mark := (Firm.prepareRotation r).run h live g
theorem marked_identities {a b : Ref} {n m : Nat} {res : HRes (Nat × Nat)} (h : Runs q (Host.identities a b n m) w u res w' u')
    (live : res ≠ .died) (x : Ref) (g : 1 ≤ (w.handle x).mark) : 1 ≤ (w'.handle x).mark := (Firm.identities a b n m).run h live g
end
end BCRun
