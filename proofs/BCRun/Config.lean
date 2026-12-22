import BCRun.Keep3

set_option autoImplicit false

/-! The fields of an endpoint that a method on the open store does not change: side, session, epoch, keys and limits. -/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Role Store Part Handle Bytes access find raise memory attr setAttr transaction
  mayRefuse replace)

/-- What an endpoint is configured with. -/
def config (h : Handle) : Role × Nat × Nat × Bytes × Bytes × Nat × Nat :=
  (h.role, h.label, h.depth, h.roundKey, h.dataKey, h.startCap, h.sessionCap)

/-- `t` leaves the configuration of `r` as it is, unless the process is lost. -/
def SameConf {α : Type} (r : Ref) (t : HM α) : Prop :=
  ∀ e w, (t e w).1 ≠ .died → config ((t e w).2.2.handle r) = config (w.handle r)

theorem SameConf.run {α : Type} {r : Ref} {t : HM α} {q : Prop} {w w1 : World} {u u1 : Supply} {x : HRes α}
    (h : SameConf r t) (k : Runs q t w u x w1 u1) (hx : x ≠ .died) : config (w1.handle r) = config (w.handle r) := by
  obtain ⟨p, c, k, _⟩ := k
  have := h ⟨p ++ [], u.1, u.2, c ++ []⟩ w
  rw [k] at this; exact this hx
theorem config_startCap {h k : Handle} (e : config h = config k) : h.startCap = k.startCap := by
  simp only [config, Prod.mk.injEq] at e; exact e.2.2.2.2.2.1
theorem config_sessionCap {h k : Handle} (e : config h = config k) : h.sessionCap = k.sessionCap := by
  simp only [config, Prod.mk.injEq] at e; exact e.2.2.2.2.2.2
theorem config_role {h k : Handle} (e : config h = config k) : h.role = k.role := by
  simp only [config, Prod.mk.injEq] at e; exact e.1
theorem config_label {h k : Handle} (e : config h = config k) : h.label = k.label := by
  simp only [config, Prod.mk.injEq] at e; exact e.2.1
theorem config_depth {h k : Handle} (e : config h = config k) : h.depth = k.depth := by
  simp only [config, Prod.mk.injEq] at e; exact e.2.2.1

namespace SameConf
variable {α β : Type} {r : Ref} {t : HM α}
protected theorem pure (a : α) : SameConf r (Pure.pure a : HM α) := fun _ _ _ => rfl
protected theorem raise : SameConf r (raise : HM α) := fun _ _ _ => rfl
protected theorem bind {g : α → HM β} (h : SameConf r t) (k : ∀ a, SameConf r (g a)) : SameConf r (t >>= g) := by
  intro e w i
  have j := h e w
  simp only [Bind.bind] at i ⊢
  rcases ht : t e w with ⟨a | _ | _, e1, w1⟩ <;> rw [ht] at i j
  · exact (k a e1 w1 i).trans (j nofun)
  · exact j nofun
  · exact absurd rfl i
protected theorem ite {c : Prop} [Decidable c] {a b : HM α} (h : SameConf r a) (k : SameConf r b) :
    SameConf r (if c then a else b) := by split <;> assumption
protected theorem access {f : World → Option (α × World)} (h : ∀ w a w1, f w = some (a, w1) → w1.handle = w.handle) :
    SameConf r (access f) := by
  intro e w i
  unfold access at i ⊢
  generalize e.fault = z at i ⊢
  obtain ⟨x, e1⟩ := z
  cases x <;> dsimp only at i ⊢ <;> try exact absurd rfl i
  rcases hf : f w with _ | ⟨a, w1⟩
  · rfl
  · dsimp only; rw [h w a w1 hf]
protected theorem find (f : World → Option α) : SameConf r (find f) := .access fun w a w1 e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; rfl
protected theorem mayRefuse : SameConf r mayRefuse := .access fun _ _ _ e => by cases e; rfl
protected theorem choice : SameConf r Host.choice := by
  intro _ _ _; rfl
protected theorem attr (x : Ref) (f : Handle → α) : SameConf r (attr x f) := fun _ _ _ => rfl
protected theorem setAttr (x : Ref) (f : Handle → Handle) (h : ∀ k, config (f k) = config k) : SameConf r (setAttr x f) := by
  intro e w _
  show config (Host.put w.handle x (f (w.handle x)) r) = _
  by_cases hr : r = x
  · subst hr; rw [Host.put_same, h]
  · rw [Host.put_other _ _ _ _ hr]
protected theorem exec (x : Ref) (f : Store → Option (α × Store)) : SameConf r (Host.Sql.exec x f) := .access fun w a v e => by
  cases hs : w.store x with
  | none => simp [hs] at e
  | some s =>
    simp only [hs, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, rfl⟩ := e; rfl
protected theorem dev (x : Ref) (f : Host.Device → Option (α × Host.Device)) : SameConf r (Host.Sql.dev x f) := .exec x _
protected theorem setDev (x : Ref) (f : Host.Device → Host.Device) : SameConf r (Host.Sql.setDev x f) := .dev x _
protected theorem ask (x : Ref) (f : Host.Device → α) : SameConf r (Host.Sql.ask x f) := .bind (.find _) fun _ => .pure _
protected theorem publishMark (x : Ref) : SameConf r (Host.publishMark x) := by
  intro e w i
  unfold Host.publishMark replace at i ⊢
  generalize e.fault = z at i ⊢
  obtain ⟨y, e1⟩ := z
  cases y <;> dsimp only at i ⊢ <;> exact absurd rfl i
protected theorem transaction (p : Part) (h : SameConf r t) : SameConf r (transaction p t) := by
  intro e w i
  have back : ∀ v : World, (p.restore w v).handle = v.handle := by intro v; cases p <;> rfl
  unfold transaction at i ⊢
  generalize e.fault = z at i ⊢
  obtain ⟨y, e1⟩ := z
  cases y <;> dsimp only at i ⊢ <;> try exact absurd rfl i
  have j := h e1 w
  rcases ht : t e1 w with ⟨a | _ | _, e2, v⟩ <;> rw [ht] at i j <;> dsimp only at i j ⊢
  · generalize e2.fault = z at i ⊢
    obtain ⟨y, e3⟩ := z
    cases y <;> dsimp only at i ⊢ <;> first | exact j nofun | (rw [back]; exact j nofun) | exact absurd rfl i
  · rw [back]; exact j nofun
  · exact absurd rfl i

theorem step (x : Ref) (h : SameConf r t) : SameConf r (Host.Endpoint.step x t) := by
  have changed : ∀ b, SameConf r (Host.Sql.changed x b) := fun b => .bind (.find _) fun _ => .ite .choice (.pure _)
  have get : ∀ {A : Type} (g : Store → A), SameConf r (Host.Sql.row x >>= fun s => Pure.pure (g s)) := fun _ => .bind (.find _) fun _ => .pure _
  unfold Host.Endpoint.step Host.Endpoint.anchored Host.readMark Host.Endpoint.writeAnchor
  refine .bind (.transaction _ (.bind (get _) fun _ => .bind (.attr _ _) fun _ => .ite .raise (.bind (get _) fun _ =>
    .bind (.attr _ _) fun _ => .bind (.ite (.pure _) (.bind (.find _) fun _ => .bind (.attr _ _) fun _ => .pure _)) fun _ =>
    .ite .raise (.bind (.find _) fun _ => .bind h fun _ => .bind (changed _) fun _ => .bind
      (.ite (.bind (.attr _ _) fun _ => .bind (.exec _ _) fun _ => .pure _) (.pure _)) fun _ => .pure _)))) fun ⟨_, _⟩ => .bind
    (.ite (.bind (.setAttr _ _ fun _ => rfl) fun _ => .bind (.bind (.publishMark _) fun _ => .pure _) fun _ => .pure _) (.pure _)) fun _ => .pure _

theorem nextParent (x : Ref) : SameConf r (Host.Endpoint.nextParent x) := .step x (.ask x _)
end SameConf
end BCRun
