import BCRun.Keep3
import BCRun.Config
import BCRun.StatusUse

set_option autoImplicit false

/-! What a method of the endpoint `r` leaves as it is: the files of all other stores; in its own store the
two limits stay, and no data key is added.
`Holds` (`Keep3`) carries it through the translation. -/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Role Store Part Handle Bytes access find raise memory attr setAttr transaction
  mayRefuse replace Purpose)

/-- The files of `r` may differ, all others are the same. -/
structure Side (r : Ref) (w0 w : World) : Prop where
  store : ∀ p, p ≠ r → w.store p = w0.store p
  anchor : ∀ p, p ≠ r → w.anchor p = w0.anchor p
  staged : w.staged = w0.staged
  stagedAnchor : w.stagedAnchor = w0.stagedAnchor
  caps : ∀ x, w.store r = some x → ∃ x0, w0.store r = some x0 ∧ x.dev.checkCap = x0.dev.checkCap ∧
    x.dev.answerCap = x0.dev.answerCap ∧ ∀ c ∈ x.dev.chunks, c ∈ x0.dev.chunks

theorem Side.refl (r : Ref) (w : World) : Side r w w := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun x h => ⟨x, h, rfl, rfl, fun _ k => k⟩⟩
theorem Side.trans {r : Ref} {w0 w1 w2 : World} (h : Side r w0 w1) (k : Side r w1 w2) : Side r w0 w2 :=
  ⟨fun p hp => (k.store p hp).trans (h.store p hp), fun p hp => (k.anchor p hp).trans (h.anchor p hp),
    k.staged.trans h.staged, k.stagedAnchor.trans h.stagedAnchor, fun x hx => by
      obtain ⟨x1, h1, a1, b1, c1⟩ := k.caps x hx
      obtain ⟨x0, h0, a0, b0, c0⟩ := h.caps x1 h1
      exact ⟨x0, h0, a1.trans a0, b1.trans b0, fun c k => c0 c (c1 c k)⟩⟩

/-- A change of the store of `r` that keeps the two limits. -/
theorem Side.put {r : Ref} {w0 w : World} (h : Side r w0 w) {x y : Store} (hx : w.store r = some x)
    (c : y.dev.checkCap = x.dev.checkCap) (b : y.dev.answerCap = x.dev.answerCap) (k : ∀ c ∈ y.dev.chunks, c ∈ x.dev.chunks) :
    Side r w0 {w with store := Host.put w.store r (some y)} := by
  refine ⟨fun p hp => (Host.put_other _ _ _ _ hp).trans (h.store p hp), h.anchor, h.staged, h.stagedAnchor, fun z hz => ?_⟩
  obtain ⟨x0, h0, a0, b0, c0⟩ := h.caps x hx
  dsimp only at hz
  rw [Host.put_same] at hz; injection hz with hz; subst hz
  exact ⟨x0, h0, c.trans a0, b.trans b0, fun c j => c0 c (k c j)⟩
theorem Side.putAnchor {r : Ref} {w0 w : World} (h : Side r w0 w) (x : Option (Nat × Nat)) :
    Side r w0 {w with anchor := Host.put w.anchor r x} :=
  ⟨h.store, fun p hp => (Host.put_other _ _ _ _ hp).trans (h.anchor p hp), h.staged, h.stagedAnchor, h.caps⟩

/-- After a block that has written its mark. -/
theorem Side.bump {r : Ref} {w0 w w' : World} (h : Side r w0 w) (b : Bump r w w') : Side r w0 w' := by
  rcases b with rfl | rfl
  · exact h
  · unfold markAnchor markHandle markStore
    refine ⟨fun p hp => (Host.put_other _ _ _ _ hp).trans (h.store p hp), fun p hp => (Host.put_other _ _ _ _ hp).trans (h.anchor p hp),
      h.staged, h.stagedAnchor, fun z hz => ?_⟩
    dsimp only at hz
    rw [Host.put_same, Option.map_eq_some_iff] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact h.caps x hx

/-- The two limits and the data keys after a statement on the store of `r`. -/
def KeepsCaps {α : Type} (f : Store → Option (α × Store)) : Prop :=
  ∀ s a t, f s = some (a, t) → t.dev.checkCap = s.dev.checkCap ∧ t.dev.answerCap = s.dev.answerCap ∧
    ∀ c ∈ t.dev.chunks, c ∈ s.dev.chunks

namespace Side
variable {α β : Type} {r : Ref} {w0 : World} {t : HM α}
theorem access {f : World → Option (α × World)} (h : ∀ w a w1, f w = some (a, w1) → w1 = w) : Holds (Side r w0) (access f) :=
  .access fun w a w1 i e => h w a w1 e ▸ i
theorem find (f : World → Option α) : Holds (Side r w0) (find f) := access fun w a w1 e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; rfl
theorem mayRefuse : Holds (Side r w0) mayRefuse := access fun _ _ _ e => by cases e; rfl
theorem choice : Holds (Side r w0) Host.choice := fun _ _ i => i
theorem attr (x : Ref) (f : Handle → α) : Holds (Side r w0) (attr x f) := fun _ _ i => i
theorem setAttr (x : Ref) (f : Handle → Handle) : Holds (Side r w0) (setAttr x f) :=
  fun _ _ i => ⟨i.store, i.anchor, i.staged, i.stagedAnchor, i.caps⟩
theorem exec {f : Store → Option (α × Store)} (h : KeepsCaps f) : Holds (Side r w0) (Host.Sql.exec r f) :=
  .access fun w a v i e => by
    cases hs : w.store r with
    | none => simp [hs] at e
    | some s =>
      simp only [hs, Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨⟨a, t⟩, hf, _, rfl⟩ := e
      exact i.put hs (h _ _ _ hf).1 (h _ _ _ hf).2.1 (h _ _ _ hf).2.2
theorem setDev (f : Host.Device → Host.Device) (h : ∀ d, (f d).checkCap = d.checkCap ∧ (f d).answerCap = d.answerCap ∧ ∀ c ∈ (f d).chunks, c ∈ d.chunks) :
    Holds (Side r w0) (Host.Sql.setDev r f) := exec fun s a t e => by
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, rfl⟩ := e; exact h _
theorem ask (x : Ref) (f : Host.Device → α) : Holds (Side r w0) (Host.Sql.ask x f) := .bind (find _) fun _ => .pure _
theorem publishMark : Holds (Side r w0) (Host.publishMark r) := by
  intro e w i
  unfold Host.publishMark replace
  rcases e.fault with ⟨y, e1⟩
  have k := i.putAnchor (some ((w.handle r).identity, (w.handle r).mark))
  cases y <;> dsimp only <;> first | exact i | exact k | exact ⟨k.store, k.anchor, k.staged, k.stagedAnchor, k.caps⟩
theorem transaction (h : Holds (Side r w0) t) : Holds (Side r w0) (transaction (.store r) t) := by
  intro e w i
  have back : ∀ v : World, Side r w0 v → Side r w0 (Part.restore (.store r) w v) := fun v k =>
    ⟨fun p hp => (Host.put_other _ _ _ _ hp).trans (k.store p hp), k.anchor, k.staged, k.stagedAnchor, fun x hx => by
      have hx : Host.put v.store r (w.store r) r = some x := hx
      rw [Host.put_same] at hx; exact i.caps x hx⟩
  unfold Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.transaction
  rcases e.fault with ⟨y, e1⟩
  cases y <;> dsimp only <;> try exact i
  have j := h e1 w i
  rcases ht : t e1 w with ⟨a | _ | _, e2, v⟩ <;> rw [ht] at j <;> dsimp only at j ⊢
  · rcases e2.fault with ⟨y, e3⟩
    cases y <;> dsimp only <;> first | exact j | exact back _ j
  · exact back _ j
  · exact back _ j
theorem step (h : Holds (Side r w0) t) : Holds (Side r w0) (Host.Endpoint.step r t) := by
  have changed : ∀ b, Holds (Side r w0) (Host.Sql.changed r b) := fun b => .bind (find _) fun _ => .ite choice (.pure _)
  have get : ∀ {A : Type} (g : Store → A), Holds (Side r w0) (Host.Sql.row r >>= fun s => Pure.pure (g s)) :=
    fun _ => .bind (find _) fun _ => .pure _
  unfold Host.Endpoint.step Host.Endpoint.anchored Host.readMark Host.Endpoint.writeAnchor
  refine .bind (transaction (.bind (get _) fun _ => .bind (attr _ _) fun _ => .ite .raise (.bind (get _) fun _ =>
    .bind (attr _ _) fun _ => .bind (.ite (.pure _) (.bind (find _) fun _ => .bind (attr _ _) fun _ => .pure _)) fun _ =>
    .ite .raise (.bind (find _) fun _ => .bind h fun _ => .bind (changed _) fun _ => .bind
      (.ite (.bind (attr _ _) fun _ => .bind (exec fun _ _ _ e => by cases e; exact ⟨rfl, rfl, fun _ k => k⟩) fun _ => .pure _) (.pure _))
      fun _ => .pure _)))) fun ⟨_, _⟩ => .bind
    (.ite (.bind (setAttr _ _) fun _ => .bind (.bind publishMark fun _ => .pure _) fun _ => .pure _) (.pure _)) fun _ => .pure _

theorem paths (p : Ref) : Holds (Side r w0) (Host.Endpoint.paths r p) :=
  .bind mayRefuse fun _ => .bind mayRefuse fun _ => .bind mayRefuse fun _ => .bind mayRefuse fun _ =>
    .bind (step (.bind (exec fun _ _ _ e => by cases e; exact ⟨rfl, rfl, fun _ k => k⟩) fun _ => .pure _)) fun _ => .pure _
theorem takeChunk (name : Nat) (p : Purpose) : Holds (Side r w0) (Host.Endpoint.takeChunk r name p) :=
  .ite .raise (.bind (ask _ _) fun x => by
    cases x with
    | none => exact .pure _
    | some x => exact .bind (setDev _ fun _ => ⟨rfl, rfl, fun _ k => (List.mem_filter.mp k).1⟩) fun _ => .pure _)
theorem remember (b : Bool) (l : Nat) (x : Bytes) (p : Ref) : Holds (Side r w0) (Host.Endpoint.remember r b l x p) :=
  .bind (setDev _ fun _ => ⟨rfl, rfl, fun _ k => k⟩) fun _ => .bind (exec fun s a t e => by
    dsimp only at e
    split at e
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, rfl⟩ := e; exact ⟨rfl, rfl, fun _ k => k⟩
    · exact nomatch e) fun _ => .bind (exec fun _ _ _ e => by cases e; exact ⟨rfl, rfl, fun _ k => k⟩) fun _ => .bind
      (setDev _ fun _ => ⟨rfl, rfl, fun _ k => k⟩) fun _ => .pure _
end Side

/-- The configuration of the handle through the methods of a rollover. -/
theorem SameConf.paths (r p : Ref) : SameConf r (Host.Endpoint.paths r p) :=
  .bind .mayRefuse fun _ => .bind .mayRefuse fun _ => .bind .mayRefuse fun _ => .bind .mayRefuse fun _ =>
    .bind (.step _ (.bind (.exec _ _) fun _ => .pure _)) fun _ => .pure _
end BCRun
