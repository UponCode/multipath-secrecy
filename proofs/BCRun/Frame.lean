import BCRun.Mark

set_option autoImplicit false

/-!
What an operation of the translation does not touch in the store: the counters of a session.

A step has to know that the store is another one at its end. The counter that moved is the witness, if everything
behind it leaves the counters alone.
-/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Device M Res Env Bytes Material)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- `t` returns only with the counters `answers` and `checks` of `r` as before. -/
def Frame {α : Type} (r : Ref) (t : HM α) : Prop :=
  ∀ e w a e' w', t e w = (.ok a, e', w') → ∀ x', w'.store r = some x' →
    ∃ x, w.store r = some x ∧ x'.dev.answers = x.dev.answers ∧ x'.dev.checks = x.dev.checks

section
variable {α β : Type} {r : Ref} {t : HM α}

theorem Frame.pure (a : α) : Frame r (Pure.pure a : HM α) := by
  intro e w b e' w' h x' hx
  injection h with _ h; injection h with _ h; subst h
  exact ⟨x', hx, rfl, rfl⟩
theorem Frame.raise : Frame r (Host.raise : HM α) := by
  intro e w b e' w' h; injection h with h; exact nomatch h
theorem Frame.bind {g : α → HM β} (h : Frame r t) (k : ∀ a, Frame r (g a)) : Frame r (t >>= g) := by
  intro e w b e2 w2 h2 x2 hx
  simp only [Bind.bind] at h2
  rcases ht : t e w with ⟨a | _ | _, e1, w1⟩ <;> rw [ht] at h2
  · obtain ⟨x1, h1, a1, c1⟩ := k a e1 w1 b e2 w2 h2 x2 hx
    obtain ⟨x, h0, a0, c0⟩ := h e w a e1 w1 ht x1 h1
    exact ⟨x, h0, a1.trans a0, c1.trans c0⟩
  · injection h2 with h2; exact nomatch h2
  · injection h2 with h2; exact nomatch h2
theorem Frame.ite {c : Prop} [Decidable c] {a b : HM α} (ha : Frame r a) (hb : Frame r b) : Frame r (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem Frame.dev {f : Device → Option (α × Device)}
    (h : ∀ d a d', f d = some (a, d') → d'.answers = d.answers ∧ d'.checks = d.checks) : Frame r (Host.Sql.dev r f) := by
  intro e w b e2 w2 h2 x2 hx
  unfold Host.Sql.dev Host.Sql.exec Host.access at h2
  rcases hx1 : e.fault with ⟨_ | _ | _ | _ | _, e1⟩ <;> rw [hx1] at h2
  · rcases hs : w.store r with _ | x
    · simp [hs] at h2
    · rcases hf : f x.dev with _ | ⟨a, d⟩
      · simp [hs, hf] at h2
      · simp only [hs, hf, Option.map_some, Prod.mk.injEq, Res.ok.injEq] at h2
        obtain ⟨h2, _, h3⟩ := h2
        subst h3 h2
        dsimp only at hx
        rw [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_same] at hx
        injection hx with hx
        subst hx
        exact ⟨x, rfl, h _ _ _ hf⟩
  all_goals simp at h2

theorem Frame.look {f : World → Option α} : Frame r (Host.find f) := by
  intro e w b e2 w2 h2 x2 hx
  unfold Host.find Host.access at h2
  rcases hx1 : e.fault with ⟨_ | _ | _ | _ | _, e1⟩ <;> rw [hx1] at h2
  · rcases hs : f w with _ | x
    · simp [hs] at h2
    · simp only [hs, Option.map_some, Prod.mk.injEq] at h2
      obtain ⟨_, _, h3⟩ := h2
      subst h3
      exact ⟨x2, hx, rfl, rfl⟩
  all_goals simp at h2
theorem Frame.ask {f : Device → α} : Frame r (Host.Sql.ask r f) := .bind .look fun _ => .pure _

theorem Frame.setDev {f : Device → Device} (h : ∀ d, (f d).answers = d.answers ∧ (f d).checks = d.checks) :
    Frame r (Host.Sql.setDev r f) := .dev fun d a d' e => by
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  rw [← e.2]; exact h d

theorem frame_takeMask (name : Nat) : Frame r (Host.Endpoint.takeMask r name) := by
  unfold Host.Endpoint.takeMask
  refine .bind .ask fun o => ?_
  cases o with
  | none => exact .pure _
  | some b => exact .bind (.setDev fun _ => ⟨rfl, rfl⟩) fun _ => .pure _

theorem frame_children (name : Nat) : Frame r (Host.children name) := by
  unfold Host.children
  exact .ite .raise (.pure _)

theorem frame_addMasks : ∀ xs : List (Nat × Bytes), Frame r (Host.Sql.addMasks r xs)
  | [] => .pure _
  | (i, x) :: xs => .bind (frame_addMasks xs) fun _ => .dev fun d a d' h => by
      obtain ⟨t, _, h⟩ := Option.map_eq_some_iff.mp h
      injection h with _ h; subst h; exact ⟨rfl, rfl⟩

theorem frame_grant (name : Nat) (m : Material) : Frame r (Host.Endpoint.grant r name m) := by
  unfold Host.Endpoint.grant
  refine .bind (frame_children _) fun _ => .bind (frame_addMasks _) fun _ => .bind (.dev fun d a d' h => ?_) fun _ => .pure _
  obtain ⟨t, _, h⟩ := Option.map_eq_some_iff.mp h
  injection h with _ h; subst h; exact ⟨rfl, rfl⟩
end

theorem Frame.run {α : Type} {q : Prop} {r : Ref} {t : HM α} {w w' : World} {u u' : Supply} {a : α} (h : Frame r t)
    (hr : Runs q t w u (.ok a) w' u') : ∀ x', w'.store r = some x' →
      ∃ x, w.store r = some x ∧ x'.dev.answers = x.dev.answers ∧ x'.dev.checks = x.dev.checks := by
  obtain ⟨p, c, hr, _⟩ := hr
  exact h _ _ _ _ _ (hr [] [])

/-- A counter that has grown stays so. -/
theorem Frame.checks {α : Type} {q : Prop} {r : Ref} {t : HM α} {w w' : World} {u u' : Supply} {a : α} {k : Nat} (h : Frame r t)
    (hr : Runs q t w u (.ok a) w' u') (up : ∀ x, w.store r = some x → k < x.dev.checks) :
    ∀ x', w'.store r = some x' → k < x'.dev.checks := fun x' hx => by
  obtain ⟨x, h0, _, hc⟩ := h.run hr x' hx
  rw [hc]; exact up x h0

/-- The count of checks of `r` is larger in `b` than in `a`. -/
def CheckUp (r : Ref) (a b : World) : Prop := ∀ x0 x1, a.store r = some x0 → b.store r = some x1 →
  x0.dev.checks < x1.dev.checks
theorem CheckUp.mk {r : Ref} {a b : World} {x : Store} (h : a.store r = some x)
    (k : ∀ x1, b.store r = some x1 → x.dev.checks < x1.dev.checks) : CheckUp r a b := fun x0 x1 h0 h1 => by
  rw [h] at h0; injection h0 with h0; rw [← h0]; exact k x1 h1

/-- The name of the open stream attempt of `r` is the same in `b` as in `a`. -/
def SameOpen (r : Ref) (a b : World) : Prop := ∀ x1, b.store r = some x1 →
  ∃ x0, a.store r = some x0 ∧ x1.dev.outstanding = x0.dev.outstanding
theorem SameOpen.trans {r : Ref} {a b c : World} (h : SameOpen r a b) (k : SameOpen r b c) : SameOpen r a c := fun x2 h2 => by
  obtain ⟨x1, h1, e1⟩ := k x2 h2
  obtain ⟨x0, h0, e0⟩ := h x1 h1
  exact ⟨x0, h0, e1.trans e0⟩
theorem SameOpen.put {r : Ref} {a b : World} {x : Store} (h : a.store r = some x)
    (e : (b.store r).map (·.dev.outstanding) = some x.dev.outstanding) : SameOpen r a b := fun x1 h1 => by
  rw [h1] at e; injection e with e; exact ⟨x, h, e⟩

end BCRun
