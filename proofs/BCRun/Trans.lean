import BCRun.Endpoint
import HostSource

set_option autoImplicit false

/-!
Steps of the translated program beside an evaluation of the bytecode.

The rules `tr` write a translated program as a sequence of single operations. `Ends.step` and `Done.step`
take the first of them; `Ends.raises` and `Ends.gone` end both runs.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Fault Bytes Part Crypto Handle Store Device dictGet access look find mayRefuse memory
    attr setAttr self? setSelf raise)

section
variable {α β γ : Type}

@[tr] theorem hm_bind_assoc (t : HM α) (f : α → HM β) (g : β → HM γ) :
    (t >>= f) >>= g = t >>= fun x => f x >>= g := by
  funext e w
  simp only [Bind.bind]
  rcases t e w with ⟨_ | _ | _, _, _⟩ <;> rfl
@[tr] theorem hm_pure_bind (a : α) (f : α → HM β) : (pure a : HM α) >>= f = f a := rfl
@[tr] theorem hm_bind_pure (t : HM α) : (t >>= fun x => (pure x : HM α)) = t := by
  funext e w
  simp only [Bind.bind]
  rcases t e w with ⟨_ | _ | _, _, _⟩ <;> rfl
@[tr] theorem hm_raise_bind (f : α → HM β) : (raise : HM α) >>= f = raise := rfl
@[tr] theorem hm_ite_bind (c : Prop) [Decidable c] (a b : HM α) (f : α → HM β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by split <;> rfl
end

attribute [tr] Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Sql.row
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Sql.exec
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Sql.dev
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Sql.ask
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Sql.setDev
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Sql.guarded
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Sql.value
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Sql.without
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.find
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.look
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.mayRefuse
  Bool.true_and Bool.and_true Bool.true_or Bool.or_true Bool.false_or Bool.or_false Bool.false_and
  Bool.and_false Bool.not_true Bool.not_false Bool.false_eq_true Bool.true_eq_false Bool.not_eq_true'
  Bool.not_eq_false' decide_true decide_false decide_eq_true_eq decide_eq_false_iff_not Option.map_some
  Option.map_none reduceCtorEq ite_true ite_false not_true_eq_false not_false_eq_true ne_eq eq_self

section
variable {α β B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {g : α → HM β} {w w1 : World}
  {u u1 : Supply} {K : β → B → St → World → Prop} {E : St → World → Prop} {a : α}

/-- The translation makes one step. -/
theorem Ends.step {out : Except V B × St} (h : Runs q t w u (.ok a) w1 u1)
    (k : Ends q txns (g a) w1 u1 K E out) : Ends q txns (t >>= g) w u K E out := by
  rcases out with ⟨v | b, s⟩
  · rcases k with ⟨m, qu, x, w', r, e⟩ | ⟨m, w', r, e⟩
    · exact .inl ⟨m, qu, x, w', h.bind r, e⟩
    · exact .inr ⟨m, w', h.bind r, e⟩
  · obtain ⟨m, qu, x, w', r, e⟩ := k
    exact ⟨m, qu, x, w', h.bind r, e⟩

theorem Done.step {out : Option (Except V B × St)} (h : Runs q t w u (.ok a) w1 u1)
    (k : Done (Ends q txns (g a) w1 u1 K E) out) : Done (Ends q txns (t >>= g) w u K E) out := by
  obtain ⟨x, hx, k⟩ := k
  exact ⟨x, hx, k.step h⟩

theorem Ends.congr {t' : HM β} {t : HM β} {out : Except V B × St} (h : t = t') (k : Ends q txns t' w u K E out) :
    Ends q txns t w u K E out := h ▸ k

/-- Both raise. -/
theorem Ends.raises {t : HM β} {v : V} {s : St} (m : s.mode = .live) (qu : q → Quiet s.env) (x : IsExc v)
    (h : Runs q t w u .raised w1 (supply s.env)) (e : E s w1) :
    Ends q txns t w u K E (.error v, s) := .inl ⟨m, qu, x, w1, h, e⟩

/-- The process is lost on both sides. -/
theorem Ends.gone {t : HM β} {v : V} {s : St} (m : s.mode = .dead)
    (h : Runs q t w u .died w1 (supply s.env)) (e : Files s.world (undone txns w1)) :
    Ends q txns t w u K E (.error v, s) := .inr ⟨m, w1, h, e⟩

theorem Ends.returns {t : HM β} {b : B} {x : β} {s : St} (m : s.mode = .live) (qu : q → Quiet s.env)
    (h : Runs q t w u (.ok x) w1 (supply s.env)) (e : K x b s w1) :
    Ends q txns t w u K E (.ok b, s) := ⟨m, qu, x, w1, h, e⟩
end

/-! The ends of a failed disk operation. `e` is the environment before it, `e1` the one after it. -/

section
variable {β B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM β} {w w1 : World} {u : Supply}
  {K : β → B → St → World → Prop} {E : St → World → Prop} {s : St} {e : HEnv} {v : V}

/-- The operation has raised: the surroundings refused it. -/
theorem Ends.refused (he : Broken e s.env) (hq : q → Quiet e) (hu : supply e = u) (m : s.mode = .live)
    (x : IsExc v) (h : ¬q → Runs q t w u .raised w1 u) (k : E s w1) : Ends q txns t w u K E (.error v, s) := by
  have nq : ¬q := fun y => he.loud (hq y)
  exact .inl ⟨m, fun y => absurd y nq, x, w1, by rw [he.supply, hu]; exact h nq, k⟩

/-- The process was lost. -/
theorem Ends.lost (he : Broken e s.env) (hq : q → Quiet e) (hu : supply e = u) (m : s.mode = .dead)
    (h : ¬q → Runs q t w u .died w1 u) (k : Files s.world (undone txns w1)) :
    Ends q txns t w u K E (.error v, s) := by
  have nq : ¬q := fun y => he.loud (hq y)
  exact .inr ⟨m, w1, by rw [he.supply, hu]; exact h nq, k⟩

/-- The same when the translation has used some of its supply before the operation that fails. -/
theorem Ends.refusedAt (he : Broken e s.env) (hq : q → Quiet e) (m : s.mode = .live)
    (x : IsExc v) (h : ¬q → Runs q t w u .raised w1 (supply e)) (k : E s w1) : Ends q txns t w u K E (.error v, s) := by
  have nq : ¬q := fun y => he.loud (hq y)
  exact .inl ⟨m, fun y => absurd y nq, x, w1, by rw [he.supply]; exact h nq, k⟩
theorem Ends.lostAt (he : Broken e s.env) (hq : q → Quiet e) (m : s.mode = .dead)
    (h : ¬q → Runs q t w u .died w1 (supply e)) (k : Files s.world (undone txns w1)) :
    Ends q txns t w u K E (.error v, s) := by
  have nq : ¬q := fun y => he.loud (hq y)
  exact .inr ⟨m, w1, by rw [he.supply]; exact h nq, k⟩
end

theorem isExc (c : Cls) (args : List V) (h : c.under .Exception = true := by rfl) : IsExc (.obj (.exc c args)) :=
  ⟨c, args, rfl, h⟩

/-- The files after a change of the store `r` on both sides. -/
theorem Files.putStore {a w : World} {r : Ref} {x : Store} (h : Files a w) :
    Files (BCRun.putStore a (.store r) x)
      {w with store := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put a.store r (some x)} :=
  ⟨rfl, h.anchor, h.staged, h.stagedAnchor, h.policy, h.site⟩

/-- Rolling back does not see a change that the rolled back part does not touch, and keeps equality. -/
theorem Files.restore {a w a0 : World} (p : Part) (h : Files a w) : Files (p.restore a0 a) (p.restore a0 w) := by
  cases p <;> exact ⟨by simp [Part.restore, h.store], by simp [Part.restore, h.anchor],
    by simp [Part.restore, h.staged], by simp [Part.restore, h.stagedAnchor], by simp [Part.restore, h.policy],
    by simp [Part.restore, h.site]⟩

theorem Files.undone {a w : World} {l : List (Nat × Part × World)} (h : Files a w) :
    Files (BCRun.undone l a) (BCRun.undone l w) := by
  induction l generalizing a w with
  | nil => exact h
  | cons x l ih => exact ih (h.restore _)

/-- Closes `Post` for a concrete state. The context has `e0 : Ep s w r a n` and the bounds of its addresses. -/
macro "post" e:term "," f:term : tactic => `(tactic|
  refine Post.of $e $f (fun i hi hn => by simp only [bc, *]) (by simp only [bc, *]; rfl) (by omega)
    (fun hx => by first | omega | (simp only [bc, *]; done) | (simp only [bc, *]; rfl)) (by simp only [bc, *]; first | omega | done)
    (by simp only [bc, *]) (by simp only [bc, *]) (by simp only [bc, *]) rfl rfl)

/-! ### Tactics for one disk operation

They use fixed names of the context: `h : s.mode = .live`, `hq : q → Quiet s.env`, `f : Files s.world w`,
`fs : w.store = s.world.store`, `e0 : Ep s w r a n` and its parts, for the last state `s` that is not
written out. -/

/-- Close a goal in which the bytecode has raised and the next step of the translation can be refused. -/
syntax "refuse" ident ident term : tactic
macro_rules
  | `(tactic| refuse $he $hq $hu) => `(tactic|
      exact Ends.refused $he $hq $hu ‹_› (isExc _ _)
        (fun nq => by first | exact Runs.bind_raised (Runs.refused nq) | exact Runs.refused nq)
        (by post ‹Ep _ _ _ _ _›, ‹Files _ _›))

/-- Close a goal in which the process is lost at the next step of the translation. -/
syntax "vanish" ident ident term : tactic
macro_rules
  | `(tactic| vanish $he $hq $hu) => `(tactic|
      exact Ends.lost $he $hq $hu rfl
        (fun nq => by first | exact Runs.bind_died (Runs.lost nq) | exact Runs.lost nq) (Files.undone ‹Files _ _›))

end BCRun
