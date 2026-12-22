import BCRun.Block
import BCRun.Lib3b

set_option autoImplicit false

/-! A `for` loop over known values beside `each` of the translation. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Part Crypto each)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- `Inv acc xs L s w` holds before the round for the first element of `xs`: `acc` is the state of the loop in the
translation, `L` and `s` are the local variables and the state of Python. `Mid acc x xs L s w` holds when the iterator
has given `x`. -/
theorem loop_each {σ α : Type} {q : Prop} {txns : List (Nat × Part × World)} {C : Crypto} {run : Runner} {f : Fn}
    {y : Yield} {cur : Option V} {k : Nat} {body : V → SM Obj St (Flow Obj)} {enc : α → V} {g : σ → α → HM σ}
    {Inv : σ → List α → PyBC.Env Obj → St → World → Prop} {Mid : σ → α → List α → PyBC.Env Obj → St → World → Prop}
    {E : PyBC.Env Obj → St → World → Prop}
    (live : ∀ {acc xs L s w}, Inv acc xs L s w → s.mode = .live ∧ s.cell k = some (.iter (xs.map enc)))
    (adv : ∀ {acc x xs L s w}, Inv acc (x :: xs) L s w → Mid acc x xs L (s.setCell k (.iter (xs.map enc))) w)
    (round : ∀ acc x xs L s w, (q → Quiet s.env) → Mid acc x xs L s w →
      Done (EndsL q txns (g acc x) w (supply s.env) (fun acc' fl L s w' => fl = .go ∧ Inv acc' xs L s w') E)
        (body (enc x) L s)) :
    ∀ xs n acc L s w, xs.length < n → (q → Quiet s.env) → Inv acc xs L s w →
      Done (EndsL q txns (each g acc xs) w (supply s.env) (fun acc' fl L s w' => fl = .go ∧ Inv acc' [] L s w') E)
        ((prims C run f y).loop cur (.obj (.ref k)) body n L s)
  | _, 0, _, _, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | [], n + 1, acc, L, s, w, _, hq, hi => by
    obtain ⟨h, hk⟩ := live hi
    rw [loop_succ]
    simp only [bc, h, hk, List.map_nil]
    exact Ends.returns h hq (.pure _) ⟨rfl, hi⟩
  | x :: xs, n + 1, acc, L, s, w, hn, hq, hi => by
    obtain ⟨h, hk⟩ := live hi
    rw [loop_succ]
    simp only [bc, h, hk, List.map_cons]
    obtain ⟨⟨v | fl, L1, s1⟩, h1, h2⟩ := round acc x xs L (s.setCell k (.iter (xs.map enc))) w hq (adv hi)
    · rw [h1]
      refine ⟨_, rfl, ?_⟩
      rcases h2 with ⟨m, qu, hx, w1, r, e⟩ | ⟨m, w1, r, e⟩
      · exact Ends.raises m qu hx (.bind_raised r) e
      · exact Ends.gone m (.bind_died r) e
    · rw [h1]
      obtain ⟨m, qu, acc', w1, r, e1, e2⟩ := h2
      dsimp only at e1 e2
      subst e1
      obtain ⟨o, ho, k⟩ := loop_each (Inv := Inv) (Mid := Mid) (E := E) (g := g) (enc := enc) live adv round xs n acc' L1
        s1 w1 (by simpa using hn) qu e2
      exact ⟨o, ho, k.step r⟩

/-! ### Operations on memory and calls inside a piece -/

section
variable {α β : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {g : α → HM β}
  {w w1 : World} {u : Supply} {K : β → Flow Obj → PyBC.Env Obj → St → World → Prop}
  {E : PyBC.Env Obj → St → World → Prop}

theorem endsL_at {t t' : HM β} {w w' : World} (h : ∀ e, t e w = t' e w') :
    (EndsL q txns t w u K E) = EndsL q txns t' w' u K E := by
  funext x; unfold EndsL; rw [ends_at h]
@[bc] theorem endsL_attr (x : Ref) (f : Host.Handle → α) :
    (EndsL q txns (Host.attr x f >>= g) w u K E) = EndsL q txns (g (f (w.handle x))) w u K E :=
  endsL_at fun _ => rfl

theorem Done.stepL {a : α} {u1 : Supply} {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)}
    (h : Runs q t w u (.ok a) w1 u1) (k : Done (EndsL q txns (g a) w1 u1 K E) o) :
    Done (EndsL q txns (t >>= g) w u K E) o := by
  obtain ⟨x, hx, k⟩ := k
  exact ⟨x, hx, k.step h⟩

end

/-- `tr1` inside a piece. -/
macro_rules | `(tactic| tr1 [$xs,*]) => `(tactic| refine Done.stepL (Runs.done (by val [$xs,*])) ?_)

/-- A new or changed cell that belongs to the present function. -/
theorem PostM.setCell {k : Nat} {r : Ref} {a : Adr} {n : Nat} {s s1 : St} {w w1 : World} (h : PostM k r a n s w s1 w1)
    (i : Nat) (c : Cell) (hi : s.next ≤ i) (own : i ∉ a.own) : PostM k r a n s w (s1.setCell i c) w1 := by
  obtain ⟨f, g, ⟨n', ⟨e1, e2, ⟨kvs, e3, e3'⟩, e4, e5, e6, e7, e8, e9⟩, l, t⟩, o, ct, mk⟩ := h
  have ne : ∀ j ∈ a.own, j ≠ i := fun j hj e => own (e ▸ hj)
  have cell : ∀ j, j ≠ i → (s1.setCell i c).cell j = s1.cell j := fun j hj => by rw [cell_setCell, ite_eq_right hj]
  exact ⟨f, ⟨g.next, fun j hj hk => (cell j (by omega)).trans (g.cells j hj hk), g.txns, g.out, g.saves⟩,
    ⟨n', ⟨(cell _ (ne _ (by simp [Adr.own]))).trans e1, (cell _ (ne _ (by simp [Adr.own]))).trans e2,
      ⟨kvs, (cell _ (ne _ (by simp [Adr.own]))).trans e3, e3'⟩, e4, e5, e6, e7, e8, e9⟩, l, t⟩, o, ct, mk⟩

theorem PostM.alloc {k : Nat} {r : Ref} {a : Adr} {n : Nat} {s s1 : St} {w w1 : World} (h : PostM k r a n s w s1 w1)
    (c : Cell) : PostM k r a n s w (s1.alloc c) w1 := by
  obtain ⟨f, g, ⟨n', ⟨e1, e2, ⟨kvs, e3, e3'⟩, e4, e5, e6, e7, e8, e9⟩, l, t⟩, o, ct, mk⟩ := h
  have cell : ∀ j, j < s1.next → (s1.alloc c).cell j = s1.cell j := fun j hj => by
    rw [cell_alloc, ite_eq_right (by omega)]
  exact ⟨f, ⟨Nat.le_succ_of_le g.next, fun j hj hk => (cell j (by have := g.next; omega)).trans (g.cells j hj hk),
      g.txns, g.out, g.saves⟩,
    ⟨n', ⟨(cell _ e4).trans e1, (cell _ e5).trans e2, ⟨kvs, (cell _ e6).trans e3, e3'⟩, Nat.lt_succ_of_lt e4,
      Nat.lt_succ_of_lt e5, Nat.lt_succ_of_lt e6, e7, e8, e9⟩, l, t⟩, o, ct, mk⟩

/-- `pending.clear()` on both sides. -/
theorem PostM.clear {k : Nat} {r : Ref} {a : Adr} {n : Nat} {s s1 : St} {w w1 : World} (h : PostM k r a n s w s1 w1) :
    PostM k r a n s w (s1.setCell a.pend (.dict []))
      {w1 with handle := Host.put w1.handle r {w1.handle r with pending := []}} := by
  obtain ⟨f, g, ⟨n', ⟨e1, e2, ⟨kvs, e3, e3'⟩, e4, e5, e6, e7, e8, e9⟩, l, t⟩, o, ct, mk⟩ := h
  have cell : ∀ j, j ≠ a.pend → (s1.setCell a.pend (.dict [])).cell j = s1.cell j := fun j hj => by
    rw [cell_setCell, ite_eq_right hj]
  refine ⟨⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩,
    ⟨g.next, fun j hj hk => (cell j (fun e => hk (by simp [Adr.own, e]))).trans (g.cells j hj hk), g.txns, g.out, g.saves⟩,
    ⟨n', ⟨?_, (cell _ e9).trans e2, ⟨[], cell_same _ _ _, ?_⟩, e4, e5, e6, e7, e8, e9⟩, l, t⟩, fun r' hr => ?_, ct, ?_⟩
  · rw [cell _ e8, e1]
    simp only [Host.put_same]; rfl
  · simp only [Host.put_same]; exact ⟨fun _ => rfl, by simp, fun _ h => absurd h List.not_mem_nil⟩
  · simp only [Host.put_other _ _ _ _ hr]; exact o r' hr
  · simp only [Host.put_same]; exact mk

/-- A function that only adds to the memory, between two methods of the endpoint. -/
theorem PostM.grow0 {k : Nat} {r : Ref} {a : Adr} {n : Nat} {s s1 s2 : St} {w w1 : World} (h : PostM k r a n s w s1 w1)
    (g2 : Grow [] s1 s2) (hw : s2.world = s1.world) : PostM k r a n s w s2 w1 := by
  obtain ⟨f, g, ⟨n', ⟨e1, e2, ⟨kvs, e3, e3'⟩, e4, e5, e6, e7, e8, e9⟩, l, t⟩, o, ct, mk⟩ := h
  have cell : ∀ j, j < s1.next → s2.cell j = s1.cell j := fun j hj => g2.cells j hj (by simp)
  exact ⟨by rw [hw]; exact f, g.trans (g2.mono (by simp)),
    ⟨n', ⟨(cell _ e4).trans e1, (cell _ e5).trans e2, ⟨kvs, (cell _ e6).trans e3, e3'⟩, Nat.lt_of_lt_of_le e4 g2.next,
      Nat.lt_of_lt_of_le e5 g2.next, Nat.lt_of_lt_of_le e6 g2.next, e7, e8, e9⟩, l, by rw [hw]; exact t⟩, o, ct, mk⟩

theorem PostM.setEnv {k : Nat} {r : Ref} {a : Adr} {n : Nat} {s s1 : St} {w w1 : World} (h : PostM k r a n s w s1 w1)
    (e : HEnv) : PostM k r a n s w (s1.setEnv e) w1 := by
  obtain ⟨f, g, ⟨n', ⟨e1, e2, ⟨kvs, e3, e3'⟩, e4, e5, e6, e7, e8, e9⟩, l, t⟩, o, ct, mk⟩ := h
  exact ⟨f, ⟨g.next, g.cells, g.txns, g.out, g.saves⟩, ⟨n', ⟨e1, e2, ⟨kvs, e3, e3'⟩, e4, e5, e6, e7, e8, e9⟩, l, t⟩, o, ct, mk⟩

section
open Lean Elab Tactic Meta

/-- Use a proof `h : Done (EndsL ..) o` about the piece `o` that the evaluation has reached: a loop, a block. `h` may
contain `?_`. The goals: the rest after the piece (`intro x fl L1 s1 w1 h1 q1 k1`); that what the piece leaves after an
exception is what the function must leave, if this is not obvious; those of `h`. -/
def afterPiece (o : Lean.Expr) (h : Term) : TacticM Unit := withMainContext do
  let ty ← mkAppM ``Done #[← mkFreshExprMVar (← mkArrow (← mkAppM ``Prod #[← mkAppM ``Except #[mkConst ``V, ← mkAppM ``Flow #[mkConst ``Obj]], ← mkAppM ``Prod #[← mkAppM ``PyBC.Env #[mkConst ``Obj], mkConst ``St]]) (.sort .zero)), o]
  let (e, gs) ← elabTermWithHoles h ty `piece (allowNaturalHoles := true)
  let e ← instantiateMVars e
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOfArity ``Done 3 do throwError "no evaluation{indentExpr target}"
  let out ← kabstract target.appArg! o
  let F ← Term.exprToSyntax (.lam `out (← inferType o) out .default)
  let hc ← Term.exprToSyntax e
  evalTactic (← `(tactic| focus (
    first
      | refine Done.seq (F := $F) $hc ?_ ?_ ?_
      | refine Done.congr (hm_bind_pure _).symm (Done.seq (F := $F) $hc ?_ ?_ ?_)
      | refine Done.seqL (F := $F) $hc ?_ ?_ ?_
      | refine Done.congr (hm_bind_pure _).symm (Done.seqL (F := $F) $hc ?_ ?_ ?_)
    rotate_left
    · intro _ _ _ _ _ _ hx hE
      first
        | refine ⟨_, rfl, hx, ?_⟩
        | refine ⟨_, _, rfl, hx, ?_⟩
      revert hE
      first
        | exact id
        | exact fun hE => PostM.mono hE (by omega)
        | exact fun hE => PostM.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE (by omega)
        | exact Post.fell
        | exact fun hE => Post.fell (Post.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE)
        | exact fun hE => Fell.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE
        | intro hE
    · intro _ _ _ _
      first
        | exact ⟨_, rfl⟩
        | exact ⟨_, _, rfl⟩)))
  replaceMainGoal ((← getGoals) ++ gs)

/-- The first loop that the evaluation has reached. -/
elab "afterLoop" h:term : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some t := g.find? fun t => t.isAppOf ``Ops.loop && t.getAppNumArgs == 9 && !t.hasLooseBVars
    | throwError "the evaluation has not reached a loop"
  afterPiece t h
end

end BCRun
