import BCRun.Lib3

set_option autoImplicit false

/-!
Statements that do not run straight on: the body of a `with` block, of a `try` statement, of a loop.

`EndsL` is `Ends` for a piece of a function body. Its result is what `evalSs` gives: how the piece ended, the
local variables and the state. `Done (EndsL ..) (evalSs .. L s)` is proved in the same way as a theorem about a
whole function, and `seq` puts the piece in front of the statements behind it.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Part Crypto transaction raise attempt)

/-- `Ends` for a piece of a function body that starts with the local variables `L` in the state `s`. `K` is
what holds if it ends normally or with `return`, `E` if it raises. -/
def EndsL {α : Type} (q : Prop) (txns : List (Nat × Part × World)) (t : HM α) (w : World) (u : Supply)
    (K : α → Flow Obj → PyBC.Env Obj → St → World → Prop) (E : PyBC.Env Obj → St → World → Prop)
    (o : Except V (Flow Obj) × PyBC.Env Obj × St) : Prop :=
  Ends q txns t w u (fun x fl s w' => K x fl o.2.1 s w') (E o.2.1) (o.1, o.2.2)

section
variable {α β B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {g : α → HM β} {w w1 : World}
  {u u1 : Supply} {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}

theorem EndsL.step {γ : Type} {t : HM γ} {g : γ → HM α} {c : γ} {o : Except V (Flow Obj) × PyBC.Env Obj × St}
    (h : Runs q t w u (.ok c) w1 u1) (k : EndsL q txns (g c) w1 u1 K E o) : EndsL q txns (t >>= g) w u K E o :=
  Ends.step h k

theorem EndsL.mono {K' : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E' : PyBC.Env Obj → St → World → Prop}
    {o : Except V (Flow Obj) × PyBC.Env Obj × St} (h : EndsL q txns t w u K E o)
    (hk : ∀ x fl L s w', K x fl L s w' → K' x fl L s w') (he : ∀ L s w', E L s w' → E' L s w') :
    EndsL q txns t w u K' E' o := by
  rcases o with ⟨v | fl, L, s⟩
  · rcases h with ⟨m, qu, x, w', r, e⟩ | h
    · exact .inl ⟨m, qu, x, w', r, he _ _ _ e⟩
    · exact .inr h
  · obtain ⟨m, qu, x, w', r, e⟩ := h
    exact ⟨m, qu, x, w', r, hk _ _ _ _ _ e⟩

/-- The same piece with a weaker statement. -/
theorem Done.weaken {K' : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E' : PyBC.Env Obj → St → World → Prop}
    {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)} (h : Done (EndsL q txns t w u K E) o)
    (hk : ∀ x fl L s w', K x fl L s w' → K' x fl L s w') (he : ∀ L s w', E L s w' → E' L s w') :
    Done (EndsL q txns t w u K' E') o := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, hx, h.mono hk he⟩

variable {K' : β → B → St → World → Prop} {E' : St → World → Prop}

/-- **A piece in front of the rest.** `F` is the rest of the function as a function of what the piece gives;
in a goal it is found by `seq`. The piece ends normally, or with `return`, or it raises, or the process is
lost. -/
theorem Done.seq {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)}
    {F : Option (Except V (Flow Obj) × PyBC.Env Obj × St) → Option (Except V B × St)}
    (h : Done (EndsL q txns t w u K E) o)
    (ok : ∀ x fl L s w1, s.mode = .live → (q → Quiet s.env) → K x fl L s w1 →
      Done (Ends q txns (g x) w1 (supply s.env) K' E') (F (some (.ok fl, L, s))))
    (err : ∀ v L s w1, s.mode = .live → (q → Quiet s.env) → IsExc v → E L s w1 →
      ∃ v', F (some (.error v, L, s)) = some (.error v', s) ∧ IsExc v' ∧ E' s w1)
    (gone : ∀ v L s, s.mode = .dead → ∃ v', F (some (.error v, L, s)) = some (.error v', s)) :
    Done (Ends q txns (t >>= g) w u K' E') (F o) := by
  obtain ⟨⟨v | fl, L, s⟩, rfl, h⟩ := h
  · rcases h with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · obtain ⟨v', hF, hv, he⟩ := err v L s w1 m qu x e
      exact ⟨_, hF, .raises m qu hv (.bind_raised r) he⟩
    · obtain ⟨v', hF⟩ := gone v L s m
      exact ⟨_, hF, .gone m (.bind_died r) e⟩
  · obtain ⟨m, qu, x, w1, r, e⟩ := h
    exact Done.step r (ok x fl L s w1 m qu e)

variable {K2 : β → Flow Obj → PyBC.Env Obj → St → World → Prop} {E2 : PyBC.Env Obj → St → World → Prop}

/-- `Done.seq` inside a piece. -/
theorem Done.seqL {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)}
    {F : Option (Except V (Flow Obj) × PyBC.Env Obj × St) → Option (Except V (Flow Obj) × PyBC.Env Obj × St)}
    (h : Done (EndsL q txns t w u K E) o)
    (ok : ∀ x fl L s w1, s.mode = .live → (q → Quiet s.env) → K x fl L s w1 →
      Done (EndsL q txns (g x) w1 (supply s.env) K2 E2) (F (some (.ok fl, L, s))))
    (err : ∀ v L s w1, s.mode = .live → (q → Quiet s.env) → IsExc v → E L s w1 →
      ∃ v' L', F (some (.error v, L, s)) = some (.error v', L', s) ∧ IsExc v' ∧ E2 L' s w1)
    (gone : ∀ v L s, s.mode = .dead → ∃ v' L', F (some (.error v, L, s)) = some (.error v', L', s)) :
    Done (EndsL q txns (t >>= g) w u K2 E2) (F o) := by
  obtain ⟨⟨v | fl, L, s⟩, rfl, h⟩ := h
  · rcases h with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · obtain ⟨v', L', hF, hv, he⟩ := err v L s w1 m qu x e
      exact ⟨_, hF, Ends.raises m qu hv (.bind_raised r) he⟩
    · obtain ⟨v', L', hF⟩ := gone v L s m
      exact ⟨_, hF, Ends.gone m (.bind_died r) e⟩
  · obtain ⟨m, qu, x, w1, r, e⟩ := h
    obtain ⟨o, ho, k⟩ := ok x fl L s w1 m qu e
    exact ⟨o, ho, k.step r⟩
end

/-- A call of a captured function inside a piece. `hc` is its raw theorem, `F` what the piece does with the result. The
run of the translated callee is the last hypothesis of `ok`. -/
theorem Done.calleeL {α β A : Type} {q : Prop} {txns txns' : List (Nat × Part × World)} {t : HM α} {g : α → HM β}
    {w : World} {u u' : Supply} {K : β → Flow Obj → PyBC.Env Obj → St → World → Prop}
    {E : PyBC.Env Obj → St → World → Prop} {Kc : α → A → St → World → Prop} {Ec : St → World → Prop}
    {c : Except V A × St} {F : Except V A × St → Option (Except V (Flow Obj) × PyBC.Env Obj × St)}
    (hc : Ends q txns' t w u' Kc Ec c) (hx : txns' = txns) (hu : u' = u)
    (ok : ∀ v s1 x w1, s1.mode = .live → (q → Quiet s1.env) → Kc x v s1 w1 → Runs q t w u (.ok x) w1 (supply s1.env) →
      Done (EndsL q txns (g x) w1 (supply s1.env) K E) (F (.ok v, s1)))
    (err : ∀ v s1 w1, s1.mode = .live → (q → Quiet s1.env) → IsExc v → Ec s1 w1 →
      ∃ v' L', F (.error v, s1) = some (.error v', L', s1) ∧ IsExc v' ∧ E L' s1 w1)
    (gone : ∀ v s1, s1.mode = .dead → ∃ v' L', F (.error v, s1) = some (.error v', L', s1)) :
    Done (EndsL q txns (t >>= g) w u K E) (F c) := by
  subst hx hu
  rcases c with ⟨v | v, s1⟩
  · rcases hc with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · obtain ⟨v', L', hF, hv, he⟩ := err v s1 w1 m qu x e
      exact ⟨_, hF, Ends.raises m qu hv (.bind_raised r) he⟩
    · obtain ⟨v', L', hF⟩ := gone v s1 m
      exact ⟨_, hF, Ends.gone m (.bind_died r) e⟩
  · obtain ⟨m, qu, x, w1, r, e⟩ := hc
    obtain ⟨o, ho, k⟩ := ok v s1 x w1 m qu e r
    exact ⟨o, ho, k.step r⟩

theorem Done.congrL {α : Type} {q : Prop} {txns : List (Nat × Part × World)} {t t' : HM α} {w : World} {u : Supply}
    {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}
    {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)} (h : t = t') (k : Done (EndsL q txns t' w u K E) o) :
    Done (EndsL q txns t w u K E) o := h ▸ k

/-! ### `with transaction(db):` -/

theorem Files.restoreBoth {a0 w0 a w : World} (p : Part) (h0 : Files a0 w0) (h : Files a w) :
    Files (p.restore a0 a) (p.restore w0 w) := by
  cases p <;> exact ⟨by simp [Part.restore, h.store, h0.store], by simp [Part.restore, h.anchor],
    by simp [Part.restore, h.staged, h0.staged], by simp [Part.restore, h.stagedAnchor],
    by simp [Part.restore, h.policy, h0.policy], by simp [Part.restore, h.site, h0.site]⟩

/-- Rolling back uses the files of the old state only. -/
theorem Files.restore_eq {a0 w0 : World} (p : Part) (h0 : Files a0 w0) (w : World) :
    p.restore a0 w = p.restore w0 w := by
  cases p <;> simp [Part.restore, h0.store, h0.staged, h0.policy, h0.site]

theorem undone_cons (i : Nat) (p : Part) (w v : World) (l : List (Nat × Part × World)) :
    undone ((i, p, w) :: l) v = undone l (p.restore w v) := rfl

/-- The state in which the body of a transaction on the connection `i` starts. -/
@[bc] def beginSt (i : Nat) (p : Part) (e : HEnv) (s : St) : St := (s.setEnv e).setTxns ((i, p, s.world) :: s.txns)

/-- How a transaction ends that does not end normally. `s2`, `w2`: what the body has left, if it has begun. -/
inductive Aborted (i : Nat) (p : Part) (s : St) (w : World) (E : St → World → Prop) (K : St → World → Prop)
    (s3 : St) (w3 : World) : Prop
  /-- it has not begun -/
  | never (e : HEnv) (hs : s3 = s.setEnv e) (hw : w3 = w)
  /-- the body has raised, or the commit was refused: the files are as before -/
  | back (e : HEnv) (s2 : St) (w2 : World) (h : E s2 w2 ∨ K s2 w2)
      (hs : s3 = ((s2.setEnv e).setWorld (p.restore s.world s2.world)).setTxns s.txns) (hw : w3 = p.restore w w2)
  /-- the commit has happened and raised after that -/
  | late (e : HEnv) (s2 : St) (h : K s2 w3) (hs : s3 = (s2.setEnv e).setTxns s.txns)

section
variable {α : Type} {q : Prop} {C : Crypto} {run : Runner} {fn : Fn} {y : Yield} {k : Nat} {sc : Scope} {cl : Expr}
  {cur : Option V} {L : PyBC.Env Obj} {body : SM Obj St (Flow Obj)} {t : HM α} {s : St} {w : World} {i n : Nat} {p : Part}
  {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}

/-- **`with transaction(db): body`.** The body runs from `beginSt`, with one open transaction more. Behind the
block the transaction is committed; if the body or the commit raises, see `Aborted`. -/
theorem txn_with (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (hi : s.cell i = some (.conn p true n)) (ht : s.txns.lookup i = none)
    (hc : (evalE (prims C run fn y) k sc cl).val L cur s = some (.ok (.obj (.txn i)), s))
    (hb : ∀ e, (q → Quiet e) → supply e = supply s.env →
      Done (EndsL q ((i, p, s.world) :: s.txns) t w (supply e)
        (fun o fl L' s2 w2 => (s2.txns = (i, p, s.world) :: s.txns ∧ Files s2.world w2) ∧ K o fl L' s2 w2)
        (fun L' s2 w2 => (s2.txns = (i, p, s.world) :: s.txns ∧ Files s2.world w2) ∧ E L' s2 w2))
        (body L (beginSt i p e s))) :
    Done (EndsL q s.txns (transaction p t) w (supply s.env)
        (fun o fl L' s3 w3 => Files s3.world w3 ∧ ∃ e s2, K o fl L' s2 w3 ∧ s3 = (s2.setEnv e).setTxns s.txns)
        (fun L' s3 w3 => Files s3.world w3 ∧
          Aborted i p s w (E L') (fun s2 w2 => ∃ o fl, K o fl L' s2 w2) s3 w3))
      (evalWith (prims C run fn y) k sc (.cons cl .absent .nil) body cur L s) := by
  rw [with_one, hc]
  ev [h, hi, ht]
  by_cases x1 : s.env.fault.1 = .none
  rotate_left
  · have bad := broken_of x1
    rcases reading_bad .SqlOperational _ s x1 with c | c <;> rw [c] <;> ev []
    · exact Ends.refused bad hq rfl h (isExc _ _) (fun nq => .begin_refused nq) ⟨f, .never _ rfl rfl⟩
    · exact Ends.lost bad hq rfl rfl (fun nq => .begin_lost nq) f.undone
  ev [x1]
  obtain ⟨⟨r2, L2, s2⟩, hbody, h2⟩ := hb _ (fun y => (fine_of _).quiet (hq y)) (fine_of _).supply
  unfold beginSt at hbody
  rw [hbody]
  rw [(fine_of s.env).supply] at h2
  have hd : ((i, p, s.world) :: s.txns).filter (·.1 ≠ i) = s.txns := filter_txns ht
  rcases r2 with v | fl
  · rcases h2 with ⟨m2, q2, xv, w2, hr, ⟨tx, f2⟩, he⟩ | ⟨m2, w2, hr, f2⟩
    · -- the body has raised
      ev [show s2.mode = .live from m2, show s2.txns = _ from tx, hd]
      exact Ends.raises m2 q2 xv (.rollback hr) ⟨f.restoreBoth p f2, .back s2.env s2 w2 (.inl he) rfl rfl⟩
    · have nl : s2.mode ≠ .live := by rw [show s2.mode = .dead from m2]; exact fun x => nomatch x
      have ng : ∀ {A : Type} (k : St → Except V A × St), gate k s2 = (.error haltV, s2) := fun k => by
        unfold gate; split
        · rename_i z; exact absurd z nl
        · rfl
      ev [ng]
      refine Ends.gone m2 (.lost_inside hr) ?_
      rw [undone_cons, f.restore_eq p] at f2
      exact f2
  · obtain ⟨m2, q2, o, w2, hr, ⟨tx, f2⟩, hk⟩ := h2
    have hl : s2.txns.lookup i = some (p, s.world) := by
      rw [show s2.txns = _ from tx]; exact lookup_txn _ _ _
    ev [show s2.mode = .live from m2]
    rcases commit_cases hl with c | ⟨bad, c | c | c | c⟩ <;> rw [c]
    · ev [dropTxn, show s2.txns = _ from tx, hd]
      refine Ends.returns m2 (fun y => (fine_of _).quiet (q2 y)) ?_ ⟨f2, _, s2, hk, rfl⟩
      show Runs q _ w _ _ w2 (supply s2.env.fault.2)
      rw [(fine_of s2.env).supply]
      exact .commit hr
    · ev [show s2.txns = _ from tx, hd]
      exact Ends.refusedAt bad q2 m2 (isExc _ _) (fun nq => (Runs.commit_with hr nq).1)
        ⟨f.restoreBoth p f2, .back _ s2 w2 (.inr ⟨o, fl, hk⟩) rfl rfl⟩
    · ev [dropTxn, show s2.txns = _ from tx, hd]
      exact Ends.refusedAt bad q2 m2 (isExc _ _) (fun nq => (Runs.commit_with hr nq).2.1)
        ⟨f2, .late _ s2 ⟨o, fl, hk⟩ rfl⟩
    · refine ⟨_, rfl, Ends.lostAt bad q2 rfl (fun nq => (Runs.commit_with hr nq).2.2.1) ?_⟩
      show Files (undone s2.txns s2.world) _
      rw [show s2.txns = _ from tx, undone_cons]
      exact (f.restoreBoth p f2).undone
    · refine ⟨_, rfl, Ends.lostAt bad q2 rfl (fun nq => (Runs.commit_with hr nq).2.2.2) ?_⟩
      show Files (undone (s2.txns.filter (·.1 ≠ i)) s2.world) _
      rw [show s2.txns = _ from tx, hd]
      exact f2.undone
end

/-! ### `try` -/

section
variable {α : Type} {q : Prop} {txns : List (Nat × Part × World)} {w : World} {u : Supply}
  {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E E' : PyBC.Env Obj → St → World → Prop}
  {h : V → PyBC.Env Obj → St → RS (Flow Obj)} {els : PyBC.Env Obj → St → RS (Flow Obj)} {o : RS (Flow Obj)}

/-- **`try: t` with `except BaseException: z; raise`.** `hh` is about the handler, which always raises. `hels`:
there is no `else`. `hgone`: the handler does nothing in a lost process. -/
theorem try_cleanup {t : HM α} {z : HM Unit} {K' : α → Flow Obj → PyBC.Env Obj → St → World → Prop}
    (hb : Done (EndsL q txns t w u K E) o)
    (hh : ∀ v L s w1, s.mode = .live → (q → Quiet s.env) → IsExc v → E L s w1 →
      Done (EndsL q txns (z >>= fun _ => (raise : HM α)) w1 (supply s.env) K' E') (h v L s))
    (hk : ∀ x fl L s w1, K x fl L s w1 → K' x fl L s w1)
    (hels : ∀ L s, els L s = some (.ok .go, L, s))
    (hgone : ∀ v L s, s.mode = .dead → ∃ v' L', h v L s = some (.error v', L', s)) :
    Done (EndsL q txns (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.cleanup t z) w u K' E')
      (tryS h els o) := by
  obtain ⟨⟨v | fl, L, s⟩, rfl, hb⟩ := hb
  · rcases hb with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · obtain ⟨⟨v' | fl, L', s'⟩, ho, k⟩ := hh v L s w1 m qu x e
      · refine ⟨_, ho, ?_⟩
        rcases k with ⟨m, qu, x, w2, r2, e2⟩ | ⟨m, w2, r2, e2⟩
        · exact .inl ⟨m, qu, x, w2, .cleanup_then r r2, e2⟩
        · exact .inr ⟨m, w2, .cleanup_then r r2, e2⟩
      · refine ⟨_, ho, ?_⟩
        obtain ⟨m, qu, x, w2, r2, e2⟩ := k
        exact ⟨m, qu, x, w2, .cleanup_then r r2, e2⟩
    · obtain ⟨v', L', ho⟩ := hgone v L s m
      exact ⟨_, ho, .inr ⟨m, w1, .cleanup_died r, e⟩⟩
  · obtain ⟨m, qu, x, w1, r, e⟩ := hb
    cases fl with
    | go => exact ⟨_, hels L s, m, qu, x, w1, .cleanup_ok r, hk _ _ _ _ _ e⟩
    | ret v => exact ⟨_, rfl, m, qu, x, w1, .cleanup_ok r, hk _ _ _ _ _ e⟩

/-- **`try: t` with `except Exception as x: ..`.** The translation goes on with `true` or `false`. -/
theorem try_attempt {t : HM Unit} {K : Unit → Flow Obj → PyBC.Env Obj → St → World → Prop}
    {K' : Bool → Flow Obj → PyBC.Env Obj → St → World → Prop}
    (hb : Done (EndsL q txns t w u K E) o)
    (hok : ∀ fl L s w1, s.mode = .live → (q → Quiet s.env) → K () fl L s w1 →
      Done (EndsL q txns (pure true : HM Bool) w1 (supply s.env) K' E') (tryS h els (some (.ok fl, L, s))))
    (hh : ∀ v L s w1, s.mode = .live → (q → Quiet s.env) → IsExc v → E L s w1 →
      Done (EndsL q txns (pure false : HM Bool) w1 (supply s.env) K' E') (h v L s))
    (hgone : ∀ v L s, s.mode = .dead → ∃ v' L', h v L s = some (.error v', L', s)) :
    Done (EndsL q txns (attempt t) w u K' E') (tryS h els o) := by
  have glue : ∀ {b : Bool} {w1 : World} {s1 : St}, Runs q (attempt t) w u (.ok b) w1 (supply s1.env) →
      ∀ {o'}, Done (EndsL q txns (pure b : HM Bool) w1 (supply s1.env) K' E') o' →
      Done (EndsL q txns (attempt t) w u K' E') o' := by
    intro b w1 s1 r o' ⟨x, hx, k⟩
    refine ⟨x, hx, ?_⟩
    have := EndsL.step (g := fun b => (pure b : HM Bool)) r k
    exact (hm_bind_pure (attempt t)) ▸ this
  obtain ⟨⟨v | fl, L, s⟩, rfl, hb⟩ := hb
  · rcases hb with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · exact glue (.attempt_raised r) (hh v L s w1 m qu x e)
    · obtain ⟨v', L', ho⟩ := hgone v L s m
      exact ⟨_, ho, .inr ⟨m, w1, .attempt_died r, e⟩⟩
  · obtain ⟨m, qu, x, w1, r, e⟩ := hb
    exact glue (.attempt_ok r) (hok fl L s w1 m qu e)
end

section
open Lean Elab Tactic Meta

/-- Beta reduction of the goal. -/
elab "beta_target" : tactic => liftMetaTactic fun g => do
  return [← g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))]

/-- `callee` of `Lib3` inside a piece (`EndsL`). The run of the translated callee is the last hypothesis. -/
elab "calleeL" h:term : tactic => withMainContext do
  let e ← Tactic.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let c := (← instantiateMVars (← inferType e)).appArg!
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOfArity ``Done 3 do throwError "no evaluation{indentExpr target}"
  let out ← kabstract target.appArg! c
  unless out.hasLooseBVars do throwError "the evaluation has not reached the call{indentExpr c}"
  let F ← Term.exprToSyntax (.lam `out (← inferType c) out .default)
  let hc ← Term.exprToSyntax e
  evalTactic (← `(tactic| focus (
    first
      | refine Done.calleeL (F := $F) $hc ?_ ?_ ?_ ?_ ?_
      | refine Done.congrL (hm_bind_pure _).symm (Done.calleeL (F := $F) $hc ?_ ?_ ?_ ?_ ?_)
    all_goals beta_target
    · first | rfl | assumption | exact Grow.txns (PostM.grow ‹PostM _ _ _ _ _ _ _ _›)
    · left
    rotate_left
    · intro _ _ _ _ _ hx hE
      refine ⟨_, _, rfl, hx, ?_⟩
      revert hE
      first
        | exact id
        | exact fun hE => PostM.mono hE (by omega)
        | exact fun hE => PostM.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE (by omega)
        | exact Post.fell
        | exact fun hE => Post.fell (Post.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE)
        | exact fun hE => Fell.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE
        | (intro ⟨hs, hw⟩; subst hs hw; posts ‹Files _ _›)
        | intro hE
    · intro _ _ _; exact ⟨_, _, rfl⟩)))

/-- `piece h`: the evaluation has stopped before a statement that is no straight line (`with`, `try`), and `h` proves
`Done (EndsL ..)` of it. `h` may contain `?_`. The goals: those of `h`, the rest of the function behind the
piece, and that what the piece leaves after an exception is what the function must leave. -/
elab "piece" h:term : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some t := g.find? fun t =>
      (t.isAppOfArity ``evalWith 10 || t.isAppOfArity ``tryS 3) && !t.hasLooseBVars
    | throwError "no piece is to be decided"
  -- the first operation of the translation is the one of the piece
  let some goal := g.find? fun t => t.isAppOf ``Ends || t.isAppOf ``EndsL
    | throwError "the goal is not about `Ends`"
  let args := goal.getAppArgs
  let k := if goal.isAppOf ``Ends then 2 else 1
  let run ← whnfR args[k + 2]!
  let run := if run.isAppOfArity ``Bind.bind 6 then run.getArg! 4 else run
  let p ← mkAppM ``EndsL #[args[k]!, args[k + 1]!, run, args[k + 3]!, args[k + 4]!]
  let (ks, _, _) ← forallMetaBoundedTelescope (← inferType p) 2
  let ty ← mkAppM ``Done #[mkAppN p ks, t]
  let (e, gs) ← elabTermWithHoles h ty `piece (allowNaturalHoles := true)
  let e ← instantiateMVars e
  let g ← getMainGoal
  let g ← g.assert `hpiece (← instantiateMVars (← inferType e)) e
  let (_, g) ← g.intro `hpiece
  replaceMainGoal (gs ++ [g])
  let some out := (← instantiateMVars (← g.getType)).consumeMData.getAppArgs.back?
    | throwError "the goal is not `Done`"
  let f := .lam `o (← inferType t) (← kabstract (← instantiateMVars out) t) .default
  let f ← Term.exprToSyntax f
  let hp := mkIdent `hpiece
  for _ in gs do evalTactic (← `(tactic| rotate_left))
  evalTactic (← `(tactic| focus (
    first
      | refine Done.seq (F := $f) $hp ?_ ?_ ?_
      | refine Done.congr (hm_bind_pure _).symm (Done.seq (F := $f) $hp ?_ ?_ ?_)
      | refine Done.seqL (F := $f) $hp ?_ ?_ ?_
      | refine Done.congr (hm_bind_pure _).symm (Done.seqL (F := $f) $hp ?_ ?_ ?_)
    all_goals clear $hp
    all_goals beta_target
    rotate_left
    · intro _ _ _ _ _ _ hx hE
      refine ⟨_, rfl, hx, ?_⟩
      revert hE
      first
        | exact id
        | exact fun hE => PostM.mono hE (by omega)
        | exact fun hE => PostM.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE (by omega)
        | intro hE
    · intro _ _ _ _; exact ⟨_, rfl⟩)))
  for _ in gs do evalTactic (← `(tactic| rotate_right))
end

end BCRun
