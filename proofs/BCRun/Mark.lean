import BCRun.Step
import BCRun.Rules

set_option autoImplicit false

/-!
Stops on the way through a long function.

The state of the machine is a term that grows with every operation. `here s2 hs` gives it a name, `there w2 hw` the
world of the translation. After that one states what is known about them (`Post`, the store, the environment), proves it
with `subst hs hw`, and goes on as from the beginning of a function.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Part Store Handle Material put setAttr)

section
open Lean Elab Tactic Meta

/-- See `shared`. -/
structure _root_.BCRun.Shared (T : Prop) : Prop where
  out : T
/-- A lemma whose statement is found by its first use: `apply shared; rotate_left; intro tail`, and in every branch
that comes to the same point `revert ..; exact tail.out`. The goal that is left is the statement. -/
theorem _root_.BCRun.shared {T G : Prop} (t : T) (m : Shared T → G) : G := m ⟨t⟩

/-- Is this a state that is written out? -/
def isWritten (t : Lean.Expr) : Bool :=
  ([``St.setEnv, ``St.setWorld, ``St.alloc, ``St.setTxns, ``St.setOut, ``St.setMode].any (t.isAppOfArity · 2) ||
    t.isAppOfArity ``St.setCell 3) && !t.hasLooseBVars

/-- `goal[t]` becomes `∀ z, t = z → goal[z]`, with new names for `z` and the equation. -/
def nameTerm (g : MVarId) (t abs : Lean.Expr) (z h : TSyntax `ident) : TacticM Unit := g.withContext do
  let ty ← inferType t
  let new ← withLocalDeclD z.getId ty fun x => do
    withLocalDeclD h.getId (← mkEq t x) fun e => mkForallFVars #[x, e] (abs.instantiate1 x)
  let m ← mkFreshExprSyntheticOpaqueMVar new (← g.getTag)
  g.assign (mkApp2 m t (← mkEqRefl t))
  let (_, m) ← m.mvarId!.introNP 2
  replaceMainGoal [m]

/-- Name the present state of the machine. -/
elab "here" z:ident h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  let some out := goal.getAppArgs.back? | throwError "no evaluation"
  let some t := out.find? isWritten | throwError "the state is not written out"
  let out' ← kabstract out t
  nameTerm g t (.app goal.appFn! out') z h

/-- Name the present world of the translation. -/
elab "there" z:ident h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  let some e := goal.find? fun t => t.isAppOfArity ``Ends 9 || t.isAppOfArity ``EndsL 8
    | throwError "the goal is not about `Ends`"
  let args := e.getAppArgs
  let i := if e.isAppOf ``Ends then 5 else 4
  let w := args[i]!
  let e' := mkAppN e.getAppFn (args.set! i (.bvar 0))
  let goal' := goal.replace fun t => if t == e then some e' else none
  nameTerm g w goal' z h
end

section
variable {β B : Type} {q : Prop} {txns : List (Nat × Part × World)} {g : Unit → HM β} {w : World} {u : Supply}
  {K : β → B → St → World → Prop} {E : St → World → Prop}
@[bc] theorem ends_setAttr (r : Ref) (f : Handle → Handle) :
    (Ends q txns (setAttr r f >>= g) w u K E : Except V B × St → Prop) =
      Ends q txns (g ()) {w with handle := put w.handle r (f (w.handle r))} u K E := ends_at fun _ => rfl
end

/-- The endpoint after a change of its three cells, written out. -/
theorem PostM.make {c : Nat} {r : Ref} {a : Adr} {n n' : Nat} {s s' : St} {w w' : World} (f : Files s'.world w')
    (e : Ep s' w' r a n') (cells : ∀ i, i < s.next → i ≠ a.obj → i ≠ a.db → i ≠ a.pend → s'.cell i = s.cell i)
    (le : n ≤ n') (same : n' = n → s'.world.store r = s.world.store r) (next : s.next ≤ s'.next)
    (txns : s'.txns = s.txns) (out : s'.out = s.out) (saves : s'.saves = s.saves)
    (others : ∀ r', r' ≠ r → w'.handle r' = w.handle r') (ctl : w'.ctl = w.ctl)
    (mark : (w'.handle r).mark ≤ (w.handle r).mark + c) : PostM c r a n s w s' w' := by
  refine ⟨f, ⟨next, fun i h k => ?_, txns, out, by rw [saves]; exact List.suffix_rfl⟩, ⟨n', e, le, same⟩, others, ctl, mark⟩
  simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false, not_or] at k
  exact cells i h k.1 k.2.1 k.2.2

attribute [bc] Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_other

@[bc] theorem epFields_pending (r : Ref) (h : Handle) (a : Adr) (p : List (Nat × Material)) :
    epFields r {h with pending := p} a = epFields r h a := rfl

theorem Files.withHandle {a w : World} (h : Files a w) (hd : Ref → Handle) : Files a {w with handle := hd} :=
  ⟨h.store, h.anchor, h.staged, h.stagedAnchor, h.policy, h.site⟩

/-- A statement that changes nothing (`CREATE TABLE IF NOT EXISTS`). -/
@[bc] theorem putStore_self {w : World} {r : Ref} {x : Store} (h : w.store r = some x) : putStore w (.store r) x = w := by
  unfold putStore
  dsimp only
  rw [← h, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_self]
/-- `Files.putStore` for a statement that changes nothing. -/
theorem Files.putSame {a w : World} {r : Ref} {x : Store} (h : Files a w) (hx : a.store r = some x) :
    Files a {w with store := put a.store r (some x)} := by
  rw [← hx, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_self]
  exact ⟨rfl, h.anchor, h.staged, h.stagedAnchor, h.policy, h.site⟩
attribute [bc] Nat.add_zero List.length_nil

/-- A statement about no row changes nothing. -/
theorem hits_zero {β : Type} {t : List (Nat × β)} {i : Nat} (h : hits t i = 0) :
    Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.dictPop t i = t := by
  unfold hits at h
  unfold Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.dictPop
  refine List.filter_eq_self.mpr fun x hx => decide_eq_true fun e => ?_
  have := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero h) x hx
  simp [e] at this

/-- **What is known at a stop** in a method of the endpoint `r` that began in `s`, `w`: the process runs, the
random values `u` are left, `PostM c` holds so far, `m` is the present change count and `x` the present store. -/
structure Stop (q : Prop) (u : Supply) (c : Nat) (r : Ref) (a : Adr) (n : Nat) (s : St) (w : World) (s2 : St) (w2 : World)
    (m : Nat) (x : Store) : Prop where
  live : s2.mode = .live
  quiet : q → Quiet s2.env
  env : supply s2.env = u
  post : PostM c r a n s w s2 w2
  conn : s2.cell a.db = some (.conn (.store r) true m)
  store : s2.world.store r = some x

theorem PostM.at {c : Nat} {r : Ref} {a : Adr} {n m : Nat} {s s2 : St} {w w2 : World} (p : PostM c r a n s w s2 w2)
    (h : s2.cell a.db = some (.conn (.store r) true m)) : Ep s2 w2 r a m := by
  obtain ⟨n', e, _⟩ := p.ep
  have := e.conn.symm.trans h
  simp only [Option.some.injEq, Cell.conn.injEq] at this
  rw [← this.2.2]; exact e

set_option hygiene false in
/-- Go on from a stop: the facts about the state `s2` and the world `w2` come into the context as `m2` (live), `q2`, `u2`
(environment), `p2` (`PostM`), `hw2` (store), `e2` (`Ep`), `f2`, `fs2` (files) and the cells. -/
macro "resume" k:ident : tactic => `(tactic| (
  obtain ⟨m2, q2, u2, p2, ec2, hw2⟩ := $k
  have e2 := PostM.at p2 ec2
  have f2 := PostM.files p2
  have fs2 := Files.store f2
  have eo2 := Ep.obj e2
  have lo2 := Ep.obj_lt e2
  have ld2 := Ep.db_lt e2
  have lp2 := Ep.pend_lt e2
  have no2 := Ep.obj_db e2
  have np2 := Ep.obj_pend e2
  have nd2 := Ep.db_pend e2
  have no2' := Ne.symm no2
  have np2' := Ne.symm np2
  have nd2' := Ne.symm nd2
  rw [← Grow.txns (PostM.grow p2)]))

set_option hygiene false in
/-- Forget the state of the last `resume`, after the next stop is stated. -/
macro "leave" : tactic => `(tactic| (
  rw [Grow.txns (PostM.grow p2)]
  clear m2 q2 u2 hw2 ec2 fs2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
  clear e2 f2 p2))

/-- `Stop` where nothing is said about the store, for instance after a call of another method. -/
structure Rest (q : Prop) (u : Supply) (c : Nat) (r : Ref) (a : Adr) (n : Nat) (s : St) (w : World) (s2 : St) (w2 : World) : Prop where
  live : s2.mode = .live
  quiet : q → Quiet s2.env
  env : supply s2.env = u
  post : PostM c r a n s w s2 w2

set_option hygiene false in
/-- `resume` for `Rest`. The change count is `n2`. -/
macro "proceed" k:term : tactic => `(tactic| (
  obtain ⟨m2, q2, u2, p2⟩ := (show Rest _ _ _ _ _ _ _ _ _ _ from $k)
  obtain ⟨n2, e2, ln2, -⟩ := PostM.ep p2
  have f2 := PostM.files p2
  have fs2 := Files.store f2
  have eo2 := Ep.obj e2
  have ec2 := Ep.conn e2
  have lo2 := Ep.obj_lt e2
  have ld2 := Ep.db_lt e2
  have lp2 := Ep.pend_lt e2
  have no2 := Ep.obj_db e2
  have np2 := Ep.obj_pend e2
  have nd2 := Ep.db_pend e2
  have no2' := Ne.symm no2
  have np2' := Ne.symm np2
  have nd2' := Ne.symm nd2
  rw [← Grow.txns (PostM.grow p2)]))

set_option hygiene false in
/-- `leave` for `proceed`. -/
macro "depart" : tactic => `(tactic| (
  rw [Grow.txns (PostM.grow p2)]
  first | clear fs2 | skip
  clear m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
  clear e2 f2 p2 ln2))

/-- The stop after a call of a method: `p` is what the method has left, `h` the last stop. -/
theorem Rest.call {q : Prop} {u : Supply} {c c1 c2 : Nat} {r : Ref} {a : Adr} {n m : Nat} {s s1 s2 : St} {w w1 w2 : World}
    (h : PostM c1 r a n s w s1 w1) (e : Ep s1 w1 r a m) (live : s2.mode = .live) (quiet : q → Quiet s2.env)
    (env : supply s2.env = u) (p : PostM c2 r a m s1 w1 s2 w2) (hc : c1 + c2 ≤ c) :
    Rest q u c r a n s w s2 w2 := ⟨live, quiet, env, PostM.next h e p hc⟩

/-- The cells of the endpoint and their addresses as facts for `go`. -/
macro "parts" e:term:max : tactic => `(tactic| (
  have := Ep.obj $e
  have := Ep.conn $e
  have := Ep.obj_lt $e
  have := Ep.db_lt $e
  have := Ep.pend_lt $e
  have := Ep.obj_db $e
  have := Ep.obj_pend $e
  have := Ep.db_pend $e
  have := Ne.symm (Ep.obj_db $e)
  have := Ne.symm (Ep.obj_pend $e)
  have := Ne.symm (Ep.db_pend $e)))

/-- Two records differ if a part of them does. -/
theorem some_ne {A B : Type} (g : A → B) {x y : A} (h : g x ≠ g y) : ¬some x = some y := fun e =>
  h (by injection e with e; rw [e])

/-- `PostM` for a written-out state in which the dictionary `pending` has changed. `m` is the change count, `k` compares the files, `p` is the
new `Pending`, `e` the old `Ep`. The parts of `e` are in the context. -/
macro "marks" e:term "," m:term "," k:term "," p:term : tactic => `(tactic| (
  refine PostM.make (n' := $m) $k ⟨?_, ?_, ⟨_, ?_, by first | exact $p | (simp only [bc]; exact $p)⟩, ?_, ?_, ?_, Ep.obj_db $e, Ep.obj_pend $e, Ep.db_pend $e⟩
    (fun i ha hb hc hd => ?_) ?_ ?_ ?_ ?_ ?_ ?_ (fun r' ha => ?_) ?_ ?_
  all_goals first
    | rfl
    | omega
    | (simp only [bc, *]; done)
    | (simp only [bc, *]; omega)
    | (intro ha; omega)
    | (simp only [bc]; omega)))

/-! ### Operations on files outside a transaction -/

theorem durably_split {act : World → Except Cls World} {s : St} {w' : World} (h : act s.world = .ok w') :
    (∃ e, durably act s = (.ok noneV, (s.setEnv e).setWorld w') ∧ Fine s.env e) ∨
    (∃ e, durably act s = (.error (excV .OSError), s.setEnv e) ∧ Broken s.env e) ∨
    (∃ e, durably act s = (.error (excV .OSError), (s.setEnv e).setWorld w') ∧ Broken s.env e) ∨
    (∃ e, durably act s = (.error haltV, (s.setEnv e).die) ∧ Broken s.env e) ∨
    ∃ e, durably act s = (.error haltV, ((s.setEnv e).setWorld w').die) ∧ Broken s.env e := by
  unfold durably
  rcases tick_cases s with ⟨e, ht, q⟩ | ⟨x, e, hx, ht, q⟩
  · rw [ht]; exact .inl ⟨e, by dsimp only; rw [show act (s.setEnv e).world = _ from h], q⟩
  · rw [ht]
    cases x with
    | none => exact absurd rfl hx
    | refuse => exact .inr (.inl ⟨e, rfl, q⟩)
    | late => exact .inr (.inr (.inl ⟨e, by dsimp only; rw [show act (s.setEnv e).world = _ from h]; rfl, q⟩))
    | die => exact .inr (.inr (.inr (.inl ⟨e, rfl, q⟩)))
    | dieLate => exact .inr (.inr (.inr (.inr ⟨e, by dsimp only; rw [show act (s.setEnv e).world = _ from h], q⟩)))

section
open Lean Elab Tactic Meta

/-- `disk` for `durably`; `h : act s.world = .ok w'`. -/
elab "durable" e:ident he:ident h:term : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some t := g.find? fun t => t.isAppOfArity ``durably 2 && !t.hasLooseBVars
    | throwError "no operation on a file is to be decided"
  let act ← Term.exprToSyntax (t.getArg! 0)
  let s ← Term.exprToSyntax (t.getArg! 1)
  evalTactic (← `(tactic| rcases (durably_split (act := $act) (s := $s) $h) with ⟨$e, hstep, $he⟩ | ⟨$e, hstep, $he⟩ |
      ⟨$e, hstep, $he⟩ | ⟨$e, hstep, $he⟩ | ⟨$e, hstep, $he⟩ <;> rw [hstep] <;> clear hstep))
end

/-- `op` for an operation on a file against `durable`. `h`: its effect; `k`: the files are the same behind it. -/
macro "opDurable" e:ident h:term:max k:term : tactic => `(tactic| focus (
  durable $e he $h
  rotate_left
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) ‹_› (isExc _ _)
        (fun nq => by first | exact Runs.bind_raised (Runs.durable_refused nq) | exact Runs.durable_refused nq)
        (by posts ‹Files _ _›)
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) ‹_› (isExc _ _)
        (fun nq => by first | exact Runs.bind_raised (Runs.durable_late nq) | exact Runs.durable_late nq)
        (by posts $k)
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl
        (fun nq => by first | exact Runs.bind_died (Runs.durable_lost nq) | exact Runs.durable_lost nq)
        (Files.undone ‹Files _ _›)
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl
        (fun nq => by first | exact Runs.bind_died (Runs.durable_lostLate nq) | exact Runs.durable_lostLate nq)
        (Files.undone $k)
  try simp only [bc] at he
  have hue := he.supply
  have hqe := he.next ‹_›
  clear he))

/-- `op` for a look at a file where the translation has the change of the file as its next operation (`durable`). -/
macro "opFile" e:ident : tactic => `(tactic| focus (
  disk $e he
  rotate_left
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) ‹_› (isExc _ _)
        (fun nq => by first | exact Runs.bind_raised (Runs.durable_refused nq) | exact Runs.durable_refused nq)
        (by posts ‹Files _ _›)
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl
        (fun nq => by first | exact Runs.bind_died (Runs.durable_lost nq) | exact Runs.durable_lost nq)
        (Files.undone ‹Files _ _›)
  try simp only [bc] at he
  have hue := he.supply
  have hqe := he.next ‹_›
  clear he))

section
variable {a w : World}
theorem Files.dropStore (h : Files a w) (p : Ref) :
    Files {a with staged := put a.staged p none} {w with staged := put w.staged p none} :=
  ⟨h.store, h.anchor, by simp only [h.staged], h.stagedAnchor, h.policy, h.site⟩
theorem Files.dropAnchor (h : Files a w) (p : Ref) :
    Files {a with stagedAnchor := put a.stagedAnchor p none} {w with stagedAnchor := put w.stagedAnchor p none} :=
  ⟨h.store, h.anchor, h.staged, by simp only [h.stagedAnchor], h.policy, h.site⟩
theorem unlink_store {p : Ref} {z : Option Store} (h : w.staged p = some z) :
    unlinkFile (.store p true) w = .ok {w with staged := put w.staged p none} := by
  unfold unlinkFile; dsimp only; rw [h]; rfl
theorem unlink_anchor {p : Ref} {z : Nat × Nat} (h : w.stagedAnchor p = some z) :
    unlinkFile (.anchor p true) w = .ok {w with stagedAnchor := put w.stagedAnchor p none} := by
  unfold unlinkFile; dsimp only; rw [h]; rfl
theorem Files.noStore (h : Files a w) {p : Ref} (hn : a.staged p = none) :
    Files a {w with staged := put w.staged p none} :=
  ⟨h.store, h.anchor, by
    dsimp only
    rw [show (none : Option (Option Store)) = w.staged p by rw [h.staged, hn],
      Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_self]
    exact h.staged, h.stagedAnchor, h.policy, h.site⟩
theorem Files.noAnchor (h : Files a w) {p : Ref} (hn : a.stagedAnchor p = none) :
    Files a {w with stagedAnchor := put w.stagedAnchor p none} :=
  ⟨h.store, h.anchor, h.staged, by
    dsimp only
    rw [show (none : Option (Nat × Nat)) = w.stagedAnchor p by rw [h.stagedAnchor, hn],
      Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_self]
    exact h.stagedAnchor, h.policy, h.site⟩
end

section
variable {a w : World}
theorem link_anchor {p : Ref} {z : Nat × Nat} (h : w.stagedAnchor p = some z) (k : w.anchor p = none) :
    linkFile p true w = .ok {w with anchor := put w.anchor p (some z)} := by
  unfold linkFile; rw [ite_eq_left rfl, h]; dsimp only; rw [k]; rfl
theorem link_store {p : Ref} {x : Store} (h : w.staged p = some (some x)) (k : w.store p = none) :
    linkFile p false w = .ok {w with store := put w.store p (some x)} := by
  unfold linkFile; rw [ite_eq_right (by simp), h]; dsimp only; rw [k]; rfl
theorem Files.linkAnchor (h : Files a w) (p : Ref) (z : Option (Nat × Nat)) :
    Files {a with anchor := put a.anchor p z} {w with anchor := put w.anchor p z} :=
  ⟨h.store, by simp only [h.anchor], h.staged, h.stagedAnchor, h.policy, h.site⟩
theorem Files.linkStore (h : Files a w) (p : Ref) (z : Option Store) :
    Files {a with store := put a.store p z} {w with store := put w.store p z} :=
  ⟨by simp only [h.store], h.anchor, h.staged, h.stagedAnchor, h.policy, h.site⟩
end

/-- An operation on a file that cannot be done: it raises, or the process is lost there. -/
theorem durably_error {act : World → Except Cls World} {s : St} {c : Cls} (h : act s.world = .error c)
    (hc : c.under .Exception = true) :
    (∃ e c', durably act s = (.error (excV c'), s.setEnv e) ∧ c'.under .Exception = true ∧ supply e = supply s.env ∧
      ∀ q : Prop, (q → Quiet s.env) → q → Quiet e) ∨
    ∃ e, durably act s = (.error haltV, (s.setEnv e).die) ∧ Broken s.env e := by
  unfold durably
  rcases tick_cases s with ⟨e, ht, q⟩ | ⟨x, e, hx, ht, q⟩
  · rw [ht]; exact .inl ⟨e, c, by dsimp only; rw [show act (s.setEnv e).world = _ from h]; rfl, hc, q.supply,
      fun _ => q.next⟩
  · have hb : ∀ q' : Prop, (q' → Quiet s.env) → q' → Quiet e := fun q' k y => absurd (k y) q.loud
    rw [ht]
    cases x with
    | none => exact absurd rfl hx
    | refuse => exact .inl ⟨e, .OSError, rfl, rfl, q.supply, hb⟩
    | late => exact .inl ⟨e, c, by dsimp only; rw [show act (s.setEnv e).world = _ from h]; rfl, hc, q.supply, hb⟩
    | die => exact .inr ⟨e, rfl, q⟩
    | dieLate => exact .inr ⟨e, by dsimp only; rw [show act (s.setEnv e).world = _ from h], q⟩

section
open Lean Elab Tactic Meta

/-- Split on the first operation on a file, which cannot be done: `h : act s.world = .error c`. The goals: it raises
(`e`, the class `c'` and the facts about them), the process is lost. -/
elab "durableBad" e:ident c':ident hclass:ident hused:ident hcalm:ident he:ident h:term:max : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some t := g.find? fun t => t.isAppOfArity ``durably 2 && !t.hasLooseBVars
    | throwError "no operation on a file is to be decided"
  let act ← Term.exprToSyntax (t.getArg! 0)
  let s ← Term.exprToSyntax (t.getArg! 1)
  evalTactic (← `(tactic| rcases (durably_error (act := $act) (s := $s) $h rfl) with
      ⟨$e, $c', hstep, $hclass, $hused, $hcalm⟩ | ⟨$e, hstep, $he⟩ <;> rw [hstep] <;> clear hstep))
end

/-- An operation on a file that cannot be done, where the translation raises: `stop : ∀ u, Runs q t w u .raised w u`. -/
macro "opBad" e:ident h:term:max stop:term : tactic => `(tactic| (
  durableBad $e c' hclass hused hcalm he $h
  · try simp only [bc] at hused hcalm
    go
    exact Ends.exc (Eq.trans hused (by left)) ‹_› (hcalm _ (by calm)) ⟨c', [], rfl, hclass⟩ ($stop _) (by posts ‹Files _ _›)
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl (fun nq => Runs.bind_died (Runs.lost nq)) (Files.undone ‹Files _ _›)))

theorem link_partial {w : World} {p : Ref} (h : w.staged p = some none) : linkFile p false w = .error .OSError := by
  unfold linkFile; rw [ite_eq_right (by simp), h]

end BCRun
