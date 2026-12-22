import BCRun.Gens2
import BCRun.Loop

set_option autoImplicit false

/-!
The block `with transaction(db):` on a connection that is open and has no transaction, against `transaction`
of the translation.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Part Crypto transaction)

/-- Rolling back needs the files only. -/
theorem restore_files {a w : World} (h : Files a w) (p : Part) (x : World) : p.restore a x = p.restore w x := by
  cases p <;> simp only [Part.restore, h.store, h.staged, h.policy, h.site]

section
variable {α : Type} {q : Prop} {t : HM α} {w : World} {L : PyBC.Env Obj} {cur : Option V} {s : St} {C : Crypto}
  {run : Runner} {fn : Fn} {y : Yield} {i n : Nat} {p : Part}

/-- `BEGIN IMMEDIATE`: it happens, it raises, or the process is lost. -/
theorem enter_txn (h : s.mode = .live) (hi : s.cell i = some (.conn p true n)) (ht : s.txns.lookup i = none) :
    (∃ e, Fine s.env e ∧ (prims C run fn y).enter (.obj (.txn i)) cur s =
      (.ok (.obj (.exitTxn i), noneV), (s.setEnv e).setTxns ((i, p, s.world) :: s.txns))) ∨
    (∃ e, Broken s.env e ∧ (prims C run fn y).enter (.obj (.txn i)) cur s = (.error (excV .SqlOperational), s.setEnv e)) ∨
    ∃ e, Broken s.env e ∧ (prims C run fn y).enter (.obj (.txn i)) cur s = (.error haltV, (s.setEnv e).die) := by
  have hb : beginTxn i s = reading .SqlOperational (fun s => (.ok noneV, s.setTxns ((i, p, s.world) :: s.txns))) s := by
    simp only [begin_cell, hi, txnOf_def, ht, beginOp_conn, Bool.true_eq_false, ite_false, Option.isSome_none,
      Bool.false_eq_true]
  rw [prims_enter, gate_live h]
  unfold enterV
  rcases reading_cases .SqlOperational (fun s => ((.ok noneV, s.setTxns ((i, p, s.world) :: s.txns)) : Res St)) s with
    ⟨e, k, he⟩ | ⟨e, k, he⟩ | ⟨e, k, he⟩
  · exact .inl ⟨e, he, by simp only [hb, k]; rfl⟩
  · exact .inr (.inl ⟨e, he, by simp only [hb, k]⟩)
  · exact .inr (.inr ⟨e, he, by simp only [hb, k]⟩)

/-- The state after `COMMIT` or `ROLLBACK`, with the decision that it took. -/
def St.closed (s : St) (e : HEnv) (w : World) (l : List (Nat × Part × World)) : St :=
  ((s.setEnv e).setWorld w).setTxns l

/-- **The block `with transaction(db): body`** on the connection `i` to the database `p`. `KB` and `EB` say
what the body leaves after a normal end or a `return` and after an exception. The rest of the hypotheses
says how `K` and `E` follow for the state after the commit and after the rollback. -/
theorem with_txn {k : Nat} {sc : Scope} {cl : Expr} {body : SM Obj St (Flow Obj)}
    {K KB : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E EB : PyBC.Env Obj → St → World → Prop}
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (hi : s.cell i = some (.conn p true n)) (ht : s.txns.lookup i = none)
    (hc : (evalE (prims C run fn y) k sc cl).val L cur s = some (.ok (.obj (.txn i)), s))
    (hb : ∀ e, supply e = supply s.env → (q → Quiet e) →
      Done (EndsL q ((i, p, s.world) :: s.txns) t w (supply s.env) KB EB)
        (body L ((s.setEnv e).setTxns ((i, p, s.world) :: s.txns))))
    (kf : ∀ x fl L2 s2 w2, KB x fl L2 s2 w2 → Files s2.world w2 ∧ s2.txns = (i, p, s.world) :: s.txns)
    (ef : ∀ L2 s2 w2, EB L2 s2 w2 → s2.txns = (i, p, s.world) :: s.txns)
    (done : ∀ x fl L2 s2 w2 e, KB x fl L2 s2 w2 → K x fl L2 (s2.closed e s2.world s.txns) w2)
    (refused : ∀ e, E L (s.setEnv e) w)
    (late : ∀ x fl L2 s2 w2 e, KB x fl L2 s2 w2 → E L2 (s2.closed e s2.world s.txns) w2)
    (undo : ∀ x fl L2 s2 w2 e, KB x fl L2 s2 w2 →
      E L2 (s2.closed e (p.restore s.world s2.world) s.txns) (p.restore w w2))
    (back : ∀ L2 s2 w2, EB L2 s2 w2 → E L2 (s2.closed s2.env (p.restore s.world s2.world) s.txns) (p.restore w w2)) :
    Done (EndsL q s.txns (transaction p t) w (supply s.env) K E)
      (evalWith (prims C run fn y) k sc (.cons cl .absent .nil) body cur L s) := by
  rw [with_one, hc]
  simp only [withL_ok, thenS_ok]
  rcases enter_txn (C := C) (run := run) (fn := fn) (y := y) (cur := cur) h hi ht with
    ⟨e, he, k1⟩ | ⟨e, he, k1⟩ | ⟨e, he, k1⟩
  · rw [k1]
    simp only [withL_ok, thenS_ok]
    obtain ⟨⟨r, L2, s2⟩, o1, o2⟩ := hb e he.supply (fun x => he.quiet (hq x))
    rw [o1]
    rcases r with v | fl
    · rcases o2 with ⟨m, qu, x, w2, r, eb⟩ | ⟨m, w2, r, fd⟩
      · have m : s2.mode = .live := m
        have lk : s2.txns.lookup i = some (p, s.world) := by rw [ef _ _ _ eb]; exact lookup_txn _ _ _
        have ex : (prims C run fn y).opc .exitExc [.obj (.exitTxn i), v] (some v) s2 =
            (.ok (boolV false), rollback i s2) := by
          rw [opc_exitExc, gate_live m]; rfl
        refine ⟨(.error v, L2, rollback i s2), ?_, ?_⟩
        · rw [exitS_error, ex]; rfl
        · have rb : rollback i s2 = s2.closed s2.env (p.restore s.world s2.world) s.txns := by
            rw [rollback_eq lk, ef _ _ _ eb, filter_txns ht]; rfl
          rw [rb]
          exact .inl ⟨m, qu, x, _, .rollback r, back _ _ _ eb⟩
      · have m : s2.mode = .dead := m
        have ex : (prims C run fn y).opc .exitExc [.obj (.exitTxn i), v] (some v) s2 = (.error haltV, s2) := by
          rw [opc_exitExc]; unfold gate; rw [m]
        refine ⟨(.error haltV, L2, s2), ?_, ?_⟩
        · rw [exitS_error, ex]; rfl
        · refine .inr ⟨m, _, .lost_inside r, ?_⟩
          rw [← restore_files f]; exact fd
    · obtain ⟨m, qu, x, w2, r, kb⟩ := o2
      have m : s2.mode = .live := m
      have qu : q → Quiet s2.env := qu
      have r : Runs q t w (supply s.env) (.ok x) w2 (supply s2.env) := r
      obtain ⟨f2, t2⟩ := kf _ _ _ _ _ kb
      have lk : s2.txns.lookup i = some (p, s.world) := by rw [t2]; exact lookup_txn _ _ _
      have ex : (prims C run fn y).opc .call [.obj (.exitTxn i), .lit .none, .lit .none, .lit .none] cur s2 =
          (match commitTxn i s2 with
            | (.ok _, s) => (.ok (boolV false), s)
            | r => r : Res St) := by
        rw [opc_call, gate_live m]; rfl
      have dr : ∀ e, dropTxn i (s2.setEnv e) = s2.closed e s2.world s.txns := fun e => by
        show (s2.setEnv e).setTxns (s2.txns.filter (·.1 ≠ i)) = _
        rw [t2, filter_txns ht]; rfl
      have rb : ∀ e, rollback i (s2.setEnv e) = s2.closed e (p.restore s.world s2.world) s.txns := fun e => by
        rw [rollback_eq (s := s2.setEnv e) lk]
        show ((s2.setEnv e).setWorld _).setTxns (s2.txns.filter (·.1 ≠ i)) = _
        rw [t2, filter_txns ht]; rfl
      rw [exitS_ok, ex]
      rcases commit_cases (s := s2) lk with c | ⟨bk, c | c | c | c⟩
      · rw [c, dr]
        refine ⟨_, rfl, ?_⟩
        have fi := fine_of s2.env
        exact Ends.returns (u := supply s.env) m (fun z => fi.quiet (qu z)) (.commit r) (done _ _ _ _ _ _ kb)
      · rw [c, rb]
        refine ⟨_, rfl, Ends.refusedAt bk qu m (isExc _ _) (fun nq => (Runs.commit_with r nq).1) (undo _ _ _ _ _ _ kb)⟩
      · rw [c, dr]
        refine ⟨_, rfl, Ends.refusedAt bk qu m (isExc _ _) (fun nq => (Runs.commit_with r nq).2.1) (late _ _ _ _ _ _ kb)⟩
      · rw [c]
        refine ⟨_, rfl, Ends.lostAt bk qu rfl (fun nq => (Runs.commit_with r nq).2.2.1) ?_⟩
        show Files (undone s2.txns s2.world) _
        rw [t2, ← restore_files f]
        show Files (undone s.txns (p.restore s.world s2.world)) (undone s.txns (p.restore s.world w2))
        exact Files.undone (f2.restore p)
      · rw [c, dr]
        refine ⟨_, rfl, Ends.lostAt bk qu rfl (fun nq => (Runs.commit_with r nq).2.2.2) ?_⟩
        exact Files.undone f2
  · rw [k1]
    exact ⟨_, rfl, Ends.refused he hq rfl h (isExc _ _) (fun nq => .begin_refused nq) (refused e)⟩
  · rw [k1]
    exact ⟨_, rfl, Ends.lost he hq rfl rfl (fun nq => .begin_lost nq) (Files.undone f)⟩

end
/-! ### The registry: `with closing(_open(path)) as db, transaction(db):` -/

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

/-- `with a as x, ...: body` for a plain local variable `x`. -/
theorem with_as (c : Expr) (x : Name) (rest : Items) (body : SM Obj St (Flow Obj)) :
    evalWith O n sc (.cons c (.name x) rest) body cur L s =
    thenS (withL L ((evalE O n sc c).val L cur s)) fun m L s =>
      thenS (withL L (some (O.enter m cur s))) fun p L s =>
        exitS O cur p.1 (thenS (store O n sc (.name x) p.2 cur L s) fun _ L s => evalWith O n sc rest body cur L s) := by
  simp only [evalWith, sm_bind, sm_lift]
  congr 1; funext m L s
  simp only [sm_bind, sm_lift, em_prim]
  congr 1; funext p L s
  obtain ⟨p, v⟩ := p
  rw [withExit_app]
  simp only [sm_bind]
end

/-- The end of the registered range is a label of eight bytes. -/
def SiteOk (w : World) : Prop := ∀ z, w.site = some z → z.high < 18446744073709551616

/-- What a transaction on the registry leaves: the registry of the translation has changed in the same way,
and nothing else but unused memory. -/
structure PostS (s : St) (w : World) (s' : St) (w' : World) : Prop where
  files : Files s'.world w'
  grow : Grow [] s s'
  only : w' = {w with site := w'.site}
  ok : SiteOk w → SiteOk w'

theorem PostS.refl {s : St} {w : World} (f : Files s.world w) : PostS s w s w := ⟨f, .refl _ _, rfl, id⟩

/-- The same inside the transaction on the connection `i`. -/
structure InSite (i : Nat) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  files : Files s'.world w'
  grow : Grow [i] s s'
  only : w' = {w with site := w'.site}
  ok : SiteOk w → SiteOk w'
  conn : ∃ n, s'.cell i = some (.conn .site true n)

section
variable {α : Type} {q : Prop} {t : HM α} {w : World} {L : PyBC.Env Obj} {cur : Option V} {s : St} {C : Crypto}
  {run : Runner} {fn : Fn} {y : Yield}

/-- `closing(..)` closes the connection at the end of the block, whatever its end is. -/
theorem exit_closing {i m : Nat} {p : Part} {s2 : St} (h : s2.mode = .live)
    (hi : s2.cell i = some (.conn p true m)) (ht : s2.txns.lookup i = none) (L2 : PyBC.Env Obj) (r : Except V (Flow Obj)) :
    exitS (prims C run fn y) cur (.obj (.exitClosing (.obj (.ref i)))) (some (r, L2, s2)) =
      some (r, L2, s2.setCell i (.conn p false m)) := by
  have rb : rollback i s2 = s2 := by rw [rollback_def, ht]; rfl
  have cl : closeConn (.obj (.ref i)) s2 = (.ok noneV, s2.setCell i (.conn p false m)) := by
    show (match s2.cell i with
      | some (.conn p _ n) => (.ok noneV, (rollback i s2).setCell i (.conn p false n))
      | _ => odd "close" s2 : Res St) = _
    rw [hi, rb]
  cases r with
  | ok fl =>
    have ex : (prims C run fn y).opc .call [.obj (.exitClosing (.obj (.ref i))), .lit .none, .lit .none, .lit .none]
        cur s2 = (.ok (boolV false), s2.setCell i (.conn p false m)) := by
      rw [opc_call, gate_live h]
      show (match closeConn (.obj (.ref i)) s2 with
        | (.ok _, s) => (.ok (boolV false), s)
        | r => r : Res St) = _
      rw [cl]
    rw [exitS_ok, ex]; rfl
  | error v =>
    have ex : (prims C run fn y).opc .exitExc [.obj (.exitClosing (.obj (.ref i))), v] (some v) s2 =
        (.ok (boolV false), s2.setCell i (.conn p false m)) := by
      rw [opc_exitExc, gate_live h]
      show (match closeConn (.obj (.ref i)) s2 with
        | (.ok _, s) => (.ok (boolV false), s)
        | r => r : Res St) = _
      rw [cl]
    rw [exitS_error, ex]; rfl

/-- The same in a process that is lost: nothing happens. -/
theorem exit_dead {x v : V} {s2 : St} (h : s2.mode = .dead) (L2 : PyBC.Env Obj) :
    exitS (prims C run fn y) cur x (some (.error v, L2, s2)) = some (.error haltV, L2, s2) := by
  have ex : (prims C run fn y).opc .exitExc [x, v] (some v) s2 = (.error haltV, s2) := by
    rw [opc_exitExc]; unfold gate; rw [h]
  rw [exitS_error, ex]; rfl

theorem undoSite {a w a2 w2 : World} (f : Files a w) (g : Files a2 w2) :
    Files (Part.site.restore a a2) (Part.site.restore w w2) := by
  rw [restore_files f]; exact g.restore _

/-- The state after the commit or the rollback of the transaction on the registry. -/
theorem inClosed {i : Nat} {s0 s2 : St} {w w2 : World} {l : List (Nat × Part × World)} {e0 : HEnv}
    (b : InSite i ((s0.setEnv e0).setTxns l) w s2 w2) {a' w' : World} (g : Files a' w') (e : HEnv)
    (o : w' = {w with site := w'.site}) (k : SiteOk w → SiteOk w') : InSite i s0 w (s2.closed e a' s0.txns) w' :=
  ⟨g, ⟨b.grow.next, b.grow.cells, rfl, b.grow.out, b.grow.saves⟩, o, k, b.conn⟩

/-- The newest transaction is on another connection. -/
theorem no_txn_cons {l : List (Nat × Part × World)} {i j : Nat} {p : Part} {w : World} (h : i ≠ j) (k : l.lookup i = none) :
    ((j, p, w) :: l).lookup i = none := by
  rw [List.lookup_cons, beq_false_of_ne h]; exact k

/-- No transaction is open on a connection that does not exist yet. -/
theorem no_txn {l : List (Nat × Part × World)} {n m : Nat} (h : ∀ t ∈ l, t.1 < n) (k : n ≤ m) :
    l.lookup m = none := by
  rw [List.lookup_eq_none_iff]
  intro t ht
  have := h t ht
  simp; omega

/-- Closes `InSite` for a written out state inside the transaction. After `with` stands the proof that the range
stays sound. -/
macro "insite" f:term "with" k:term : tactic => `(tactic|
  exact ⟨$f, by grows, rfl, $k, _, by first | assumption | (simp only [bc, *]; done) | (simp only [bc, *]; rfl)⟩)
macro "insite" f:term : tactic => `(tactic| insite $f with id)

/-- Opening the registry. -/
def openSiteOp (s : St) : Res St := (.ok (.obj (.ref s.next)), s.alloc (.conn .site true 0))

/-- **The block on the registry**, against `connection (transaction .site ..)`. `R` says what the caller needs
of the result. `hop` evaluates `closing(_open(path))` for each decision of the surroundings, `htr` evaluates
`transaction(db)`. The body starts in a state `s1` with the open connection `s.next`. -/
theorem site_with {k : Nat} {sc : Scope} {c c2 : Expr} {x : Name} {body : SM Obj St (Flow Obj)}
    {R : α → Flow Obj → World → Prop}
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hx : sc.kind x = .fast)
    (hf : s.txns.lookup s.next = none)
    (hop : ∀ r : Res St, reading .SqlOperational openSiteOp s = r → (∀ v s1, r = (.ok v, s1) → s1.mode = .live) →
      (evalE (prims C run fn y) k sc c).val L cur s =
      some (match r with
        | (.ok v, s) => (.ok (.obj (.closing v)), s)
        | (.error e, s) => (.error e, s)))
    (htr : ∀ s1 : St, s1.mode = .live → (evalE (prims C run fn y) k sc c2).val (L.set x (some (.obj (.ref s.next)))) cur s1 =
      some (.ok (.obj (.txn s.next)), s1))
    (hb : ∀ s1 : St, s1.mode = .live → (q → Quiet s1.env) → supply s1.env = supply s.env → s1.world = s.world →
      s1.cell s.next = some (.conn .site true 0) → s.next < s1.next → (∀ j, j < s.next → s1.cell j = s.cell j) →
      Done (EndsL q s1.txns t w (supply s1.env) (fun a fl _ s2 w2 => InSite s.next s1 w s2 w2 ∧ R a fl w2)
        (fun _ s2 w2 => InSite s.next s1 w s2 w2)) (body (L.set x (some (.obj (.ref s.next)))) s1)) :
    Done (EndsL q s.txns (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.connection (transaction .site t)) w
        (supply s.env) (fun a fl _ s3 w3 => PostS s w s3 w3 ∧ R a fl w3) (fun _ s3 w3 => PostS s w s3 w3))
      (evalWith (prims C run fn y) k sc (.cons c (.name x) (.cons c2 .absent .nil)) body cur L s) := by
  rw [with_as]
  unfold Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.connection
    Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.mayRefuse
    Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.look
  rcases reading_cases .SqlOperational openSiteOp s with ⟨e, kr, he⟩ | ⟨e, kr, he⟩ | ⟨e, kr, he⟩
  · rw [hop _ kr (fun v s1 z => by injection z with _ z; rw [← z]; exact h)]
    let s0 : St := (s.setEnv e).alloc (.conn .site true 0)
    have h0 : s0.mode = .live := h
    have c0 : s0.cell s.next = some (.conn .site true 0) := cell_new (s.setEnv e) _
    have g0 : Grow [] s s0 := ((Grow.refl _ _).setEnv e).alloc _
    have en : (prims C run fn y).enter (.obj (.closing (.obj (.ref s.next)))) cur s0 =
        (.ok (.obj (.exitClosing (.obj (.ref s.next))), .obj (.ref s.next)), s0) := by
      rw [prims_enter, gate_live h0]; rfl
    show Done _ (thenS (withL L (some ((prims C run fn y).enter (.obj (.closing (.obj (.ref s.next)))) cur s0))) _)
    rw [en]
    simp only [withL_ok, thenS_ok, store_name _ _ _ _ _ _ _ _ hx]
    have key := with_txn (q := q) (t := t) (w := w) (L := L.set x (some (.obj (.ref s.next)))) (cur := cur) (s := s0)
      (C := C) (run := run) (fn := fn) (y := y) (k := k) (sc := sc) (cl := c2) (body := body)
      (K := fun a fl _ s3 w3 => InSite s.next s0 w s3 w3 ∧ R a fl w3)
      (E := fun _ s3 w3 => InSite s.next s0 w s3 w3)
      (KB := fun a fl _ s2 w2 => (∃ e', InSite s.next ((s0.setEnv e').setTxns ((s.next, .site, s.world) :: s.txns)) w s2 w2) ∧
        R a fl w2)
      (EB := fun _ s2 w2 => ∃ e', InSite s.next ((s0.setEnv e').setTxns ((s.next, .site, s.world) :: s.txns)) w s2 w2)
      h0 (fun z => he.quiet (hq z)) f c0 hf (htr s0 h0) ?_
      (fun _ _ _ _ _ b => by obtain ⟨⟨_, b⟩, _⟩ := b; exact ⟨b.files, b.grow.txns⟩)
      (fun _ _ _ b => by obtain ⟨_, b⟩ := b; exact b.grow.txns)
      (fun _ _ _ _ _ e b => by obtain ⟨⟨_, b⟩, r⟩ := b; exact ⟨inClosed b b.files e b.only b.ok, r⟩)
      (fun e => ⟨f, (Grow.refl _ _).setEnv e, rfl, id, _, c0⟩)
      (fun _ _ _ _ _ e b => by obtain ⟨⟨_, b⟩, _⟩ := b; exact inClosed b b.files e b.only b.ok)
      (fun _ _ _ _ _ e b => by
        obtain ⟨⟨_, b⟩, _⟩ := b; exact inClosed b (undoSite f b.files) e (by rw [b.only]; rfl) (fun h => h))
      (fun _ _ _ b => by obtain ⟨_, b⟩ := b; exact inClosed b (undoSite f b.files) _ (by rw [b.only]; rfl) (fun h => h))
    · -- the end of the outer block
      obtain ⟨⟨r, L3, s3⟩, o1, o2⟩ := key
      rw [show supply s0.env = supply s.env from he.supply] at o2
      rw [o1]
      have post : ∀ {s3 : St} {w3 : World} {m : Nat}, InSite s.next s0 w s3 w3 →
          PostS s w (s3.setCell s.next (.conn .site false m)) w3 := fun {s3 w3 m} b =>
        ⟨b.files, by
          have g1 : Grow [] s s3 := by
            refine ⟨Nat.le_trans (Nat.le_succ _) b.grow.next, fun j hj _ => ?_, b.grow.txns, b.grow.out, b.grow.saves⟩
            rw [b.grow.cells j (Nat.lt_succ_of_lt hj) (by simp; omega)]
            exact g0.cells j hj (by simp)
          exact g1.setCell _ _ (.inl (Nat.le_refl _)), b.only, b.ok⟩
      have txn : ∀ {s3 : St} {w3 : World}, InSite s.next s0 w s3 w3 → s3.txns.lookup s.next = none := fun b => by
        rw [b.grow.txns]; exact hf
      rcases r with v | fl
      · rcases o2 with ⟨m, qu, x, w3, r, b⟩ | ⟨m, w3, r, fd⟩
        · obtain ⟨n3, cn⟩ := b.conn
          exact ⟨_, exit_closing m cn (txn b) L3 _, Ends.raises m qu x (.bind (.done rfl) r) (post b)⟩
        · exact ⟨_, exit_dead m L3, Ends.gone m (.bind (.done rfl) r) fd⟩
      · obtain ⟨m, qu, x, w3, r, b, rr⟩ := o2
        obtain ⟨n3, cn⟩ := b.conn
        exact ⟨_, exit_closing m cn (txn b) L3 _, Ends.returns m qu (.bind (.done rfl) r) ⟨post b, rr⟩⟩
    · intro e' hs hq'
      obtain ⟨o, o1, o2⟩ := hb ((s0.setEnv e').setTxns ((s.next, .site, s.world) :: s.txns)) h0 hq' (hs.trans he.supply) rfl
        c0 (Nat.lt_succ_self _) fun j hj => g0.cells j hj (by simp)
      refine ⟨o, o1, ?_⟩
      rw [show supply s0.env = supply e' from hs.symm]
      exact EndsL.mono o2 (fun _ _ _ _ _ b => ⟨⟨e', b.1⟩, b.2⟩) fun _ _ _ b => ⟨e', b⟩
  · rw [hop _ kr (fun _ _ z => by cases z)]
    exact ⟨_, rfl, Ends.refused he hq rfl h (isExc _ _) (fun nq => .bind_raised (.refused nq))
      ⟨f, (Grow.refl _ _).setEnv e, rfl, id⟩⟩
  · rw [hop _ kr (fun _ _ z => by cases z)]
    exact ⟨_, rfl, Ends.lost he hq rfl rfl (fun nq => .bind_died (.lost nq)) (Files.undone f)⟩

end

/-! ### Calls and memory inside a block -/

section
variable {α β A : Type} {q : Prop} {txns txns' : List (Nat × Part × World)} {t : HM α} {g : α → HM β}
  {w : World} {u u' : Supply} {K : β → Flow Obj → PyBC.Env Obj → St → World → Prop}
  {E : PyBC.Env Obj → St → World → Prop}
  {Kc : α → A → St → World → Prop} {Ec : St → World → Prop} {c : Except V A × St}
  {F : Except V A × St → Option (Except V (Flow Obj) × PyBC.Env Obj × St)}

/-- `Done.calleeL` without the run of the translated callee. -/
theorem Done.callL (hc : Ends q txns' t w u' Kc Ec c) (hx : txns' = txns) (hu : u' = u)
    (ok : ∀ v s1 x w1, s1.mode = .live → (q → Quiet s1.env) → Kc x v s1 w1 →
      Done (EndsL q txns (g x) w1 (supply s1.env) K E) (F (.ok v, s1)))
    (err : ∀ v s1 w1, s1.mode = .live → (q → Quiet s1.env) → IsExc v → Ec s1 w1 →
      ∃ v' L', F (.error v, s1) = some (.error v', L', s1) ∧ IsExc v' ∧ E L' s1 w1)
    (gone : ∀ v s1, s1.mode = .dead → ∃ v' L', F (.error v, s1) = some (.error v', L', s1)) :
    Done (EndsL q txns (t >>= g) w u K E) (F c) :=
  Done.calleeL hc hx hu (fun v s1 x w1 a b k _ => ok v s1 x w1 a b k) err gone

@[bc] theorem endsL_self (f : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Control → α) :
    (EndsL q txns (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.self? f >>= g) w u K E) =
      EndsL q txns (g (f w.ctl)) w u K E := endsL_at fun _ => rfl
@[bc] theorem endsL_memory (f : World → α × World) :
    (EndsL q txns (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.memory f >>= g) w u K E) =
      EndsL q txns (g (f w).1) (f w).2 u K E := endsL_at fun _ => rfl
@[bc] theorem ends_setSelf {B : Type} {K : β → B → St → World → Prop} {E : St → World → Prop}
    (f : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Control → Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Control)
    (g : Unit → HM β) :
    (Ends q txns (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.setSelf f >>= g) w u K E : Except V B × St → Prop) =
      Ends q txns (g ()) {w with ctl := f w.ctl} u K E := ends_at fun _ => rfl
@[bc] theorem endsL_pure (a : α) (h : α → HM β) : (EndsL q txns (pure a >>= h) w u K E) = EndsL q txns (h a) w u K E :=
  endsL_at fun _ => rfl
end

section
open Lean Elab Tactic Meta

/-- The evaluation has reached a call or a block `with`. `S` is a name for the state of the machine and `W` for the world of the
translation at the call, `hS` and `hW` are the equations. -/
elab "at_call" S:ident hS:ident W:ident hW:ident : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some t := target.find? fun t => (t.isAppOfArity ``call 8 || t.isAppOfArity ``evalWith 10) && !t.hasLooseBVars
    | throwError "no call and no block is reached"
  let some e := target.find? fun t => t.isAppOf ``Ends || t.isAppOf ``EndsL
    | throwError "the goal is not about `Ends`"
  let k := if e.isAppOf ``Ends then 5 else 4
  let g ← getMainGoal
  let (_, _, g) ← g.generalizeHyp #[{expr := t.appArg!, xName? := S.getId, hName? := hS.getId}] #[]
  replaceMainGoal [g]
  withMainContext do
    let (_, _, g) ← (← getMainGoal).generalizeHyp #[{expr := e.getArg! k, xName? := W.getId, hName? := hW.getId}] #[]
    replaceMainGoal [g]

/-- `piece` inside a piece. -/
elab "lpiece" h:term : tactic => withMainContext do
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
  let (e, gs) ← elabTermWithHoles h ty `lpiece (allowNaturalHoles := true)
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
      | refine Done.seqL (F := $f) $hp ?_ ?_ ?_
      | refine Done.congrL (hm_bind_pure _).symm (Done.seqL (F := $f) $hp ?_ ?_ ?_)
    all_goals clear $hp
    all_goals beta_target
    rotate_left
    · intro _ _ _ _ _ _ hx hE
      refine ⟨_, _, rfl, hx, ?_⟩
      revert hE
      first | exact id | intro hE
    · intro _ _ _ _; exact ⟨_, _, rfl⟩)))
  for _ in gs do evalTactic (← `(tactic| rotate_right))

/-- `mcall` inside a block. -/
elab "lcall" h:term "=>" leaves:term : tactic => withMainContext do
  let e ← Tactic.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  let c := ty.consumeMData.appArg!
  let target ← instantiateMVars (← getMainTarget)
  let o := target.consumeMData.appArg!
  let body ← kabstract o c
  unless body.hasLooseBVars do throwError "the call is not in the goal{indentExpr c}"
  let F := Lean.mkLambda `out .default (← inferType c) body
  let F ← Term.exprToSyntax F
  let e ← Term.exprToSyntax e
  evalTactic (← `(tactic| focus (
    first
      | refine Done.callL (F := $F) $e ?_ ?_ ?_ ?_ ?_
      | refine Done.congrL (hm_bind_pure _).symm (Done.callL (F := $F) $e ?_ ?_ ?_ ?_ ?_)
    · first | rfl | assumption
    · left
    rotate_left
    · exact fun _ _ _ _ _ hx hE => ⟨_, _, rfl, hx, $leaves hE⟩
    · intro _ _ _; exact ⟨_, _, rfl⟩
    skip)))

/-- `mcall` for a call in a protected part (`try`). Three goals are left: the rest after a return, what the handler
makes of an exception, and that it does nothing in a lost process. -/
elab "xcall" h:term : tactic => withMainContext do
  let e ← Tactic.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  let c := ty.consumeMData.appArg!
  let target ← instantiateMVars (← getMainTarget)
  let o := target.consumeMData.appArg!
  let body ← kabstract o c
  unless body.hasLooseBVars do throwError "the call is not in the goal{indentExpr c}"
  let F := Lean.mkLambda `out .default (← inferType c) body
  let F ← Term.exprToSyntax F
  let e ← Term.exprToSyntax e
  evalTactic (← `(tactic| focus (
    first
      | refine Done.callee (F := $F) $e ?_ ?_ ?_ ?_ ?_
      | refine Done.congr (hm_bind_pure _).symm (Done.callee (F := $F) $e ?_ ?_ ?_ ?_ ?_)
    · first | rfl | assumption
    · left
    skip)))
end

end BCRun
