import BCRun.Raw.epOpenAnchor
import BCRun.Came

set_option autoImplicit false

/-! `Endpoint.__init__` (`oem_pilot.py`): the captured code object and the translated function `Endpoint.open`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Store Part Handle)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

section
variable {q : Prop} {C : Crypto} {d m n : Nat} {y : Yield} {r : Ref} {i c j low : Nat} {s0 : St} {z : Store} {w : World}

/-- The body of the transaction refuses at its first query, before anything has changed. -/
theorem epOpenBody_bad {u : Supply} : Refusable q (epOpenBody r low) w u := by
  unfold epOpenBody Host.Sql.row Host.find
  exact ⟨fun nq => .bind_raised (.refused nq), fun nq => .bind_died (.lost nq)⟩

/-- The body of `with transaction(self.db):`, from its first query. -/
theorem epOpen_block_run (hf : Files s0.world w) (hx : w.store r = some z) (sp : Spots i c j s0) (cj : c ≠ j) (hn : (w.handle r).pending = [])
    (hm : q → z.mark + 1 < 9223372036854775808) (fits : q → Loads z) (h2 : 16 ≤ m)
    (L : PyBC.Env Obj) (s : St) (rd : Reading q r i c j n low s0 (openFs0 r c j) L s) :
    Done (EndsL q s0.txns (epOpenBody r low) w (supply s0.env)
        (fun _ fl L' s2 w2 => fl = .go ∧ Making r i c j s0 w L' s2 w2 ∧
          (∃ n', Ep s2 w2 r ⟨i, c, j, oddBlocks z⟩ n') ∧
          config (w2.handle r) = configOf z ∧ (w2.handle r).mark = z.mark + 1 ∧
          w2.store r = some {z with mark := z.mark + 1, generation := z.generation + 1})
        (fun L' s2 w2 => Making r i c j s0 w L' s2 w2))
      (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t1 none L s) := by
  have ref : Refusable q (epOpenBody r low) w (supply s0.env) := epOpenBody_bad
  have err : OnFail q r i c j n low s0 w (fun L' s2 w2 => Making r i c j s0 w L' s2 w2) := fun fs L s rd d => rd.making hf d
  refine epOpen_run1 hf hx sp ref fits err (fun L s rd hp => ?_) L s rd
  refine epOpen_run2 hf hx sp ref h2 err (fun L s rd hp hm ho => ?_) L s rd hp
  refine epOpen_run3 sp ref fits err (fun L s rd hp hn ho => ?_) L s rd hp hm ho
  refine epOpen_run4 hf hx sp ref err (fun L s rd hp hn ho => ?_) L s rd hp hn ho
  exact epOpen_run5 hf hx sp cj ‹_› ‹_› fits (by omega) L s rd hp hn ho
end

theorem run_sync (p : Part) (w : World) : runSql p n!"PRAGMA synchronous=FULL" [] w = .rows [] := by
  unfold runSql; rw [ite_eq_left (by decide), ite_eq_left (by rfl)]
theorem run_secure (p : Part) (w : World) : runSql p n!"PRAGMA secure_delete=ON" [] w = .rows [] := by
  unfold runSql; rw [ite_eq_left (by decide), ite_eq_left (by rfl)]

section
variable {α : Type} {q : Prop} {C : Crypto} {run : Runner} {fn : Fn} {y : Yield} {k : Nat} {sc : Scope} {cl : Expr}
  {cur : Option V} {L : PyBC.Env Obj} {body : SM Obj St (Flow Obj)} {t : HM α} {s : St} {w : World} {i n : Nat} {p : Part}
  {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}

/-- `txn_with`, which also says that a transaction that has not begun has left the variables alone. -/
theorem txn_with_vars (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (hi : s.cell i = some (.conn p true n)) (ht : s.txns.lookup i = none)
    (hc : (evalE (prims C run fn y) k sc cl).val L cur s = some (.ok (.obj (.txn i)), s))
    (hb : ∀ e, (q → Quiet e) → supply e = supply s.env →
      Done (EndsL q ((i, p, s.world) :: s.txns) t w (supply e)
        (fun o fl L' s2 w2 => (s2.txns = (i, p, s.world) :: s.txns ∧ Files s2.world w2) ∧ K o fl L' s2 w2)
        (fun L' s2 w2 => (s2.txns = (i, p, s.world) :: s.txns ∧ Files s2.world w2) ∧ E L' s2 w2))
        (body L (beginSt i p e s))) :
    Done (EndsL q s.txns (Host.transaction p t) w (supply s.env)
        (fun o fl L' s3 w3 => Files s3.world w3 ∧ ∃ e s2, K o fl L' s2 w3 ∧ s3 = (s2.setEnv e).setTxns s.txns)
        (fun L' s3 w3 => Files s3.world w3 ∧
          ((L' = L ∧ ∃ e, s3 = s.setEnv e ∧ w3 = w) ∨
            (∃ e s2 w2, (E L' s2 w2 ∨ ∃ o fl, K o fl L' s2 w2) ∧
              s3 = ((s2.setEnv e).setWorld (p.restore s.world s2.world)).setTxns s.txns ∧ w3 = p.restore w w2) ∨
            ∃ e s2, (∃ o fl, K o fl L' s2 w3) ∧ s3 = (s2.setEnv e).setTxns s.txns)))
      (evalWith (prims C run fn y) k sc (.cons cl .absent .nil) body cur L s) := by
  rw [with_one, hc]
  ev [h, hi, ht]
  by_cases x1 : s.env.fault.1 = .none
  rotate_left
  · have bad := broken_of x1
    rcases reading_bad .SqlOperational _ s x1 with c | c <;> rw [c] <;> ev []
    · exact Ends.refused bad hq rfl h (isExc _ _) (fun nq => .begin_refused nq) ⟨f, .inl ⟨rfl, _, rfl, rfl⟩⟩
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
      exact Ends.raises m2 q2 xv (.rollback hr) ⟨f.restoreBoth p f2, .inr (.inl ⟨s2.env, s2, w2, .inl he, rfl, rfl⟩)⟩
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
        ⟨f.restoreBoth p f2, .inr (.inl ⟨_, s2, w2, .inr ⟨o, fl, hk⟩, rfl, rfl⟩)⟩
    · ev [dropTxn, show s2.txns = _ from tx, hd]
      exact Ends.refusedAt bad q2 m2 (isExc _ _) (fun nq => (Runs.commit_with hr nq).2.1)
        ⟨f2, .inr (.inr ⟨_, s2, ⟨o, fl, hk⟩, rfl⟩)⟩
    · refine ⟨_, rfl, Ends.lostAt bad q2 rfl (fun nq => (Runs.commit_with hr nq).2.2.1) ?_⟩
      show Files (undone s2.txns s2.world) _
      rw [show s2.txns = _ from tx, undone_cons]
      exact (f.restoreBoth p f2).undone
    · refine ⟨_, rfl, Ends.lostAt bad q2 rfl (fun nq => (Runs.commit_with hr nq).2.2.2) ?_⟩
      show Files (undone (s2.txns.filter (·.1 ≠ i)) s2.world) _
      rw [show s2.txns = _ from tx, hd]
      exact f2.undone
end

/-- What the block of the transaction leaves is a state of the constructor, whatever the end of the transaction does with the files. -/
theorem Making.leave {r : Ref} {i c j : Nat} {p : Part} {e : HEnv} {s s1 s2 s3 : St} {w w1 w2 w3 : World} {L : PyBC.Env Obj}
    (k : Making r i c j (beginSt c p e s1) w1 L s2 w2) (o : Opening r i s w s1 w1) (lc : s.next ≤ c) (lj : s.next ≤ j)
    (f : Files s3.world w3) (hh : w3.handle = w2.handle) (hc : w3.ctl = w2.ctl) (h1 : s3.cell = s2.cell) (h2 : s3.next = s2.next)
    (h3 : s3.txns = s1.txns) (h4 : s3.out = s2.out) (h5 : s3.saves = s2.saves) :
    Opening r i s w s3 w3 ∧ HalfOpen r i s L s3 := by
  obtain ⟨-, g, ot, ct, b0, ⟨fs, eo, ed⟩, b, n, ec⟩ := k
  refine ⟨⟨f, ⟨?_, fun l hl hk => ?_, h3.trans o.grow.txns, h4.trans (g.out.trans o.grow.out), h5 ▸ o.grow.saves.trans g.saves⟩,
    fun r' hr => (congrFun hh r').trans ((ot r' hr).trans (o.others r' hr)), hc.trans (ct.trans o.ctl)⟩,
    b0, fs, c, b, n, by rw [h1]; exact eo, ed, by rw [h1]; exact ec, lc⟩
  · rw [h2]; exact Nat.le_trans o.grow.next g.next
  · rw [h1]
    simp only [List.mem_singleton] at hk
    exact (g.cells l (Nat.lt_of_lt_of_le hl o.grow.next) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans
      (o.grow.cells l hl (by simpa using hk))

/-- **`with transaction(self.db):`** of `Endpoint.__init__`. The object `i` has the attributes from before the `try`. -/
theorem epOpen_with_run (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s s1 : St) (w w1 : World) (r : Ref) (i j low m : Nat) (z : Store)
    (h : s1.mode = .live) (hq : q → Quiet s1.env) (o : Opening r i s w s1 w1) (hw : w1.store = w.store) (li : i < s.next)
    (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none) (hx : w.store r = some z) (hn : (w1.handle r).pending = [])
    (hm : q → z.mark + 3 < 9223372036854775808) (fits : q → Loads z)
    (eo : s1.cell i = some (.inst .Store (openFs0 r s.next j))) (ec : s1.cell s.next = some (.conn (.store r) true 0))
    (ep : s1.cell j = some (.dict [])) (nj : s.next < j) (lj : j < s1.next) (hm2 : 16 ≤ m)
    (L : PyBC.Env Obj) (b0 : L n!"self" = some (.obj (.ref i))) (b1 : L n!"minimum" = some (nat low)) :
    Done (EndsL q s1.txns (Host.transaction (.store r) (epOpenBody r low)) w1 (supply s1.env)
        (fun _ fl L' s3 w3 => fl = .go ∧ L' n!"self" = some (.obj (.ref i)) ∧ Opening r i s w s3 w3 ∧
          (∃ n', IsOpen q r 1 s w s3 w3 ⟨i, s.next, j, oddBlocks z⟩ n') ∧ (w3.handle r).mark = z.mark + 1)
        (fun L' s3 w3 => Opening r i s w s3 w3 ∧ HalfOpen r i s L' s3))
      (evalWith (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc
        (.cons (.call (.name n!"transaction") (.cons (.attr (.name n!"self") n!"db") .nil) [] .nil) .absent .nil)
        (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t1 none) none L s1) := by
  have hx1 : w1.store r = some z := by rw [hw]; exact hx
  have ln := o.grow.next
  have own : (evalE (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc
      (.call (.name n!"transaction") (.cons (.attr (.name n!"self") n!"db") .nil) [] .nil)).val L none s1 =
      some (.ok (.obj (.txn s.next)), s1) := by
    ev [h, b0, eo, openFs0, nameBeq]
  refine Done.weaken (txn_with_vars (p := .store r) (i := s.next) (n := 0)
    (K := fun _ fl L' s2 w2 => fl = .go ∧ (∃ e, Making r i s.next j (beginSt s.next (.store r) e s1) w1 L' s2 w2) ∧
      (∃ n', Ep s2 w2 r ⟨i, s.next, j, oddBlocks z⟩ n') ∧ config (w2.handle r) = configOf z ∧ (w2.handle r).mark = z.mark + 1 ∧
      w2.store r = some {z with mark := z.mark + 1, generation := z.generation + 1})
    (E := fun L' s2 w2 => ∃ e, Making r i s.next j (beginSt s.next (.store r) e s1) w1 L' s2 w2)
    h hq o.files ec (by rw [o.grow.txns]; exact hj _ (Nat.le_refl _)) own ?_) ?_ ?_
  · intro e qe ue
    have run := epOpen_block_run (q := q) (C := C) (d := d) (m := m) (n := 0) (y := y) (r := r) (i := i) (c := s.next) (j := j) (low := low)
      (s0 := beginSt s.next (.store r) e s1) (z := z) (w := w1) o.files hx1 ⟨by show i < s1.next; omega, by show s.next < s1.next; omega, lj, by omega, by omega⟩
      (by omega) hn (fun x => by have := hm x; omega) fits hm2 L (beginSt s.next (.store r) e s1)
      ⟨h, qe, rfl, .refl _ _, rfl, eo, ec, ep, b0, b1⟩
    refine Done.weaken (show Done (EndsL q _ _ w1 (supply e) _ _) _ from run) ?_ ?_
    · rintro _ fl L' s2 w2 ⟨a, b, c⟩
      exact ⟨⟨b.grow.txns, b.files⟩, a, ⟨e, b⟩, c⟩
    · rintro L' s2 w2 b
      exact ⟨⟨b.grow.txns, b.files⟩, e, b⟩
  · rintro _ fl L' s3 w3 ⟨f3, e, s2, ⟨rfl, ⟨e0, k⟩, ⟨n', p⟩, cf, mk, st⟩, rfl⟩
    refine ⟨rfl, k.self, (k.leave o (Nat.le_refl _) (Nat.le_of_lt nj) f3 rfl rfl rfl rfl rfl rfl rfl).1, ⟨n', ?_⟩, mk⟩
    exact ⟨⟨p.obj, p.conn, p.pend, p.obj_lt, p.db_lt, p.pend_lt, p.obj_db, p.obj_pend, p.db_pend⟩, Nat.le_refl _, Nat.le_of_lt nj,
      fun x => oddBlocks_zero (fits x), z, _, hx, st, rfl, rfl, cf, Nat.le_of_eq mk⟩
  · rintro L' s3 w3 ⟨f3, a⟩
    rcases a with ⟨rfl, e, rfl, rfl⟩ | ⟨e, s2, w2, k, rfl, rfl⟩ | ⟨e, s2, ⟨_, _, k⟩, rfl⟩
    · exact ⟨⟨f3, o.grow.setEnv e, o.others, o.ctl⟩, b0, _, s.next, true, 0, eo, rfl, ec, Nat.le_refl _⟩
    · rcases k with ⟨e0, k⟩ | ⟨_, _, _, ⟨e0, k⟩, _⟩ <;>
        exact k.leave o (Nat.le_refl _) (Nat.le_of_lt nj) f3 rfl rfl rfl rfl rfl rfl rfl
    · obtain ⟨_, ⟨e0, k⟩, _⟩ := k
      exact k.leave o (Nat.le_refl _) (Nat.le_of_lt nj) f3 rfl rfl rfl rfl rfl rfl rfl

/-- The state in the body of `try`, before the transaction: `s.next` is the connection, `j` the dictionary `pending`. -/
structure Tried (q : Prop) (r : Ref) (i j : Nat) (s : St) (w w1 : World) (u : Supply) (s2 : St) : Prop where
  live : s2.mode = .live
  quiet : q → Quiet s2.env
  sup : supply s2.env = u
  op : Opening r i s w s2 w1
  obj : s2.cell i = some (.inst .Store (openFs0 r s.next j))
  conn : s2.cell s.next = some (.conn (.store r) true 0)
  pend : s2.cell j = some (.dict [])
  lt : j < s2.next

section
variable {q : Prop} {r : Ref} {i j : Nat} {s s2 : St} {w w1 : World} {u : Supply}
theorem Tried.env (h : Tried q r i j s w w1 u s2) {e : HEnv} (hq : q → Quiet e) (hu : supply e = supply s2.env) :
    Tried q r i j s w w1 u (s2.setEnv e) :=
  ⟨h.live, hq, hu.trans h.sup, ⟨h.op.files, h.op.grow.setEnv e, h.op.others, h.op.ctl⟩, h.obj, h.conn, h.pend, h.lt⟩
theorem Tried.alloc (h : Tried q r i j s w w1 u s2) (li : i < s.next) (nj : s.next < j) (x : Cell) :
    Tried q r i j s w w1 u (s2.alloc x) := by
  have := h.lt
  have old : ∀ l, l ≤ j → (s2.alloc x).cell l = s2.cell l := fun l hl => by rw [cell_alloc, ite_eq_right (by omega)]
  exact ⟨h.live, h.quiet, h.sup, ⟨h.op.files, h.op.grow.alloc x, h.op.others, h.op.ctl⟩, (old i (by omega)).trans h.obj,
    (old _ (by omega)).trans h.conn, (old j (Nat.le_refl _)).trans h.pend, Nat.lt_succ_of_lt this⟩
theorem Tried.left (h : Tried q r i j s w w1 u s2) (e : HEnv) {L : PyBC.Env Obj} (b0 : L n!"self" = some (.obj (.ref i))) :
    Opening r i s w (s2.setEnv e) w1 ∧ HalfOpen r i s L (s2.setEnv e) :=
  ⟨⟨h.op.files, h.op.grow.setEnv e, h.op.others, h.op.ctl⟩, b0, _, s.next, true, 0, h.obj, rfl, h.conn, Nat.le_refl _⟩
end

/-- The body of `try`, from the two PRAGMAs to `self._sweep()`. The object `i` has the attributes from before the `try`. -/
theorem epOpen_try_body (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s s1 : St) (w w1 : World) (r : Ref) (i j low m : Nat) (z : Store)
    (u : Supply) (o : Tried q r i j s w w1 u s1) (hw : w1.store = w.store) (li : i < s.next)
    (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none) (hx : w.store r = some z) (hn : (w1.handle r).pending = [])
    (hm : q → z.mark + 3 < 9223372036854775808) (fits : q → Loads z) (nj : s.next < j) (hm2 : 16 ≤ m)
    (L : PyBC.Env Obj) (b0 : L n!"self" = some (.obj (.ref i))) (b1 : L n!"minimum" = some (nat low)) :
    Done (EndsL q s.txns (do
          Host.mayRefuse
          let _ ← Host.transaction (.store r) (epOpenBody r low)
          let _ ← Host.Endpoint.writeAnchor r
          let _ ← Host.Endpoint.sweep r
          pure ()) w1 u
        (fun _ fl _ s3 w3 => fl = .go ∧ Opening r i s w s3 w3 ∧ ∃ n', IsOpen q r 3 s w s3 w3 ⟨i, s.next, j, oddBlocks z⟩ n')
        (fun L' s3 w3 => Opening r i s w s3 w3 ∧ HalfOpen r i s L' s3))
      (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_try none L s1) := by
  unfold epOpen_try
  ev [o.live, o.obj, o.conn, b0, openFs0, nameBeq, run_sync]
  have hq := o.quiet
  disk e1 he
  rotate_left
  · go
    exact Ends.refused he hq o.sup o.live (isExc _ _) (fun nq => .bind_raised (may_refused nq)) (o.left e1 b0)
  · go
    exact Ends.lost he hq o.sup rfl (fun nq => .bind_died (may_lost nq)) (by rw [← o.op.grow.txns]; exact o.op.files.undone)
  have o2 := (o.env (he.next hq) he.supply).alloc li nj (.cursor [] (.obj (.neg 0)))
  clear he hq o
  generalize (s1.setEnv e1).alloc _ = s2 at o2 ⊢
  ev [o2.live, o2.obj, o2.conn, b0, openFs0, nameBeq, run_secure]
  have hq := o2.quiet
  disk e2 he
  rotate_left
  · go
    exact Ends.refused he hq o2.sup o2.live (isExc _ _) (fun nq => .bind_raised (may_refused nq)) (o2.left e2 b0)
  · go
    exact Ends.lost he hq o2.sup rfl (fun nq => .bind_died (may_lost nq)) (by rw [← o2.op.grow.txns]; exact o2.op.files.undone)
  have o3 := (o2.env (he.next hq) he.supply).alloc li nj (.cursor [] (.obj (.neg 0)))
  clear he hq o2
  generalize (s2.setEnv e2).alloc _ = s3 at o3 ⊢
  refine Done.stepL runs_may ?_
  ev []
  have t3 := o3.op.grow.txns
  have run := epOpen_with_run q C d y s s3 w w1 r i j low m z o3.live o3.quiet o3.op hw li hj hx hn hm fits o3.obj o3.conn o3.pend nj o3.lt hm2
    L b0 b1
  rw [t3, o3.sup] at run
  refine Done.seqL (F := fun o => thenS o (next fun L s => evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_last none L s))
    run ?_ ?_ ?_
  · rintro _ fl L4 s4 w4 h4 q4 ⟨rfl, b4, o4, ⟨n', is⟩, mk⟩
    ev []
    have t4 := o4.grow.txns
    rw [← t4]
    refine epOpen_last_run q C d y s s4 w w4 r i n' m ⟨i, s.next, j, oddBlocks z⟩ h4 q4 o4 is rfl (by rw [t4]; exact hj _ (Nat.le_refl _))
      (fun x => by have := hm x; omega) L4 b4
  · rintro v L4 s4 w4 h4 q4 hv e
    ev []
    exact ⟨v, L4, rfl, hv, e⟩
  · intro v L4 s4 h4
    ev []
    exact ⟨v, L4, rfl⟩

/-- Without a store of the device both sides refuse: `sqlite3.connect` with `mode=rw` finds no file, and the translation has no row. -/
theorem no_store {q : Prop} {r : Ref} {low : Nat} {w : World} {u : Supply} (hx : w.store r = none) :
    Runs q (do
      Host.mayRefuse
      Host.setAttr r fun h => {h with pending := []}
      Host.cleanup (do
          Host.mayRefuse
          let _ ← Host.transaction (.store r) (epOpenBody r low)
          let _ ← Host.Endpoint.writeAnchor r
          let _ ← Host.Endpoint.sweep r
          pure ()) (do
        let _ ← Host.closeHandle r
        pure ())) w u .raised (handled (Part.restore (.store r) w (handled w r {w.handle r with pending := []})) r .blank) u := by
  refine .bind runs_may (.bind .memory (.cleanup_then (.bind runs_may (.bind_raised (.rollback (.bind_raised (.fails ?_)))))
    (.bind (.bind (a := ()) (w1 := handled (Part.restore (.store r) w (handled w r {w.handle r with pending := []})) r .blank)
      (by unfold Host.closeHandle; exact .memory) (.pure _)) .raise)))
  show Option.map _ (w.store r) = none
  rw [hx]; rfl

set_option maxRecDepth 4000 in
/-- The function has no variables of an outer function. -/
theorem epOpen_closure : Endpoint_open_src.closure Endpoint_open_around.outer = [] := rfl

/-- **`Endpoint.__init__`.** The object `i` is new and has no attributes. If the call returns, the endpoint is open: it has the configuration of
the store, and its mark is one more than that of the store, which the anchor had. What an undisturbed run needs of the store is `Loads`, and
room for three marks. -/
theorem raw_epOpen (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (i minimum : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (hi : s.cell i = some (.inst .Store [])) (li : i < s.next) (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (hm : q → ∀ z, w.store r = some z → z.mark + 3 < 9223372036854775808) (fits : q → ∀ z, w.store r = some z → Loads z) :
    Ends q s.txns (Host.Endpoint.open r minimum) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Opening r i s w s' w' ∧ ∃ a n, a.obj = i ∧ IsOpen q r 3 s w s' w' a n)
      (fun s' w' => Opening r i s w s' w')
      (call C (d + 4) .Endpoint_open none y [.obj (.ref i), storeV r, anchorV r, nat minimum] [] s) := by
  refine of_tree Endpoint_open_same C (d + 3) .Endpoint_open none rfl y _ _ s epOpen_sc
    [n!"self", n!"path", n!"anchor", n!"minimum"] false 16 rfl (congrArg List.length epOpen_closure).symm epOpen_scope rfl rfl
    (congrArg (_ ++ ·) epOpen_closure) ?_
  rw [epOpen_split]
  ev [Endpoint_open_src, Src.eval, epOpen_body, h, hi]
  ev [storeV, anchorV, placeOf, nameBeq, bindAll, h, hi]
  disk e1 he
  rotate_left
  · go
    exact Ends.refused he hq rfl h (isExc _ _) (fun nq => .bind_raised (may_refused nq)) ⟨f, (Grow.refl _ s).setEnv e1, fun _ _ => rfl, rfl⟩
  · go
    exact Ends.lost he hq rfl rfl (fun nq => .bind_died (may_lost nq)) f.undone
  have hue := he.supply
  have hqe := he.next hq
  clear he
  have g1 := (Grow.refl [i] s).setEnv e1
  rcases hx : s.world.store r with _ | z
  · ev [h, hx]
    have hx' : w.store r = none := by rw [f.store]; exact hx
    refine Ends.raises h hqe (isExc _ _) (by rw [show supply (s.setEnv e1).env = supply s.env from hue]; exact no_store hx') ?_
    refine ⟨⟨?_, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩, g1, fun r' hr => ?_, rfl⟩
    · show Host.put w.store r (w.store r) = s.world.store
      rw [f.store]; funext x; unfold Host.put; split
      · rename_i e; rw [e]
      · rfl
    · show Host.put (Host.put w.handle r _) r _ r' = _
      rw [Host.put_other _ _ _ _ hr, Host.put_other _ _ _ _ hr]
  have n1 : i ≠ s.next := by omega
  have n2 : i ≠ s.next + 1 := by omega
  have hx' : w.store r = some z := by rw [f.store]; exact hx
  ev [h, hi, hx, n1, n2, nameBeq]
  refine Done.step runs_may ?_
  refine Done.step .memory ?_
  have o1 : Tried q r i (s.next + 1) s w (handled w r {w.handle r with pending := []}) (supply s.env)
      (((((s.setEnv e1).alloc (.conn (.store r) true 0)).setCell i (.inst .Store (setField n!"db" (.obj (.ref s.next)) []))).alloc
        (.dict [])).setCell i (.inst .Store (openFs0 r s.next (s.next + 1)))) := by
    refine ⟨h, hqe, hue, ⟨⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩, ?_, fun r' hr => Host.put_other _ _ _ _ hr, rfl⟩,
      ?_, ?_, ?_, ?_⟩
    · exact (((g1.alloc _).setCell i _ (.inr (List.mem_singleton.mpr rfl))).alloc _).setCell i _ (.inr (List.mem_singleton.mpr rfl))
    · ev []
    · ev [Ne.symm n1, Nat.ne_of_lt (Nat.lt_succ_self _)]
    · ev [Ne.symm n2]
    · exact Nat.lt_succ_self _
  generalize hL : (Env.set _ n!"self" _ : PyBC.Env Obj) = L
  have b0 : L n!"self" = some (.obj (.ref i)) := by subst hL; ev [nameBeq]
  have b1 : L n!"minimum" = some (nat minimum) := by subst hL; ev [nameBeq]
  generalize hs1 : St.setCell (St.alloc _ _) i _ = s1
  have o2 : Tried q r i (s.next + 1) s w (handled w r {w.handle r with pending := []}) (supply s.env) s1 := by
    subst hs1; exact o1
  clear o1 hs1 hL
  have body := epOpen_try_body q C d y s s1 w _ r i (s.next + 1) minimum 16 z (supply s.env) o2 rfl li hj hx'
    (by show Handle.pending (Host.put _ r _ r) = []; rw [Host.put_same]) (fun x => hm x z hx') (fun x => fits x z hx') (Nat.lt_succ_self _)
    (Nat.le_refl _) L b0 b1
  have run := epOpen_try_run C d y s s1 w _ r i 16 (supply s.env) hj L body
  refine Done.congr (hm_bind_pure _).symm (Done.seq (F := fun o => wrap false (prims C (call C (d + 3)) .Endpoint_open y).opc
    (thenS o (next fun L s => evalSs (prims C (call C (d + 3)) .Endpoint_open y) 16 epOpen_sc .nil none L s))) run ?_ ?_ ?_)
  · rintro _ fl L4 s4 w4 h4 q4 ⟨rfl, o4, is⟩
    ev []
    exact Ends.ret rfl h4 q4 (.pure _) ⟨rfl, o4, _, _, rfl, is.choose_spec⟩
  · rintro v L4 s4 w4 h4 q4 hv e
    exact ⟨v, rfl, hv, e⟩
  · intro v L4 s4 h4
    exact ⟨v, rfl⟩

/-- `Endpoint.__init__` as `Core.__init__` asks for it: three steps. -/
theorem epOpen_opens (q : Prop) (C : Crypto) (d : Nat) (r : Ref) (minimum : Nat) (w : World)
    (hm : q → ∀ z, w.store r = some z → z.mark + 3 < 9223372036854775808) (fits : q → ∀ z, w.store r = some z → Loads z) :
    OpensStore q C d 3 r minimum w :=
  fun y s i h hq f hi li hj => raw_epOpen q C d y s w r i minimum h hq f hi li hj hm fits

end BCRun
