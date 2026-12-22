import BCRun.OpenTree
import BCRun.Opened
import BCRun.Side

set_option autoImplicit false

/-! `Endpoint.__init__`: what follows the transaction (`self._write_anchor()`, `self._sweep()`), and the handler
`except BaseException: self.db.close(); raise`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Store Part find mayRefuse)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The store of `r` holds the device `d` and the side `x`. -/
def SameDev (r : Ref) (d : Host.Device) (x : Role) (w : World) : Prop := ∃ z, w.store r = some z ∧ z.dev = d ∧ z.role = x

namespace SameDev
variable {α : Type} {r : Ref} {d : Host.Device} {x : Role} {t : HM α}
theorem same {f : World → Option (α × World)} (h : ∀ w a w1, f w = some (a, w1) → w1.store = w.store) :
    Holds (SameDev r d x) (Host.access f) := .access fun w a w1 i e => by unfold SameDev; rw [h w a w1 e]; exact i
theorem find (f : World → Option α) : Holds (SameDev r d x) (find f) := same fun w a w1 e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; rfl
theorem attr (p : Ref) (f : Host.Handle → α) : Holds (SameDev r d x) (Host.attr p f) := fun _ _ i => i
theorem setAttr (p : Ref) (f : Host.Handle → Host.Handle) : Holds (SameDev r d x) (Host.setAttr p f) := fun _ _ i => i
theorem ask (p : Ref) (f : Host.Device → α) : Holds (SameDev r d x) (Host.Sql.ask p f) := .bind (find _) fun _ => .pure _
theorem exec {f : Store → Option (α × Store)} (h : ∀ s a t, f s = some (a, t) → t.dev = s.dev ∧ t.role = s.role) :
    Holds (SameDev r d x) (Host.Sql.exec r f) := .access fun w a v i e => by
  obtain ⟨z, hz, hd, hr⟩ := i
  simp only [hz, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨⟨a, t⟩, hf, _, rfl⟩ := e
  exact ⟨t, Host.put_same _ _ _, (h _ _ _ hf).1.trans hd, (h _ _ _ hf).2.trans hr⟩
theorem publishMark : Holds (SameDev r d x) (Host.publishMark r) := by
  intro e w i
  unfold Host.publishMark Host.replace
  rcases e.fault with ⟨y, e1⟩
  cases y <;> exact i
theorem dropStaged (p : Ref) : Holds (SameDev r d x) (Host.dropStaged p) := by
  have h : ∀ f : World → World, (∀ w, (f w).store = w.store) → Holds (SameDev r d x) (Host.durable f) := fun f h e w i => by
    have j : SameDev r d x (f w) := by unfold SameDev; rw [h w]; exact i
    unfold Host.durable
    rcases e.fault with ⟨y, e1⟩
    cases y <;> dsimp only <;> first | exact i | exact j
  exact .bind (h _ fun _ => rfl) fun _ => h _ fun _ => rfl
theorem transaction (h : Holds (SameDev r d x) t) : Holds (SameDev r d x) (Host.transaction (.store r) t) := by
  intro e w i
  have back : ∀ v : World, SameDev r d x (Part.restore (.store r) w v) := fun v => by
    obtain ⟨z, hz, k⟩ := i
    exact ⟨z, (Host.put_same _ _ _).trans hz, k⟩
  unfold Host.transaction
  rcases e.fault with ⟨y, e1⟩
  cases y <;> dsimp only <;> try exact i
  have j := h e1 w i
  rcases ht : t e1 w with ⟨a | _ | _, e2, v⟩ <;> rw [ht] at j <;> dsimp only at j ⊢
  · rcases e2.fault with ⟨y, e3⟩
    cases y <;> dsimp only <;> first | exact j | exact back _
  · exact back _
  · exact back _
theorem step (h : Holds (SameDev r d x) t) : Holds (SameDev r d x) (Host.Endpoint.step r t) := by
  have choice : Holds (SameDev r d x) Host.choice := fun _ _ i => i
  have changed : ∀ b, Holds (SameDev r d x) (Host.Sql.changed r b) := fun b => .bind (find _) fun _ => .ite choice (.pure _)
  have get : ∀ {A : Type} (g : Store → A), Holds (SameDev r d x) (Host.Sql.row r >>= fun s => Pure.pure (g s)) :=
    fun _ => .bind (find _) fun _ => .pure _
  unfold Host.Endpoint.step Host.Endpoint.anchored Host.readMark Host.Endpoint.writeAnchor
  refine .bind (transaction (.bind (get _) fun _ => .bind (attr _ _) fun _ => .ite .raise (.bind (get _) fun _ =>
    .bind (attr _ _) fun _ => .bind (.ite (.pure _) (.bind (find _) fun _ => .bind (attr _ _) fun _ => .pure _)) fun _ =>
    .ite .raise (.bind (find _) fun _ => .bind h fun _ => .bind (changed _) fun _ => .bind
      (.ite (.bind (attr _ _) fun _ => .bind (exec fun _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) fun _ => .pure _) (.pure _))
      fun _ => .pure _)))) fun ⟨_, _⟩ => .bind
    (.ite (.bind (setAttr _ _) fun _ => .bind (.bind publishMark fun _ => .pure _) fun _ => .pure _) (.pure _)) fun _ => .pure _
/-- `_sweep` clears the intent only. -/
theorem sweep : Holds (SameDev r d x) (Host.Endpoint.sweep r) := by
  unfold Host.Endpoint.sweep
  refine .bind (step (.bind (.bind (find _) fun _ => .pure _) fun _ => .bind (ask _ _) fun _ => .pure _)) fun t => ?_
  rcases t with v | ⟨_ | p, b⟩
  · exact .pure _
  · exact .pure _
  · exact .bind (.ite (.bind (dropStaged _) fun _ => .pure _) (.pure _)) fun _ =>
      step (.bind (exec fun _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) fun _ => .pure _)
theorem writeAnchor : Holds (SameDev r d x) (Host.Endpoint.writeAnchor r) := .bind publishMark fun _ => .pure _
end SameDev

theorem SameConf.dropStaged (r p : Ref) : SameConf r (Host.dropStaged p) := by
  unfold Host.dropStaged Host.durable
  refine .bind ?_ fun _ => ?_ <;>
  · intro e w i
    dsimp only at i ⊢
    generalize e.fault = z at i ⊢
    obtain ⟨y, e1⟩ := z
    cases y <;> dsimp only at i ⊢ <;> first | rfl | exact absurd rfl i
theorem SameConf.sweep (r : Ref) : SameConf r (Host.Endpoint.sweep r) := by
  unfold Host.Endpoint.sweep
  refine .bind (.step _ (.bind (.bind (.find _) fun _ => .pure _) fun _ => .bind (.ask _ _) fun _ => .pure _)) fun t => ?_
  rcases t with v | ⟨_ | p, b⟩
  · exact .pure _
  · exact .pure _
  · exact .bind (.ite (.bind (.dropStaged _ _) fun _ => .pure _) (.pure _)) fun _ =>
      .step _ (.bind (.exec _ _) fun _ => .pure _)
theorem SameConf.writeAnchor (r : Ref) : SameConf r (Host.Endpoint.writeAnchor r) := .bind (.publishMark _) fun _ => .pure _

/-- What the handler of `__init__` needs after every exception: `self` is the object `i`, its attribute `db` is a connection to the store
of `r`, and this connection is a cell that is newer than the state `s` of the call. -/
def HalfOpen (r : Ref) (i : Nat) (s : St) (L : PyBC.Env Obj) (s' : St) : Prop :=
  L n!"self" = some (.obj (.ref i)) ∧ ∃ fs c b n, s'.cell i = some (.inst .Store fs) ∧ fs.lookup n!"db" = some (.obj (.ref c)) ∧
    s'.cell c = some (.conn (.store r) b n) ∧ s.next ≤ c

/-- After a method of the endpoint that `__init__` has made. -/
theorem HalfOpen.of_ep {r : Ref} {a : Adr} {n : Nat} {s s' : St} {w' : World} {L : PyBC.Env Obj} (e : Ep s' w' r a n)
    (h : s.next ≤ a.db) (b0 : L n!"self" = some (.obj (.ref a.obj))) : HalfOpen r a.obj s L s' :=
  ⟨b0, _, a.db, true, n, e.obj, rfl, e.conn, h⟩

/-- `Opening.next` while the object itself is the cell `c`. -/
theorem Opening.after {r : Ref} {c k n : Nat} {a : Adr} {s s2 s3 : St} {w w2 w3 : World} (h : Opening r c s w s2 w2)
    (p : PostM k r a n s2 w2 s3 w3) (own : ∀ i ∈ a.own, s.next ≤ i ∨ i = c) : Opening r c s w s3 w3 :=
  ⟨p.files, ⟨Nat.le_trans h.grow.next p.grow.next, fun j hj hk =>
      (p.grow.cells j (Nat.lt_of_lt_of_le hj h.grow.next) (fun e => by
        simp only [List.mem_singleton] at hk
        have := own j e; omega)).trans (h.grow.cells j hj hk),
    p.grow.txns.trans h.grow.txns, p.grow.out.trans h.grow.out, h.grow.saves.trans p.grow.saves⟩,
    fun r' hr => (p.others r' hr).trans (h.others r' hr), p.ctl.trans h.ctl⟩

/-- An opened endpoint after a method that keeps the device and the configuration. -/
theorem IsOpen.next {q : Prop} {r : Ref} {k k' n n' : Nat} {s s2 s3 : St} {w w2 w3 : World} {a : Adr} (h : IsOpen q r k s w s2 w2 a n)
    (p : PostM k' r a n s2 w2 s3 w3) (e' : Ep s3 w3 r a n') (hd : ∀ d x, SameDev r d x w2 → SameDev r d x w3)
    (hc : config (w3.handle r) = config (w2.handle r)) : IsOpen q r (k + k') s w s3 w3 a n' := by
  obtain ⟨-, h1, h2, h3, z, z2, hz, hz2, d2, r2, c2, m2⟩ := h
  obtain ⟨z3, hz3, d3, r3⟩ := hd _ _ ⟨z2, hz2, rfl, rfl⟩
  exact ⟨e', h1, h2, h3, z, z3, hz, hz3, d3.trans d2, r3.trans r2, hc.trans c2, by have := p.mark; omega⟩

/-- **`Endpoint.__init__` behind the transaction**: the mark goes into the anchor, and `_sweep` clears a hand-over that was not finished. -/
theorem epOpen_last_run (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s s2 : St) (w w2 : World) (r : Ref) (i n m : Nat) (a : Adr)
    (h : s2.mode = .live) (hq : q → Quiet s2.env) (o : Opening r i s w s2 w2) (is : IsOpen q r 1 s w s2 w2 a n) (ha : a.obj = i)
    (ht : s2.txns.lookup a.db = none) (hm : q → (w2.handle r).mark + 2 < 9223372036854775808)
    (L : PyBC.Env Obj) (b0 : L n!"self" = some (.obj (.ref i))) :
    Done (EndsL q s2.txns (do
          let _ ← Host.Endpoint.writeAnchor r
          let _ ← Host.Endpoint.sweep r
          pure ()) w2 (supply s2.env)
        (fun _ fl _ s3 w3 => fl = .go ∧ Opening r i s w s3 w3 ∧ ∃ n', IsOpen q r 3 s w s3 w3 a n')
        (fun L' s3 w3 => Opening r i s w s3 w3 ∧ HalfOpen r i s L' s3))
      (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_last none L s2) := by
  subst ha
  have f2 := o.files
  have e2 := is.ep
  have eo := e2.obj
  have ld := is.db
  ev [epOpen_last, h, b0, eo]
  have own : ∀ j ∈ a.own, s.next ≤ j ∨ j = a.obj := fun j hj => by
    have := is.db; have := is.pend
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  have bad : ∀ (k : Nat) (s3 : St) (w3 : World), PostM k r a n s2 w2 s3 w3 →
      Opening r a.obj s w s3 w3 ∧ HalfOpen r a.obj s L s3 := fun k s3 w3 p => by
    obtain ⟨n3, e3, -, -⟩ := p.ep
    exact ⟨o.after p own, .of_ep e3 ld b0⟩
  calleeL (raw_writeAnchor q C (d + 2) noYield s2 w2 r a n h hq f2 e2).imp
    (E' := fun s3 w3 => Opening r a.obj s w s3 w3 ∧ HalfOpen r a.obj s L s3) (fun _ _ _ _ k => k) (fun _ _ => bad 0 _ _)
  intro v s3 x w3 h3 q3 ⟨hv, p3⟩ hrun
  subst v
  have c3 := (SameConf.writeAnchor r).run hrun nofun
  have d3 : ∀ d x, SameDev r d x w2 → SameDev r d x w3 := fun _ _ => SameDev.writeAnchor.run hrun
  have t3 : s3.txns.lookup a.db = none := by rw [p3.grow.txns]; exact ht
  have m3 := p3.mark
  obtain ⟨n3, e3, l3, -⟩ := p3.ep
  have f3 := p3.files
  rw [← p3.grow.txns]
  ev [h3, b0, e3.obj]
  calleeL (raw_sweep q C d noYield s3 w3 r a n3 h3 q3 f3 e3 t3 (fun x => by have := hm x; omega)).imp
    (E' := fun s4 w4 => Opening r a.obj s w s4 w4 ∧ HalfOpen r a.obj s L s4) (fun _ _ _ _ k => k)
    (fun _ _ p => bad 2 _ _ (PostM.next p3 e3 p (by omega)))
  intro v s4 x w4 h4 q4 ⟨hv, p4⟩ hrun
  subst v
  go
  obtain ⟨n4, e4, -, -⟩ := p4.ep
  exact Ends.ret rfl h4 q4 (.pure _) ⟨rfl, (o.after p3 own).after p4 own, n4,
    (is.next p3 e3 d3 c3).next p4 e4 (fun _ _ => SameDev.sweep.run hrun) ((SameConf.sweep r).run hrun nofun)⟩

/-- **The handler `except BaseException: self.db.close(); raise`** of `Endpoint.__init__`: the connection is closed, the exception goes on. -/
theorem epOpen_handler_run (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s s2 : St) (w w2 : World) (r : Ref) (i m : Nat)
    (v : V) (txns : List (Nat × Part × World)) (h : s2.mode = .live) (hq : q → Quiet s2.env) (x : IsExc v)
    (o : Opening r i s w s2 w2) (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none) (tx : s2.txns = txns)
    (L : PyBC.Env Obj) (hf : HalfOpen r i s L s2) (α : Type) (K : α → Flow Obj → PyBC.Env Obj → St → World → Prop) :
    Done (EndsL q txns ((do
          let _ ← Host.closeHandle r
          pure ()) >>= fun _ => (Host.raise : HM α)) w2 (supply s2.env) K (fun _ s3 w3 => Opening r i s w s3 w3))
      (evalHs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_handler v L s2) := by
  obtain ⟨v, xs, rfl, hu⟩ := x
  obtain ⟨b0, fs, c, b, n, eo, ed, ec, lc⟩ := hf
  have t2 : s2.txns.lookup c = none := by rw [o.grow.txns]; exact hj c lc
  unfold Host.closeHandle
  simp only [tr]
  ev [epOpen_handler, h, hu, b0, eo, ed, ec, t2]
  rw [← tx]
  refine Ends.exc rfl h hq ⟨v, xs, rfl, hu⟩ (.bind .memory .raise) ?_
  obtain ⟨f, g, ot, ct⟩ := o
  refine ⟨⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩, ⟨g.next, fun l hl hk => ?_, g.txns, g.out, g.saves⟩,
    fun r' hr => (Host.put_other _ _ _ _ hr).trans (ot r' hr), ct⟩
  rw [cell_setCell, ite_eq_right (by omega)]
  exact g.cells l hl hk

/-- **The statement `try: .. except BaseException: self.db.close(); raise`** of `Endpoint.__init__`, from a theorem about the body of `try`:
whatever leaves the body, the connection exists and is newer than the call. -/
theorem epOpen_try_run {q : Prop} (C : Crypto) (d : Nat) (y : Yield) (s s1 : St) (w w1 : World) (r : Ref) (i m : Nat) (u : Supply)
    (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none) (L : PyBC.Env Obj) {α : Type} {t : HM α}
    {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop}
    (hb : Done (EndsL q s.txns t w1 u K (fun L' s3 w3 => Opening r i s w s3 w3 ∧ HalfOpen r i s L' s3))
      (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_try none L s1)) :
    Done (EndsL q s.txns (Host.cleanup t (do
          let _ ← Host.closeHandle r
          pure ())) w1 u K (fun _ s3 w3 => Opening r i s w s3 w3))
      (evalS (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc (.try_ epOpen_try epOpen_handler .nil .nil) none L s1) := by
  have handler := epOpen_handler_run q C d y s
  unfold epOpen_handler at handler ⊢
  rw [s_try]
  refine try_cleanup hb (fun v L2 s2 w2 h2 q2 x ⟨o, hf⟩ => ?_) (fun _ _ _ _ _ k => k) (fun _ _ => by ev []) (fun v L2 s2 h2 => ?_)
  · exact handler s2 w w2 r i m v s.txns h2 q2 x o hj o.grow.txns L2 hf α K
  · ev [h2]
    exact ⟨_, _, rfl⟩

end BCRun
