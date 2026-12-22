import BCRun.Block
set_option autoImplicit false

/-!
# `with self._step():`

`Endpoint._step` is a generator with `@contextmanager`. Its code object runs twice in this model: once up to
the `yield`, when the block begins, and once from the same state to the end, when the block ends.

- `step_enter` and `step_prefix`: from the start to the `yield`, for every meaning of the `yield`;
- `stepRest_stopped`, `stepRest_error`, `step_exit_same`, `step_exit_more`: from the `yield` to the end;
- `step_with`: the rule for a block in a caller, against `Host.Endpoint.step`. The body of the block is proved
  like the body of a function, from the state `Start`.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes Ref Store Part Handle World Fault put access raise choice transaction setAttr)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def self_sc (i : List Name) : Scope := ⟨[n!"self"], [], [], i⟩

theorem call_anchored (C : Crypto) (d : Nat) (y : Yield) (s : St) (r : Ref) (a : Adr) (g : Handle)
    (h : s.mode = .live) (eo : s.cell a.obj = some (.inst .Store (epFields r g a))) :
    call C (d + 1) .Endpoint_anchored none y [.obj (.ref a.obj)] [] s =
      helper C .readMark [.obj (.path (.anchor r false)), namedV g.identity] s := by
  refine of_tree (P := fun o => o = _) Endpoint_anchored_same C d .Endpoint_anchored none rfl y _ _ s
    (self_sc Endpoint_anchored_around.imports) [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [Endpoint_anchored_src, Src.eval, Endpoint_anchored_body, h, eo]
  generalize reading _ _ _ = o
  rcases o with ⟨_ | _, _⟩ <;> go

theorem call_writeAnchor (C : Crypto) (d : Nat) (y : Yield) (s : St) (r : Ref) (a : Adr) (g : Handle)
    (h : s.mode = .live) (eo : s.cell a.obj = some (.inst .Store (epFields r g a))) :
    call C (d + 1) .Endpoint_writeAnchor none y [.obj (.ref a.obj)] [] s =
      replacing (fun w => {w with anchor := Host.put w.anchor r (some (g.identity, g.mark))}) s := by
  refine of_tree (P := fun o => o = _) Endpoint_writeAnchor_same C d .Endpoint_writeAnchor none rfl y _ _ s
    (self_sc Endpoint_writeAnchor_around.imports) [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [Endpoint_writeAnchor_src, Src.eval, Endpoint_writeAnchor_body, h, eo]
  rcases replacing_cases (fun w => {w with anchor := Host.put w.anchor r (some (g.identity, g.mark))}) s with
    x | ⟨_, x | x | x⟩ <;> rw [x] <;> go

def step_sc : Scope :=
  ⟨[n!"self", n!"changed", n!"generation", n!"stored", n!"before"], [], [], Endpoint_step_around.imports⟩

/-- The statements of `_step` after the `yield`, inside the transaction and behind it. -/
def step_mid : Stmts :=
  .cons (.assign (.cons (.name n!"changed") .nil) (.boolop false (.cons (.compare (.attr (.name n!"self") n!"mark") [.isNot] (.cons (.const .none) .nil)) (.cons (.compare (.attr (.attr (.name n!"self") n!"db") n!"total_changes") [.ne] (.cons (.name n!"before") .nil)) .nil))))
   (.cons (.ite (.name n!"changed")
    (.cons (.expr (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"UPDATE options SET value=? WHERE name='mark'")) (.cons (.tuple (.cons (.binop .add (.attr (.name n!"self") n!"mark") (.const (.int 1))) .nil)) .nil)) [] .nil))
    .nil) .nil) .nil)
def step_end : Stmts :=
  .cons (.ite (.name n!"changed")
   (.cons (.aug (.attr (.name n!"self") n!"mark") .add (.const (.int 1)))
   (.cons (.expr (.call (.attr (.name n!"self") n!"_write_anchor") .nil [] .nil)) .nil)) .nil) .nil

/-- The generator `_step` reaches its `yield`: no operation fails and every check passes. -/
structure Enters (s : St) (w : World) (r : Ref) (x : Store) : Prop where
  begin_ : s.env.fault.1 = .none
  read1 : s.env.fault.2.fault.1 = .none
  read2 : s.env.fault.2.fault.2.fault.1 = .none
  read3 : s.env.fault.2.fault.2.fault.2.fault.1 = .none
  store : s.world.store r = some x
  generation : x.generation = (w.handle r).generation
  mark : x.mark = (w.handle r).mark
  anchor : s.world.anchor r = some ((w.handle r).identity, (w.handle r).mark)
  fits : (w.handle r).mark < 9223372036854775808

/-- The state at the `yield`: the transaction is open, two used cursors are on the heap. -/
def yieldSt (r : Ref) (a : Adr) (g m : Nat) (s : St) : St :=
  (((((((s.setEnv s.env.fault.2).setTxns ((a.db, .store r, s.world) :: s.txns)).setEnv
    s.env.fault.2.fault.2).alloc (.cursor [.tup [nat g]] (.obj (.neg 0)))).setCell
    s.next (.cursor [] (.obj (.neg 0)))).setEnv s.env.fault.2.fault.2.fault.2).alloc
    (.cursor [.tup [nat m]] (.obj (.neg 0)))).setCell (s.next + 1) (.cursor [] (.obj (.neg 0))) |>.setEnv
    s.env.fault.2.fault.2.fault.2.fault.2

/-- The local variables of `_step` at the `yield`. -/
def stepL (a : Adr) (g m n : Nat) : PyBC.Env Obj :=
  (((((bindAll [n!"self"] [.obj (.ref a.obj)]).set n!"changed" (some (boolV false))).set
    n!"generation" (some (nat g))).set n!"stored" (some (nat m))).set n!"before" (some (nat n)))

/-- `_step` from its `yield` on, when that has given `z`. -/
def stepRest (O : Ops Obj St) (a : Adr) (L : PyBC.Env Obj) (z : Res St) : Option (Res St) :=
  wrap true O.opc (thenS (exitS O none (.obj (.exitTxn a.db))
    (thenS (thenS (withL L (some z)) fun _ L s => some (.ok .go, L, s))
      (next fun L s => evalSs O 0 step_sc step_mid none L s)))
    (next fun L s => evalSs O 0 step_sc step_end none L s))

theorem step_prefix (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat)
    (h : s.mode = .live) (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (x : Store) (z : Enters s w r x)
    {P : Res St → Prop}
    (hp : Done P (stepRest (prims C (call C (d + 1)) .Endpoint_step y) a
      (stepL a (w.handle r).generation (w.handle r).mark n)
      (y noneV (yieldSt r a (w.handle r).generation (w.handle r).mark s)))) :
    P (call C (d + 2) .Endpoint_step none y [.obj (.ref a.obj)] [] s) := by
  obtain ⟨x1, x2, x3, x4, hx, hg, hm, ha, hf⟩ := z
  obtain ⟨eo, ec, ⟨kvs, ep, _⟩, l1, l2, l3, n1, n2, n3⟩ := e
  refine of_tree Endpoint_step_same C (d+1) .Endpoint_step none rfl y _ _ s
    step_sc [n!"self"] true 0 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [Endpoint_step_src, Src.eval, Endpoint_step_body, h, eo]
  rw [with_one]
  ev [h, eo, ec, ht, txnOf, x1, x2, x3, x4, hx, hg, hm, ha, hf, call_anchored C d _ _ r a (w.handle r), List.map_cons, List.map_nil]
  exact hp

/-- In a process that has stopped the rest of `_step` changes nothing. -/
theorem stepRest_stopped (C : Crypto) (run : Runner) (y : Yield) (a : Adr) (L : PyBC.Env Obj) (e : V) (s : St)
    (h : s.mode ≠ .live) :
    stepRest (prims C run .Endpoint_step y) a L (.error e, s) = some (.error haltV, s) := by
  unfold stepRest step_mid step_end
  ev [gate_stopped _ _ h]

/-- The body of the block has raised: the transaction is rolled back and the exception goes on. -/
theorem stepRest_error (C : Crypto) (run : Runner) (y : Yield) (a : Adr) (L : PyBC.Env Obj) (e : V) (s : St)
    (h : s.mode = .live) (p : Part) (w0 : World) (ht : s.txns.lookup a.db = some (p, w0)) :
    stepRest (prims C run .Endpoint_step y) a L (.error e, s) = some (.error e, rollback a.db s) := by
  unfold stepRest step_mid step_end
  ev [h, ht]

/-- The part of `Endpoint.step` inside the transaction, for any answer `ch` to the question whether the change count has moved although the
contents of the store have not. In the translation this is `choice`. -/
def stepBody {α : Type} (ch : HM Bool) (r : Ref) (b : HM α) : HM (Bool × α) := do
  let x ← access fun w => (w.store r).map (·, w)
  let g ← Host.attr r Handle.generation
  if x.generation ≠ g then raise else
  let y ← access fun w => (w.store r).map (·, w)
  let k ← Host.attr r Handle.mark
  let bad ← (if y.mark ≠ k then pure true else do
    let m ← Host.readMark r
    let k ← Host.attr r Handle.mark
    pure (decide (m ≠ k)) : HM Bool)
  if bad then raise else
  let before ← access fun w => (w.store r).map (·, w)
  let out ← b
  let now ← access fun w => (w.store r).map (·, w)
  let changed ← (if now = before then ch else pure true : HM Bool)
  if changed then
    let m ← Host.attr r Handle.mark
    Host.Sql.setMark r (m + 1)
    pure (changed, out)
  else pure (changed, out)

/-- `Endpoint.step` with `ch` in the place of `choice`. With `pure true` every block counts as a change: that is what SQLite does with an
UPDATE that has found its row, also when it writes the value that is there. -/
def stepAs {α : Type} (ch : HM Bool) (r : Ref) (b : HM α) : HM α := do
  let z ← transaction (.store r) (stepBody ch r b)
  if z.1 then
    setAttr r fun h => {h with mark := h.mark + 1}
    let _ ← Host.publishMark r
    pure z.2
  else pure z.2

theorem step_eq {α : Type} (r : Ref) (b : HM α) : Host.Endpoint.step r b = stepAs choice r b := by
  unfold Host.Endpoint.step stepAs stepBody
  simp only [Host.Sql.generation, Host.Sql.mark, Host.Endpoint.anchored, Host.Sql.changed, Host.Endpoint.writeAnchor, tr]
/-- The checks of `Endpoint.step` pass. -/
structure Passes (w : World) (r : Ref) (x : Store) : Prop where
  store : w.store r = some x
  generation : x.generation = (w.handle r).generation
  mark : x.mark = (w.handle r).mark
  anchor : w.anchor r = some ((w.handle r).identity, (w.handle r).mark)

/-- The store of `r` with the next mark of its handle. -/
def markStore (r : Ref) (w : World) : World :=
  {w with store := put w.store r ((w.store r).map fun x => {x with mark := (w.handle r).mark + 1})}
/-- The handle of `r` with the next mark. -/
def markHandle (r : Ref) (w : World) : World :=
  {w with handle := put w.handle r {w.handle r with mark := (w.handle r).mark + 1}}
/-- The anchor of `r` with the mark of the handle. -/
def markAnchor (r : Ref) (w : World) : World :=
  {w with anchor := put w.anchor r (some ((w.handle r).identity, (w.handle r).mark))}

section
variable {α : Type} {q : Prop} {ch : HM Bool} {r : Ref} {b : HM α} {w w2 : World} {u u2 : Supply} {x x2 : Store} {o : α}

/-- Up to the body of the block. -/
theorem stepBody_enter {res : Host.Res (Bool × α)} {w3 : World} {u3 : Supply} (z : Passes w r x)
    (h : Runs q (do
      let out ← b
      let now ← access fun w => (w.store r).map (·, w)
      let changed ← (if now = x then ch else pure true : HM Bool)
      if changed then
        let m ← Host.attr r Handle.mark
        Host.Sql.setMark r (m + 1)
        pure (changed, out)
      else pure (changed, out)) w u res w3 u3) : Runs q (stepBody ch r b) w u res w3 u3 := by
  unfold stepBody
  refine .bind (.done (a := x) (w1 := w) (by rw [z.store]; rfl)) (.bind .attr ?_)
  rw [ite_eq_right (by simp [z.generation])]
  refine .bind (.done (a := x) (w1 := w) (by rw [z.store]; rfl)) (.bind .attr ?_)
  rw [ite_eq_right (by simp [z.mark])]
  refine .bind (a := false) (w1 := w) (u1 := u)
    (.bind (a := (w.handle r).mark) (w1 := w) (.done (by simp only [z.anchor, ite_true, Option.map_some]))
      (.bind .attr ?_)) ?_
  · simp only [ne_eq, not_true_eq_false, decide_false]; exact .pure _
  · simp only [Bool.false_eq_true, ite_false]
    exact .bind (.done (a := x) (w1 := w) (by rw [z.store]; rfl)) h

theorem stepBody_ok (z : Passes w r x) (h : Runs q b w u (.ok o) w2 u2) (h2 : w2.store r = some x2) (c : Bool)
    (hc : c = false → x2 = x) (hch : x2 = x → Runs q ch w2 u2 (.ok c) w2 u2) :
    Runs q (stepBody ch r b) w u (.ok (c, o)) (if c then markStore r w2 else w2) u2 := by
  refine stepBody_enter z (.bind h (.bind (.done (a := x2) (w1 := w2) (by rw [h2]; rfl)) ?_))
  refine .bind (a := c) (w1 := w2) (u1 := u2) ?_ ?_
  · by_cases e : x2 = x
    · rw [ite_eq_left e]; exact hch e
    · rw [ite_eq_right e]
      cases c
      · exact absurd (hc rfl) e
      · exact .pure _
  · cases c
    · simp only [Bool.false_eq_true, ite_false]; exact .pure _
    · simp only [ite_true]
      refine .bind .attr (.bind (.done (a := ()) (w1 := markStore r w2) ?_) (.pure _))
      simp only [h2, markStore, Option.map_some]

/-- The transaction fails after the body: a query is refused, or the process is lost there. -/
theorem stepBody_refused (z : Passes w r x) (h : Runs q b w u (.ok o) w2 u2) (hq : ¬q) :
    Runs q (stepBody ch r b) w u .raised w2 u2 := stepBody_enter z (.bind h (.bind_raised (.refused hq)))
theorem stepBody_lost (z : Passes w r x) (h : Runs q b w u (.ok o) w2 u2) (hq : ¬q) :
    Runs q (stepBody ch r b) w u .died w2 u2 := stepBody_enter z (.bind h (.bind_died (.lost hq)))
/-- The store is gone after the body. -/
theorem stepBody_nothing (z : Passes w r x) (h : Runs q b w u (.ok o) w2 u2) (h2 : w2.store r = none) :
    Runs q (stepBody ch r b) w u .raised w2 u2 :=
  stepBody_enter z (.bind h (.bind_raised (.fails (by simp only [h2, Option.map_none]))))

theorem stepBody_raised (z : Passes w r x) (h : Runs q b w u .raised w2 u2) :
    Runs q (stepBody ch r b) w u .raised w2 u2 := stepBody_enter z (.bind_raised h)
theorem stepBody_died (z : Passes w r x) (h : Runs q b w u .died w2 u2) :
    Runs q (stepBody ch r b) w u .died w2 u2 := stepBody_enter z (.bind_died h)

/-- `stepAs` from its transaction. -/
theorem step_of {c : Bool} {res : Host.Res α} {w3 w4 : World} {u4 : Supply}
    (h : Runs q (transaction (.store r) (stepBody ch r b)) w u (.ok (c, o)) w3 u2)
    (k : Runs q (if c then do
        setAttr r fun h => {h with mark := h.mark + 1}
        let _ ← Host.publishMark r
        pure o
      else pure o : HM α) w3 u2 res w4 u4) : Runs q (stepAs ch r b) w u res w4 u4 := by
  unfold stepAs; exact .bind h k
theorem step_raised {w3 : World} (h : Runs q (transaction (.store r) (stepBody ch r b)) w u .raised w3 u2) :
    Runs q (stepAs ch r b) w u .raised w3 u2 := by unfold stepAs; exact .bind_raised h
theorem step_died {w3 : World} (h : Runs q (transaction (.store r) (stepBody ch r b)) w u .died w3 u2) :
    Runs q (stepAs ch r b) w u .died w3 u2 := by unfold stepAs; exact .bind_died h

theorem setAttr_mark (w : World) :
    Runs q (setAttr r fun h => {h with mark := h.mark + 1}) w u (.ok ()) (markHandle r w) u := .memory
theorem publish_mark (w : World) : Runs q (Host.publishMark r) w u (.ok ()) (markAnchor r w) u := .replace
end


/-- The state `s2`, `w2` inside a block that has begun in `s`, `w`: the transaction is open, only the objects
of the endpoint have changed. -/
structure Mid (r : Ref) (a : Adr) (n : Nat) (s : St) (w : World) (s2 : St) (w2 : World) (n2 : Nat) : Prop where
  files : Files s2.world w2
  ep : Ep s2 w2 r a n2
  next : s.next ≤ s2.next
  cells : ∀ i, i < s.next → i ∉ a.own → s2.cell i = s.cell i
  txns : s2.txns = (a.db, .store r, s.world) :: s.txns
  out : s2.out = s.out
  saves : s.saves <:+ s2.saves
  le : n ≤ n2
  same : n2 = n → s2.world.store r = s.world.store r
  others : ∀ r', r' ≠ r → w2.handle r' = w.handle r'
  ctl : w2.ctl = w.ctl
  mark : (w2.handle r).mark ≤ (w.handle r).mark

/-- After the end of the block: nothing but the endpoint object and its connection has changed. -/
structure Later (a : Adr) (s2 s3 : St) : Prop where
  next : s2.next ≤ s3.next
  cells : ∀ i, i < s2.next → i ≠ a.obj → i ≠ a.db → s3.cell i = s2.cell i

/-- The world after the end of the block: the next mark is written everywhere, or nothing has happened. -/
def Bump (r : Ref) (w2 w3 : World) : Prop :=
  w3 = w2 ∨ w3 = markAnchor r (markHandle r (markStore r w2))

/-- `Post` after a block that began in `s`, from the state `s2` inside it. -/
theorem Mid.post {r : Ref} {a : Adr} {n n2 n3 : Nat} {s s2 s3 : St} {w w2 w3 : World} (m : Mid r a n s w s2 w2 n2)
    (f : Files s3.world w3) (next : s2.next ≤ s3.next)
    (cells : ∀ i, i < s2.next → i ≠ a.obj → i ≠ a.db → s3.cell i = s2.cell i)
    (obj : s3.cell a.obj = some (.inst .Store (epFields r (w3.handle r) a)))
    (conn : s3.cell a.db = some (.conn (.store r) true n3)) (le : n2 ≤ n3)
    (same : n3 = n → s3.world.store r = s.world.store r)
    (pend : (w3.handle r).pending = (w2.handle r).pending) (txns : s3.txns = s.txns) (out : s3.out = s2.out)
    (saves : s3.saves = s2.saves) (others : ∀ r', r' ≠ r → w3.handle r' = w2.handle r') (ctl : w3.ctl = w2.ctl)
    (mark : (w3.handle r).mark ≤ (w2.handle r).mark + 1) : PostM 1 r a n s w s3 w3 := by
  obtain ⟨_, _, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2', n3'⟩ := m.ep
  refine ⟨f, ⟨Nat.le_trans m.next next, fun i h k => ?_, txns, out.trans m.out, by rw [saves]; exact m.saves⟩,
    ⟨n3, ⟨obj, conn, ⟨kvs, ?_, ?_⟩, Nat.lt_of_lt_of_le l1 next, Nat.lt_of_lt_of_le l2 next,
      Nat.lt_of_lt_of_le l3 next, n1, n2', n3'⟩, Nat.le_trans m.le le, same⟩,
    fun r' h => (others r' h).trans (m.others r' h), ctl.trans m.ctl, by have := m.mark; omega⟩
  · simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false, not_or] at k
    rw [cells i (Nat.lt_of_lt_of_le h m.next) k.1 k.2.1]
    exact m.cells i h (by simpa [Adr.own] using k)
  · rw [cells _ l3 (Ne.symm n2') (Ne.symm n3')]; exact ep
  · rw [pend]; exact hp


theorem Files.markStore {a w : World} (r : Ref) (x : Store) (m : Nat) (h : Files a w) (hx : a.store r = some x)
    (hm : (w.handle r).mark + 1 = m) : Files (BCRun.putStore a (.store r) {x with mark := m}) (BCRun.markStore r w) :=
  ⟨by simp only [BCRun.putStore, BCRun.markStore, h.store, hx, hm]; rfl, h.anchor, h.staged, h.stagedAnchor, h.policy, h.site⟩

/-- Rolling back does not see what was written to the store. -/
theorem restore_putStore (r : Ref) (w0 w : World) (x : Store) :
    (Part.store r).restore w0 (putStore w (.store r) x) = (Part.store r).restore w0 w := by
  simp only [Part.restore, BCRun.putStore]
  congr 1
  funext r'
  by_cases h : r' = r <;> simp [put, h]

/-- Rolling back the store of `r` on both sides gives the store that was there at the beginning. -/
theorem restore_store (r : Ref) (w0 w : World) : ((Part.store r).restore w0 w).store r = w0.store r := by
  simp [Part.restore]

section
variable {α : Type} {q : Prop} {ch : HM Bool} {r : Ref} {b : HM α} {w w2 : World} {u : Supply} {x : Store} {o : α}
  {C : Crypto} {d : Nat} {y : Yield} {s s2 : St} {a : Adr} {n n2 : Nat} (g k : Nat)

/-- What holds after a `with self._step():` block whose body gave `o` in `s2`, `w2`. -/
def StepEnd (q : Prop) (ch : HM Bool) (r : Ref) (a : Adr) (n : Nat) (s : St) (w : World) (b : HM α) (u : Supply) (o : α)
    (s2 : St) (w2 : World) (t : Res St) : Prop :=
  Ends q s.txns (stepAs ch r b) w u
    (fun o' _ t w3 => o' = o ∧ PostM 1 r a n s w t w3 ∧ Later a s2 t ∧ Bump r w2 w3) (PostM 1 r a n s w) t

theorem step_exit_same (h : s2.mode = .live) (hq : q → Quiet s2.env) (f : Files s.world w)
    (m : Mid r a n s w s2 w2 n) (ht : s.txns.lookup a.db = none) (z : Passes w r x)
    (hb : Runs q b w u (.ok o) w2 (supply s2.env)) (hch : ∀ w u, Runs q ch w u (.ok false) w u) :
    ∃ t, stepRest (prims C (call C (d + 1)) .Endpoint_step y) a (stepL a g k n) (.ok noneV, s2) = some t ∧
      StepEnd q ch r a n s w b u o s2 w2 t := by
  have hs : w2.store r = some x := by rw [m.files.store, m.same rfl, ← f.store, z.store]
  have hj := stepBody_ok z hb hs false (fun _ => rfl) (fun _ => hch _ _)
  have ho := m.ep.obj
  have hc := m.ep.conn
  have l := m.ep.obj_lt
  have hl : s2.txns.lookup a.db = some (.store r, s.world) := by rw [m.txns]; simp
  have hd : s2.txns.filter (·.1 ≠ a.db) = s.txns := by rw [m.txns]; exact filter_txns ht
  unfold stepRest step_mid step_end stepL
  ev [h, ho, hc]
  rcases commit_cases hl with c | ⟨bad, c | c | c | c⟩ <;> rw [c]
  · ev [dropTxn, h, hd]
    refine ⟨_, rfl, .returns h (fun y => (fine_of _).quiet (hq y)) (x := o) (w1 := w2) ?_ ⟨rfl, ?_, ?_, .inl rfl⟩⟩
    · ev [(fine_of _).supply]
      exact step_of (c := false) (.commit hj) (.pure _)
    · refine m.post m.files (Nat.le_refl _) (fun _ _ _ _ => rfl) ho hc (Nat.le_refl _) (fun _ => m.same rfl) rfl rfl rfl rfl
        (fun _ _ => rfl) rfl (Nat.le_succ _)
    · exact ⟨Nat.le_refl _, fun _ _ _ _ => rfl⟩
  · -- refused: rolled back
    have nq : ¬q := fun y => bad.loud (hq y)
    rw [rollback_eq (s := s2.setEnv _) (p := .store r) (w := s.world) (by exact hl)]
    ev [h, hd]
    refine ⟨_, rfl, .refusedAt bad hq h (isExc _ _) (w1 := (Part.store r).restore w w2)
      (fun _ => step_raised (Runs.commit_with hj nq).1) ?_⟩
    exact m.post (f.restoreBoth (.store r) m.files) (Nat.le_refl _) (fun _ _ _ _ => rfl) ho hc (Nat.le_refl _)
      (fun _ => restore_store _ _ _) rfl rfl rfl rfl (fun _ _ => rfl) rfl (Nat.le_succ _)
  · -- an error after the commit
    have nq : ¬q := fun y => bad.loud (hq y)
    ev [dropTxn, h, hd]
    refine ⟨_, rfl, .refusedAt bad hq h (isExc _ _) (w1 := w2)
      (fun _ => step_raised (Runs.commit_with hj nq).2.1) ?_⟩
    exact m.post m.files (Nat.le_refl _) (fun _ _ _ _ => rfl) ho hc (Nat.le_refl _) (fun _ => m.same rfl) rfl rfl
      rfl rfl (fun _ _ => rfl) rfl (Nat.le_succ _)
  · -- lost before the commit
    have nq : ¬q := fun y => bad.loud (hq y)
    ev [h]
    refine ⟨_, rfl, .lostAt bad hq rfl (w1 := (Part.store r).restore w w2)
      (fun _ => step_died (Runs.commit_with hj nq).2.2.1) ?_⟩
    rw [world_die, txns_setEnv, m.txns, undone_cons]
    exact (f.restoreBoth _ m.files).undone
  · -- lost after it
    have nq : ¬q := fun y => bad.loud (hq y)
    ev [dropTxn, h, hd]
    refine ⟨_, rfl, .lostAt bad hq rfl (w1 := w2) (fun _ => step_died (Runs.commit_with hj nq).2.2.2) ?_⟩
    rw [world_die]
    exact m.files.undone

/-- The change count has grown: the next mark is written to the store, to the object and to the anchor. -/
theorem step_exit_more (h : s2.mode = .live) (hq : q → Quiet s2.env) (f : Files s.world w)
    (m : Mid r a n s w s2 w2 n2) (ht : s.txns.lookup a.db = none) (z : Passes w r x) (hn : n2 ≠ n)
    (hf : q → (w2.handle r).mark + 1 < 9223372036854775808)
    (hb : Runs q b w u (.ok o) w2 (supply s2.env)) (hch : s2.world.store r = s.world.store r → ∀ w u, Runs q ch w u (.ok true) w u) :
    ∃ t, stepRest (prims C (call C (d + 1)) .Endpoint_step y) a (stepL a g k n) (.ok noneV, s2) = some t ∧
      StepEnd q ch r a n s w b u o s2 w2 t := by
  have hs := m.files.store
  obtain ⟨ho, hc, ⟨kvs, hp, _⟩, l1, l2, l3, n1, n2', n3⟩ := m.ep
  have hl : s2.txns.lookup a.db = some (.store r, s.world) := by rw [m.txns]; simp
  have hd : s2.txns.filter (·.1 ≠ a.db) = s.txns := by rw [m.txns]; exact filter_txns ht
  -- what is left behind when the transaction is rolled back in a state `t` that differs from `s2` in the cursor only
  have gone : ∀ (v : V) (t : St), (q → Quiet t.env) →
      Runs q (stepBody ch r b) w u .raised w2 (supply s2.env) → supply t.env = supply s2.env → IsExc v → t.mode = .live → s2.next ≤ t.next →
      (∀ i, i < s2.next → i ≠ a.db → t.cell i = s2.cell i) →
      t.cell a.db = some (.conn (.store r) true n2) ∨ t.cell a.db = some (.conn (.store r) true (n2 + 1)) →
      t.world = (Part.store r).restore s.world s2.world → t.txns = s.txns → t.out = s2.out → t.saves = s2.saves →
      StepEnd q ch r a n s w b u o s2 w2 (.error v, t) := fun v t qt hj hu hv ht hn hc hd hw h1 h2 h3 =>
    .raises ht qt hv (w1 := (Part.store r).restore w w2) (by rw [hu]; exact step_raised (.rollback hj)) (by
        rcases hd with hd | hd
        · exact m.post (by rw [hw]; exact f.restoreBoth (.store r) m.files) hn (fun i a _ c => hc i a c)
            ((hc _ l1 n1).trans ho) hd (Nat.le_refl _) (fun _ => by rw [hw]; exact restore_store _ _ _) rfl h1 h2 h3
            (fun _ _ => rfl) rfl (Nat.le_succ _)
        · exact m.post (by rw [hw]; exact f.restoreBoth (.store r) m.files) hn (fun i a _ c => hc i a c)
            ((hc _ l1 n1).trans ho) hd (Nat.le_succ _) (fun _ => by rw [hw]; exact restore_store _ _ _) rfl h1 h2 h3
            (fun _ _ => rfl) rfl (Nat.le_succ _))
  unfold stepRest step_mid step_end stepL
  ev [h, ho, hc, hn]
  by_cases x1 : s2.env.fault.1 = .none
  · rcases hx : s2.world.store r with _ | x2
    · ev [h, ho, hc, x1, hx, hl, hd]
      exact ⟨_, rfl, gone _ _ (fun y => (fine_of _).quiet (hq y)) (stepBody_nothing z hb (by rw [hs, hx]))
          (fine_of _).supply (isExc _ _) h (Nat.le_refl _) (fun _ _ _ => rfl) (.inl hc) rfl rfl rfl rfl⟩
    have hx2 : w2.store r = some x2 := by rw [hs, hx]
    by_cases fit : (w2.handle r).mark + 1 < 9223372036854775808
    · ev [h, ho, hc, x1, hx, fit]
      have hj := stepBody_ok z hb hx2 true (fun e => nomatch e) (fun e => hch (by rw [hx, e, ← z.store, f.store]) _ _)
      have hm : Files (putStore s2.world (.store r) {x2 with mark := (w2.handle r).mark + 1}) (markStore r w2) :=
        m.files.markStore r x2 _ hx rfl
      generalize hs3 : (((s2.setEnv (Host.Env.fault s2.env).snd).setWorld (putStore s2.world (Part.store r)
          { x2 with mark := (w2.handle r).mark + 1})).setCell a.db (Cell.conn (Part.store r) true (n2 + 1))).alloc
            (Cell.cursor [] (Val.lit (Const.int 1))) = s3
      have h3 : s3.mode = .live := by rw [← hs3]; exact h
      have hl3 : s3.txns.lookup a.db = some (.store r, s.world) := by rw [← hs3]; exact hl
      have hd3 : s3.txns.filter (·.1 ≠ a.db) = s.txns := by rw [← hs3]; exact hd
      have hw3 : s3.world = putStore s2.world (.store r) {x2 with mark := (w2.handle r).mark + 1} := by rw [← hs3]; rfl
      have he3 : s3.env = s2.env.fault.2 := by rw [← hs3]; rfl
      have ho3 : s3.cell a.obj = some (.inst .Store (epFields r (w2.handle r) a)) := by
        rw [← hs3]; ev [ho, n1]
      have hc3 : s3.cell a.db = some (.conn (.store r) true (n2 + 1)) := by rw [← hs3]; ev []
      have hn3 : s2.next ≤ s3.next := by rw [← hs3]; exact Nat.le_succ _
      have hk3 : ∀ i, i < s2.next → i ≠ a.db → s3.cell i = s2.cell i := fun i a b => by
        rw [← hs3]; ev [a, b]
      have hv3 : s3.out = s2.out ∧ s3.saves = s2.saves := by rw [← hs3]; exact ⟨rfl, rfl⟩
      have htx3 : s3.txns = s2.txns := by rw [← hs3]; rfl
      clear hs3
      have qe : q → Quiet s3.env := fun y => by rw [he3]; exact (fine_of _).quiet (hq y)
      have ue : supply s3.env = supply s2.env := by rw [he3]; exact (fine_of _).supply
      rw [← ue] at hj
      rcases commit_cases hl3 with c | ⟨bad, c | c | c | c⟩ <;> rw [c]
      · -- committed: the object and the anchor get the new mark
        have hf3 : Files s3.world (markHandle r (markStore r w2)) := by
          rw [hw3]; exact ⟨hm.store, hm.anchor, hm.staged, hm.stagedAnchor, hm.policy, hm.site⟩
        have qe4 : q → Quiet s3.env.fault.2 := fun y => (fine_of _).quiet (qe y)
        have hk : supply s3.env.fault.2 = supply s3.env := (fine_of _).supply
        have ht3 : Runs q (transaction (.store r) (stepBody ch r b)) w u (.ok (true, o)) (markStore r w2)
            (supply s3.env.fault.2) := by rw [hk]; exact .commit hj
        have hh : (markHandle r (markStore r w2)).handle r = {w2.handle r with mark := (w2.handle r).mark + 1} := by
          simp [markHandle, markStore]
        ev [dropTxn, h3, hd3, ho3, hc3, call_writeAnchor C d _ _ r a {w2.handle r with mark := (w2.handle r).mark + 1}]
        have mp : ∀ (t : St) (w3 : World), Files t.world w3 → s3.next ≤ t.next →
            (∀ i, i ≠ a.obj → t.cell i = s3.cell i) → w3.handle = (markHandle r (markStore r w2)).handle →
            w3.ctl = w2.ctl → t.cell a.obj = some (.inst .Store (epFields r {w2.handle r with mark := (w2.handle r).mark + 1} a)) →
            t.txns = s.txns → t.out = s3.out → t.saves = s3.saves → PostM 1 r a n s w t w3 := fun t w3 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
          m.post (n3 := n2 + 1) a1 (Nat.le_trans hn3 a2) (fun i x y z => (a3 i y).trans (hk3 i x z)) (by rw [a4, hh]; exact a6)
            ((a3 _ (Ne.symm n1)).trans hc3) (Nat.le_succ _) (fun e => absurd e (by have := m.le; omega))
            (by rw [a4, hh]) a7 (a8.trans hv3.1) (a9.trans hv3.2)
            (fun r' z => by rw [a4]; simp only [markHandle, markStore, put, z, ite_false]) a5
            (by rw [a4, hh]; exact Nat.le_refl _)
        rcases replacing_cases _ _ with c | ⟨bad, c | c | c⟩ <;> rw [c]
        · ev [h3]
          refine ⟨_, rfl, .returns h3 (fun y => (fine_of _).quiet (qe4 y)) (x := o)
            (w1 := markAnchor r (markHandle r (markStore r w2))) ?_ ⟨rfl, ?_, ?_, .inr rfl⟩⟩
          · ev [(fine_of _).supply]
            refine step_of ht3 ?_
            rw [ite_eq_left rfl]
            exact .bind (setAttr_mark _) (.bind (publish_mark _) (.pure _))
          · refine mp _ _ ⟨hf3.store, ?_, hf3.staged, hf3.stagedAnchor, hf3.policy, hf3.site⟩ (Nat.le_refl _)
              (fun i z => ?_) rfl rfl ?_ rfl rfl rfl
            · simp only [markAnchor, hh, hf3.anchor]; rfl
            · ev [z]
            · ev []
          · exact ⟨hn3, fun i a b c => by ev [b, hk3 i a c]⟩
        · ev [h3]
          refine ⟨_, rfl, .refusedAt bad qe4 h3 (isExc _ _) (w1 := markHandle r (markStore r w2)) (fun nq => ?_) ?_⟩
          · refine step_of ht3 ?_
            rw [ite_eq_left rfl]
            exact .bind (setAttr_mark _) (.bind_raised (.replace_refused nq))
          · exact mp _ _ hf3 (Nat.le_refl _) (fun i z => by ev [z]) rfl rfl (by ev []) rfl rfl rfl
        · ev [h3]
          refine ⟨_, rfl, .lostAt bad qe4 rfl (w1 := markHandle r (markStore r w2)) (fun nq => ?_) ?_⟩
          · refine step_of ht3 ?_
            rw [ite_eq_left rfl]
            exact .bind (setAttr_mark _) (.bind_died (.replace_lost nq))
          · rw [world_die]; exact hf3.undone
        · ev [h3]
          refine ⟨_, rfl, .lostAt bad qe4 rfl (w1 := (markAnchor r (markHandle r (markStore r w2))).lost) (fun nq => ?_) ?_⟩
          · refine step_of ht3 ?_
            rw [ite_eq_left rfl]
            exact .bind (setAttr_mark _) (.bind_died (.replace_lostLate nq))
          · rw [world_die]
            exact Files.undone (l := s.txns)
              ⟨hf3.store, by simp only [World.lost, markAnchor, hh, hf3.anchor]; rfl, hf3.staged, hf3.stagedAnchor,
                hf3.policy, hf3.site⟩
      · -- refused: rolled back
        ev [h3, hl3, hd3]
        refine ⟨_, rfl, gone _ _ (fun y => absurd (qe y) bad.loud) (stepBody_refused z hb fun y => bad.loud (qe y)) (bad.supply.trans ue) (isExc _ _) h3 hn3 hk3 (.inr hc3) ?_
          rfl hv3.1 hv3.2⟩
        ev [hw3]; exact restore_putStore _ _ _ _
      · ev [dropTxn, h3, hd3]
        refine ⟨_, rfl, .refusedAt bad qe h3 (isExc _ _) (w1 := markStore r w2)
          (fun nq => step_raised (Runs.commit_with hj nq).2.1) ?_⟩
        exact m.post (n3 := n2 + 1) (by rw [← hw3] at hm; exact hm) hn3 (fun i a _ c => hk3 i a c) ho3 hc3 (Nat.le_succ _)
          (fun e => absurd e (by have := m.le; omega)) rfl rfl hv3.1 hv3.2 (fun _ _ => rfl) rfl (Nat.le_succ _)
      · ev [h3]
        refine ⟨_, rfl, .lostAt bad qe rfl (w1 := (Part.store r).restore w (markStore r w2))
          (fun nq => step_died (Runs.commit_with hj nq).2.2.1) ?_⟩
        have ht4 : s3.txns = (a.db, .store r, s.world) :: s.txns := by rw [htx3, m.txns]
        rw [world_die, txns_setEnv, ht4, undone_cons]
        rw [← hw3] at hm
        exact (f.restoreBoth _ hm).undone
      · ev [h3, dropTxn, hd3]
        refine ⟨_, rfl, .lostAt bad qe rfl (w1 := markStore r w2)
          (fun nq => step_died (Runs.commit_with hj nq).2.2.2) ?_⟩
        rw [world_die]
        rw [← hw3] at hm
        exact hm.undone
    · -- the next mark does not fit into the column
      ev [h, ho, hc, x1, hx, fit, hl, hd]
      exact ⟨_, rfl, gone _ _ (fun y => (fine_of _).quiet (hq y)) (stepBody_refused z hb fun y => fit (hf y)) (fine_of _).supply (isExc _ _) h (Nat.le_refl _)
          (fun _ _ _ => rfl) (.inl hc) rfl rfl rfl rfl⟩
  · rcases reading_bad .SqlOperational _ _ x1 with c | c <;> rw [c]
    · ev [h, hl, hd]
      exact ⟨_, rfl, gone _ _ (fun y => absurd (hq y) (broken_of x1).loud)
          (stepBody_refused z hb fun y => (broken_of x1).loud (hq y)) (broken_of x1).supply (isExc _ _) h (Nat.le_refl _)
        (fun _ _ _ => rfl) (.inl hc) rfl rfl rfl rfl⟩
    · ev []
      refine ⟨_, rfl, .lostAt (broken_of x1) hq rfl (w1 := (Part.store r).restore w w2)
        (fun nq => step_died (.lost_inside (stepBody_lost z hb nq))) ?_⟩
      rw [world_die, txns_setEnv, m.txns, undone_cons]
      exact (f.restoreBoth _ m.files).undone
end

@[bc] theorem restore_self (p : Part) (w : World) : p.restore w w = w := by
  cases p <;> simp [Part.restore]

/-- The next operation of the generator fails: it is refused, or the process is lost there. -/
theorem runs_failed {α : Type} {q : Prop} {p : Part} {b : HM α} {w : World} {u : Supply}
    (h : Runs q b w u .raised w u) : Runs q (transaction p b) w u .raised w u := by
  have := Runs.rollback (p := p) h
  rwa [restore_self] at this
theorem runs_gone {α : Type} {q : Prop} {p : Part} {b : HM α} {w : World} {u : Supply}
    (h : Runs q b w u .died w u) : Runs q (transaction p b) w u .died w u := by
  have := Runs.lost_inside (p := p) h
  rwa [restore_self] at this

section
variable {α : Type} {q : Prop} {ch : HM Bool} {r : Ref} {b : HM α} {w : World} {u : Supply} {x : Store} {res : Host.Res (Bool × α)}

/-- What is left of `stepBody` after the check of the generation. -/
def stepBody2 {α : Type} (ch : HM Bool) (r : Ref) (b : HM α) : HM (Bool × α) := do
  let y ← access fun w => (w.store r).map (·, w)
  let k ← Host.attr r Handle.mark
  let bad ← (if y.mark ≠ k then pure true else do
    let m ← Host.readMark r
    let k ← Host.attr r Handle.mark
    pure (decide (m ≠ k)) : HM Bool)
  if bad then raise else
  let before ← access fun w => (w.store r).map (·, w)
  let out ← b
  let now ← access fun w => (w.store r).map (·, w)
  let changed ← (if now = before then ch else pure true : HM Bool)
  if changed then
    let m ← Host.attr r Handle.mark
    Host.Sql.setMark r (m + 1)
    pure (changed, out)
  else pure (changed, out)

theorem stepBody_two (hx : w.store r = some x) (hg : x.generation = (w.handle r).generation)
    (h : Runs q (stepBody2 ch r b) w u res w u) : Runs q (stepBody ch r b) w u res w u := by
  unfold stepBody
  refine .bind (.done (a := x) (w1 := w) (by rw [hx]; rfl)) (.bind .attr ?_)
  rw [ite_eq_right (by simp [hg])]
  exact h
theorem stepBody_generation (hx : w.store r = some x) (hg : x.generation ≠ (w.handle r).generation) :
    Runs q (stepBody ch r b) w u .raised w u := by
  unfold stepBody
  refine .bind (.done (a := x) (w1 := w) (by rw [hx]; rfl)) (.bind .attr ?_)
  rw [ite_eq_left hg]
  exact .raise
theorem stepBody2_mark (hx : w.store r = some x) (hg : x.mark ≠ (w.handle r).mark) :
    Runs q (stepBody2 ch r b) w u .raised w u := by
  unfold stepBody2
  refine .bind (.done (a := x) (w1 := w) (by rw [hx]; rfl)) (.bind .attr ?_)
  rw [ite_eq_left hg]
  exact .bind (.pure _) .raise
theorem stepBody2_raised (hx : w.store r = some x) (hg : x.mark = (w.handle r).mark)
    (h : Runs q (Host.readMark r) w u .raised w u) : Runs q (stepBody2 ch r b) w u .raised w u := by
  unfold stepBody2
  refine .bind (.done (a := x) (w1 := w) (by rw [hx]; rfl)) (.bind .attr ?_)
  rw [ite_eq_right (by simp [hg])]
  exact .bind_raised (.bind_raised h)
theorem stepBody2_died (hx : w.store r = some x) (hg : x.mark = (w.handle r).mark)
    (h : Runs q (Host.readMark r) w u .died w u) : Runs q (stepBody2 ch r b) w u .died w u := by
  unfold stepBody2
  refine .bind (.done (a := x) (w1 := w) (by rw [hx]; rfl)) (.bind .attr ?_)
  rw [ite_eq_right (by simp [hg])]
  exact .bind_died (.bind_died h)
theorem stepBody2_anchor {m : Nat} (hx : w.store r = some x) (hg : x.mark = (w.handle r).mark)
    (h : Runs q (Host.readMark r) w u (.ok m) w u) (hm : m ≠ (w.handle r).mark) :
    Runs q (stepBody2 ch r b) w u .raised w u := by
  unfold stepBody2
  refine .bind (.done (a := x) (w1 := w) (by rw [hx]; rfl)) (.bind .attr ?_)
  rw [ite_eq_right (by simp [hg])]
  refine .bind (a := true) (.bind h (.bind .attr ?_)) .raise
  rw [decide_eq_true hm]; exact .pure _
end

/-- `disk` for an operation that is known to fail: refused or lost. -/
elab "diskBad" x:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let some t := g.find? fun t => t.isAppOfArity ``reading 4 && !t.hasLooseBVars
    | throwError "no disk operation is to be decided"
  let c ← Lean.Elab.Term.exprToSyntax (t.getArg! 1)
  let k ← Lean.Elab.Term.exprToSyntax (t.getArg! 2)
  let s ← Lean.Elab.Term.exprToSyntax (t.getArg! 3)
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    rcases reading_bad $c $k $s (by exact $x) with hstep | hstep <;> rw [hstep] <;> clear hstep))

/-- `_step` ends before its `yield`. -/
def Fails (q : Prop) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat) (o : Res St) : Prop :=
  ∃ v t, o = (.error v, t) ∧ ∀ {α B : Type} (ch : HM Bool) (b : HM α) (K : α → B → St → World → Prop),
    Ends q s.txns (stepAs ch r b) w (supply s.env) K (Post r a n s w) (.error v, t)
theorem Fails.done {q : Prop} {s : St} {w : World} {r : Ref} {a : Adr} {n : Nat} {v : V} {t : St}
    (h : ∀ {α B : Type} (ch : HM Bool) (b : HM α) (K : α → B → St → World → Prop),
      Ends q s.txns (stepAs ch r b) w (supply s.env) K (Post r a n s w) (.error v, t)) :
    Fails q s w r a n (.error v, t) := ⟨v, t, rfl, h⟩

theorem step_enter (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n)
    (ht : s.txns.lookup a.db = none) (hm : q → (w.handle r).mark < 9223372036854775808) :
    (∃ x, Enters s w r x ∧ Passes w r x) ∨
    Fails q s w r a n (call C (d + 2) .Endpoint_step none y [.obj (.ref a.obj)] [] s) := by
  by_cases good : ∃ x, Enters s w r x ∧ Passes w r x
  · exact .inl good
  right
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, _⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have hd := filter_txns (p := .store r) (w := s.world) ht
  refine of_tree (P := Fails q s w r a n)
    Endpoint_step_same C (d+1) .Endpoint_step none rfl y _ _ s
    step_sc [n!"self"] true 0 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [Endpoint_step_src, Src.eval, Endpoint_step_body, h, eo]
  rw [with_one]
  ev [h, eo, ec, ht]
  by_cases x1 : s.env.fault.1 = .none
  · ev [h, eo, ec, x1]
    have fs := f.store
    have q1 : q → Quiet s.env.fault.2 := fun y => (fine_of _).quiet (hq y)
    have u1 : supply s.env.fault.2 = supply s.env := (fine_of _).supply
    by_cases x2 : s.env.fault.2.fault.1 = .none
    · have q2 : q → Quiet s.env.fault.2.fault.2 := fun y => (fine_of _).quiet (q1 y)
      have u2 : supply s.env.fault.2.fault.2 = supply s.env := (fine_of _).supply.trans u1
      ev [h, eo, ec, x2]
      rcases hx : s.world.store r with _ | x
      · ev [h, hd, ht, true_and]
        refine Fails.done fun ch b K => ?_
        exact .exc u2 h q2 (isExc _ _) (step_raised (runs_failed (by
          unfold stepBody; exact .bind_raised (.fails (by rw [fs, hx]; rfl))))) (by post e0, f)
      have hx' : w.store r = some x := by rw [fs, hx]
      ev [h, eo, ec]
      by_cases hg : x.generation = (w.handle r).generation
      rotate_left
      · ev [h, hd, ht, hg]
        refine Fails.done fun ch b K => ?_
        exact .exc u2 h q2 (isExc _ _) (step_raised (runs_failed (stepBody_generation hx' hg))) (by post e0, f)
      ev [h, eo, ec, hg]
      by_cases x3 : s.env.fault.2.fault.2.fault.1 = .none
      rotate_left
      · have bad := broken_of x3
        diskBad x3
        · ev [h, hd, ht]
          refine Fails.done fun ch b K => ?_
          exact .refused bad q2 u2 h (isExc _ _) (fun nq => step_raised (runs_failed (stepBody_two hx' hg
            (by unfold stepBody2; exact .bind_raised (.refused nq))))) (by post e0, f)
        · ev []
          refine Fails.done fun ch b K => ?_
          refine .lost bad q2 u2 rfl (fun nq => step_died (runs_gone (stepBody_two hx' hg
            (by unfold stepBody2; exact .bind_died (.lost nq))))) ?_
          ev [undone_cons]; exact f.undone
      have q3 : q → Quiet s.env.fault.2.fault.2.fault.2 := fun y => (fine_of _).quiet (q2 y)
      have u3 : supply s.env.fault.2.fault.2.fault.2 = supply s.env := (fine_of _).supply.trans u2
      ev [h, eo, ec, x3, hx]
      by_cases hk : x.mark = (w.handle r).mark
      rotate_left
      · ev [h, hd, ht, hk]
        refine Fails.done fun ch b K => ?_
        exact .exc u3 h q3 (isExc _ _) (step_raised (runs_failed (stepBody_two hx' hg (stepBody2_mark hx' hk))))
          (by post e0, f)
      ev [h, eo, ec, hk, call_anchored C d _ _ r a (w.handle r)]
      by_cases x4 : s.env.fault.2.fault.2.fault.2.fault.1 = .none
      rotate_left
      · have bad := broken_of x4
        diskBad x4
        · ev [h, hd, ht]
          refine Fails.done fun ch b K => ?_
          exact .refused bad q3 u3 h (isExc _ _) (fun nq => step_raised (runs_failed (stepBody_two hx' hg
            (stepBody2_raised hx' hk (.refused nq))))) (by post e0, f)
        · ev []
          refine Fails.done fun ch b K => ?_
          refine .lost bad q3 u3 rfl (fun nq => step_died (runs_gone (stepBody_two hx' hg
            (stepBody2_died hx' hk (.lost nq))))) ?_
          ev [undone_cons]; exact f.undone
      have q4 : q → Quiet s.env.fault.2.fault.2.fault.2.fault.2 := fun y => (fine_of _).quiet (q3 y)
      have u4 : supply s.env.fault.2.fault.2.fault.2.fault.2 = supply s.env := (fine_of _).supply.trans u3
      have fa := f.anchor
      rcases ha : s.world.anchor r with _ | ⟨j, m⟩
      · ev [h, hd, ht, x4, ha]
        refine Fails.done fun ch b K => ?_
        exact .exc u4 h q4 (isExc _ _) (step_raised (runs_failed (stepBody_two hx' hg (stepBody2_raised hx' hk
          (.fails (by simp only [fa, ha, Option.map_none])))))) (by post e0, f)
      by_cases hj : j = (w.handle r).identity
      rotate_left
      · ev [h, hd, ht, x4, ha, hj]
        refine Fails.done fun ch b K => ?_
        exact .exc u4 h q4 (isExc _ _) (step_raised (runs_failed (stepBody_two hx' hg (stepBody2_raised hx' hk
          (.fails (by simp only [fa, ha, hj, ite_false, Option.map_none])))))) (by post e0, f)
      by_cases hb : m < 9223372036854775808
      rotate_left
      · ev [h, hd, ht, x4, ha, hj, hb]
        refine Fails.done fun ch b K => ?_
        by_cases hv : m = (w.handle r).mark
        · have nq : ¬q := fun y => hb (hv ▸ hm y)
          exact .exc u4 h q4 (isExc _ _) (step_raised (runs_failed (stepBody_two hx' hg (stepBody2_raised hx' hk
            (.refused nq))))) (by post e0, f)
        · exact .exc u4 h q4 (isExc _ _) (step_raised (runs_failed (stepBody_two hx' hg (stepBody2_anchor hx' hk
            (.done (by simp only [fa, ha, hj, ite_true]; rfl)) hv)))) (by post e0, f)
      by_cases hv : m = (w.handle r).mark
      · subst hv hj
        exact absurd ⟨x, ⟨x1, x2, x3, x4, hx, hg, hk, ha, hb⟩, ⟨hx', hg, hk, by rw [fa, ha]⟩⟩ good
      · ev [h, hd, ht, x4, ha, hj, hb, eo, hv]
        refine Fails.done fun ch b K => ?_
        exact .exc u4 h q4 (isExc _ _) (step_raised (runs_failed (stepBody_two hx' hg (stepBody2_anchor hx' hk
          (.done (by simp only [fa, ha, hj, ite_true]; rfl)) hv)))) (by post e0, f)
    · have bad := broken_of x2
      diskBad x2
      · ev [h, hd, ht]
        refine Fails.done fun ch b K => ?_
        exact .refused bad q1 u1 h (isExc _ _) (fun nq => step_raised (runs_failed
          (by unfold stepBody; exact .bind_raised (.refused nq)))) (by post e0, f)
      · ev []
        refine Fails.done fun ch b K => ?_
        refine .lost bad q1 u1 rfl (fun nq => step_died (runs_gone
          (by unfold stepBody; exact .bind_died (.lost nq)))) ?_
        ev [undone_cons]; exact f.undone
  · have bad := broken_of x1
    diskBad x1
    · ev [h]
      refine Fails.done fun ch b K => ?_
      exact .refused bad hq rfl h (isExc _ _) (fun nq => step_raised (.begin_refused nq)) (by post e0, f)
    · ev []
      refine Fails.done fun ch b K => ?_
      exact .lost bad hq rfl rfl (fun nq => step_died (.begin_lost nq)) f.undone

/-! ### The block -/

/-- The state in which the body of `with self._step():` starts: the generator waits at its `yield`, the
transaction is open. The body runs from here like a function. -/
structure Start (q : Prop) (r : Ref) (a : Adr) (n : Nat) (s : St) (w : World) (s1 : St) : Prop where
  live : s1.mode = .live
  quiet : q → Quiet s1.env
  env : supply s1.env = supply s.env
  world : s1.world = s.world
  ep : Ep s1 w r a n
  next : s.next ≤ s1.next
  cells : ∀ i, i < s.next → s1.cell i = s.cell i
  txns : s1.txns = (a.db, .store r, s.world) :: s.txns
  out : s1.out = s.out
  saves : s1.saves = s.toSnap :: s.saves

/-- What the proof about the body begins with: the same facts as at the beginning of a function. -/
theorem Start.body {q : Prop} {r : Ref} {a : Adr} {n : Nat} {s : St} {w : World} {s1 : St} {x : Store}
    (b : Start q r a n s w s1) (f : Files s.world w) (z : Passes w r x) :
    s1.mode = .live ∧ (q → Quiet s1.env) ∧ Files s1.world w ∧ Ep s1 w r a n ∧ s1.world.store r = some x :=
  ⟨b.live, b.quiet, b.world ▸ f, b.ep, by rw [b.world, ← f.store, z.store]⟩

/-- The state at the `yield` with the process running on, and the generator remembered. -/
def startSt (r : Ref) (a : Adr) (g m : Nat) (s : St) : St :=
  {((yieldSt r a g m s).setMode .live).setOut s.out with saves := s.toSnap :: s.saves}

theorem startSt_start {q : Prop} {r : Ref} {a : Adr} {n g m : Nat} {s : St} {w : World}
    (hq : q → Quiet s.env) (e : Ep s w r a n) : Start q r a n s w (startSt r a g m s) := by
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have hc : ∀ i, i < s.next → (startSt r a g m s).cell i = s.cell i := fun i hi => by
    show (yieldSt r a g m s).cell i = _
    unfold yieldSt; ev [hi, Nat.ne_of_lt hi, Nat.ne_of_lt (Nat.lt_succ_of_lt hi)]
  exact ⟨rfl, fun y => (fine_of _).quiet ((fine_of _).quiet ((fine_of _).quiet ((fine_of _).quiet (hq y)))),
    (((fine_of _).supply.trans (fine_of _).supply).trans (fine_of _).supply).trans (fine_of _).supply, rfl,
    ⟨(hc _ l1).trans eo, (hc _ l2).trans ec, ⟨kvs, (hc _ l3).trans ep, hp⟩, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt l1),
      Nat.lt_succ_of_lt (Nat.lt_succ_of_lt l2), Nat.lt_succ_of_lt (Nat.lt_succ_of_lt l3), n1, n2, n3⟩,
    Nat.le_add_right s.next 2, hc, rfl, rfl, rfl⟩

section
variable {q : Prop} {C : Crypto} {d : Nat} {s s1 s2 : St} {w w2 : World} {r : Ref} {a : Adr} {n : Nat} {x : Store}

/-- The two generator arguments of the exit object. -/
def exitX (a : Adr) (s : St) : V :=
  .obj (.exitManager .Endpoint_step [.obj (.ref a.obj)] s.saves.length s.saves.length)

theorem enter_step (h : s.mode = .live) (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (z : Enters s w r x) :
    enterManager (call C (d + 2)) .Endpoint_step [.obj (.ref a.obj)] s =
      (.ok (exitX a s, noneV), startSt r a (w.handle r).generation (w.handle r).mark s) := by
  unfold enterManager
  dsimp only
  rw [step_prefix (P := fun o => o = (.error haltV,
    ((yieldSt r a (w.handle r).generation (w.handle r).mark s).setOut [noneV]).setMode .idle)) C d _ s w r a n h e ht x z
    ⟨_, stepRest_stopped C _ _ a _ _ _ (by simp [St.setMode]), rfl⟩]
  rfl

theorem entered_eq (h : (s.toSnap :: s.saves) <:+ s2.saves) : entered s.saves.length s.saves.length s2 = some s := by
  obtain ⟨l, h⟩ := h
  unfold entered
  rw [← h]
  simp

/-- The `yield` of the generator when it runs again to its end. -/
def exitY (j : Nat) (how : Option V) (s : St) : Yield := fun _ t =>
  if t.saves.length = j then (match how with | none => .ok noneV | some e => .error e, s) else odd "second yield" t

/-- The end of the block is the rest of the generator, run in the state that the body has left. -/
theorem exit_step (h : s.mode = .live) (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (z : Enters s w r x)
    (hs : (s.toSnap :: s.saves) <:+ s2.saves) (how : Option V) {t : Res St}
    (hr : stepRest (prims C (call C (d + 1)) .Endpoint_step (exitY s.saves.length how s2)) a
      (stepL a (w.handle r).generation (w.handle r).mark n)
      (match (generalizing := false) how with | none => .ok noneV | some e => .error e, s2) = some t) :
    exitManager (call C (d + 2)) .Endpoint_step [.obj (.ref a.obj)] s.saves.length s.saves.length how s2 =
      match (generalizing := false) t with | (.ok _, t) => (.ok (boolV how.isSome), t) | r => r := by
  unfold exitManager
  rw [entered_eq hs]
  dsimp only
  rw [gate_live h]
  rw [step_prefix (P := fun o => o = t) C d _ s w r a n h e ht x z ⟨t, ?_, rfl⟩]
  · rcases t with ⟨_ | _, _⟩ <;> rfl
  · rw [ite_eq_left (by rfl)]; exact hr

/-- What the body of the block has to leave: `Post` from its start, and in an undisturbed run no change of the
count without a change of the store. (SQLite counts a row that is overwritten with the same values; the mark is
moved then although nothing has changed. `choice` stands for this case in the translation.) -/
structure Inner (q : Prop) (r : Ref) (a : Adr) (n : Nat) (s1 : St) (w : World) (s2 : St) (w2 : World) : Prop where
  post : Post r a n s1 w s2 w2
  real : q → s2.world.store r = s1.world.store r → s2.cell a.db = some (.conn (.store r) true n)

/-- The same for any `ch`: if the contents of the store are what they were, `ch` may say whether the change count has moved. -/
structure InnerAs (q : Prop) (ch : HM Bool) (r : Ref) (a : Adr) (n : Nat) (s1 : St) (w : World) (s2 : St) (w2 : World) : Prop where
  post : Post r a n s1 w s2 w2
  says : ∀ m, s2.cell a.db = some (.conn (.store r) true m) → s2.world.store r = s1.world.store r →
    ∀ w u, Runs q ch w u (.ok (decide (m ≠ n))) w u

theorem Inner.choice (h : Inner q r a n s1 w s2 w2) : InnerAs q choice r a n s1 w s2 w2 :=
  ⟨h.post, fun m hm e _ _ => .choice _ fun y => by
    have k := h.real y e
    rw [hm] at k
    injection k with k; injection k with _ _ k
    simp [k]⟩

theorem Start.mid (b : Start q r a n s w s1) (p : Post r a n s1 w s2 w2) : ∃ n2, Mid r a n s w s2 w2 n2 := by
  obtain ⟨n2, e2, l, same⟩ := p.ep
  exact ⟨n2, p.files, e2, Nat.le_trans b.next p.grow.next,
    fun i h k => (p.grow.cells i (Nat.lt_of_lt_of_le h b.next) k).trans (b.cells i h), p.grow.txns.trans b.txns,
    p.grow.out.trans b.out, (List.suffix_cons _ _).trans (b.saves ▸ p.grow.saves), l,
    fun x => (same x).trans (by rw [b.world]), p.others, p.ctl, p.mark⟩

theorem ends_failed {α B : Type} {t : HM α} {u : Supply} {K : α → B → St → World → Prop} {E : St → World → Prop}
    {o : Except V B × St} {v : V} {s : St} {l : List (Nat × Part × World)} (h : Ends q l t w u K E o) (e : o = (.error v, s)) :
    s.mode = .live ∨ s.mode = .dead := by
  subst e; rcases h with h | h
  · exact .inl h.1
  · exact .inr h.1

variable {α : Type} {t : HM α} {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop}
  {fn : Fn} {y : Yield} {k : Nat} {sc : Scope} {cl : Expr} {cur : Option V} {L : PyBC.Env Obj}
  {body : SM Obj St (Flow Obj)}

/-- **`with self._step(): body`.** `cl` is the expression of the context manager. The body is proved from its
start `s1` as a piece of a function (`EndsL`), with the one open transaction more. Behind the block the change
is committed and, if there was one, the next mark is written to the store, to the object and to the anchor
(`Bump`, `Later`). If the body raises, the store is as before; so the body may leave different stores on the two
sides then (`Fell`). -/
theorem step_withAs (ch : HM Bool) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n)
    (ht : s.txns.lookup a.db = none) (hm : q → (w.handle r).mark + 1 < 9223372036854775808)
    (hc : (evalE (prims C (call C (d + 2)) fn y) k sc cl).val L cur s =
      some (.ok (.obj (.manager .Endpoint_step [.obj (.ref a.obj)])), s))
    (hb : ∀ x s1, Passes w r x → Start q r a n s w s1 →
      Done (EndsL q s1.txns t w (supply s1.env) (fun o fl L' s2 w2 => InnerAs q ch r a n s1 w s2 w2 ∧ K o fl L' s2 w2)
        (fun _ => Fell r a n s1 w)) (body L s1)) :
    Done (EndsL q s.txns (stepAs ch r t) w (supply s.env)
        (fun o fl L' s3 w3 => PostM 1 r a n s w s3 w3 ∧ ∃ s2 w2, K o fl L' s2 w2 ∧ Later a s2 s3 ∧ Bump r w2 w3)
        (fun _ => PostM 1 r a n s w))
      (evalWith (prims C (call C (d + 2)) fn y) k sc (.cons cl .absent .nil) body cur L s) := by
  rw [with_one, hc]
  ev [h]
  rcases step_enter q C d (fun v s => (.error haltV, (s.setOut [v]).setMode .idle)) s w r a n h hq f e ht
      (fun y => by have := hm y; omega) with ⟨x, z, z'⟩ | ⟨v, t', hcall, hf⟩
  · rw [enter_step h e ht z]
    have st := startSt_start (g := (w.handle r).generation) (m := (w.handle r).mark) hq e
    generalize startSt r a (w.handle r).generation (w.handle r).mark s = s1 at st ⊢
    obtain ⟨⟨r2, L2, s2⟩, hbody, h2⟩ := hb x s1 z' st
    ev []
    rw [hbody]
    have hs2 : ∀ {l}, Grow l s1 s2 → (s.toSnap :: s.saves) <:+ s2.saves := fun g => st.saves ▸ g.saves
    rcases r2 with v | fl
    · rcases h2 with ⟨m2, q2, xv, w2, hr, p2⟩ | ⟨m2, w2, hr, p2⟩
      · -- the body has raised: the transaction is rolled back
        have tx : s2.txns = (a.db, .store r, s.world) :: s.txns := p2.grow.txns.trans st.txns
        rw [st.env] at hr
        have hl : s2.txns.lookup a.db = some (.store r, s.world) := by rw [tx]; exact lookup_txn _ _ _
        have hd : s2.txns.filter (·.1 ≠ a.db) = s.txns := by rw [tx]; exact filter_txns ht
        have hx := exit_step h e ht z (hs2 p2.grow) (some v) (stepRest_error C (call C (d + 1)) _ a _ v s2 m2 _ _ hl)
        rw [rollback_eq hl, hd] at hx
        ev [show (s2.mode = .live) from m2, exitX, hx]
        refine Ends.raises m2 q2 xv (step_raised (.rollback (stepBody_raised z' hr))) ?_
        obtain ⟨n2, e2, l2⟩ := p2.ep
        have fx := p2.files (s.world.store r)
        have fw : w.store r = s.world.store r := by rw [f.store]
        refine ⟨by simp only [Part.restore, fw]; exact fx, ⟨Nat.le_trans st.next p2.grow.next,
          fun i h k => (p2.grow.cells i (Nat.lt_of_lt_of_le h st.next) k).trans (st.cells i h), rfl,
          p2.grow.out.trans st.out, (List.suffix_cons _ _).trans (st.saves ▸ p2.grow.saves)⟩, ⟨n2, ?_, l2, fun _ =>
          restore_store _ _ _⟩, p2.others, p2.ctl, Nat.le_succ_of_le p2.mark⟩
        exact ⟨e2.obj, e2.conn, e2.pend, e2.obj_lt, e2.db_lt, e2.pend_lt, e2.obj_db, e2.obj_pend, e2.db_pend⟩
      · -- the process is lost in the body
        have nl : s2.mode ≠ .live := by rw [show s2.mode = .dead from m2]; exact fun x => nomatch x
        rw [st.env] at hr
        ev [gate_stopped _ _ nl]
        refine Ends.gone m2 (step_died (.lost_inside (stepBody_died z' hr))) ?_
        rw [st.txns, undone_cons] at p2
        have : (Part.store r).restore w w2 = (Part.store r).restore s.world w2 := by simp only [Part.restore, f.store]
        rw [this]; exact p2
    · obtain ⟨m2, q2, o, w2, hr, ⟨p2, says⟩, hk⟩ := h2
      obtain ⟨n2, mid⟩ := st.mid p2
      rw [st.env] at hr
      have hx : ∃ t3, stepRest (prims C (call C (d + 1)) .Endpoint_step (exitY s.saves.length none s2)) a
          (stepL a (w.handle r).generation (w.handle r).mark n) (.ok noneV, s2) = some t3 ∧
          StepEnd q ch r a n s w t (supply s.env) o s2 w2 t3 := by
        by_cases en : n2 = n
        · subst en
          exact step_exit_same _ _ m2 q2 f mid ht z' hr fun w u => by
            simpa using says _ mid.ep.conn (by rw [mid.same rfl, st.world]) w u
        · refine step_exit_more _ _ m2 q2 f mid ht z' en (fun y => ?_) hr fun x w u => ?_
          · have := hm y; have := mid.mark; omega
          · simpa [en] using says _ mid.ep.conn (by rw [x, st.world]) w u
      obtain ⟨t3, hrest, h3⟩ := hx
      have hx := exit_step h e ht z (hs2 p2.grow) none hrest
      ev [show s2.mode = .live from m2, exitX, hx]
      rcases t3 with ⟨v3 | v3, s3⟩
      · ev []
        exact h3
      · ev []
        obtain ⟨m3, q3, o', w3, hr3, rfl, hp, hla, hbu⟩ := h3
        exact ⟨m3, q3, _, w3, hr3, hp, s2, w2, hk, hla, hbu⟩
  · have hm' := ends_failed (hf ch t (fun _ (_ : Unit) _ _ => True)) rfl
    have : enterManager (call C (d + 2)) .Endpoint_step [.obj (.ref a.obj)] s = (.error v, t') := by
      unfold enterManager
      dsimp only
      rw [hcall]
      rcases hm' with m | m <;> simp only [m]
    rw [this]
    ev []
    have hf := hf (B := Flow Obj) ch t (fun _ _ _ _ => True)
    rcases hf with ⟨a1, a2, a3, w', a4, a5⟩ | hf
    · exact .inl ⟨a1, a2, a3, w', a4, a5.mono (Nat.le_succ _)⟩
    · exact .inr hf

/-- `step_withAs` for the translation. -/
theorem step_with (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n)
    (ht : s.txns.lookup a.db = none) (hm : q → (w.handle r).mark + 1 < 9223372036854775808)
    (hc : (evalE (prims C (call C (d + 2)) fn y) k sc cl).val L cur s =
      some (.ok (.obj (.manager .Endpoint_step [.obj (.ref a.obj)])), s))
    (hb : ∀ x s1, Passes w r x → Start q r a n s w s1 →
      Done (EndsL q s1.txns t w (supply s1.env) (fun o fl L' s2 w2 => Inner q r a n s1 w s2 w2 ∧ K o fl L' s2 w2)
        (fun _ => Fell r a n s1 w)) (body L s1)) :
    Done (EndsL q s.txns (Host.Endpoint.step r t) w (supply s.env)
        (fun o fl L' s3 w3 => PostM 1 r a n s w s3 w3 ∧ ∃ s2 w2, K o fl L' s2 w2 ∧ Later a s2 s3 ∧ Bump r w2 w3)
        (fun _ => PostM 1 r a n s w))
      (evalWith (prims C (call C (d + 2)) fn y) k sc (.cons cl .absent .nil) body cur L s) := by
  rw [step_eq]
  exact step_withAs choice h hq f e ht hm hc fun x s1 z st =>
    (hb x s1 z st).weaken (fun _ _ _ _ _ k => ⟨k.1.choice, k.2⟩) fun _ _ _ h => h
end
end BCRun
