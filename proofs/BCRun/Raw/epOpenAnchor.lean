import BCRun.Raw.epOpenFlags
import BCRun.Raw.epOpenTail
import BCRun.Raw.anchored

set_option autoImplicit false

/-! `Endpoint.__init__`: the pending control sends, the test against the anchor, the new mark. After this the transaction is committed. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Store Part Handle)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The body of the transaction in the translation. -/
def epOpenBody (r : Ref) (minimum : Nat) : HM Unit := do
  let row ← Host.Sql.row r
  Host.mayRefuse
  Host.setAttr r fun h => {h with role := row.role, generation := row.generation + 1, roundKey := row.dev.roundKey, dataKey := row.dev.dataKey, label := row.dev.label}
  let options ← Host.Sql.row r
  Host.setAttr r fun h => {h with startCap := options.dev.startCap, sessionCap := options.dev.sessionCap, identity := options.identity}
  Host.mayRefuse
  let pending := options.dev.outstanding
  Host.mayRefuse
  Host.mayRefuse
  Host.mayRefuse
  Host.setAttr r fun h => {h with closed := options.dev.closed, locked := options.dev.locked, abandoned := options.dev.abandoned, depth := options.dev.depth}
  Host.mayRefuse
  Host.mayRefuse
  let t3 ← Host.attr r Handle.role
  let () ← (if (decide (t3 = Host.Role.alice)) then do
      let t4 ← Host.Sql.ask r Host.Device.recovery
      let () ← Host.each (fun (_ : Unit) row => Host.Endpoint.reload r pending row) () t4
      pure ()
    else do
      pure ())
  if Host.rule Dispatch.progressDecisionTree options.mark minimum 0 0 0 = 0 then Host.raise
  let anchored ← Host.Endpoint.anchored r
  if (decide (anchored ≠ options.mark)) then do
    Host.raise
  else do
    if (decide (anchored > options.mark)) then do
      Host.raise
    else do
      Host.setAttr r fun h => {h with mark := (options.mark + 1)}
      let t6 ← Host.attr r Handle.mark
      let _ ← Host.Sql.setMark r t6
      let t8 ← Host.attr r Handle.generation
      let _ ← Host.Sql.setGeneration r t8
      pure ()

/-- The translation of `__init__`, with the body of its transaction named. -/
theorem epOpen_split (r : Ref) (minimum : Nat) : Host.Endpoint.open r minimum = (do
    Host.mayRefuse
    Host.setAttr r fun h => {h with pending := []}
    Host.cleanup (do
      Host.mayRefuse
      let _ ← Host.transaction (.store r) (epOpenBody r minimum)
      let _ ← Host.Endpoint.writeAnchor r
      let _ ← Host.Endpoint.sweep r
      pure ()) (do
        let _ ← Host.closeHandle r
        pure ())) := rfl

/-- What the body has read before the pending control sends. -/
def readIn (z : Store) (h : Handle) : Handle :=
  {h with role := z.role, generation := z.generation + 1, roundKey := z.dev.roundKey, dataKey := z.dev.dataKey, label := z.dev.label,
          startCap := z.dev.startCap, sessionCap := z.dev.sessionCap, identity := z.identity, closed := z.dev.closed,
          locked := z.dev.locked, abandoned := z.dev.abandoned, depth := z.dev.depth}

/-- The end of the body: the comparison with the anchor, the new mark and the generation. -/
def openMark (r : Ref) (z : Store) : HM Unit := do
  let anchored ← Host.Endpoint.anchored r
  if anchored ≠ z.mark then Host.raise
  else do
    Host.setAttr r fun h => {h with mark := z.mark + 1}
    let t6 ← Host.attr r Handle.mark
    let _ ← Host.Sql.setMark r t6
    let t8 ← Host.attr r Handle.generation
    let _ ← Host.Sql.setGeneration r t8
    pure ()

/-- The pending control sends. -/
def openSends (r : Ref) (z : Store) : HM Unit := do
  let t4 ← Host.Sql.ask r Host.Device.recovery
  Host.each (fun (_ : Unit) row => Host.Endpoint.reload r z.dev.outstanding row) () t4

/-- The rest of the body, from the pending control sends. -/
def openRest (r : Ref) (minimum : Nat) (z : Store) : HM Unit := do
  let _ ← (if z.role = Host.Role.alice then openSends r z else pure ())
  if z.mark < minimum then Host.raise else openMark r z

theorem rule_least (a b : Nat) : (Host.rule Dispatch.progressDecisionTree a b 0 0 0 = 0) = (a < b) := by
  show ((if decide (a < b) = true then 0 else 1) = 0) = (a < b)
  by_cases h : a < b <;> simp [h]

/-- The same as it stands in the translation. -/
theorem open_rest (r : Ref) (minimum : Nat) (z : Store) : (do
    let () ← (if (decide (z.role = Host.Role.alice)) then do
        let t4 ← Host.Sql.ask r Host.Device.recovery
        let () ← Host.each (fun (_ : Unit) row => Host.Endpoint.reload r z.dev.outstanding row) () t4
        pure ()
      else do
        pure ())
    if Host.rule Dispatch.progressDecisionTree z.mark minimum 0 0 0 = 0 then Host.raise
    let anchored ← Host.Endpoint.anchored r
    if (decide (anchored ≠ z.mark)) then do
      Host.raise
    else do
      if (decide (anchored > z.mark)) then do
        Host.raise
      else do
        Host.setAttr r fun h => {h with mark := (z.mark + 1)}
        let t6 ← Host.attr r Handle.mark
        let _ ← Host.Sql.setMark r t6
        let t8 ← Host.attr r Handle.generation
        let _ ← Host.Sql.setGeneration r t8
        pure () : HM Unit) = openRest r minimum z := by
  have e : ∀ (a : Nat) (A B : HM Unit), (if decide (a ≠ z.mark) = true then A else if decide (a > z.mark) = true then A else B) =
      if a ≠ z.mark then A else B := fun a A B => by
    by_cases x : a = z.mark
    · have h1 : ¬a > z.mark := by omega
      have h2 : ¬a ≠ z.mark := fun y => y x
      simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false]
    · have y : a ≠ z.mark := x
      simp only [y, decide_true, ite_true, ne_eq, not_false_eq_true]
  simp only [e]
  unfold openRest openSends openMark
  simp only [rule_least, tr]

theorem put_twice {β : Type} (f : Ref → β) (r : Ref) (a b : β) : Host.put (Host.put f r a) r b = Host.put f r b := by
  funext x; unfold Host.put; split <;> rfl

/-- `w` with the handle `h` at `r`. -/
def handled (w : World) (r : Ref) (h : Handle) : World := {w with handle := Host.put w.handle r h}

section
variable {q : Prop} {r : Ref} {w : World} {u : Supply} {h : Handle}
/-- An operation that is refused only when the disk is. -/
theorem runs_set {f : Handle → Handle} : Runs q (Host.setAttr r f) (handled w r h) u (.ok ()) (handled w r (f h)) u := by
  have : (handled w r (f h)) = {handled w r h with handle := Host.put (handled w r h).handle r (f ((handled w r h).handle r))} := by
    unfold handled; dsimp only; rw [Host.put_same, put_twice]
  rw [this]; exact Runs.memory
theorem runs_set1 {f : Handle → Handle} : Runs q (Host.setAttr r f) w u (.ok ()) (handled w r (f (w.handle r))) u := Runs.memory
theorem runs_get {α : Type} {f : Handle → α} : Runs q (Host.attr r f) (handled w r h) u (.ok (f h)) (handled w r h) u := by
  have e : f h = f ((handled w r h).handle r) := congrArg f (Host.put_same _ _ _).symm
  rw [e]; exact Runs.attr
theorem runs_row {z : Store} (hx : w.store r = some z) : Runs q (Host.Sql.row r) w u (.ok z) w u := by
  unfold Host.Sql.row Host.find; exact Runs.done (by dsimp only; rw [hx]; rfl)
end

/-- Everything up to there is read in one go: the files have not changed since the first query. -/
theorem open_reads {q : Prop} {r : Ref} {minimum : Nat} {z : Store} {w : World} {u : Supply} (hx : w.store r = some z)
    {txns : List (Nat × Part × World)} {K : Unit → Flow Obj → PyBC.Env Obj → St → World → Prop}
    {E : PyBC.Env Obj → St → World → Prop} {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)}
    (k : Done (EndsL q txns (openRest r minimum z) (handled w r (readIn z (w.handle r))) u K E) o) :
    Done (EndsL q txns (epOpenBody r minimum) w u K E) o := by
  unfold epOpenBody
  refine Done.stepL (runs_row hx) ?_
  refine Done.stepL runs_may ?_
  refine Done.stepL runs_set1 ?_
  refine Done.stepL (runs_row (z := z) hx) ?_
  refine Done.stepL runs_set ?_
  refine Done.stepL runs_may ?_
  refine Done.stepL runs_may ?_
  refine Done.stepL runs_may ?_
  refine Done.stepL runs_may ?_
  refine Done.stepL runs_set ?_
  refine Done.stepL runs_may ?_
  refine Done.stepL runs_may ?_
  refine Done.stepL runs_get ?_
  rw [← open_rest] at k
  exact k

/-- `self._anchored()` for an object that is still being made: it has no mark yet. The caller says what its translation does in each case. -/
theorem raw_anchored_new {α : Type} (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (i id : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (fs : List (Name × V))
    (eo : s.cell i = some (.inst .Store fs)) (fa : fs.lookup n!"anchor" = some (.obj (.path (.anchor r false))))
    (fi : fs.lookup n!"anchor_id" = some (namedV id)) (t : HM α) (g : Nat → α)
    (good : ∀ m, w.anchor r = some (id, m) → m < 9223372036854775808 → Runs q t w (supply s.env) (.ok (g m)) w (supply s.env))
    (bad : (∀ m, w.anchor r = some (id, m) → ¬m < 9223372036854775808) → Runs q t w (supply s.env) .raised w (supply s.env))
    (ref : Refusable q t w (supply s.env)) :
    Ends q s.txns t w (supply s.env)
      (fun x v s' w' => (∃ m, x = g m ∧ v = nat m ∧ w.anchor r = some (id, m) ∧ m < 9223372036854775808) ∧ w' = w ∧ ∃ e, s' = s.setEnv e)
      (fun s' w' => w' = w ∧ ∃ e, s' = s.setEnv e)
      (call C (d + 1) .Endpoint_anchored none y [.obj (.ref i)] [] s) := by
  refine of_tree Endpoint_anchored_same C d .Endpoint_anchored none rfl y _ _ s anchored_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have an := f.anchor
  ev [Endpoint_anchored_src, Src.eval, Endpoint_anchored_body, h, eo, fa, fi]
  disk e1 he
  rotate_left
  · go
    exact Ends.refused he hq rfl h (isExc _ _) ref.refused ⟨rfl, _, rfl⟩
  · go
    exact Ends.lost he hq rfl rfl ref.lost f.undone
  have hu1 := he.supply
  have hq1 := he.next hq
  rcases ha : s.world.anchor r with _ | ⟨i', m⟩
  · ev [h, ha]
    raises (bad fun m hm => by rw [an, ha] at hm; cases hm), ⟨rfl, _, rfl⟩
  by_cases k : i' = id ∧ m < 9223372036854775808
  · ev [h, ha, k]
    obtain ⟨rfl, k⟩ := k
    returns (good m (by rw [an, ha]) k), ⟨⟨m, rfl, rfl, by rw [an, ha], k⟩, rfl, _, rfl⟩
  · ev [h, ha, k]
    raises (bad fun m' hm l => k (by rw [an, ha] at hm; injection hm with hm; injection hm with h1 h2; exact ⟨h1, h2 ▸ l⟩)), ⟨rfl, _, rfl⟩

section
variable {q : Prop} {r : Ref} {w : World} {u : Supply} {id : Nat}
theorem anchored_ok (hi : (w.handle r).identity = id) {m : Nat} (ha : w.anchor r = some (id, m)) : Runs q (Host.Endpoint.anchored r) w u (.ok m) w u := by
  simp only [Host.Endpoint.anchored, Host.readMark, tr]
  exact .done (by val [ha, hi])
theorem anchored_no (hi : (w.handle r).identity = id) (ha : ∀ m, w.anchor r ≠ some (id, m)) : Runs q (Host.Endpoint.anchored r) w u .raised w u := by
  simp only [Host.Endpoint.anchored, Host.readMark, tr]
  refine .fails ?_
  rcases h : w.anchor r with _ | ⟨i, m⟩
  · val [h]
  · have : i ≠ id := fun e => ha m (by rw [h, e])
    val [h, hi, this]
theorem anchored_bad : Refusable q (Host.Endpoint.anchored r) w u := by
  simp only [Host.Endpoint.anchored, Host.readMark, tr]
  exact ⟨fun nq => .refused nq, fun nq => .lost nq⟩
end

/-- What the body of the transaction keeps, also if it raises: `self` is the object `i` with its connection `c`, and only `i`, `c` and `j`
among the old cells have changed. -/
structure Making (r : Ref) (i c j : Nat) (s0 : St) (w : World) (L : PyBC.Env Obj) (s2 : St) (w2 : World) : Prop where
  files : Files s2.world w2
  grow : Grow [i, c, j] s0 s2
  others : ∀ r', r' ≠ r → w2.handle r' = w.handle r'
  ctl : w2.ctl = w.ctl
  self : L n!"self" = some (.obj (.ref i))
  obj : ∃ fs, s2.cell i = some (.inst .Store fs) ∧ fs.lookup n!"db" = some (.obj (.ref c))
  conn : ∃ b n, s2.cell c = some (.conn (.store r) b n)

theorem Making.env {r : Ref} {i c j : Nat} {s0 s : St} {w w2 : World} {L : PyBC.Env Obj} (h : Making r i c j s0 w L s w2) (e : HEnv) :
    Making r i c j s0 w L (s.setEnv e) w2 :=
  ⟨h.files, ⟨h.grow.next, h.grow.cells, h.grow.txns, h.grow.out, h.grow.saves⟩, h.others, h.ctl, h.self, h.obj, h.conn⟩
theorem Making.vars {r : Ref} {i c j : Nat} {s0 s : St} {w w2 : World} {L L' : PyBC.Env Obj} (h : Making r i c j s0 w L s w2)
    (e : L' n!"self" = L n!"self") : Making r i c j s0 w L' s w2 :=
  ⟨h.files, h.grow, h.others, h.ctl, e.trans h.self, h.obj, h.conn⟩

section
variable {r : Ref} {i c j : Nat} {s0 s : St} {w w2 : World} {L : PyBC.Env Obj}
/-- An attribute is set. -/
theorem Making.attr (h : Making r i c j s0 w L s w2) (ic : i ≠ c) (fs : List (Name × V)) (d : fs.lookup n!"db" = some (.obj (.ref c))) :
    Making r i c j s0 w L (s.setCell i (.inst .Store fs)) w2 :=
  ⟨h.files, h.grow.setCell i _ (.inr (by simp)), h.others, h.ctl, h.self, ⟨fs, by rw [cell_setCell, ite_eq_left rfl], d⟩, by
    rw [cell_setCell, ite_eq_right (Ne.symm ic)]; exact h.conn⟩
/-- The handle changes. -/
theorem Making.memory (h : Making r i c j s0 w L s w2) (x : Handle) : Making r i c j s0 w L s (handled w2 r x) :=
  ⟨h.files.withHandle _, h.grow, fun r' k => (Host.put_other _ _ _ _ k).trans (h.others r' k), h.ctl, h.self, h.obj, h.conn⟩
/-- A statement has changed the store. -/
theorem Making.change (h : Making r i c j s0 w L s w2) (ic : i ≠ c) {li : i < s0.next} {lc : c < s0.next} {W w' : World} (f : Files W w')
    (hh : w'.handle = w2.handle) (hc : w'.ctl = w2.ctl) (k : Nat) (x : Cell) :
    Making r i c j s0 w L (((s.setWorld W).setCell c (.conn (.store r) true k)).alloc x) w' := by
  have ln := h.grow.next
  have a : ∀ l, l < s0.next → l ≠ c → (((s.setWorld W).setCell c (.conn (.store r) true k)).alloc x).cell l = s.cell l := fun l hl hk => by
    rw [cell_alloc, ite_eq_right (by simp only [next_setCell, next_setWorld]; omega), cell_setCell, ite_eq_right hk]; rfl
  refine ⟨f, ((h.grow.setWorld W).setCell c _ (.inr (by simp))).alloc x, fun r' k => by rw [hh]; exact h.others r' k, hc.trans h.ctl, h.self, ?_, true, k, ?_⟩
  · obtain ⟨fs, e, d⟩ := h.obj
    exact ⟨fs, (a i li ic).trans e, d⟩
  · rw [cell_alloc, ite_eq_right (by simp only [next_setCell, next_setWorld]; omega), cell_setCell, ite_eq_left rfl]
end

section
variable {q : Prop} {C : Crypto} {d m n : Nat} {y : Yield} {r : Ref} {i c j low : Nat} {s0 : St} {z : Store} {w w0 : World}
  {K : Unit → Flow Obj → PyBC.Env Obj → St → World → Prop}

/-- The end of the body: the mark is compared with the caller's and with the anchor, then the new mark and the generation are written. -/
theorem epOpen_run6 (L : PyBC.Env Obj) (s : St) (p : List (Nat × Host.Material)) (kvs : List (V × V))
    (sp : Spots i c j s0) (h : s.mode = .live) (hq : q → Quiet s.env) (inn : Making r i c j s0 w0 L s w) (hx : w.store r = some z)
    (hh : w.handle r = {readIn z (w0.handle r) with pending := p})
    (eo : s.cell i = some (.inst .Store (openFs4 r c j z))) (ec : s.cell c = some (.conn (.store r) true n))
    (ep : s.cell j = some (.dict kvs)) (hp : Pending kvs p) (cj : c ≠ j) (b0 : L n!"self" = some (.obj (.ref i)))
    (b1 : L n!"minimum" = some (nat low)) (ho : Opts z s0 L s) (hm : q → z.mark + 1 < 9223372036854775808) (hg : q → Loads z) :
    Done (EndsL q s.txns (if z.mark < low then Host.raise else openMark r z) w (supply s.env)
        (fun _ fl L' s2 w2 => fl = .go ∧ Making r i c j s0 w0 L' s2 w2 ∧
          (∃ n', Ep s2 w2 r ⟨i, c, j, oddBlocks z⟩ n') ∧
          config (w2.handle r) = configOf z ∧ (w2.handle r).mark = z.mark + 1 ∧
          w2.store r = some {z with mark := z.mark + 1, generation := z.generation + 1})
        (fun L' s2 w2 => Making r i c j s0 w0 L' s2 w2))
      (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t6 none L s) := by
  obtain ⟨li, lc, lj, ic, ij⟩ := id sp
  obtain ⟨o, bo, lo, ox, oc⟩ := id ho
  have f := inn.files
  unfold epOpen_t6
  ev [h, eo, oc, b0, b1, bo, opt_mark, openFs4, openFs2, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq]
  by_cases k : z.mark < low
  · have k' : atLeast (z.mark : Int) (low : Int) = 0 := by unfold atLeast; rw [ite_eq_left (by omega)]
    ev [k, k', h, eo, oc, b0, b1, bo, opt_mark, nameBeq, Nat.not_lt_zero]
    raises .raise, inn
  have k' : atLeast (z.mark : Int) (low : Int) = 1 := by unfold atLeast; rw [ite_eq_right (by omega)]
  have hi : (w.handle r).identity = z.identity := by rw [hh]; rfl
  ev [k, k', h, eo, oc, b0, b1, bo, opt_mark, openFs4, openFs2, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq, Nat.not_lt_zero]
  by_cases an : ∃ m', w.anchor r = some (z.identity, m') ∧ m' < 9223372036854775808
  rotate_left
  · -- the file has another identity, no mark, or a mark that no program has written
    rw [← hm_bind_pure (openMark r z)]
    have fail : Runs q (openMark r z) w (supply s.env) .raised w (supply s.env) := by
      unfold openMark
      by_cases ex : ∃ m', w.anchor r = some (z.identity, m')
      · obtain ⟨m', e⟩ := ex
        by_cases eq : m' = z.mark
        · have nq : ¬q := fun x => an ⟨m', e, by have := hm x; omega⟩
          exact .bind_raised (anchored_bad.refused nq)
        · refine .bind (anchored_ok hi e) ?_
          rw [ite_eq_left (show m' ≠ z.mark from eq)]; exact .raise
      · exact .bind_raised (anchored_no hi fun m' e => ex ⟨m', e⟩)
    calleeL (raw_anchored_new q C (d + 2) noYield s w r i z.identity h hq f _ eo rfl rfl (openMark r z) (fun _ => ()) (fun m' e l => absurd ⟨m', e, l⟩ an)
      (fun _ => fail) ⟨fun nq => .bind_raised (anchored_bad.refused nq), fun nq => .bind_died (anchored_bad.lost nq)⟩).imp (fun _ _ _ _ h => h)
      (E' := fun s2 w2 => Making r i c j s0 w0 L s2 w2) (fun s2 w2 h => by obtain ⟨rfl, e, rfl⟩ := h; exact inn.env e)
    rintro v s1 x w1 - - ⟨⟨m', -, -, k⟩, -⟩ -
    exact absurd ⟨m', k⟩ an
  obtain ⟨m', ha, l⟩ := an
  unfold openMark
  calleeL (raw_anchored_new q C (d + 2) noYield s w r i z.identity h hq f _ eo rfl rfl (Host.Endpoint.anchored r) id
    (fun x e _ => anchored_ok hi e) (fun x => absurd l (x m' ha)) anchored_bad).imp (fun _ _ _ _ h => h)
    (E' := fun s2 w2 => Making r i c j s0 w0 L s2 w2) (fun s2 w2 h => by obtain ⟨rfl, e, rfl⟩ := h; exact inn.env e)
  rintro v s1 x w1 h1 hq1 ⟨⟨x', rfl, rfl, hx', -⟩, rfl, e, rfl⟩ -
  have hx' := ha.symm.trans hx'
  injection hx' with hx'; injection hx' with _ hx'; subst hx'
  have inn1 := inn.env e
  by_cases eq : m' = z.mark
  rotate_left
  · ev [eq, h, eo, oc, b0, b1, bo, opt_mark, nameBeq]
    exact Ends.raises h hq1 (isExc _ _) .raise (inn1.vars (by rfl))
  have io : o ≠ i := by omega
  have ic' := Ne.symm ic
  have fs : w1.store r = some z := hx
  have fw : s.world.store r = some z := by rw [← f.store]; exact hx
  rw [ite_eq_right (show ¬m' ≠ z.mark from fun x => x eq)]
  refine Done.stepL runs_set1 ?_
  refine Done.stepL runs_get ?_
  ev [eq, h, eo, ec, oc, b0, b1, bo, opt_mark, nameBeq, Nat.lt_irrefl, io, ic']
  have inn2 := (inn1.attr ic (setField n!"mark" (nat (z.mark + 1)) (openFs4 r c j z)) rfl).memory {w1.handle r with mark := z.mark + 1}
  disk e1 he
  rotate_left
  · ev [h]
    refine Ends.refused he hq1 rfl h (isExc _ _) (fun nq => .bind_raised (.refused nq)) ?_
    exact Making.vars (L' := L.set n!"anchored" (some (nat z.mark))) (inn2.env e1) rfl
  · go
    exact Ends.lost he hq1 rfl rfl (fun nq => .bind_died (.lost nq)) (f.withHandle _).undone
  have hue := he.supply
  have hqe := he.next hq1
  clear he
  by_cases l1 : z.mark + 1 < 9223372036854775808
  rotate_left
  · ev [fw, h, storeOp, nameBeq, l1]
    have nq : ¬q := fun x => l1 (hm x)
    have ru : Runs q (Host.Sql.setMark r (z.mark + 1) >>= fun _ => Host.attr r Handle.generation >>= fun t8 => Host.Sql.setGeneration r t8 >>= fun _ =>
        (pure () : HM Unit)) (handled w1 r {w1.handle r with mark := z.mark + 1}) (supply e) .raised
        (handled w1 r {w1.handle r with mark := z.mark + 1}) (supply e1) := by
      rw [hue]; exact .bind_raised (.refused nq)
    refine Ends.raises h hqe (isExc _ _) ru ?_
    exact (inn2.env _).vars (by rfl)
  ev [fw, h, storeOp, nameBeq, l1]
  let z1 : Store := {z with mark := z.mark + 1}
  let h1 : Handle := {w1.handle r with mark := z.mark + 1}
  let wb : World := {handled w1 r h1 with store := Host.put w1.store r (some z1)}
  have step1 : Runs q (Host.Sql.setMark r (z.mark + 1)) (handled w1 r h1) (supply e) (.ok ()) wb (supply e) := by
    unfold Host.Sql.setMark Host.Sql.exec
    exact .done (by dsimp only [handled]; rw [fs]; rfl)
  have fwb : Files (putStore s.world (.store r) z1) wb := by
    refine ⟨?_, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩
    show Host.put w1.store r (some z1) = Host.put s.world.store r (some z1)
    rw [f.store]
  refine Done.stepL step1 ?_
  refine Done.stepL Runs.attr ?_
  have hg1 : (wb.handle r).generation = z.generation + 1 := by
    show ((Host.put w1.handle r h1) r).generation = _
    rw [Host.put_same]; show (w1.handle r).generation = _; rw [hh]; rfl
  rw [hg1]
  here s3 hs3
  have inn3 : Making r i c j s0 w0 L s3 wb := by
    subst hs3
    exact Making.change (inn2.env _) ic (li := li) (lc := lc) fwb rfl rfl _ _
  have ln := inn.grow.next
  have eo3 : s3.cell i = some (.inst .Store (setField n!"mark" (nat (z.mark + 1)) (openFs4 r c j z))) := by
    subst hs3; ev [ic, Nat.ne_of_lt (Nat.lt_of_lt_of_le li ln)]
  have ec3 : s3.cell c = some (.conn (.store r) true (n + 1)) := by
    subst hs3; ev [Nat.ne_of_lt (Nat.lt_of_lt_of_le lc ln)]
  have ep3 : s3.cell j = some (.dict kvs) := by
    subst hs3; ev [Nat.ne_of_lt (Nat.lt_of_lt_of_le lj ln), Ne.symm cj, Ne.symm ij]; exact ep
  have fw3 : s3.world.store r = some z1 := by subst hs3; exact Host.put_same _ _ _
  have h3 : s3.mode = .live := by subst hs3; exact h
  have hq3 : q → Quiet s3.env := by subst hs3; exact hqe
  have hu3 : supply e = supply s3.env := by subst hs3; exact hue.symm
  have n3 : s3.next = s.next + 1 := by subst hs3; rfl
  have tx3 : s3.txns = s.txns := by subst hs3; rfl
  rw [hu3, ← tx3]
  clear hs3 inn2 eo ec oc
  ev [h3, eo3, ec3, b0, nameBeq, openFs4, openFs2, openFs1, openFs0, List.cons_append, List.nil_append]
  disk e2 he
  rotate_left
  · go
    refine Ends.refused he hq3 rfl h3 (isExc _ _) (fun nq => .bind_raised (.refused nq)) ?_
    exact Making.vars (L' := L.set n!"anchored" (some (nat z.mark))) (inn3.env e2) rfl
  · go
    exact Ends.lost he hq3 rfl rfl (fun nq => .bind_died (.lost nq)) (inn3.files.undoneAt tx3)
  have hue2 := he.supply
  have hqe2 := he.next hq3
  clear he
  by_cases l2 : z.generation + 1 < 9223372036854775808
  rotate_left
  · ev [fw3, h3, storeOp, nameBeq, l2]
    have nq : ¬q := fun x => l2 (hg x).generation
    have ru : Runs q (Host.Sql.setGeneration r (z.generation + 1) >>= fun _ => (pure () : HM Unit)) wb (supply s3.env) .raised wb (supply e2) := by
      rw [hue2]; exact .bind_raised (.refused nq)
    refine Ends.raises h3 hqe2 (isExc _ _) ru ?_
    exact Making.vars (L' := L.set n!"anchored" (some (nat z.mark))) (inn3.env e2) rfl
  ev [fw3, h3, storeOp, nameBeq, l2]
  let z2 : Store := {z1 with generation := z.generation + 1}
  let wc : World := {wb with store := Host.put wb.store r (some z2)}
  have step2 : Runs q (Host.Sql.setGeneration r (z.generation + 1)) wb (supply s3.env) (.ok ()) wc (supply s3.env) := by
    unfold Host.Sql.setGeneration Host.Sql.exec
    exact .done (by dsimp only [wb]; rw [Host.put_same]; rfl)
  have ru : Runs q (Host.Sql.setGeneration r (z.generation + 1) >>= fun _ => (pure () : HM Unit)) wb (supply s3.env) (.ok ()) wc (supply e2) := by
    rw [hue2]; exact .bind step2 (.pure _)
  have fwc : Files (putStore s3.world (.store r) z2) wc := by
    have f3 := inn3.files
    refine ⟨?_, f3.anchor, f3.staged, f3.stagedAnchor, f3.policy, f3.site⟩
    show Host.put wb.store r (some z2) = Host.put s3.world.store r (some z2)
    rw [f3.store]
  have inn4 := (Making.change (inn3.env e2) ic (li := li) (lc := lc) fwc rfl rfl (n + 1 + 1) (.cursor [] (nat 1)))
  have hdl : wc.handle r = {readIn z (w0.handle r) with pending := p, mark := z.mark + 1} := by
    show (Host.put w1.handle r h1) r = _
    rw [Host.put_same]; show {w1.handle r with mark := z.mark + 1} = _; rw [hh]
  refine Ends.returns h3 hqe2 ru ⟨rfl, Making.vars (L' := L.set n!"anchored" (some (nat z.mark))) inn4 rfl, ⟨n + 1 + 1, ?_⟩, ?_, ?_, ?_⟩
  · have keep : ∀ l, l < s0.next → l ≠ c → ((((s3.setEnv e2).setWorld (putStore s3.world (.store r) z2)).setCell c
        (.conn (.store r) true (n + 1 + 1))).alloc (.cursor [] (nat 1))).cell l = s3.cell l := fun l hl hk => by
      rw [cell_alloc, ite_eq_right (by simp only [next_setCell, next_setWorld, next_setEnv]; omega), cell_setCell, ite_eq_right hk]; rfl
    refine ⟨(keep i li ic).trans (eo3.trans ?_), ?_, ⟨kvs, (keep j lj (Ne.symm cj)).trans ep3, ?_⟩, ?_, ?_, ?_, ic, ij, cj⟩
    · rw [hdl]; rfl
    · show (St.alloc _ _).cell c = _
      rw [cell_alloc, ite_eq_right (by simp only [next_setCell, next_setWorld, next_setEnv]; omega), cell_setCell, ite_eq_left rfl]
    · rw [hdl]; exact hp
    · show i < s3.next + 1; omega
    · show c < s3.next + 1; omega
    · show j < s3.next + 1; omega
  · rw [hdl]; rfl
  · rw [hdl]
  · exact Host.put_same _ _ _

/-- What has been read is the state of the body so far. -/
theorem Reading.making {fs : List (Name × V)} {L : PyBC.Env Obj} {s : St} (rd : Reading q r i c j n low s0 fs L s) (hf : Files s0.world w)
    (d : fs.lookup n!"db" = some (.obj (.ref c))) : Making r i c j s0 w L s w :=
  ⟨by rw [rd.world]; exact hf, rd.grow.mono (by simp), fun _ _ => rfl, rfl, rd.self, ⟨fs, rd.obj, d⟩, true, n, rd.conn⟩

/-- The pending control sends change the dictionary and the handle. -/
theorem Making.sends {s s1 : St} {w1 w2 : World} {L L1 : PyBC.Env Obj} (h : Making r i c j s0 w L s w1) (ij : i ≠ j) (cj : c ≠ j)
    (li : i < s0.next) (lc : c < s0.next) (e : Reloaded r j s w1 s1 w2) (hL : L1 n!"self" = L n!"self") : Making r i c j s0 w L1 s1 w2 := by
  obtain ⟨g, hw, kvs, p, -, -, rfl⟩ := e
  have ln := h.grow.next
  have ci := g.cells i (by omega) (by simpa using ij)
  have cc := g.cells c (by omega) (by simpa using cj)
  exact ⟨by rw [hw]; exact h.files.withHandle _, h.grow.trans (g.mono (by simp)), fun r' k => (Host.put_other _ _ _ _ k).trans (h.others r' k),
    h.ctl, hL.trans h.self, by rw [ci]; exact h.obj, by rw [cc]; exact h.conn⟩

/-- From the test for pending control sends to the end of the body: here the translation makes up for everything that has been read. -/
theorem epOpen_run5 (hf : Files s0.world w) (hx : w.store r = some z) (sp : Spots i c j s0) (cj : c ≠ j) (hn : (w.handle r).pending = [])
    (hm : q → z.mark + 1 < 9223372036854775808) (fits : q → Loads z) (h2 : 2 ≤ m)
    (L : PyBC.Env Obj) (s : St) (rd : Reading q r i c j n low s0 (openFs4 r c j z) L s) (hp : L n!"profile" = some (.obj .pilot6))
    (hs : L n!"pending" = some (nat z.dev.outstanding)) (ho : Opts z s0 L s) :
    Done (EndsL q s0.txns (epOpenBody r low) w (supply s0.env)
        (fun _ fl L' s2 w2 => fl = .go ∧ Making r i c j s0 w L' s2 w2 ∧
          (∃ n', Ep s2 w2 r ⟨i, c, j, oddBlocks z⟩ n') ∧
          config (w2.handle r) = configOf z ∧ (w2.handle r).mark = z.mark + 1 ∧
          w2.store r = some {z with mark := z.mark + 1, generation := z.generation + 1})
        (fun L' s2 w2 => Making r i c j s0 w L' s2 w2))
      (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t5 none L s) := by
  refine open_reads hx ?_
  obtain ⟨li, lc, lj, ic, ij⟩ := id sp
  obtain ⟨h, hq, u, g, hw, eo, ec, ep, b0, b1⟩ := id rd
  have inn := (rd.making hf rfl).memory (readIn z (w.handle r))
  have nilp : Pending [] [] := ⟨fun _ => rfl, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ h => nomatch h⟩
  have hd : (handled w r (readIn z (w.handle r))).handle r = readIn z (w.handle r) := Host.put_same _ _ _
  have hh : (handled w r (readIn z (w.handle r))).handle r = {readIn z (w.handle r) with pending := []} := by
    rw [hd, ← hn]; rfl
  have ln := g.next
  have ls : i < s.next ∧ j < s.next := ⟨by omega, by omega⟩
  unfold openRest epOpen_t5
  by_cases ha : z.role = .alice
  · rw [ite_eq_left ha]
    ev [h, eo, b0, ha, openFs4, openFs2, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq]
    rw [← u, ← g.txns]
    have run := epOpen_reload_run q C d y s (handled w r (readIn z (w.handle r))) r h hq inn.files z hx i c j n m z.dev.outstanding h2 _ [] eo
      rfl rfl ec ep (by rw [hd]; show Pending [] (w.handle r).pending; rw [hn]; exact nilp) ls.1 ls.2 ij (fun x => (fits x).recovery ha) L b0 hs hp
    refine Done.seqL (F := fun o => thenS o (next fun L s => evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t6 none L s))
      run ?_ ?_ ?_
    · rintro x fl L1 s1 w1 h1 hq1 ⟨rfl, e, keep⟩
      have inn1 := inn.sends ij cj li lc e (keep _ (by decide))
      obtain ⟨g1, hw1, kvs, p, ep1, hp1, rfl⟩ := e
      obtain ⟨o, bo, lo, ox, oc⟩ := id ho
      have ln1 := g1.next
      rw [← g1.txns]
      refine Done.weaken (epOpen_run6 L1 s1 p kvs sp h1 hq1 inn1 hx (by
          show (Host.put _ r _) r = _
          rw [Host.put_same, hd])
        ((g1.cells i ls.1 (by simpa using ij)).trans eo) ((g1.cells c (by omega) (by simpa using cj)).trans ec) ep1 hp1 cj
        ((keep _ (by decide)).trans b0) ((keep _ (by decide)).trans b1)
        ⟨o, (keep _ (by decide)).trans bo, lo, by omega, (g1.cells o ox (by simp; omega)).trans oc⟩ hm fits) ?_ (fun _ _ _ k => k)
      rintro _ _ _ _ _ ⟨k1, k2, k3, k4, k5, k6⟩
      exact ⟨k1, k2, k3, k4, k5, by rw [k6, ha]⟩
    · rintro v L1 s1 w1 h1 hq1 hv ⟨e, keep⟩
      exact ⟨v, L1, rfl, hv, inn.sends ij cj li lc e (keep.trans b0.symm)⟩
    · intro v L1 s1 h1
      exact ⟨v, L1, rfl⟩
  rw [ite_eq_right ha]
  ev [h, eo, b0, ha, openFs4, openFs2, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq]
  rw [← u, ← g.txns]
  exact epOpen_run6 L s [] [] sp h hq inn hx hh eo ec ep nilp cj b0 b1 ho hm fits
end

end BCRun
