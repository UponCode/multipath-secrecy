import BCRun.Raw.start
import BCRun.Loop
import HostWidth

set_option autoImplicit false

/-! `Endpoint.__init__`: the loop that reads the table `recovery`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The names of `Endpoint.__init__`. -/
def epOpen_sc : Scope := ⟨[n!"self", n!"path", n!"anchor", n!"minimum", n!"row", n!"profile", n!"tables", n!"options", n!"mode",
  n!"phase", n!"pending", n!"label", n!"i", n!"first", n!"second", n!"raw", n!"anchored"], [], [], Endpoint_open_around.imports⟩
theorem epOpen_scope : Endpoint_open_src.scope Endpoint_open_around = epOpen_sc := rfl

/-- The body of `if self.managed and self.role == "alice":`, one `for` statement. -/
def epOpen_reload : Stmts :=
     (.cons (.forIn (.tuple (.cons (.name n!"i") (.cons (.name n!"first") (.cons (.name n!"second") .nil)))) (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"SELECT * FROM recovery")) .nil) [] .nil)
      (.cons (.ite (.boolop true (.cons (.compare (.name n!"i") [.ne] (.cons (.name n!"pending") .nil)) (.cons (.not (.compare (.const (.int 8)) [.le, .le] (.cons (.name n!"i") (.cons (.const (.int 11)) .nil)))) (.cons (.attr (.name n!"self") n!"pending") (.cons (.compare (.call (.name n!"len") (.cons (.name n!"first") .nil) [] .nil) [.ne] (.cons (.binop .add (.const (.int 4)) (.attr (.name n!"profile") n!"share")) .nil)) (.cons (.compare (.call (.name n!"len") (.cons (.name n!"second") .nil) [] .nil) [.ne] (.cons (.call (.name n!"len") (.cons (.name n!"first") .nil) [] .nil) .nil)) (.cons (.compare (.subscript (.name n!"first") (.slice .absent (.const (.int 4)))) [.ne] (.cons (.call (.name n!"wire_id") (.cons (.name n!"i") .nil) [] .nil) .nil)) (.cons (.compare (.subscript (.name n!"second") (.slice .absent (.const (.int 4)))) [.ne] (.cons (.call (.name n!"wire_id") (.cons (.name n!"i") .nil) [] .nil) .nil)) .nil))))))))
       (.cons (.raise (.call (.name n!"RuntimeError") (.cons (.const (.str n!"invalid pending control send")) .nil) [] .nil) .absent)
       .nil)
       .nil)
      (.cons (.assign (.cons (.name n!"raw") .nil) (.call (.name n!"xor_bytes") (.cons (.subscript (.name n!"first") (.slice (.const (.int 4)) (.binop .add (.const (.int 4)) (.attr (.name n!"profile") n!"raw")))) (.cons (.subscript (.name n!"second") (.slice (.const (.int 4)) (.binop .add (.const (.int 4)) (.attr (.name n!"profile") n!"raw")))) .nil)) [] .nil))
      (.cons (.assign (.cons (.subscript (.attr (.name n!"self") n!"pending") (.name n!"i")) .nil) (.call (.attr (.name n!"Material") n!"from_raw") (.cons (.name n!"raw") (.cons (.attr (.name n!"profile") n!"block") (.cons (.attr (.name n!"profile") n!"tag") .nil))) [] .nil))
      .nil))))
     .nil)

/-- What the loop leaves, also after an exception. Only the cell `j` of the dictionary `pending` and new cells have changed, the
files are the same, and `pending` of the handle has the entries of the dictionary. -/
structure Reloaded (r : Ref) (j : Nat) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  grow : Grow [j] s s'
  world : s'.world = s.world
  same : ∃ kvs p, s'.cell j = some (.dict kvs) ∧ Pending kvs p ∧
    w' = {w with handle := Host.put w.handle r {w.handle r with pending := p}}

/-- An entry of a handle that is written back unchanged. -/
theorem handle_same (w : World) (r : Ref) (h : Host.Handle) (e : h = w.handle r) : {w with handle := Host.put w.handle r h} = w := by
  have : Host.put w.handle r h = w.handle := by
    funext r'
    unfold Host.put
    split
    · next k => rw [k, e]
    · rfl
  rw [this]

/-- Nothing has happened to the dictionary. -/
theorem Reloaded.still {r : Ref} {j : Nat} {s s' : St} {w : World} {kvs : List (V × V)} (g : Grow [j] s s') (hw : s'.world = s.world)
    (cell : s'.cell j = some (.dict kvs)) (same : Pending kvs (w.handle r).pending) : Reloaded r j s w s' w :=
  ⟨g, hw, kvs, _, cell, same, (handle_same w r _ rfl).symm⟩

theorem Grow.env {A : List Nat} (s : St) (e : HEnv) : Grow A s (s.setEnv e) :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, rfl, rfl, List.suffix_rfl⟩

/-- The cursor of the query is a new cell. -/
theorem Reloaded.fresh1 {r : Ref} {j : Nat} {s : St} {e : HEnv} {w : World} {kvs : List (V × V)} {x : Cell}
    (cell : s.cell j = some (.dict kvs)) (lj : j < s.next) (same : Pending kvs (w.handle r).pending) :
    Reloaded r j s w ((s.setEnv e).alloc x) w :=
  .still ⟨Nat.le_succ _, fun i hi _ => by simp only [bc, Nat.ne_of_lt hi], rfl, rfl, List.suffix_rfl⟩ rfl
    (by simp only [bc, Nat.ne_of_lt lj, cell]) same
theorem Reloaded.fresh {r : Ref} {j : Nat} {s : St} {e : HEnv} {w : World} {kvs : List (V × V)} {x x' : Cell}
    (cell : s.cell j = some (.dict kvs)) (lj : j < s.next) (same : Pending kvs (w.handle r).pending) :
    Reloaded r j s w (((s.setEnv e).alloc x).setCell s.next x') w :=
  .still ⟨Nat.le_succ _, fun i hi _ => by simp only [bc, Nat.ne_of_lt hi], rfl, rfl, List.suffix_rfl⟩ rfl
    (by simp only [bc, Nat.ne_of_lt lj, cell]) same

theorem Reloaded.cursor {r : Ref} {j i : Nat} {s s' : St} {w w' : World} {x : Cell} (h : Reloaded r j s w s' w') (hi : s.next ≤ i)
    (ne : i ≠ j) : Reloaded r j s w (s'.setCell i x) w' := by
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, hw, kvs, p, c, h1, h2⟩ := h
  refine ⟨⟨g1, fun k hk hj => ?_, g3, g4, g5⟩, hw, kvs, p, ?_, h1, h2⟩
  · rw [cell_setCell, ite_eq_right (by omega)]; exact g2 k hk hj
  · rw [cell_setCell, ite_eq_right (Ne.symm ne)]; exact c

/-- What Python wants from the first row of `recovery`. -/
def Good (pending : Nat) (p : List (Nat × Host.Material)) (z : Nat × Bytes × Bytes) : Prop :=
  z.1 = pending ∧ 8 ≤ z.1 ∧ z.1 ≤ 11 ∧ p = [] ∧ z.2.1.length = 1108 ∧ z.2.2.length = 1108 ∧ z.2.1.take 4 = Host.word z.1 ∧
    z.2.2.take 4 = Host.word z.1

/-- When Python refuses the first row, the translation refuses it too, or it refuses the query. -/
theorem reload_refused {q : Prop} {r : Ref} {w : World} {x : Host.Store} {pending : Nat} {z : Nat × Bytes × Bytes}
    {rest : List (Nat × Bytes × Bytes)} {u : Supply} (hx : w.store r = some x) (hr : x.dev.recovery = z :: rest)
    (bad : ¬ Good pending (w.handle r).pending z) (sized : q → Host.RowSized .alice z) :
    Runs q (do
        let t ← Host.Sql.ask r Host.Device.recovery
        Host.each (fun (_ : Unit) row => Host.Endpoint.reload r pending row) () t) w u .raised w u := by
  by_cases nq : q
  rotate_left
  · simp only [Host.Sql.ask, tr]
    exact .bind_raised (.refused nq)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sized nq
  have low : z.1 ≠ pending ∨ z.1 < 8 ∨ 11 < z.1 ∨ (!(w.handle r).pending.isEmpty) = true := by
    refine Decidable.byContradiction fun c => bad ?_
    simp only [not_or, Decidable.not_not, Nat.not_lt, Bool.not_eq_true, Bool.not_eq_false', List.isEmpty_iff] at c
    exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, h4, h5, h3, h6⟩
  simp only [Host.Sql.ask, tr, Host.Endpoint.reload]
  refine .bind (.done (by val [hx])) ?_
  rw [hr]
  exact .bind_raised (.bind .attr (by rw [ite_eq_left low]; exact .raise))

/-- `wire_id(k)` for the name of a control message. -/
theorem wireId_call (C : Crypto) (d : Nat) (y : Yield) (s : St) (h : s.mode = .live) (k : Nat) (h1 : 8 ≤ k) (h2 : k ≤ 11) :
    call C (d + 1) .wireId none y [.lit (.int k)] [] s = (.ok (bytesV (Host.word k)), s) := by
  have e : Host.wireId k = pure (Host.word k) := by
    unfold Host.wireId
    rw [ite_eq_right]
    have : k < Host.idLimit := by unfold Host.idLimit; omega
    simp [h1, this]
  have := raw_wireId False C d y s s.world h (fun x => x.elim) k
  rw [e] at this
  revert this
  show Ends _ _ _ _ _ _ _ (call C (d + 1) .wireId none y [nat k] [] s) → call C (d + 1) .wireId none y [nat k] [] s = _
  rcases call C (d + 1) .wireId none y [nat k] [] s with ⟨v | b, s'⟩
  · rintro (⟨_, _, _, _, ⟨p, c, h, _⟩, _⟩ | ⟨_, _, ⟨p, c, h, _⟩, _⟩)
    · exact nomatch congrArg (·.1) (h [] [])
    · exact nomatch congrArg (·.1) (h [] [])
  · rintro ⟨_, _, _, _, ⟨p, c, h, _⟩, rfl, rfl, _⟩
    cases congrArg (·.1) (h [] [])
    rfl

/-- `for i, first, second in self.db.execute("SELECT * FROM recovery"): ..` in `__init__`, and `each reload` of the translation. The object
at `i` is still being made: `fs` are the attributes that it has so far. Two rounds (`m`) are enough for a table of any length, because the
second row is refused on both sides. Python also tests the lengths and the first four bytes of the two frames. When it refuses a row for that
reason, the translation refuses the query, which only an undisturbed run (`q`) forbids; `sized` excludes such rows there. -/
theorem epOpen_reload_run (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (h : s.mode = .live)
    (hq : q → Quiet s.env) (f : Files s.world w) (x : Host.Store) (hx : w.store r = some x)
    (i c j n m pending : Nat) (hm : 2 ≤ m) (fs : List (Name × V)) (kvs : List (V × V))
    (obj : s.cell i = some (.inst .Store fs)) (fd : fs.lookup n!"db" = some (.obj (.ref c)))
    (fp : fs.lookup n!"pending" = some (.obj (.ref j)))
    (conn : s.cell c = some (.conn (.store r) true n)) (cell : s.cell j = some (.dict kvs)) (same : Pending kvs (w.handle r).pending)
    (li : i < s.next) (lj : j < s.next) (ij : i ≠ j)
    (sized : q → ∀ z ∈ x.dev.recovery, Host.RowSized .alice z)
    (L : PyBC.Env Obj) (b0 : L n!"self" = some (.obj (.ref i))) (b1 : L n!"pending" = some (nat pending))
    (b2 : L n!"profile" = some (.obj .pilot6)) :
    Done (EndsL q s.txns (do
        let t ← Host.Sql.ask r Host.Device.recovery
        Host.each (fun (_ : Unit) row => Host.Endpoint.reload r pending row) () t) w (supply s.env)
      (fun _ fl L' s' w' => fl = .go ∧ Reloaded r j s w s' w' ∧
        ∀ v, v ∉ [n!"i", n!"first", n!"second", n!"raw"] → L' v = L v)
      (fun L' s' w' => Reloaded r j s w s' w' ∧ L' n!"self" = some (.obj (.ref i))))
      (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_reload none L s) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  unfold epOpen_reload
  have hx' : s.world.store r = some x := by rw [← f.store]; exact hx
  ev [h, obj, fd, fp, conn, cell, b0, b1, b2]
  simp only [Host.Sql.ask, tr]
  disk e1 he
  rotate_left
  · go
    exact Ends.refused he hq rfl h (isExc _ _) (fun nq => .bind_raised (.refused nq)) ⟨.still (.env _ _) rfl cell same, b0⟩
  · go
    exact Ends.lost he hq rfl rfl (fun nq => .bind_died (.lost nq)) f.undone
  have hue := he.supply
  have hqe := he.next hq
  clear he
  rcases hr : x.dev.recovery with _ | ⟨⟨k, u, v⟩, rest⟩
  · ev [hx', hr, h, loop_succ]
    refine EndsL.step (Runs.done (a := x) (w1 := w) (by simp only [hx, Option.map_some])) ?_
    rw [hr]
    returns (.pure _), ⟨rfl, .fresh1 cell lj same, fun _ _ => rfl⟩
  have sz := fun z => sized z (k, u, v) (by rw [hr]; exact List.mem_cons_self)
  by_cases good : Good pending (w.handle r).pending (k, u, v)
  rotate_left
  · have bad := reload_refused hx hr good sz (u := supply s.env)
    simp only [Host.Sql.ask, tr] at bad
    ev [hx', hr, h, obj, fp, cell, b0, b1, b2, li, lj, Nat.ne_of_lt li, Nat.ne_of_lt lj, loop_succ]
    have emp := pending_isEmpty same
    have wire := fun y s h k => wireId_call C (d + 2) y s h k
    splits
    all_goals first
      | raises bad, ⟨.fresh cell lj same, b0⟩
      | next h1 h2 h3 h4 h5 h6 h7 h8 _ =>
        exact absurd ⟨h1, h1 ▸ h2, h1 ▸ h3, by simpa using h4, h5, h6, h1 ▸ h7, h1 ▸ h8⟩ good
  obtain ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩ := good
  dsimp only at h1 h2 h4 h5 h6 h7
  have kv : kvs = [] := (pending_empty same.find same.keys).mpr h3
  subst kv
  have wire := wireId_call C (d + 2)
  have s6 : Host.slice u 0 4 = Host.word k := h6
  have s7 : Host.slice v 0 4 = Host.word k := h7
  have len : (Host.slice u 4 1092).length = 1088 := by simp [Host.slice, h4]
  have len' : (Host.slice v 4 1092).length = 1088 := by simp [Host.slice, h5]
  ev [hx', hr, h, obj, fp, cell, b0, b1, b2, li, lj, Nat.ne_of_lt li, Nat.ne_of_lt lj, loop_succ, h1, h2, h4, h5, s6, s7, wire, len, len']
  refine Done.stepL (Runs.done (a := x) (w1 := w) (by simp only [hx, Option.map_some])) ?_
  rw [hr]
  obtain ⟨G, hG⟩ : ∃ G : Unit → Nat × Bytes × Bytes → HM Unit, G = fun _ row => Host.Endpoint.reload r k row := ⟨_, rfl⟩
  rw [← hG]
  have first : ∀ g : Unit → HM Unit, G () (k, u, v) >>= g = (do
      let busy ← Host.attr r fun h => !h.pending.isEmpty
      if busy then Host.raise else do
        let material ← Host.fromRaw (Host.xorBytes (Host.slice u 4 1092) (Host.slice v 4 1092)) 1024 16
        Host.setAttr r fun h => {h with pending := Host.dictSet h.pending k material}
        g ()) := fun g => by
    subst hG
    have a1 : ¬ k < 8 := by omega
    have a2 : ¬ 11 < k := by omega
    simp only [Host.Endpoint.reload, tr, Host.xorB, len, len', a1, a2, ne_eq, not_true_eq_false, false_or, ite_true]
  simp only [Host.each, first]
  refine Done.stepL .attr ?_
  simp only [h3, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  here s2 hs2
  have m2 : s2.mode = .live := by subst hs2; exact h
  have q2 : q → Quiet s2.env := by subst hs2; exact hqe
  have u2 : supply s2.env = supply s.env := by subst hs2; exact hue
  have t2 : s2.txns = s.txns := by subst hs2; rfl
  have r2 : Reloaded r j s w s2 w := by subst hs2; exact .fresh cell lj same
  have o2 : s2.cell i = some (.inst .Store fs) := by subst hs2; simp only [bc, Nat.ne_of_lt li, obj]
  have c2 : s2.cell j = some (.dict []) := by subst hs2; simp only [bc, Nat.ne_of_lt lj, cell]
  have n2 : s2.next = s.next + 1 := by subst hs2; rfl
  obtain ⟨v2, k2⟩ : ∃ v2, s2.cell s.next = some (.cursor
      (List.map Val.tup (rest.map fun r => [Val.lit (.int r.1), Val.lit (.bytes (encB r.2.1)), Val.lit (.bytes (encB r.2.2))])) v2) :=
    ⟨_, by subst hs2; simp only [bc]; rfl⟩
  clear hs2
  calleeL (raw_fromRaw q C (d + 2) noYield s2 w m2 q2 (Host.xorBytes (Host.slice u 4 1092) (Host.slice v 4 1092)) 1024 16).imp
    (fun _ _ _ _ h => h) (E' := fun s' w' => Reloaded r j s w s' w' ∧ L n!"self" = some (.obj (.ref i)))
    (fun _ _ ⟨a, b⟩ => by subst a b; exact ⟨r2, b0⟩)
  rintro _ s3 mat w3 m2 q2 ⟨rfl, hs, hw⟩ _
  have hs := hs.symm
  have hw := hw.symm
  subst hs hw
  obtain ⟨kvs', put, same'⟩ := same.put k mat
  obtain rfl : [(nat k, materialV mat)] = kvs' := Option.some.inj put
  have r3 : Reloaded r j s w (s2.setCell j (.dict [(nat k, materialV mat)])) {w with handle := Host.put w.handle r {w.handle r with pending := Host.dictSet (w.handle r).pending k mat}} := by
    refine ⟨⟨r2.grow.next, fun i hi hk => ?_, r2.grow.txns, r2.grow.out, r2.grow.saves⟩, r2.world, _, _, ?_, same', rfl⟩
    · rw [cell_setCell, ite_eq_right (by simpa using hk)]; exact r2.grow.cells i hi hk
    · rw [cell_setCell, ite_eq_left rfl]
  refine Done.stepL .memory ?_
  dsimp only
  generalize hw3 : ({w with handle := _} : World) = w3 at r3 ⊢
  have hp3 : ((w3.handle r).pending.isEmpty) = false := by subst hw3; simp [Host.dictSet]
  rcases rest with _ | ⟨⟨k', u', v'⟩, rest⟩
  · ev [m2, o2, fp, c2, put, b0, b1, b2, loop_succ, k2, Nat.ne_of_gt lj]
    returns (.pure _), ⟨rfl, r3, fun v hv => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    simp only [bc, hv]
  subst hG
  have stop : ∀ z u, Runs q (Host.each (fun (_ : Unit) row => Host.Endpoint.reload r k row) () (z :: rest)) w3 u .raised w3 u := fun _ _ =>
    .bind_raised (.bind .attr (by rw [ite_eq_left (by simp [hp3])]; exact .raise))
  ev [m2, o2, fp, c2, put, b0, b1, b2, loop_succ, k2, Nat.ne_of_gt lj, Nat.ne_of_lt lj, ij]
  splits
  all_goals raises (stop _ _), ⟨r3.cursor (Nat.le_refl _) (Nat.ne_of_gt lj), b0⟩

end BCRun
