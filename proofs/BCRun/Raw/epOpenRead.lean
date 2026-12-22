import BCRun.OpenTree
import BCRun.Options

set_option autoImplicit false

/-! `Endpoint.__init__`: what is read from the store and tested, up to the loop over `recovery`. The files do not change here, so
the translation waits: `t` is what it has still to do. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Store Part)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- `x == y` for two names. -/
simproc_decl nameBeq ((_ : Nat) == _) := evalHead

/-- Where the reading has got to: the object in the cell `i` has the attributes `fs`, the connection `c` is open, `j` is the new
dictionary. Nothing else has changed since `s0`, and the files are the same. -/
structure Reading (q : Prop) (r : Ref) (i c j n minimum : Nat) (s0 : St) (fs : List (Name × V)) (L : PyBC.Env Obj) (s : St) : Prop where
  live : s.mode = .live
  quiet : q → Quiet s.env
  sup : supply s.env = supply s0.env
  grow : Grow [i] s0 s
  world : s.world = s0.world
  obj : s.cell i = some (.inst .Store fs)
  conn : s.cell c = some (.conn (.store r) true n)
  pend : s.cell j = some (.dict [])
  self : L n!"self" = some (.obj (.ref i))
  low : L n!"minimum" = some (nat minimum)

/-- What the translation has still to do can be refused, or the process can be lost in it; only a disturbed run does that. -/
structure Refusable {α : Type} (q : Prop) (t : HM α) (w : World) (u : Supply) : Prop where
  refused : ¬q → Runs q t w u .raised w u
  lost : ¬q → Runs q t w u .died w u

/-- The addresses of the object, the connection and the dictionary. -/
structure Spots (i c j : Nat) (s0 : St) : Prop where
  li : i < s0.next
  lc : c < s0.next
  lj : j < s0.next
  ic : i ≠ c
  ij : i ≠ j

/-- The attributes that are set before the transaction. -/
def openFs0 (r : Ref) (c j : Nat) : List (Name × V) :=
  [(n!"db", .obj (.ref c)), (n!"pending", .obj (.ref j)), (n!"anchor", .obj (.path (.anchor r false))), (n!"mark", noneV)]

/-- The attributes from the row of `config`. -/
def openFs1 (r : Ref) (c j : Nat) (z : Store) : List (Name × V) :=
  openFs0 r c j ++ [(n!"profile", .obj .pilot6), (n!"role", roleV z.role),
   (n!"generation", nat (z.generation + 1)), (n!"round_hash", .obj (.hash z.dev.roundKey 1088 16)),
   (n!"data_hash", .obj (.hash z.dev.dataKey 1024 16)), (n!"direction", direction), (n!"session", labelV z.dev.label)]

/-- `for x, in it`: one target in brackets. -/
theorem val_comp1 (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St) (k : CompKind) (elt : Expr)
    (x : Name) (it : Expr) :
    (evalE O n sc (.comp k elt (.cons (.tuple (.cons (.name x) .nil)) it .nil .nil))).val L cur s =
      thenE ((evalE O n sc it).val L cur s) fun v s =>
        thenE (some (O.opc .iter [v] cur s)) fun i s =>
          thenE (some (O.opc k.new [] cur s)) fun acc s =>
            thenE (forget (thenS (withL (unbind [x] L) (some (O.opc .iter [i] cur s)))
              fun i L s => O.loop cur i (compRound O n (sc.within [x]) cur k acc (.tuple (.cons (.name x) .nil)) elt) n L s)) fun _ s =>
                some (.ok acc, s) := val_comp_of O n sc L cur s k elt _ x [] it rfl

/-- The attributes from the tables and the options, up to `anchor_id`. -/
def openFs2 (r : Ref) (c j : Nat) (z : Store) : List (Name × V) :=
  openFs1 r c j z ++ [(n!"limited", boolV true), (n!"rotation_starts", nat z.dev.startCap), (n!"session_cap", nat z.dev.sessionCap),
    (n!"stream", boolV true), (n!"managed", boolV true), (n!"anchor_id", namedV z.identity)]

/-- `name in tables` -/
theorem in_tables {s : St} {k : Nat} {x : V} (h : s.cell k = some (.set tableNames)) (m : memV x tableNames = some true) :
    containsV x (.obj (.ref k)) s = (.ok true, s) := by
  have e : elems s (.obj (.ref k)) = some tableNames := by unfold elems; dsimp only; rw [h]
  unfold containsV; rw [e]; dsimp only; rw [m]
/-- The local variable `options` is the dictionary of the table. -/
def Opts (z : Store) (s0 : St) (L : PyBC.Env Obj) (s : St) : Prop :=
  ∃ o, L n!"options" = some (.obj (.ref o)) ∧ s0.next ≤ o ∧ o < s.next ∧ s.cell o = some (.dict (optPairs z))

/-- A look-up in the options. -/
theorem opt_whole (x : Store) : dictFind (.lit (.str n!"whole_batches")) (optPairs x) = some (some (nat 4)) := by simp only [optPairs, bc]
theorem opt_max (x : Store) : dictFind (.lit (.str n!"max_starts")) (optPairs x) = some (some (nat x.dev.startCap)) := by
  simp only [optPairs, bc]
theorem opt_cap (x : Store) : dictFind (.lit (.str n!"session_cap")) (optPairs x) = some (some (nat x.dev.sessionCap)) := by
  simp only [optPairs, bc]
theorem role_known (x : Host.Role) :
    orEq (eqV (roleV x) (.lit (.str n!"alice"))) (orEq (eqV (roleV x) (.lit (.str n!"bob"))) (some false)) = some true := by
  cases x <;> simp only [bc, roleV, strV, constEq]

section
variable {q : Prop} {r : Ref} {i c j n low : Nat} {s0 s : St} {fs : List (Name × V)} {L : PyBC.Env Obj}

theorem Reading.env (h : Reading q r i c j n low s0 fs L s) {e : HEnv} (hu : supply e = supply s.env) (hq : q → Quiet e) :
    Reading q r i c j n low s0 fs L (s.setEnv e) :=
  ⟨h.live, hq, hu.trans h.sup, ⟨h.grow.next, h.grow.cells, h.grow.txns, h.grow.out, h.grow.saves⟩, h.world, h.obj, h.conn, h.pend, h.self, h.low⟩

theorem Reading.vars (h : Reading q r i c j n low s0 fs L s) {L' : PyBC.Env Obj} (h1 : L' n!"self" = L n!"self")
    (h2 : L' n!"minimum" = L n!"minimum") : Reading q r i c j n low s0 fs L' s :=
  ⟨h.live, h.quiet, h.sup, h.grow, h.world, h.obj, h.conn, h.pend, h1.trans h.self, h2.trans h.low⟩

/-- A new cell, or a change of one. -/
theorem Reading.cell (h : Reading q r i c j n low s0 fs L s) (sp : Spots i c j s0) (k : Nat) (x : Cell) (hk : s0.next ≤ k) :
    Reading q r i c j n low s0 fs L (s.setCell k x) := by
  have ne : ∀ a, a < s0.next → (s.setCell k x).cell a = s.cell a := fun a ha => by rw [cell_setCell, ite_eq_right (by omega)]
  exact ⟨h.live, h.quiet, h.sup, ⟨h.grow.next, fun a ha hi => (ne a ha).trans (h.grow.cells a ha hi), h.grow.txns, h.grow.out, h.grow.saves⟩,
    h.world, (ne _ sp.li).trans h.obj, (ne _ sp.lc).trans h.conn, (ne _ sp.lj).trans h.pend, h.self, h.low⟩
theorem Reading.alloc (h : Reading q r i c j n low s0 fs L s) (sp : Spots i c j s0) (x : Cell) :
    Reading q r i c j n low s0 fs L (s.alloc x) := by
  have ne : ∀ a, a < s0.next → (s.alloc x).cell a = s.cell a := fun a ha => by
    rw [cell_alloc, ite_eq_right (by have := h.grow.next; omega)]
  exact ⟨h.live, h.quiet, h.sup, ⟨Nat.le_succ_of_le h.grow.next, fun a ha hi => (ne a ha).trans (h.grow.cells a ha hi), h.grow.txns, h.grow.out, h.grow.saves⟩,
    h.world, (ne _ sp.li).trans h.obj, (ne _ sp.lc).trans h.conn, (ne _ sp.lj).trans h.pend, h.self, h.low⟩

/-- An attribute is set. -/
theorem Reading.attr (h : Reading q r i c j n low s0 fs L s) (sp : Spots i c j s0) (fs' : List (Name × V)) :
    Reading q r i c j n low s0 fs' L (s.setCell i (.inst .Store fs')) := by
  have ne : ∀ a, a ≠ i → (s.setCell i (.inst .Store fs')).cell a = s.cell a := fun a ha => by rw [cell_setCell, ite_eq_right ha]
  exact ⟨h.live, h.quiet, h.sup, ⟨h.grow.next, fun a ha hi => (ne a (by simpa using hi)).trans (h.grow.cells a ha hi), h.grow.txns, h.grow.out, h.grow.saves⟩,
    h.world, by rw [cell_setCell, ite_eq_left rfl], (ne _ sp.ic.symm).trans h.conn, (ne _ sp.ij.symm).trans h.pend, h.self, h.low⟩

section
variable {α : Type} {t : HM α} {w : World} {z : Store}
  {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}

/-- What the reading does not need to know about the rest: what is true after an exception. -/
def OnFail (q : Prop) (r : Ref) (i c j n low : Nat) (s0 : St) (w : World) (E : PyBC.Env Obj → St → World → Prop) : Prop :=
  ∀ fs L s, Reading q r i c j n low s0 fs L s → fs.lookup n!"db" = some (.obj (.ref c)) → E L s w

/-- Python refuses a row that an undisturbed run never sees. -/
theorem Reading.fail (h : Reading q r i c j n low s0 fs L s) (ref : Refusable q t w (supply s0.env)) (err : OnFail q r i c j n low s0 w E)
    (nq : ¬q) (e : fs.lookup n!"db" = some (.obj (.ref c))) {v : V} (hv : IsExc v) :
    EndsL q s0.txns t w (supply s0.env) K E (.error v, L, s) :=
  Ends.raises h.live h.quiet hv (by rw [h.sup]; exact ref.refused nq) (err _ _ _ h e)

/-- A query is refused. -/
theorem Reading.bad (h : Reading q r i c j n low s0 fs L s) (ref : Refusable q t w (supply s0.env)) (err : OnFail q r i c j n low s0 w E)
    {e : HEnv} (he : Broken s.env e) (hd : fs.lookup n!"db" = some (.obj (.ref c))) {v : V} (hv : IsExc v) :
    EndsL q s0.txns t w (supply s0.env) K E (.error v, L, s.setEnv e) :=
  have nq : ¬q := fun y => he.loud (h.quiet y)
  (h.env he.supply fun y => absurd y nq).fail ref err nq hd hv

/-- The process is lost in a query. -/
theorem Reading.lost (h : Reading q r i c j n low s0 fs L s) (hf : Files s0.world w) (ref : Refusable q t w (supply s0.env))
    {e : HEnv} (he : Broken s.env e) {v : V} {s' : St} (hm : s'.mode = .dead) (hu : s'.env = e) (hw : s'.world = undone s.txns s.world) :
    EndsL q s0.txns t w (supply s0.env) K E (.error v, L, s') := by
  subst hu
  exact Ends.lost he h.quiet h.sup hm ref.lost (by rw [hw, h.grow.txns, h.world]; exact hf.undone)
end
end

/-- `Reading` for a written-out state: cells that are new have been made or changed. -/
macro "read_on" h:term "," sp:term : tactic => `(tactic| repeat' (first
  | exact $h
  | (refine Reading.cell ?_ $sp _ _ (by first | (simp only [bc]; omega) | omega))
  | refine Reading.alloc ?_ $sp _))

section
variable {α : Type} {q : Prop} {C : Crypto} {d m n : Nat} {y : Yield} {r : Ref} {i c j low : Nat} {s0 : St} {z : Store}
  {t : HM α} {w : World}
  {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}

/-- From the query of `config` to `self.session`. -/
theorem epOpen_run1 (hf : Files s0.world w) (hx : w.store r = some z) (sp : Spots i c j s0) (ref : Refusable q t w (supply s0.env))
    (fits : q → Loads z)
    (err : OnFail q r i c j n low s0 w E)
    (next : ∀ L s, Reading q r i c j n low s0 (openFs1 r c j z) L s → L n!"profile" = some (.obj .pilot6) →
      Done (EndsL q s0.txns t w (supply s0.env) K E) (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t2 none L s))
    (L : PyBC.Env Obj) (s : St) (rd : Reading q r i c j n low s0 (openFs0 r c j) L s) :
    Done (EndsL q s0.txns t w (supply s0.env) K E) (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t1 none L s) := by
  obtain ⟨li, lc, lj, ic, ij⟩ := id sp
  obtain ⟨h, hq, u, g, hw, eo, ec, ep, b0, _⟩ := id rd
  have fs : s.world.store r = some z := by rw [hw, ← hf.store]; exact hx
  unfold epOpen_t1
  ev [h, eo, ec, b0, openFs0, nameBeq]
  disk e1 he
  rotate_left
  · go
    exact rd.bad ref err he rfl (isExc _ _)
  · go
    exact rd.lost hf ref he rfl rfl rfl
  have hue := he.supply
  have hqe := he.next hq
  clear he
  have rd1 := (((rd.env hue hqe).alloc sp (.cursor [.tup [profileName, roleV z.role, nat z.generation, bytesV z.dev.roundKey,
        bytesV z.dev.dataKey, direction, labelV z.dev.label]] (.obj (.neg 0)))).cell sp s.next (.cursor [] (.obj (.neg 0))) g.next)
  ev [fs, h, storeOp, nameBeq, role_known]
  by_cases l1 : z.dev.roundKey.length = 1104
  rotate_left
  · ev [l1, h]
    exact Reading.fail (rd1.vars (by rfl) (by rfl)) ref err (fun x => l1 (fits x).roundKey) rfl (isExc _ _)
  by_cases l2 : z.dev.dataKey.length = 1040
  rotate_left
  · ev [l1, l2, h]
    exact Reading.fail (rd1.vars (by rfl) (by rfl)) ref err (fun x => l2 (fits x).dataKey) rfl (isExc _ _)
  ev [l1, l2, direction, strV, h, eo, ec, b0, nameBeq, openFs0, Nat.ne_of_lt (Nat.lt_of_lt_of_le li g.next)]
  exact next _ _ (Reading.attr (rd1.vars (by rfl) (by rfl)) sp _) rfl

/-- From `tables` to `self.anchor_id`. -/
theorem epOpen_run2 (hf : Files s0.world w) (hx : w.store r = some z) (sp : Spots i c j s0) (ref : Refusable q t w (supply s0.env))
    (hm : 16 ≤ m)
    (err : OnFail q r i c j n low s0 w E)
    (next : ∀ L s, Reading q r i c j n low s0 (openFs2 r c j z) L s → L n!"profile" = some (.obj .pilot6) → L n!"mode" = some (nat 4) →
      Opts z s0 L s →
      Done (EndsL q s0.txns t w (supply s0.env) K E) (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t3 none L s))
    (L : PyBC.Env Obj) (s : St) (rd : Reading q r i c j n low s0 (openFs1 r c j z) L s) (hp : L n!"profile" = some (.obj .pilot6)) :
    Done (EndsL q s0.txns t w (supply s0.env) K E) (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t2 none L s) := by
  obtain ⟨li, lc, lj, ic, ij⟩ := id sp
  obtain ⟨h, hq, u, g, hw, eo, ec, ep, b0, _⟩ := id rd
  have fs : s.world.store r = some z := by rw [hw, ← hf.store]; exact hx
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 16 := ⟨m - 16, by omega⟩
  unfold epOpen_t2
  ev [h, eo, ec, b0, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq, val_comp1]
  disk e1 he
  rotate_left
  · go
    exact rd.bad ref err he rfl (isExc _ _)
  · go
    exact rd.lost hf ref he rfl rfl rfl
  have hue := he.supply
  have hqe := he.next hq
  clear he
  have ln := g.next
  ev [fs, h, storeOp, nameBeq, tableNames, List.map_cons, List.map_nil]
  here s2 hs2
  have rd2 : Reading q r i c j n low s0 (openFs1 r c j z) L s2 := by
    subst hs2
    read_on (rd.env hue hqe), sp
  have tb : s2.cell (s.next + 1) = some (.set tableNames) := by subst hs2; ev []; rfl
  have t1 := in_tables (x := .lit (.str n!"limits")) tb (by simp only [tableNames, bc])
  have t2 := in_tables (x := .lit (.str n!"options")) tb (by simp only [tableNames, bc])
  have le : s.next + 1 < s2.next := by subst hs2; ev []; omega
  clear hs2 rd eo ec ep
  obtain ⟨h2, hq2, u2, g2, hw2, eo2, ec2, ep2, _, _⟩ := id rd2
  have fs2 : s2.world.store r = some z := by rw [hw2, ← hf.store]; exact hx
  have n1 : i ≠ s.next + 1 := by omega
  have n2 : c ≠ s.next + 1 := by omega
  ev [h2, eo2, ec2, b0, t1, t2, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq, n1]
  here s3 hs3
  have rd3 : Reading q r i c j n low s0 (openFs1 r c j z ++ [(n!"limited", boolV true)]) L s3 := by
    subst hs3
    exact Reading.attr rd2 sp _
  have tb3 : s3.cell (s.next + 1) = some (.set tableNames) := by
    subst hs3; rw [cell_setCell, ite_eq_right (Ne.symm n1)]; exact tb
  have t2 := in_tables (x := .lit (.str n!"options")) tb3 (by simp only [tableNames, bc])
  have le3 : s3.next = s2.next := by subst hs3; rfl
  clear hs3 rd2 eo2 ec2 ep2 t1
  obtain ⟨h3, hq3, u3, g3, hw3, eo3, ec3, ep3, _, _⟩ := id rd3
  have fs3 : s3.world.store r = some z := by rw [hw3, ← hf.store]; exact hx
  ev [h3, eo3, ec3, b0, t2, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq, n1]
  disk e2 he
  rotate_left
  · go
    exact Reading.bad (rd3.vars (by rfl) (by rfl)) ref err he rfl (isExc _ _)
  · go
    exact Reading.lost (rd3.vars (by rfl) (by rfl)) hf ref he rfl rfl rfl
  have hue2 := he.supply
  have hqe2 := he.next hq3
  clear he
  ev [fs3, h3, storeOp, nameBeq]
  rw [options_dict]
  ev [nameBeq]
  here s4 hs4
  have rd4 : Reading q r i c j n low s0 (openFs1 r c j z ++ [(n!"limited", boolV true)]) L s4 := by
    subst hs4
    read_on (rd3.env hue2 hqe2), sp
  have oc : s4.cell (s3.next + 1) = some (.dict (optPairs z)) := by subst hs4; ev []
  have le4 : s3.next + 1 < s4.next := by subst hs4; exact Nat.lt_succ_self _
  have tb4 : s4.cell (s.next + 1) = some (.set tableNames) := by
    have a1 : s.next + 1 ≠ s3.next + 1 := by omega
    have a2 : s.next + 1 ≠ s3.next := by omega
    subst hs4
    rw [cell_alloc, ite_eq_right (by simp only [next_setCell, next_alloc, next_setEnv]; exact a1), cell_setCell, ite_eq_right a2, cell_alloc,
      ite_eq_right (by simp only [next_setEnv]; exact a2)]
    exact tb3
  clear hs4 rd3 eo3 ec3 ep3 t2
  obtain ⟨h4, hq4, u4, g4, hw4, eo4, ec4, ep4, _, _⟩ := id rd4
  have fs4 : s4.world.store r = some z := by rw [hw4, ← hf.store]; exact hx
  have ln3 := g3.next
  have o1 : i ≠ s3.next + 1 := by omega
  have o2 := Ne.symm o1
  have n1' := Ne.symm n1
  have ic' := Ne.symm ic
  have t3 : ∀ s' : St, s'.cell (s.next + 1) = some (.set tableNames) →
      containsV (.lit (.str n!"recovery")) (.obj (.ref (s.next + 1))) s' = (.ok true, s') :=
    fun s' x => in_tables x (by simp only [tableNames, bc])
  have t4 : ∀ s' : St, s'.cell (s.next + 1) = some (.set tableNames) →
      containsV (.lit (.str n!"stream_identity")) (.obj (.ref (s.next + 1))) s' = (.ok true, s') :=
    fun s' x => in_tables x (by simp only [tableNames, bc])
  ev [h4, eo4, ec4, oc, b0, t3, t4, tb4, n1', ic', opt_whole, opt_max, opt_cap, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq, n1, o1, o2]
  disk e3 he
  rotate_left
  · go
    exact Reading.bad (Reading.attr (rd4.vars (by rfl) (by rfl)) sp _) ref err he rfl (isExc _ _)
  · go
    exact Reading.lost (Reading.attr (rd4.vars (by rfl) (by rfl)) sp _) hf ref he rfl rfl rfl
  have hue3 := he.supply
  have hqe3 := he.next hq4
  clear he
  ev [fs4, h4, eo4, b0, storeIn, nameBeq, n1, o1]
  refine next _ _ ?_ ?_ ?_ ⟨s3.next + 1, ?_, by omega, ?_, ?_⟩
  · exact Reading.attr (Reading.env (Reading.attr (rd4.vars (by rfl) (by rfl)) sp _) hue3 hqe3) sp _
  · exact hp
  · rfl
  · rfl
  · exact le4
  · rw [cell_setCell, ite_eq_right o2, cell_setEnv, cell_setCell, ite_eq_right o2]
    exact oc

end
end BCRun
