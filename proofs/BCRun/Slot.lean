import BCRun.Answers
import BCRun.Loose3
import BCRun.Txn2
import BCRun.Loop
import BCRun.Stmt
import HostProvision

set_option autoImplicit false

/-!
A new store under its final or its staging name, while the one transaction of `provision` fills it.

The bytecode makes about thirty disk operations, the translation about twenty, in another order. So the two runs are not
compared step by step. `Seed` describes the state of the bytecode between two statements: the contents `x` of the new
file and an otherwise unchanged memory. `Stuck` says that the translated body can be refused at a place where it has
used the same random values. The rules `seed_ddl`, `seed_exec` and `seed_many` take one statement each.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Part Store Slot Opening New.part)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-! ### Values -/

def slotPlace : Slot → Place
  | .final r => .store r false
  | .staged r => .store r true
def slotAnchor : Slot → Place
  | .final r => .anchor r false
  | .staged r => .anchor r true
/-- The path of the database file, and of the anchor file. -/
def slotV (z : Slot) : V := .obj (.path (slotPlace z))
def slotAnchorV (z : Slot) : V := .obj (.path (slotAnchor z))
/-- `None` or `(key, masks, old_session)`. -/
def openingV : Option Opening → V
  | none => noneV
  | some o => .tup [bytesV o.key, bytesV o.masks, labelV o.old]

theorem roleOf_roleV (r : Role) : roleOf (roleV r) = some r := by cases r <;> rfl

section
variable (C : Crypto) (run : Runner) (f : Fn) (y : Yield) (cur : Option V) (s : St)
/-- `a + b` for tuples. -/
@[bc] theorem opc_add_tup (vs ws : List V) (h : s.mode = .live) :
    (prims C run f y).opc (.binary .add false) [.tup vs, .tup ws] cur s = (.ok (.tup (vs ++ ws)), s) := by
  refine (opc_values _ _ _ _ _ _ _ _ rfl).trans ?_
  rw [gate_live h]; rfl
end

/-! ### Files -/

theorem Files.fill {a w : World} (h : Files a w) (z : Slot) (x : Store) : Files (z.fill a x) (z.fill w x) := by
  cases z <;> exact ⟨by simp [Slot.fill, h.store], h.anchor, by simp [Slot.fill, h.staged], h.stagedAnchor, h.policy, h.site⟩
theorem Files.begun {a w : World} (h : Files a w) (z : Slot) : Files (z.begun a) (z.begun w) := by
  cases z
  · exact h
  · exact ⟨h.store, h.anchor, by simp [Slot.begun, h.staged], h.stagedAnchor, h.policy, h.site⟩
theorem Files.marked {a w : World} (h : Files a w) (z : Slot) (m : Nat × Nat) : Files (z.marked a m) (z.marked w m) := by
  cases z
  · exact ⟨h.store, by simp [Slot.marked, h.anchor], h.staged, h.stagedAnchor, h.policy, h.site⟩
  · exact ⟨h.store, h.anchor, h.staged, by simp [Slot.marked, h.stagedAnchor], h.policy, h.site⟩
theorem Files.erased {a w : World} (h : Files a w) (z : Slot) : Files (z.erased a) (z.erased w) := by
  cases z
  · exact ⟨by simp [Slot.erased, h.store], h.anchor, h.staged, h.stagedAnchor, h.policy, h.site⟩
  · exact ⟨h.store, h.anchor, by simp [Slot.erased, h.staged], h.stagedAnchor, h.policy, h.site⟩

theorem putStore_fill (z : Slot) (a : World) (x : Store) : putStore (z.fill a x) (New.part z) = z.fill a := by
  funext y
  cases z <;> simp only [putStore, New.part, Slot.fill, Host.put_put]
theorem storeIn_fill (z : Slot) (a : World) (x : Store) : storeIn (z.fill a x) (New.part z) = some x := by
  cases z <;> simp only [storeIn, New.part, Slot.fill, Host.put_same, Option.getD_some]
theorem storeIn_begun (z : Slot) (a : World) (h : storeIn a (New.part z) = none) : storeIn (z.begun a) (New.part z) = none := by
  cases z
  · exact h
  · simp only [storeIn, New.part, Slot.begun, Host.put_same, Option.getD_some]

theorem runSql_part (z : Slot) (n : Name) (ps : List V) (a : World) (hn : isPragma n = false) :
    runSql (New.part z) n ps a = storeOp (storeIn a (New.part z)) (New.part z) n ps a := by
  cases z <;> · unfold runSql; simp only [hn, New.part]; rfl
theorem runMany_part (z : Slot) (n : Name) (rs : List (List V)) (a : World) :
    runMany (New.part z) n rs a = manyOp (storeIn a (New.part z)) (New.part z) n rs a := by
  cases z <;> rfl

theorem runSql_fill (z : Slot) (n : Name) (ps : List V) (a : World) (x : Store) (hn : isPragma n = false) :
    runSql (New.part z) n ps (z.fill a x) = match storeTable.lookup n with
      | some f => (f ps x).did (z.fill a)
      | none => if n = createConfig then .fail .SqlOperational else .odd := by
  rw [runSql_part _ _ _ _ hn, storeIn_fill, storeOp_some, putStore_fill]; rfl

theorem runMany_fill (z : Slot) (n : Name) (rs : List (List V)) (a : World) (x : Store) :
    runMany (New.part z) n rs (z.fill a x) = match storeMany.lookup n with
      | some f => (f rs x).did (z.fill a)
      | none => .odd := by
  rw [runMany_part, storeIn_fill, manyOp_some, putStore_fill]; rfl

/-- The first statement of a new file. -/
theorem runSql_config (z : Slot) (a : World) (h : storeIn a (New.part z) = none) {n : Name} (hn : n = createConfig) :
    runSql (New.part z) n [] a = .done 0 (z.fill a blankStore) := by
  subst hn
  rw [runSql_part _ _ _ _ rfl, h]
  cases z <;> rfl

/-! ### The state between two statements -/

/-- The connection `i` to the new file is inside its transaction, the files are `x`. `a`: the files before the
transaction, `base`: the memory before the connection was made. -/
structure Seed (z : Slot) (i : Nat) (T : List (Nat × Part × World)) (a : World) (base : St) (x : World) (s : St) : Prop where
  mode : s.mode = .live
  conn : ∃ n, s.cell i = some (.conn (New.part z) true n)
  txns : s.txns = T
  grow : Grow [] base (s.setTxns base.txns)
  low : base.next ≤ i
  next : i < s.next
  world : s.world = x
  back : (New.part z).restore a x = a

/-- What the body of the transaction leaves when it raises. -/
structure Torn (z : Slot) (i : Nat) (T : List (Nat × Part × World)) (a w : World) (base : St) (s : St) (w' : World) : Prop where
  txns : s.txns = T
  conn : ∃ n, s.cell i = some (.conn (New.part z) true n)
  grow : Grow [] base (s.setTxns base.txns)
  next : i < s.next
  left : (New.part z).restore a s.world = a
  right : (New.part z).restore w w' = w

/-- The translated program can be refused, or lose the process, where `u'` is left of the random values, and it has
written to the new file only. -/
structure Stuck {α : Type} (q : Prop) (z : Slot) (t : HM α) (w : World) (u u' : Supply) : Prop where
  raised : ¬q → ∃ w', (New.part z).restore w w' = w ∧ Runs q t w u .raised w' u'
  died : ¬q → ∃ w', (New.part z).restore w w' = w ∧ Runs q t w u .died w' u'

section
variable {z : Slot} {i : Nat} {T : List (Nat × Part × World)} {a : World} {base s : St} {x : World}

theorem Seed.setEnv (S : Seed z i T a base x s) (e : HEnv) : Seed z i T a base x (s.setEnv e) :=
  ⟨S.mode, S.conn, S.txns, ⟨S.grow.next, S.grow.cells, rfl, S.grow.out, S.grow.saves⟩, S.low, S.next, S.world, S.back⟩

theorem Seed.alloc (S : Seed z i T a base x s) (c : Cell) : Seed z i T a base x (s.alloc c) := by
  obtain ⟨m, ⟨n, k⟩, t, g, l, b, w, r⟩ := S
  have cell : ∀ j, j < s.next → (s.alloc c).cell j = s.cell j := fun j hj => by rw [cell_alloc, ite_eq_right (by omega)]
  have l1 : base.next ≤ s.next := g.next
  refine ⟨m, ⟨n, (cell i b).trans k⟩, t, ⟨Nat.le_succ_of_le g.next, fun j hj hk => ?_, rfl, g.out, g.saves⟩, l,
    Nat.lt_succ_of_lt b, w, r⟩
  exact (cell j (by omega)).trans (g.cells j hj hk)

/-- A cell that belongs to the present function. -/
theorem Seed.setCell (S : Seed z i T a base x s) (j : Nat) (c : Cell) (hj : base.next ≤ j) (hi : j ≠ i) :
    Seed z i T a base x (s.setCell j c) := by
  obtain ⟨m, ⟨n, k⟩, t, g, l, b, w, r⟩ := S
  have cell : ∀ j', j' ≠ j → (s.setCell j c).cell j' = s.cell j' := fun j' h => by rw [cell_setCell, ite_eq_right h]
  exact ⟨m, ⟨n, (cell i (Ne.symm hi)).trans k⟩, t, ⟨g.next, fun j' h1 h2 => (cell j' (by omega)).trans (g.cells j' h1 h2), rfl,
    g.out, g.saves⟩, l, b, w, r⟩

/-- The state after a statement that has written `y`. -/
def wrote (z : Slot) (i : Nat) (s : St) (e : HEnv) (y : World) (m k : Nat) : St :=
  (((s.setEnv e).setWorld y).setCell i (.conn (New.part z) true m)).alloc (.cursor [] (nat k))

theorem Seed.wrote (S : Seed z i T a base x s) (e : HEnv) {y : World} (hy : (New.part z).restore a y = a) (m k : Nat) :
    Seed z i T a base y (wrote z i s e y m k) := by
  refine Seed.alloc ?_ _
  obtain ⟨m, _, t, g, l, b, _, _⟩ := S
  refine ⟨m, ⟨_, cell_same _ _ _⟩, t, ⟨g.next, fun j h1 h2 => ?_, rfl, g.out, g.saves⟩, l, b, rfl, hy⟩
  exact (show ((s.setEnv e).setWorld _ |>.setCell i _).cell j = s.cell j by
    rw [cell_setCell, ite_eq_right (by omega)]; rfl).trans (g.cells j h1 h2)

theorem Seed.torn (S : Seed z i T a base x s) {w w' : World} (h : (New.part z).restore w w' = w) :
    Torn z i T a w base s w' :=
  ⟨S.txns, S.conn, S.grow, S.next, by rw [S.world]; exact S.back, h⟩
end

section
variable {α : Type} {q : Prop} {z : Slot} {t : HM α} {i : Nat} {T0 : List (Nat × Part × World)} {a w : World} {base s : St}
  {x : World} {u : Supply} {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {L : PyBC.Env Obj} {cur : Option V} {G : PyBC.Env Obj → Prop}

/-- What is to be proved about the rest of the body. `G`: what is known about the local variables when it raises. -/
abbrev Seeds (q : Prop) (z : Slot) (t : HM α) (i : Nat) (T0 : List (Nat × Part × World)) (a w : World) (base : St)
    (u : Supply) (G : PyBC.Env Obj → Prop) (K : α → Flow Obj → PyBC.Env Obj → St → World → Prop) (o : RS (Flow Obj)) : Prop :=
  Done (EndsL q ((i, New.part z, a) :: T0) t w u K
    (fun L2 s2 w2 => G L2 ∧ Torn z i ((i, New.part z, a) :: T0) a w base s2 w2)) o

/-- The body raises, the surroundings are not quiet. -/
theorem Seeds.refused (hG : G L) (st : Stuck q z t w u (supply s.env)) (nq : ¬q) (S : Seed z i ((i, New.part z, a) :: T0) a base x s)
    (v : V) (hv : IsExc v) : Seeds q z t i T0 a w base u G K (some (.error v, L, s)) := by
  obtain ⟨w', h1, h2⟩ := st.raised nq
  exact ⟨_, rfl, Ends.raises S.mode (fun y => absurd y nq) hv h2 ⟨hG, S.torn h1⟩⟩

/-- The process is lost in the body. -/
theorem Seeds.lost (st : Stuck q z t w u (supply s.env)) (nq : ¬q) (f : Files a w)
    (S : Seed z i ((i, New.part z, a) :: T0) a base x s) (v : V) :
    Seeds q z t i T0 a w base u G K (some (.error v, L, s.die)) := by
  obtain ⟨w', h1, h2⟩ := st.died nq
  refine ⟨_, rfl, Ends.gone rfl h2 ?_⟩
  show Files (undone s.txns s.world) (undone _ w')
  rw [S.txns, undone_cons, undone_cons, S.world, S.back, restore_files f, h1]
  exact f.undone

/-- **A statement on the new file.** `k0` is the statement, `F` the rest of the body as a function of its result. -/
theorem Seeds.stmt {F : Res St → RS (Flow Obj)} {k0 : St → Res St}
    (hG : G L) (f : Files a w) (hq : q → Quiet s.env) (st : Stuck q z t w u (supply s.env))
    (S : Seed z i ((i, New.part z, a) :: T0) a base x s) {m k : Nat} {y : World} (hy : (New.part z).restore a y = a)
    (hd : ∀ e, k0 (s.setEnv e) = (.ok (.obj (.ref s.next)), wrote z i s e y m k))
    (err : ∀ v s', F (.error v, s') = some (.error v, L, s'))
    (ok : ∀ s', Seed z i ((i, New.part z, a) :: T0) a base y s' → (q → Quiet s'.env) → supply s'.env = supply s.env →
      s.next < s'.next → (∀ j, j < s.next → j ≠ i → s'.cell j = s.cell j) →
      Seeds q z t i T0 a w base u G K (F (.ok (.obj (.ref s.next)), s'))) :
    Seeds q z t i T0 a w base u G K (F (reading .SqlOperational k0 s)) := by
  disk e he
  · rw [hd]
    refine ok _ (S.wrote e hy m k) (fun x => he.quiet (hq x)) he.supply (Nat.lt_succ_self _) fun j h1 h2 => ?_
    show (wrote z i s e y m k).cell j = _
    unfold BCRun.wrote
    rw [cell_alloc, ite_eq_right (by show j ≠ s.next; omega), cell_setCell, ite_eq_right h2]; rfl
  · rw [err]
    exact Seeds.refused hG (s := s.setEnv e) (by rw [show supply (s.setEnv e).env = _ from he.supply]; exact st)
      (fun x => he.loud (hq x)) (S.setEnv e) _ (isExc _ _)
  · rw [err]
    exact Seeds.lost (s := s.setEnv e) (by rw [show supply (s.setEnv e).env = _ from he.supply]; exact st)
      (fun x => he.loud (hq x)) f (S.setEnv e) _

/-- A statement with a number that does not fit. -/
theorem Seeds.over {F : Res St → RS (Flow Obj)} {k0 : St → Res St} (hG : G L) (f : Files a w) (st : Stuck q z t w u (supply s.env))
    (nq : ¬q) (S : Seed z i ((i, New.part z, a) :: T0) a base x s) (c : Cls) (hc : c.under .Exception = true)
    (hd : ∀ e, k0 (s.setEnv e) = (.error (excV c), s.setEnv e))
    (err : ∀ v s', F (.error v, s') = some (.error v, L, s')) :
    Seeds q z t i T0 a w base u G K (F (reading .SqlOperational k0 s)) := by
  disk e he
  · rw [hd, err]
    exact Seeds.refused hG (s := s.setEnv e) (by rw [show supply (s.setEnv e).env = _ from he.supply]; exact st)
      nq (S.setEnv e) _ (isExc _ _ hc)
  · rw [err]
    exact Seeds.refused hG (s := s.setEnv e) (by rw [show supply (s.setEnv e).env = _ from he.supply]; exact st)
      nq (S.setEnv e) _ (isExc _ _)
  · rw [err]
    exact Seeds.lost (s := s.setEnv e) (by rw [show supply (s.setEnv e).env = _ from he.supply]; exact st)
      nq f (S.setEnv e) _

end

section
open Lean Elab Tactic Meta

/-- The evaluation has reached a disk operation: apply a rule for `F (reading ..)`. -/
elab "seed" "(" h:ident as:term:max* ")" : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some t := g.find? fun t => t.isAppOfArity ``reading 4 && !t.hasLooseBVars
    | throwError "the evaluation has not reached a statement"
  let out := g.consumeMData.appArg!
  let F ← Term.exprToSyntax (.lam `out (← inferType t) (← kabstract out t) .default)
  let k0 ← Term.exprToSyntax (t.getArg! 2)
  evalTactic (← `(tactic| refine $h (F := $F) (k0 := $k0) $as*))
end

/-- What one statement does: `S : Seed ..` is about the state before it, `r` is `runSql_fill` or a rule like it. -/
macro "effect" S:term "," r:term : tactic => `(tactic| (
  intro e
  beta_target
  rw [show (St.setEnv _ e).world = _ from Seed.world (Seed.setEnv $S e), $r:term]
  all_goals rfl))

/-- The same with facts about the parameters. -/
macro "effect" S:term "," r:term "with" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro e
  beta_target
  rw [show (St.setEnv _ e).world = _ from Seed.world (Seed.setEnv $S e), $r:term]
  rotate_left
  first | rfl | skip
  all_goals try simp only [bc, $xs,*]
  all_goals rfl))

/-! ### Parts of a body -/

def takeS : Nat → Stmts → Stmts
  | 0, _ => .nil
  | _, .nil => .nil
  | n + 1, .cons s ss => .cons s (takeS n ss)
/-- The block of `with` or `try`. -/
def blockS : Stmts → Stmts
  | .cons (.with_ _ b) _ => b
  | .cons (.try_ b _ _ _) _ => b
  | _ => .nil

theorem evalSs_split (O : Ops Obj St) (n : Nat) (sc : Scope) (cur : Option V) : ∀ (k : Nat) (ss : Stmts) (L : PyBC.Env Obj)
    (s : St), evalSs O n sc ss cur L s =
      thenS (evalSs O n sc (takeS k ss) cur L s) (next fun L s => evalSs O n sc (dropS k ss) cur L s)
  | 0, ss, L, s => by simp only [takeS, dropS, bc]
  | k + 1, .nil, L, s => by simp only [takeS, dropS, bc]
  | k + 1, .cons x ss, L, s => by
    simp only [takeS, bc]
    unfold thenS
    rcases evalS O n sc x cur L s with _ | ⟨_ | _ | _, L1, s1⟩
    · rfl
    · rfl
    · simp only [next]
      exact evalSs_split O n sc cur k ss L1 s1
    · rfl

end BCRun
