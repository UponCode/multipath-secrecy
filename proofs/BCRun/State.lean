import BCRun.Sim

set_option autoImplicit false

/-!
States after primitives, one disk operation of the bytecode, and the objects of an endpoint.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Fault Bytes Part Crypto Handle Control Material Store Device dictGet)

/-! ### Parts of a changed state -/

section
variable (s : St) (e : HEnv) (w : World) (i j : Nat) (c : Cell) (t : List (Nat × Part × World)) (o : List V)
  (m : Mode)

@[bc] theorem env_setEnv : (s.setEnv e).env = e := rfl
@[bc] theorem env_setWorld : (s.setWorld w).env = s.env := rfl
@[bc] theorem env_setCell : (s.setCell i c).env = s.env := rfl
@[bc] theorem env_alloc : (s.alloc c).env = s.env := rfl
@[bc] theorem env_setTxns : (s.setTxns t).env = s.env := rfl
@[bc] theorem env_setOut : (s.setOut o).env = s.env := rfl
@[bc] theorem env_setMode : (s.setMode m).env = s.env := rfl
@[bc] theorem env_die : s.die.env = s.env := rfl
@[bc] theorem world_setEnv : (s.setEnv e).world = s.world := rfl
@[bc] theorem world_setWorld : (s.setWorld w).world = w := rfl
@[bc] theorem world_setCell : (s.setCell i c).world = s.world := rfl
@[bc] theorem world_alloc : (s.alloc c).world = s.world := rfl
@[bc] theorem world_setTxns : (s.setTxns t).world = s.world := rfl
@[bc] theorem world_setOut : (s.setOut o).world = s.world := rfl
@[bc] theorem world_setMode : (s.setMode m).world = s.world := rfl
@[bc] theorem world_die : s.die.world = undone s.txns s.world := rfl
@[bc] theorem mode_setEnv : (s.setEnv e).mode = s.mode := rfl
@[bc] theorem mode_setWorld : (s.setWorld w).mode = s.mode := rfl
@[bc] theorem mode_setCell : (s.setCell i c).mode = s.mode := rfl
@[bc] theorem mode_alloc : (s.alloc c).mode = s.mode := rfl
@[bc] theorem mode_setTxns : (s.setTxns t).mode = s.mode := rfl
@[bc] theorem mode_setOut : (s.setOut o).mode = s.mode := rfl
@[bc] theorem mode_setMode : (s.setMode m).mode = m := rfl
@[bc] theorem mode_die : s.die.mode = .dead := rfl
@[bc] theorem next_setEnv : (s.setEnv e).next = s.next := rfl
@[bc] theorem next_setWorld : (s.setWorld w).next = s.next := rfl
@[bc] theorem next_setCell : (s.setCell i c).next = s.next := rfl
@[bc] theorem next_alloc : (s.alloc c).next = s.next + 1 := rfl
@[bc] theorem next_setTxns : (s.setTxns t).next = s.next := rfl
@[bc] theorem next_setOut : (s.setOut o).next = s.next := rfl
@[bc] theorem next_setMode : (s.setMode m).next = s.next := rfl
@[bc] theorem next_die : s.die.next = s.next := rfl
@[bc] theorem txns_setEnv : (s.setEnv e).txns = s.txns := rfl
@[bc] theorem txns_setWorld : (s.setWorld w).txns = s.txns := rfl
@[bc] theorem txns_setCell : (s.setCell i c).txns = s.txns := rfl
@[bc] theorem txns_alloc : (s.alloc c).txns = s.txns := rfl
@[bc] theorem txns_setTxns : (s.setTxns t).txns = t := rfl
@[bc] theorem txns_setOut : (s.setOut o).txns = s.txns := rfl
@[bc] theorem txns_setMode : (s.setMode m).txns = s.txns := rfl
@[bc] theorem out_setEnv : (s.setEnv e).out = s.out := rfl
@[bc] theorem out_setWorld : (s.setWorld w).out = s.out := rfl
@[bc] theorem out_setCell : (s.setCell i c).out = s.out := rfl
@[bc] theorem out_alloc : (s.alloc c).out = s.out := rfl
@[bc] theorem out_setTxns : (s.setTxns t).out = s.out := rfl
@[bc] theorem out_setOut : (s.setOut o).out = o := rfl
@[bc] theorem out_setMode : (s.setMode m).out = s.out := rfl
@[bc] theorem saves_setEnv : (s.setEnv e).saves = s.saves := rfl
@[bc] theorem saves_setWorld : (s.setWorld w).saves = s.saves := rfl
@[bc] theorem saves_setCell : (s.setCell i c).saves = s.saves := rfl
@[bc] theorem saves_alloc : (s.alloc c).saves = s.saves := rfl
@[bc] theorem saves_setTxns : (s.setTxns t).saves = s.saves := rfl
@[bc] theorem saves_setOut : (s.setOut o).saves = s.saves := rfl
@[bc] theorem saves_setMode : (s.setMode m).saves = s.saves := rfl
@[bc] theorem cell_setEnv : (s.setEnv e).cell i = s.cell i := rfl
@[bc] theorem cell_setWorld : (s.setWorld w).cell i = s.cell i := rfl
@[bc] theorem cell_setTxns : (s.setTxns t).cell i = s.cell i := rfl
@[bc] theorem cell_setOut : (s.setOut o).cell i = s.cell i := rfl
@[bc] theorem cell_setMode : (s.setMode m).cell i = s.cell i := rfl
@[bc] theorem cell_same : (s.setCell i c).cell i = some c := by simp [St.cell, St.setCell]
theorem cell_new : (s.alloc c).cell s.next = some c := by simp [St.cell, St.alloc]
@[bc] theorem cell_setCell : (s.setCell i c).cell j = if j = i then some c else s.cell j := by
  simp [St.cell, St.setCell, Tree.get_set]
@[bc] theorem cell_alloc : (s.alloc c).cell j = if j = s.next then some c else s.cell j := by
  simp [St.cell, St.alloc, Tree.get_set]
end

section
open Lean Meta Simp Elab

/-- Compare two addresses of heap cells. -/
simproc [bc] addressEq (_ = _) := fun e => do
  let some (α, a, b) := e.eq? | return .continue
  unless α.isConstOf ``Nat do return .continue
  let isAddress (t : Lean.Expr) : Bool := (t.find? fun x => x.isAppOf ``Snap.next).isSome
  unless isAddress a || isAddress b do return .continue
  let prove (p : Lean.Expr) : SimpM (Option Lean.Expr) := do
    let g ← mkFreshExprMVar p
    try
      let left ← Term.TermElabM.run' (Tactic.run g.mvarId! (Tactic.evalTactic (← `(tactic| omega))))
      if left.isEmpty then return some (← instantiateMVars g) else return none
    catch _ => return none
  if let some h ← prove (mkNot e) then
    return .done {expr := mkConst ``False, proof? := some (← mkAppM ``eq_false #[h])}
  if let some h ← prove e then
    return .done {expr := mkConst ``True, proof? := some (← mkAppM ``eq_true #[h])}
  return .continue
end

/-! ### One decision of the surroundings -/

/-- `e'` is `e` after one decision that lets the operation happen. -/
structure Fine (e e' : HEnv) : Prop where
  supply : supply e' = supply e
  quiet : Quiet e → Quiet e'

/-- `e'` is `e` after a failure. -/
structure Broken (e e' : HEnv) : Prop where
  supply : supply e' = supply e
  loud : ¬Quiet e

theorem tick_cases (s : St) :
    (∃ e, s.tick = (.none, s.setEnv e) ∧ Fine s.env e) ∨
    ∃ x e, x ≠ .none ∧ s.tick = (x, s.setEnv e) ∧ Broken s.env e := by
  unfold St.tick Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault
  rcases hf : s.env.faults with _ | ⟨x, xs⟩
  · exact .inl ⟨_, rfl, rfl, fun _ => by simp [Quiet]⟩
  · by_cases hx : x = .none
    · subst hx
      exact .inl ⟨_, rfl, rfl, fun q f h => q f (by rw [hf]; exact List.mem_cons_of_mem _ (by simpa [hf] using h))⟩
    · exact .inr ⟨x, _, hx, rfl, rfl, fun q => hx (q x (by rw [hf]; exact List.mem_cons_self))⟩

/-- A statement or a read: it happens, or it raises and has no effect, or the process is lost. -/
theorem reading_cases {A : Type} (c : Cls) (k : St → Except V A × St) (s : St) :
    (∃ e, reading c k s = k (s.setEnv e) ∧ Fine s.env e) ∨
    (∃ e, reading c k s = (.error (excV c), s.setEnv e) ∧ Broken s.env e) ∨
    ∃ e, reading c k s = (.error haltV, (s.setEnv e).die) ∧ Broken s.env e := by
  unfold reading
  rcases tick_cases s with ⟨e, h, q⟩ | ⟨x, e, hx, h, q⟩
  · exact .inl ⟨e, by rw [h], q⟩
  · rw [h]
    cases x with
    | none => exact absurd rfl hx
    | refuse => exact .inr (.inl ⟨e, rfl, q⟩)
    | late => exact .inr (.inl ⟨e, rfl, q⟩)
    | die => exact .inr (.inr ⟨e, rfl, q⟩)
    | dieLate => exact .inr (.inr ⟨e, rfl, q⟩)

/-! The same with a decision that is known: `s.env.fault.1` is the decision, `s.env.fault.2` the rest. -/

theorem tick_def (s : St) : s.tick = (s.env.fault.1, s.setEnv s.env.fault.2) := rfl

@[bc] theorem reading_ok {A : Type} (c : Cls) (k : St → Except V A × St) (s : St) (h : s.env.fault.1 = .none) :
    reading c k s = k (s.setEnv s.env.fault.2) := by
  unfold reading; rw [tick_def, h]

theorem fine_of (e : HEnv) : Fine e e.fault.2 := by
  unfold Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault
  refine ⟨rfl, fun q f hf => q f ?_⟩
  exact List.mem_of_mem_tail hf

theorem broken_of {e : HEnv} (h : e.fault.1 ≠ .none) : Broken e e.fault.2 := by
  unfold Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault at *
  refine ⟨rfl, fun q => h ?_⟩
  rcases hf : e.faults with _ | ⟨x, xs⟩
  · rfl
  · exact q x (by rw [hf]; exact List.mem_cons_self)

/-- A read whose decision is a failure: it raises or the process is lost. -/
theorem reading_bad {A : Type} (c : Cls) (k : St → Except V A × St) (s : St) (h : s.env.fault.1 ≠ .none) :
    reading c k s = (.error (excV c), s.setEnv s.env.fault.2) ∨
    reading c k s = (.error haltV, (s.setEnv s.env.fault.2).die) := by
  unfold reading; rw [tick_def]
  revert h
  cases s.env.fault.1 with
  | none => exact fun h => absurd rfl h
  | refuse | late => exact fun _ => .inl rfl
  | die | dieLate => exact fun _ => .inr rfl

section
open Lean Elab Tactic Meta

/-- Split on the decision of the first disk operation in the goal: `ok` for the operation, `bad` for
its error, `gone` for the lost process. In every case the environment is `e` and its description `he`. -/
elab "disk" e:ident he:ident : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some t := g.find? fun t => t.isAppOfArity ``reading 4 && !t.hasLooseBVars
    | throwError "no disk operation is to be decided"
  let pf ← mkAppM ``reading_cases #[t.getArg! 1, t.getArg! 2, t.getArg! 3]
  let pf ← Term.exprToSyntax pf
  evalTactic (← `(tactic| rcases $pf:term with ⟨$e, hstep, $he⟩ | ⟨$e, hstep, $he⟩ | ⟨$e, hstep, $he⟩ <;>
    rw [hstep] <;> clear hstep))
end

/-! A rule with an unknown on the left side of a hypothesis cannot be used by `simp`. So the object that
decides is an argument of the function here. -/

/-- `onConn` with the contents of the cell. -/
def connOp (c : Option Cell) (i : Nat) (q : Name) (act : Part → World → Did) (s : St) : Res St :=
  match c with
  | some (.conn p opened n) =>
    if opened = false then throwC .SqlProgramming s else
    reading .SqlOperational (fun s =>
      match act p s.world with
      | .rows rs => new (.cursor rs (intV (-1))) s
      | .done k w => new (.cursor [] (nat k)) ((s.setWorld w).setCell i (.conn p opened (n + k)))
      | .fail c => throwC c s
      | .odd => odd "sql" s q) s
  | _ => odd "connection" s
@[bc] theorem onConn_cell (i : Nat) (q : Name) (act : Part → World → Did) (s : St) :
    onConn i q act s = connOp (s.cell i) i q act s := rfl
@[bc] theorem connOp_conn (p : Part) (opened : Bool) (n i : Nat) (q : Name) (act : Part → World → Did) (s : St) :
    connOp (some (.conn p opened n)) i q act s =
    if opened = false then throwC .SqlProgramming s else
    reading .SqlOperational (fun s =>
      match act p s.world with
      | .rows rs => new (.cursor rs (intV (-1))) s
      | .done k w => new (.cursor [] (nat k)) ((s.setWorld w).setCell i (.conn p opened (n + k)))
      | .fail c => throwC c s
      | .odd => odd "sql" s q) s := rfl

/-- A statement on the store with the contents `x`. -/
def storeOp (x : Option Store) (p : Part) (q : Name) (ps : List V) (w : World) : Did :=
  match x with
  | none =>
    if q = createConfig then (if ps.isEmpty then .done 0 (putStore w p blankStore) else .odd)
    else .fail .SqlOperational
  | some s =>
    match storeTable.lookup q with
    | some f => (f ps s).did (putStore w p)
    | none => if q = createConfig then .fail .SqlOperational else .odd
@[bc] theorem runSql_store (r : Ref) (q : Name) (ps : List V) (w : World) (hq : isPragma q = false) :
    runSql (.store r) q ps w = storeOp (w.store r) (.store r) q ps w := by
  unfold runSql; simp only [hq]; rfl
@[bc] theorem storeOp_none (p : Part) (q : Name) (ps : List V) (w : World) :
    storeOp none p q ps w =
      if q = createConfig then (if ps.isEmpty then .done 0 (putStore w p blankStore) else .odd)
      else .fail .SqlOperational := rfl
@[bc] theorem storeOp_some (x : Store) (p : Part) (q : Name) (ps : List V) (w : World) :
    storeOp (some x) p q ps w = match storeTable.lookup q with
      | some f => (f ps x).did (putStore w p)
      | none => if q = createConfig then .fail .SqlOperational else .odd := rfl

@[bc] theorem intV_nat (n : Nat) : intV (n : Int) = .lit (.int n) := rfl
@[bc] theorem intV_add (a b : Nat) : intV ((a : Int) + (b : Int)) = .lit (.int (a + b)) := rfl
@[bc] theorem intV_minus : intV (-1) = .obj (.neg 0) := rfl

section
open Lean Meta Simp Elab
/-- Does an integer parameter of a statement fit? Decided by `omega` from the bounds in the context. -/
simproc [bc] fits (_ < 9223372036854775808) := fun e => do
  let g ← mkFreshExprMVar e
  try
    let left ← Term.TermElabM.run' (Tactic.run g.mvarId! (Tactic.evalTactic (← `(tactic| omega))))
    unless left.isEmpty do return .continue
    return .done {expr := mkConst ``True, proof? := some (← mkAppM ``eq_true #[← instantiateMVars g])}
  catch _ => return .continue
end

attribute [bc] Bool.true_and Bool.and_true Bool.true_or Bool.or_true Bool.false_and Bool.and_false
  Bool.and_eq_true Bool.and_eq_false_imp createConfig isPragma Bool.or_eq_true Bool.or_false Bool.false_or decide_true decide_false ne_eq
  not_false_eq_true not_true_eq_false new throwC excV throwC List.lookup Ans.did Ans.int Ans.blob Ans.opt
  Ans.one Ans.label Ans.named Ans.role Option.map_some Option.map_none Option.toList_some Option.toList_none
  true_and and_true false_and and_false or_true true_or or_false false_or not_and Option.getD_some Option.getD_none List.getElem?_cons_zero List.getElem?_cons_succ List.getElem?_nil

/-! ### Transactions and `with` blocks -/

/-- The end of a `with` block after the block has ended with `r`. -/
def exitS (O : Ops Obj St) (cur : Option V) (x : V) (r : RS (Flow Obj)) : RS (Flow Obj) :=
  match r with
  | none => none
  | some (.ok fl, L, s) =>
    thenS (withL L (some (O.opc .call [x, .lit .none, .lit .none, .lit .none] cur s))) fun _ L s =>
      some (.ok fl, L, s)
  | some (.error e, L, s) =>
    thenS (withL L (some (O.opc .exitExc [x, e] (some e) s))) fun v L s =>
      thenS (withL L (some (O.truthOf v (some e) s))) fun b L s =>
        if b then some (.ok .go, L, s) else some (.error e, L, s)

/-- The assignment to the target of a `with` item. -/
def asTarget (O : Ops Obj St) (n : Nat) (sc : Scope) (t : Expr) (v : V) (cur : Option V) (L : PyBC.Env Obj)
    (s : St) : RS Unit :=
  match t with
  | .absent => some (.ok (), L, s)
  | t => store O n sc t v cur L s

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

@[bc] theorem exitS_ok (x : V) (fl : Flow Obj) :
    exitS O cur x (some (.ok fl, L, s)) =
    thenS (withL L (some (O.opc .call [x, .lit .none, .lit .none, .lit .none] cur s))) fun _ L s =>
      some (.ok fl, L, s) := rfl
@[bc] theorem exitS_error (x e : V) :
    exitS O cur x (some (.error e, L, s)) =
    thenS (withL L (some (O.opc .exitExc [x, e] (some e) s))) fun v L s =>
      thenS (withL L (some (O.truthOf v (some e) s))) fun b L s =>
        if b then some (.ok .go, L, s) else some (.error e, L, s) := rfl

theorem withExit_app (x : V) (m : SM Obj St (Flow Obj)) :
    O.withExit cur x m L s = exitS O cur x (m L s) := by
  unfold Ops.withExit exitS
  rcases m L s with _ | ⟨e | fl, L, s⟩
  · rfl
  · simp only [sm_bind, sm_lift, call_app]
    congr 1; funext v L s
    simp only [sm_bind, sm_lift]
    congr 1; funext b L s
    split <;> rfl
  · simp only [sm_bind, sm_lift, call_app]; rfl

/-- `with a: body`. Not a rule of `bc`: a block is taken as a whole (`BCRun.Block`). -/
theorem with_one (c : Expr) (body : SM Obj St (Flow Obj)) :
    evalWith O n sc (.cons c .absent .nil) body cur L s =
    thenS (withL L ((evalE O n sc c).val L cur s)) fun m L s =>
      thenS (withL L (some (O.enter m cur s))) fun x L s =>
        exitS O cur x.1 (body L s) := by
  simp only [evalWith, sm_bind, sm_lift]
  congr 1; funext m L s
  simp only [sm_bind, sm_lift, em_prim]
  congr 1; funext x L s
  obtain ⟨x, v⟩ := x
  rw [withExit_app]
  rfl
/-- `with a as x, b as y: body`: the first item is opened, the others belong to its block. Applied by hand. -/
theorem with_item (c t : Expr) (rest : Items) (body : SM Obj St (Flow Obj)) :
    evalWith O n sc (.cons c t rest) body cur L s =
    thenS (withL L ((evalE O n sc c).val L cur s)) fun m L s =>
      thenS (withL L (some (O.enter m cur s))) fun x L s =>
        exitS O cur x.1 (thenS (asTarget O n sc t x.2 cur L s) fun _ L s => evalWith O n sc rest body cur L s) := by
  simp only [evalWith, sm_bind, sm_lift]
  congr 1; funext m L s
  simp only [sm_bind, sm_lift, em_prim]
  congr 1; funext x L s
  obtain ⟨x, v⟩ := x
  rw [withExit_app]
  simp only [sm_bind]
  cases t <;> rfl
@[bc] theorem asTarget_absent (v : V) : asTarget O n sc .absent v cur L s = some (.ok (), L, s) := rfl
@[bc] theorem asTarget_name (x : Name) (v : V) :
    asTarget O n sc (.name x) v cur L s = store O n sc (.name x) v cur L s := rfl
@[bc] theorem with_done (body : SM Obj St (Flow Obj)) : evalWith O n sc .nil body cur L s = body L s := by
  simp only [evalWith]
end

/-! ### `try` -/

/-- `try` with `except` after the protected part has ended with `r`. -/
def tryS (h : V → PyBC.Env Obj → St → RS (Flow Obj)) (els : PyBC.Env Obj → St → RS (Flow Obj))
    (r : RS (Flow Obj)) : RS (Flow Obj) :=
  match r with
  | none => none
  | some (.error e, L, s) => h e L s
  | some (.ok .go, L, s) => els L s
  | some (.ok (.ret v), L, s) => some (.ok (.ret v), L, s)

/-- A piece that has no `return`. -/
def goS (r : RS (Flow Obj)) : RS (Flow Obj) :=
  match r with
  | none => none
  | some (.ok (.ret _), _, _) => none
  | some (.ok .go, L, s) => some (.ok .go, L, s)
  | some (.error e, L, s) => some (.error e, L, s)

/-- `finally` after the protected part has ended with `r`. -/
def finS (cur : Option V) (fin : Option V → PyBC.Env Obj → St → RS (Flow Obj)) (r : RS (Flow Obj)) : RS (Flow Obj) :=
  match r with
  | none => none
  | some (.ok (.ret _), _, _) => none
  | some (.ok .go, L, s) => goS (fin cur L s)
  | some (.error e, L, s) => thenS (goS (fin (some e) L s)) fun _ L s => some (.error e, L, s)

/-- The end of `except .. as x`: the name is deleted. -/
def delS (x : Name) (r : RS (Flow Obj)) : RS (Flow Obj) :=
  match r with
  | none => none
  | some (r, L, s) => some (r, PyBC.Env.set L x none, s)

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

section
variable (h : V → PyBC.Env Obj → St → RS (Flow Obj)) (els : PyBC.Env Obj → St → RS (Flow Obj))
@[bc] theorem tryS_error (e : V) : tryS h els (some (.error e, L, s)) = h e L s := rfl
@[bc] theorem tryS_go : tryS h els (some (.ok .go, L, s)) = els L s := rfl
@[bc] theorem tryS_ret (v : V) : tryS h els (some (.ok (.ret v), L, s)) = some (.ok (.ret v), L, s) := rfl
@[bc] theorem tryS_ite (c : Prop) [Decidable c] (a b : RS (Flow Obj)) :
    tryS h els (if c then a else b) = if c then tryS h els a else tryS h els b := by split <;> rfl
end
@[bc] theorem goS_go : goS (some (.ok .go, L, s)) = some (.ok .go, L, s) := rfl
@[bc] theorem goS_error (e : V) : goS (some (.error e, L, s)) = some (.error e, L, s) := rfl
@[bc] theorem goS_ite (c : Prop) [Decidable c] (a b : RS (Flow Obj)) :
    goS (if c then a else b) = if c then goS a else goS b := by split <;> rfl
section
variable (fin : Option V → PyBC.Env Obj → St → RS (Flow Obj))
@[bc] theorem finS_go : finS cur fin (some (.ok .go, L, s)) = goS (fin cur L s) := rfl
@[bc] theorem finS_error (e : V) : finS cur fin (some (.error e, L, s)) =
    thenS (goS (fin (some e) L s)) fun _ L s => some (.error e, L, s) := rfl
@[bc] theorem finS_ite (c : Prop) [Decidable c] (a b : RS (Flow Obj)) :
    finS cur fin (if c then a else b) = if c then finS cur fin a else finS cur fin b := by split <;> rfl
end
@[bc] theorem delS_some (x : Name) (r : Except V (Flow Obj)) :
    delS x (some (r, L, s)) = some (r, PyBC.Env.set L x none, s) := rfl
@[bc] theorem delS_ite (x : Name) (c : Prop) [Decidable c] (a b : RS (Flow Obj)) :
    delS x (if c then a else b) = if c then delS x a else delS x b := by split <;> rfl
@[bc] theorem exitS_ite (x : V) (c : Prop) [Decidable c] (a b : RS (Flow Obj)) :
    exitS O cur x (if c then a else b) = if c then exitS O cur x a else exitS O cur x b := by split <;> rfl

theorem noRet_app (m : SM Obj St (Flow Obj)) : noRet m L s = goS (m L s) := by
  unfold noRet goS
  simp only [sm_bind]
  unfold thenS
  rcases m L s with _ | ⟨_ | _ | _, _, _⟩ <;> rfl

@[bc] theorem s_try (body : Stmts) (t : Expr) (x : Option Name) (b : Stmts) (hs : Handlers) (els : Stmts) :
    evalS O n sc (.try_ body (.cons t x b hs) els .nil) cur L s =
    tryS (fun e L s => evalHs O n sc (.cons t x b hs) e L s) (fun L s => evalSs O n sc els cur L s)
      (evalSs O n sc body cur L s) := by
  simp only [evalS]
  unfold tryExcept tryS
  rcases evalSs O n sc body cur L s with _ | ⟨_ | _ | _, _, _⟩ <;> rfl
@[bc] theorem s_finally (body els f : Stmts) (g : Stmt) :
    evalS O n sc (.try_ body .nil els (.cons g f)) cur L s =
    finS cur (fun c L s => evalSs O n sc (.cons g f) c L s) (evalSs O n sc body cur L s) := by
  simp only [evalS]
  unfold PyBC.tryFinally finS
  rw [noRet_app]
  rcases evalSs O n sc body cur L s with _ | ⟨_ | _ | _, _, _⟩ <;>
    simp only [goS, noRet_app, sm_bind] <;> rfl

@[bc] theorem hs_nil (e : V) : evalHs O n sc .nil e L s = some (.error e, L, s) := by simp only [evalHs]; rfl
@[bc] theorem hs_all (body : Stmts) (rest : Handlers) (e : V) :
    evalHs O n sc (.cons .absent none body rest) e L s = goS (evalSs O n sc body (some e) L s) := by
  simp only [evalHs, sm_bind]
  exact noRet_app _ _ _

/-- One `except` clause after its test. -/
def clauseS (x : Option Name) (body : Stmts) (rest : Handlers) (e : V) (hit : Bool) (L : PyBC.Env Obj) (s : St) :
    RS (Flow Obj) :=
  if hit = true then
    match x with
    | none => goS (evalSs O n sc body (some e) L s)
    | some x => delS x (goS (evalSs O n sc body (some e) (PyBC.Env.set L x (some e)) s))
  else evalHs O n sc rest e L s
@[bc] theorem clauseS_none (body : Stmts) (rest : Handlers) (e : V) :
    clauseS O n sc none body rest e true L s = goS (evalSs O n sc body (some e) L s) := rfl
@[bc] theorem clauseS_as (x : Name) (body : Stmts) (rest : Handlers) (e : V) :
    clauseS O n sc (some x) body rest e true L s =
      delS x (goS (evalSs O n sc body (some e) (PyBC.Env.set L x (some e)) s)) := rfl
@[bc] theorem clauseS_miss (x : Option Name) (body : Stmts) (rest : Handlers) (e : V) :
    clauseS O n sc x body rest e false L s = evalHs O n sc rest e L s := rfl

theorem bindFor_app (x : Name) (hx : sc.kind x = .fast) (e : V) (m : SM Obj St (Flow Obj)) :
    O.bindFor sc x e m L s = delS x (m (PyBC.Env.set L x (some e)) s) := by
  have hb : (O.bindName sc x (some e) (some e) : SM Obj St Unit) L s =
      some (.ok (), PyBC.Env.set L x (some e), s) := by
    unfold Ops.bindName; rw [hx]
  unfold Ops.bindFor delS
  rw [hx]
  refine (sm_bind _ _ L s).trans ?_
  rw [hb]
  dsimp only [thenS]
  rcases m (PyBC.Env.set L x (some e)) s with _ | ⟨_, _, _⟩ <;> rfl

theorem hs_test (t : Expr) (ht : t ≠ .absent) (x : Option Name) (hx : ∀ y, x = some y → sc.kind y = .fast)
    (body : Stmts) (rest : Handlers) (e : V) :
    evalHs O n sc (.cons t x body rest) e L s =
    thenS (withL L ((evalE O n sc t).val L (some e) s)) fun c L s =>
      thenS (withL L (some (O.test .excMatch [e, c] (some e) s))) fun hit L s =>
        clauseS O n sc x body rest e hit L s := by
  have key : ∀ (hit : Bool) (L : PyBC.Env Obj) (s : St), (if hit = true then
      (match (generalizing := false) x with
        | none => noRet (evalSs O n sc body (some e))
        | some x => O.bindFor sc x e (noRet (evalSs O n sc body (some e))))
      else evalHs O n sc rest e) L s = clauseS O n sc x body rest e hit L s := by
    intro hit L s
    cases hit
    · rfl
    · cases x with
      | none => exact noRet_app _ _ _
      | some x => exact (bindFor_app O sc L s x (hx x rfl) e _).trans (congrArg (delS x) (noRet_app _ _ _))
  have go : evalHs O n sc (.cons t x body rest) e L s = thenS
      (thenS (withL L ((evalE O n sc t).val L (some e) s)) fun c L s =>
        withL L (some (O.test .excMatch [e, c] (some e) s))) fun hit L s => clauseS O n sc x body rest e hit L s := by
    cases t with
    | absent => exact absurd rfl ht
    | _ =>
      simp only [evalHs, sm_bind, sm_lift]
      congr 1
      funext hit L s
      exact key hit L s
  rw [go]
  unfold thenS
  rcases withL L ((evalE O n sc t).val L (some e) s) with _ | ⟨_ | _, _, _⟩ <;> rfl

@[bc] theorem hs_name (c : Name) (body : Stmts) (rest : Handlers) (e : V) :
    evalHs O n sc (.cons (.name c) none body rest) e L s =
    thenS (withL L ((evalE O n sc (.name c)).val L (some e) s)) fun c L s =>
      thenS (withL L (some (O.test .excMatch [e, c] (some e) s))) fun hit L s =>
        clauseS O n sc none body rest e hit L s := hs_test _ _ _ _ _ _ (by simp) _ (by simp) _ _ _
@[bc] theorem hs_name_as (c x : Name) (body : Stmts) (rest : Handlers) (e : V) (hx : sc.kind x = .fast) :
    evalHs O n sc (.cons (.name c) (some x) body rest) e L s =
    thenS (withL L ((evalE O n sc (.name c)).val L (some e) s)) fun c L s =>
      thenS (withL L (some (O.test .excMatch [e, c] (some e) s))) fun hit L s =>
        clauseS O n sc (some x) body rest e hit L s := hs_test _ _ _ _ _ _ (by simp) _ (by simpa using hx) _ _ _
@[bc] theorem hs_attr_as (t : Expr) (c x : Name) (body : Stmts) (rest : Handlers) (e : V) (hx : sc.kind x = .fast) :
    evalHs O n sc (.cons (.attr t c) (some x) body rest) e L s =
    thenS (withL L ((evalE O n sc (.attr t c)).val L (some e) s)) fun c L s =>
      thenS (withL L (some (O.test .excMatch [e, c] (some e) s))) fun hit L s =>
        clauseS O n sc (some x) body rest e hit L s := hs_test _ _ _ _ _ _ (by simp) _ (by simpa using hx) _ _ _
@[bc] theorem hs_tuple_as (ts : Exprs) (x : Name) (body : Stmts) (rest : Handlers) (e : V) (hx : sc.kind x = .fast) :
    evalHs O n sc (.cons (.tuple ts) (some x) body rest) e L s =
    thenS (withL L ((evalE O n sc (.tuple ts)).val L (some e) s)) fun c L s =>
      thenS (withL L (some (O.test .excMatch [e, c] (some e) s))) fun hit L s =>
        clauseS O n sc (some x) body rest e hit L s := hs_test _ _ _ _ _ _ (by simp) _ (by simpa using hx) _ _ _
end

/-! The class of an exception that comes from a called function is not known: the test stays `c.under d`. -/

@[bc] theorem excMatch_one (c d : Cls) (args : List V) (s : St) :
    excMatchV (.obj (.exc c args)) (.obj (.cls d)) s = (.ok (c.under d), s) := by
  simp [excMatchV, classes]
@[bc] theorem excMatch_two (c d1 d2 : Cls) (args : List V) (s : St) :
    excMatchV (.obj (.exc c args)) (.tup [.obj (.cls d1), .obj (.cls d2)]) s =
      (.ok (c.under d1 || c.under d2), s) := by
  simp [excMatchV, classes]
@[bc] theorem excMatch_three (c d1 d2 d3 : Cls) (args : List V) (s : St) :
    excMatchV (.obj (.exc c args)) (.tup [.obj (.cls d1), .obj (.cls d2), .obj (.cls d3)]) s =
      (.ok (c.under d1 || (c.under d2 || c.under d3)), s) := by
  simp [excMatchV, classes]
@[bc] theorem under_base (c : Cls) (h : c.under .Exception = true) : c.under .BaseException = true := by
  revert h; cases c <;> decide

/-- `beginTxn` with the contents of the cell and the open transaction of the connection. -/
def beginOp (c : Option Cell) (t : Option (Part × World)) (i : Nat) (s : St) : Res St :=
  match c with
  | some (.conn p opened _) =>
    if opened = false then throwC .SqlProgramming s
    else if t.isSome then throwC .SqlOperational s
    else reading .SqlOperational (fun s => (.ok noneV, s.setTxns ((i, p, s.world) :: s.txns))) s
  | _ => odd "connection" s
@[bc] theorem begin_cell (i : Nat) (s : St) : beginTxn i s = beginOp (s.cell i) (txnOf i s) i s := rfl
@[bc] theorem beginOp_conn (p : Part) (opened : Bool) (n : Nat) (t : Option (Part × World)) (i : Nat) (s : St) :
    beginOp (some (.conn p opened n)) t i s =
    if opened = false then throwC .SqlProgramming s
    else if t.isSome then throwC .SqlOperational s
    else reading .SqlOperational (fun s => (.ok noneV, s.setTxns ((i, p, s.world) :: s.txns))) s := rfl

@[bc] theorem txnOf_def (i : Nat) (s : St) : txnOf i s = s.txns.lookup i := rfl

theorem rollback_eq {i : Nat} {s : St} {p : Part} {w : World} (h : s.txns.lookup i = some (p, w)) :
    rollback i s = (s.setWorld (p.restore w s.world)).setTxns (s.txns.filter (·.1 ≠ i)) := by
  unfold rollback; rw [txnOf_def, h]; rfl

@[bc high] theorem lookup_txn (i : Nat) (x : Part × World) (t : List (Nat × Part × World)) :
    ((i, x) :: t).lookup i = some x := List.lookup_cons_self

/-- `ROLLBACK`, by the transaction that is open on the connection. -/
def rollbackOf (o : Option (Part × World)) (i : Nat) (s : St) : St :=
  match o with
  | some (p, w) => (s.setWorld (p.restore w s.world)).setTxns (s.txns.filter (·.1 ≠ i))
  | none => s
@[bc] theorem rollback_def (i : Nat) (s : St) : rollback i s = rollbackOf (s.txns.lookup i) i s := by
  unfold rollback; rw [txnOf_def]; cases s.txns.lookup i <;> rfl
@[bc] theorem rollbackOf_some (p : Part) (w : World) (i : Nat) (s : St) :
    rollbackOf (some (p, w)) i s = (s.setWorld (p.restore w s.world)).setTxns (s.txns.filter (·.1 ≠ i)) := rfl

/-- Nothing runs in a process that is lost. -/
@[bc] theorem gate_die {A : Type} (k : St → Except V A × St) (s : St) : gate k s.die = (.error haltV, s.die) := rfl

@[bc] theorem gate_lost {A : Type} (k : St → Except V A × St) (s : St) (h : s.mode = .dead) :
    gate k s = (.error haltV, s) := gate_stopped k s (by rw [h]; exact fun x => nomatch x)

/-- A transaction that is the last one opened on its connection is the first of the list. -/
theorem filter_txns {i : Nat} {p : Part} {w : World} {t : List (Nat × Part × World)} (h : t.lookup i = none) :
    ((i, p, w) :: t).filter (·.1 ≠ i) = t := by
  rw [List.filter_cons_of_neg (by simp)]
  refine List.filter_eq_self.mpr fun x hx => ?_
  rw [List.lookup_eq_none_iff] at h
  exact decide_eq_true fun e => by have := h x hx; rw [e] at this; simp at this

/-- `COMMIT`: it happens; it raises and the transaction is rolled back; it raises after it has happened;
the process is lost before or after it. -/
theorem commit_cases {i : Nat} {s : St} {p : Part} {w : World} (h : s.txns.lookup i = some (p, w)) :
    (commitTxn i s = (.ok noneV, dropTxn i (s.setEnv s.env.fault.2))) ∨
    Broken s.env s.env.fault.2 ∧ (
      commitTxn i s = (.error (excV .SqlOperational), rollback i (s.setEnv s.env.fault.2)) ∨
      commitTxn i s = (.error (excV .SqlOperational), dropTxn i (s.setEnv s.env.fault.2)) ∨
      commitTxn i s = (.error haltV, (s.setEnv s.env.fault.2).die) ∨
      commitTxn i s = (.error haltV, (dropTxn i (s.setEnv s.env.fault.2)).die)) := by
  unfold commitTxn
  rw [txnOf_def, h, tick_def]
  have b := @broken_of s.env
  revert b
  cases s.env.fault.1 with
  | none => exact fun _ => .inl rfl
  | refuse => exact fun b => .inr ⟨b (by simp), .inl rfl⟩
  | late => exact fun b => .inr ⟨b (by simp), .inr (.inl rfl)⟩
  | die => exact fun b => .inr ⟨b (by simp), .inr (.inr (.inl rfl))⟩
  | dieLate => exact fun b => .inr ⟨b (by simp), .inr (.inr (.inr rfl))⟩

/-- `os.replace`: it happens; it raises and changes nothing; the process is lost before or after it. -/
theorem replacing_cases (act : World → World) (s : St) :
    (replacing act s = (.ok noneV, (s.setEnv s.env.fault.2).setWorld (act s.world))) ∨
    Broken s.env s.env.fault.2 ∧ (
      replacing act s = (.error (excV .OSError), s.setEnv s.env.fault.2) ∨
      replacing act s = (.error haltV, (s.setEnv s.env.fault.2).die) ∨
      replacing act s = (.error haltV, ((s.setEnv s.env.fault.2).setWorld (act s.world)).die)) := by
  unfold replacing
  rw [tick_def]
  have b := @broken_of s.env
  revert b
  cases s.env.fault.1 with
  | none => exact fun _ => .inl rfl
  | refuse | late => exact fun b => .inr ⟨b (by simp), .inl rfl⟩
  | die => exact fun b => .inr ⟨b (by simp), .inr (.inl rfl)⟩
  | dieLate => exact fun b => .inr ⟨b (by simp), .inr (.inr rfl)⟩

theorem hits_pos {β : Type} {t : List (Nat × β)} {i : Nat} {b : β}
    (h : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.dictGet t i = some b) : 0 < hits t i := by
  unfold Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.dictGet at h
  unfold hits
  rcases hf : t.find? (·.1 = i) with _ | x
  · rw [hf] at h; cases h
  · exact List.length_pos_iff_exists_mem.mpr ⟨x, List.mem_filter.mpr
      ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩⟩

end BCRun
