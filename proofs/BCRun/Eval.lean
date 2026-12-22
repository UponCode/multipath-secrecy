import BCRun.Facts
import BCRun.Attr

set_option autoImplicit false

/-!
Rewriting rules that evaluate a source tree on a state, one primitive after another.

`thenE` and `thenS` are the binds of the evaluator applied to a result. The procedures `stepE`, `stepS`
and `stepIf` evaluate the first part (or the condition) and go on only when its result is known, so the
rest of a program is not touched before the state in which it starts is known.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto)

abbrev RE (A : Type) := Option (Except V A × St)
abbrev RS (A : Type) := Option (Except V A × PyBC.Env Obj × St)

def thenE {A B : Type} (r : RE A) (k : A → St → RE B) : RE B :=
  match r with
  | none => none
  | some (.error e, s) => some (.error e, s)
  | some (.ok a, s) => k a s

def thenS {A B : Type} (r : RS A) (k : A → PyBC.Env Obj → St → RS B) : RS B :=
  match r with
  | none => none
  | some (.error e, L, s) => some (.error e, L, s)
  | some (.ok a, L, s) => k a L s

section
variable {A B : Type}

theorem thenE_ok (a : A) (s : St) (k : A → St → RE B) : thenE (some (.ok a, s)) k = k a s := rfl
theorem thenE_error (e : V) (s : St) (k : A → St → RE B) :
    thenE (some (.error e, s)) k = some (.error e, s) := rfl
theorem thenS_ok (a : A) (L : PyBC.Env Obj) (s : St) (k : A → PyBC.Env Obj → St → RS B) :
    thenS (some (.ok a, L, s)) k = k a L s := rfl
theorem thenS_error (e : V) (L : PyBC.Env Obj) (s : St) (k : A → PyBC.Env Obj → St → RS B) :
    thenS (some (.error e, L, s)) k = some (.error e, L, s) := rfl
end

section
open Lean Meta Simp

/-- The parts of `some (.ok a, x)` and `some (.error e, x)`. -/
def outcomeOf (r : Lean.Expr) : Option (Bool × Lean.Expr × Lean.Expr) :=
  match r.getAppFnArgs with
  | (``Option.some, #[_, p]) =>
    match p.getAppFnArgs with
    | (``Prod.mk, #[_, _, x, y]) =>
      match x.getAppFnArgs with
      | (``Except.ok, #[_, _, a]) => some (true, a, y)
      | (``Except.error, #[_, _, a]) => some (false, a, y)
      | _ => none
    | _ => none
  | _ => none

/-- Evaluate the first argument of a bind and take its continuation when the result is known. The step is the lemma `ok` or `error`,
not a bare `rfl`: a checker that compares two binds by their arguments would evaluate the rest of the program. -/
def stepBind (ok error : Lean.Name) (args : Lean.Expr → Array Lean.Expr) (e : Lean.Expr) : SimpM Step := do
  let #[α, β, r, k] := e.getAppArgs | return .continue
  let r' ← simp r
  let e' ← mkCongrFun (← mkCongrArg e.appFn!.appFn! r') k
  let some (isOk, a, y) := outcomeOf r'.expr | do
    -- an open condition goes to the outside
    unless r'.expr.isAppOfArity ``ite 5 do return .done e'
    let #[_, c, i, x, y] := r'.expr.getAppArgs | return .done e'
    let f ← withLocalDeclD `r (← inferType r) fun v => mkLambdaFVars #[v] (mkApp2 e.appFn!.appFn! v k)
    let new := mkApp5 (mkConst ``ite [Level.one]) (← inferType e) c i (mkApp2 e.appFn!.appFn! x k)
      (mkApp2 e.appFn!.appFn! y k)
    let proof ← mkExpectedTypeHint (← mkAppOptM ``apply_ite #[none, none, f, c, i, x, y]) (← mkEq e'.expr new)
    return .done (← e'.mkEqTrans {expr := new, proof? := some proof})
  let new ← if isOk then pure (k.beta (#[a] ++ args y)) else withDefault (whnf e'.expr)
  let step := mkAppN (mkConst (if isOk then ok else error)) (#[α, β, a] ++ args y ++ #[k])
  let proof ← mkExpectedTypeHint step (← mkEq e'.expr new)
  return .visit (← e'.mkEqTrans {expr := new, proof? := some proof})

simproc ↓ [bc] stepE (thenE _ _) := stepBind ``thenE_ok ``thenE_error fun s => #[s]
simproc ↓ [bc] stepS (thenS _ _) := stepBind ``thenS_ok ``thenS_error fun p =>
  match p.getAppFnArgs with
  | (``Prod.mk, #[_, _, L, s]) => #[L, s]
  | _ => #[p]

theorem _root_.BCRun.cond_only {α : Type} {c c' : Prop} {i : Decidable c} {i' : Decidable c'} {a b : α}
    (h : c = c') : @ite α c i a b = @ite α c' i' a b := by
  subst h; congr

/-- A literal of type `Nat` or `PyBC.Name`. -/
def literal? (e : Lean.Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
  | _ => match e with
    | .lit (.natVal n) => some n
    | _ => none

/-- Equations between literals, names of Python among them. -/
simproc [bc] literalEq (_ = _) := fun e => do
  let some (_, a, b) := e.eq? | return .continue
  let some m := literal? a | return .continue
  let some n := literal? b | return .continue
  let d ← mkDecide e
  if m = n then
    let h ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) (← mkEq d (mkConst ``true))
    return .done {expr := mkConst ``True, proof? := some (← mkAppM ``eq_true_of_decide #[h])}
  else
    let h ← mkExpectedTypeHint (← mkEqRefl (mkConst ``false)) (← mkEq d (mkConst ``false))
    return .done {expr := mkConst ``False, proof? := some (← mkAppM ``eq_false_of_decide #[h])}

/-- Decide a condition; the branches of an open one are left alone. -/
simproc ↓ [bc] stepIf (ite _ _ _) := fun e => do
  let #[α, c, i, a, b] := e.getAppArgs | return .continue
  let c' ← simp c
  let h ← mkExpectedTypeHint (← c'.getProof) (← mkEq c c'.expr)
  if c'.expr.isTrue then
    return .visit {expr := a, proof? := some (← mkAppOptM ``ite_cond_eq_true #[α, c, i, a, b, h])}
  if c'.expr.isFalse then
    return .visit {expr := b, proof? := some (← mkAppOptM ``ite_cond_eq_false #[α, c, i, a, b, h])}
  if c'.expr == c then return .done {expr := e}
  let some i' ← synthInstance? (mkApp (mkConst ``Decidable) c'.expr) | return .done {expr := e}
  let e' := mkApp5 e.getAppFn α c'.expr i' a b
  return .done {expr := e', proof? := some (← mkAppOptM ``cond_only #[α, c, c'.expr, i, i', a, b, h])}
end

/-- The result of an expression in a statement. -/
def withL {A : Type} (L : PyBC.Env Obj) (r : RE A) : RS A :=
  match r with
  | none => none
  | some (r, s) => some (r, L, s)

@[bc] theorem withL_ite {A : Type} (L : PyBC.Env Obj) (c : Prop) [Decidable c] (a b : RE A) :
    withL L (if c then a else b) = if c then withL L a else withL L b := by split <;> rfl
@[bc] theorem some_ite {A : Type} (c : Prop) [Decidable c] (a b : A) :
    some (if c then a else b) = if c then some a else some b := by split <;> rfl

/-- The end of a function body. -/
def wrap (yld : Bool) (o : Op → List V → Option V → St → Res St) (r : RS (Flow Obj)) : Option (Res St) :=
  match r with
  | none => none
  | some (.ok .go, _, s) => some (.ok noneV, s)
  | some (.ok (.ret v), _, s) => some (.ok v, s)
  | some (.error e, _, s) =>
    if yld then
      match o .stopIter [e] none s with
      | (.ok e, s) => some (.error e, s)
      | (.error e, s) => some (.error e, s)
    else some (.error e, s)

section
variable {A B : Type}

@[bc] theorem withL_ok (L : PyBC.Env Obj) (r : Except V A) (s : St) : withL L (some (r, s)) = some (r, L, s) := rfl

@[bc] theorem em_bind (m : EM Obj St A) (f : A → EM Obj St B) (s : St) : (m >>= f) s = thenE (m s) f := by
  dsimp only [Bind.bind]
  unfold thenE
  rcases m s with _ | ⟨_ | _, _⟩ <;> rfl
@[bc] theorem em_pure (a : A) (s : St) : (pure a : EM Obj St A) s = some (.ok a, s) := rfl
@[bc] theorem em_prim (f : St → Except V A × St) (s : St) : (prim f : EM Obj St A) s = some (f s) := rfl
@[bc] theorem em_throw (e : V) (s : St) : (EM.throw e : EM Obj St A) s = some (.error e, s) := rfl

@[bc] theorem sm_bind (m : SM Obj St A) (f : A → SM Obj St B) (L : PyBC.Env Obj) (s : St) :
    (m >>= f) L s = thenS (m L s) f := by
  dsimp only [Bind.bind]
  unfold thenS
  rcases m L s with _ | ⟨_ | _, _, _⟩ <;> rfl
@[bc] theorem sm_pure (a : A) (L : PyBC.Env Obj) (s : St) : (pure a : SM Obj St A) L s = some (.ok a, L, s) := rfl
@[bc] theorem sm_throw (e : V) (L : PyBC.Env Obj) (s : St) : (SM.throw e : SM Obj St A) L s = some (.error e, L, s) := rfl
@[bc] theorem sm_lift (m : PyBC.Env Obj → EM Obj St A) (L : PyBC.Env Obj) (s : St) :
    (lift m) L s = withL L (m L s) := by
  unfold lift withL
  rcases m L s with _ | ⟨_, _⟩ <;> rfl
end

@[bc] theorem wrap_ite (y : Bool) (o : Op → List V → Option V → St → Res St) (c : Prop) [Decidable c]
    (a b : RS (Flow Obj)) : wrap y o (if c then a else b) = if c then wrap y o a else wrap y o b := by
  split <;> rfl

/-- A run of a function that is no generator, as the result of its body. -/
theorem run_wrap (O : Ops Obj St) (src : Src) (cx : Around) (args cells : List V) (s : St) (n : Nat)
    (sc : Scope) (hs : src.scope cx = sc) (hc : sc.cell = []) (L : PyBC.Env Obj)
    (hL : bindAll (src.params ++ src.closure cx.outer) (args ++ cells) = L)
    (r : Except V V) (t : St)
    (h : wrap src.info.yld O.opc (src.eval O n sc L s) = some (r, t)) :
    ∃ o, src.run O cx args cells s n = some (o, t) ∧ give o t = (r, t) := by
  unfold Src.run
  simp only [hs, hc, hL, Ops.makeCells]
  revert h
  unfold wrap
  rcases src.eval O n sc L s with _ | ⟨r1, L1, s1⟩
  · simp
  · rcases r1 with e | fl
    · dsimp only
      split
      · rcases O.opc .stopIter [e] none s1 with ⟨_ | _, _⟩ <;>
          · intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨_, rfl, rfl⟩
      · intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, rfl, rfl⟩
    · cases fl <;>
        · intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, rfl, rfl⟩

/-- Two continuations that agree on every argument. -/
syntax "eta" : tactic
macro_rules
  | `(tactic| eta) => `(tactic| rfl)
macro_rules
  | `(tactic| eta) => `(tactic| split <;> rfl)
macro_rules
  | `(tactic| eta) => `(tactic| (congr 1; funext _ _; first | rfl | (split <;> rfl)))
macro_rules
  | `(tactic| eta) => `(tactic| (congr 1; funext _ _ _; first | rfl | (split <;> rfl)))

/-! ### Expressions, applied to a state -/

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

/-- One primitive operation as an expression. -/
@[bc] theorem call_app (o : Op) (args : List V) : O.call o args cur s = some (O.opc o args cur s) := rfl

@[bc] theorem truth_app (v : V) : some (O.truthOf v cur s) = some (O.truthOf v cur s) := rfl

/-- What `raise` does with the exception that a primitive makes. -/
def raised {A : Type} (r : Res St) : Except V A × St :=
  match r with
  | (.ok e, s) => (.error e, s)
  | (.error e, s) => (.error e, s)

@[bc] theorem raised_ok {A : Type} (e : V) : (raised (.ok e, s) : Except V A × St) = (.error e, s) := rfl
@[bc] theorem raised_ite {A : Type} (c : Prop) [Decidable c] (a b : Res St) :
    (raised (if c then a else b) : Except V A × St) = if c then raised a else raised b := by split <;> rfl
@[bc] theorem raised_error {A : Type} (e : V) : (raised (.error e, s) : Except V A × St) = (.error e, s) := rfl

@[bc] theorem raise_app {A : Type} (o : Op) (args : List V) :
    (O.raise o args cur : EM Obj St A) s = some (raised (O.opc o args cur s)) := by
  unfold Ops.raise raised
  rcases O.opc o args cur s with ⟨_ | _, _⟩ <;> rfl

@[bc] theorem val_const (c : Const) : (evalE O n sc (.const c)).val L cur s = some (.ok (constVal c), s) := by
  simp only [evalE, EvE.of]; rfl
@[bc] theorem val_name (x : Name) : (evalE O n sc (.name x)).val L cur s = O.loadName sc x L cur s := by
  simp only [evalE, EvE.of]
@[bc] theorem val_attr (e : Expr) (a : Name) : (evalE O n sc (.attr e a)).val L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => some (O.opc (.attr a) [v] cur s) := by
  simp only [evalE, EvE.of, em_bind] <;> eta
@[bc] theorem callee_attr (e : Expr) (a : Name) : (evalE O n sc (.attr e a)).callee L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s =>
      if sc.isImport e then thenE (some (O.opc (.attr a) [v] cur s)) fun g s => some (.ok (g, none), s)
      else some (O.method a v cur s) := by
  simp only [evalE, EvE.of, em_bind]
  congr 1; funext v s; split
  · simp only [em_bind]; rfl
  · rfl
@[bc] theorem callee_name (x : Name) : (evalE O n sc (.name x)).callee L cur s =
    thenE (O.loadName sc x L cur s) fun v s => some (.ok (v, none), s) := by
  simp only [evalE, EvE.of, em_bind]; rfl
@[bc] theorem val_slice (e lo hi : Expr) : (evalE O n sc (.subscript e (.slice lo hi))).val L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => thenE ((evalE O n sc lo).val L cur s) fun a s =>
      thenE ((evalE O n sc hi).val L cur s) fun b s => some (O.opc .slice [v, a, b] cur s) := by
  simp only [evalE, EvE.of, em_bind]
  congr 1; funext v s; simp only [em_bind]
  congr 1; funext v s; simp only [em_bind] <;> eta
theorem val_subscript (e i : Expr) (h : ∀ lo hi, i ≠ .slice lo hi) :
    (evalE O n sc (.subscript e i)).val L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => thenE ((evalE O n sc i).val L cur s) fun j s =>
      some (O.opc .subscr [v, j] cur s) := by
  rw [evalE.eq_5 _ _ _ _ _ (fun lo hi e => h lo hi e)]
  simp only [EvE.of, em_bind]
  congr 1; funext v s; simp only [em_bind] <;> eta
@[bc] theorem val_index (e : Expr) (c : Const) : (evalE O n sc (.subscript e (.const c))).val L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => some (O.opc .subscr [v, constVal c] cur s) := by
  rw [val_subscript _ _ _ _ _ _ _ _ (by simp)]; simp only [val_const, thenE]
@[bc] theorem val_at (e : Expr) (x : Name) : (evalE O n sc (.subscript e (.name x))).val L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => thenE (O.loadName sc x L cur s) fun j s =>
      some (O.opc .subscr [v, j] cur s) := by
  rw [val_subscript _ _ _ _ _ _ _ _ (by simp)]; simp only [val_name]
@[bc] theorem val_binop (o : BinOp) (l r : Expr) : (evalE O n sc (.binop o l r)).val L cur s =
    thenE ((evalE O n sc l).val L cur s) fun a s => thenE ((evalE O n sc r).val L cur s) fun b s =>
      some (O.opc (.binary o false) [a, b] cur s) := by
  simp only [evalE, EvE.of, em_bind]
  congr 1; funext v s; simp only [em_bind] <;> eta
@[bc] theorem val_not (e : Expr) : (evalE O n sc (.not e)).val L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => thenE (some (O.truthOf v cur s)) fun b s => some (.ok (boolV !b), s) := by
  simp only [evalE, em_bind]
  congr 1; funext v s; simp only [em_bind]; rfl
@[bc] theorem cond_not (e : Expr) : (evalE O n sc (.not e)).cond L cur s =
    thenE ((evalE O n sc e).cond L cur s) fun b s => some (.ok (!b), s) := by
  simp only [evalE, em_bind]; rfl
@[bc] theorem val_boolop (b : Bool) (es : Exprs) : (evalE O n sc (.boolop b es)).val L cur s =
    evalBool O n sc b es L cur s := by simp only [evalE]
@[bc] theorem cond_boolop (b : Bool) (es : Exprs) : (evalE O n sc (.boolop b es)).cond L cur s =
    evalBoolC O n sc b es L cur s := by simp only [evalE]
@[bc] theorem val_compare (l : Expr) (ops : List CmpOp) (rs : Exprs) :
    (evalE O n sc (.compare l ops rs)).val L cur s =
    if ops.length = rs.count then
      thenE ((evalE O n sc l).val L cur s) fun a s => evalCmp O n sc a ops rs L cur s
    else none := by
  simp only [evalE]
  by_cases h : ops.length = rs.count
  · simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true, em_bind]
  · simp only [h, ne_eq, not_false_eq_true, ite_false, ite_true]; rfl
@[bc] theorem cond_compare (l : Expr) (ops : List CmpOp) (rs : Exprs) :
    (evalE O n sc (.compare l ops rs)).cond L cur s =
    if ops.length = rs.count then
      thenE ((evalE O n sc l).val L cur s) fun a s => evalCmpC O n sc a ops rs L cur s
    else none := by
  simp only [evalE]
  by_cases h : ops.length = rs.count
  · simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true, em_bind]
  · simp only [h, ne_eq, not_false_eq_true, ite_false, ite_true]; rfl
/-- A call without stars and keywords. -/
@[bc] theorem val_call (f : Expr) (args : Exprs) : (evalE O n sc (.call f args [] .nil)).val L cur s =
    if args.hasStar then
      thenE ((evalE O n sc f).val L cur s) fun g s =>
        thenE ((match args with
          | .cons (.starred e) .nil => (evalE O n sc e).val L cur
          | args => do
            let l ← evalStar O n sc args [] L cur
            O.call .listToTuple [l] cur : EM Obj St V) s) fun a s => some (O.opc .callEx [g, a] cur s)
    else
      thenE ((evalE O n sc f).callee L cur s) fun g s => thenE (evalEs O n sc args L cur s) fun vs s =>
        some (O.opc .call (g.1 :: g.2.toList ++ vs) cur s) := by
  simp only [evalE, EvE.of, List.length_nil, Exprs.count, ne_eq, not_true_eq_false, ite_false,
    List.isEmpty_nil, ite_true]
  split
  · simp only [em_bind]
    congr 1; funext g s; simp only [em_bind]; rfl
  · simp only [em_bind]
    congr 1; funext g s; simp only [em_bind] <;> eta
/-- A call with keywords and without stars; a call with both is not evaluated by this rule. -/
@[bc] theorem val_callKw (f : Expr) (args : Exprs) (k : Name) (ks : List Name) (kvs : Exprs) :
    (evalE O n sc (.call f args (k :: ks) kvs)).val L cur s =
      if (k :: ks).length = kvs.count then
        if args.hasStar then
          thenE ((evalE O n sc f).val L cur s) fun g s =>
            thenE ((match args with
              | .cons (.starred e) .nil => (evalE O n sc e).val L cur
              | args => do
                let l ← evalStar O n sc args [] L cur
                O.call .listToTuple [l] cur : EM Obj St V) s) fun a s =>
              thenE (evalEs O n sc kvs L cur s) fun vs s =>
                thenE (some (O.opc .dict (interleave (strs (k :: ks)) vs) cur s)) fun d s =>
                  some (O.opc .callEx [g, a, d] cur s)
        else
          thenE ((evalE O n sc f).callee L cur s) fun g s => thenE (evalEs O n sc args L cur s) fun vs s =>
            thenE (evalEs O n sc kvs L cur s) fun ws s =>
              some (O.opc .callKw (g.1 :: g.2.toList ++ vs ++ ws ++ [.tup (strs (k :: ks))]) cur s)
      else none := by
  simp only [evalE, EvE.of]
  by_cases hk : (k :: ks).length = kvs.count
  · simp only [hk, ne_eq, not_true_eq_false, ite_false, ite_true, List.isEmpty_cons, Bool.false_eq_true]
    split
    · simp only [em_bind]
      congr 1; funext g s; simp only [em_bind]
      congr 1; funext g s; simp only [em_bind]
      congr 1; funext g s; simp only [em_bind]
      rfl
    · simp only [em_bind]
      congr 1; funext g s; simp only [em_bind]
      congr 1; funext g s; simp only [em_bind]
      eta
  · simp only [hk, ne_eq, not_false_eq_true, ite_false, ite_true]; rfl
@[bc] theorem val_ifExp (c a b : Expr) : (evalE O n sc (.ifExp c a b)).val L cur s =
    thenE ((evalE O n sc c).cond L cur s) fun t s =>
      if t then (evalE O n sc a).val L cur s else (evalE O n sc b).val L cur s := by
  simp only [evalE, em_bind] <;> eta
@[bc] theorem cond_ifExp (c a b : Expr) : (evalE O n sc (.ifExp c a b)).cond L cur s =
    thenE ((evalE O n sc c).cond L cur s) fun t s =>
      if t then (evalE O n sc a).cond L cur s else (evalE O n sc b).cond L cur s := by
  simp only [evalE, em_bind] <;> eta
@[bc] theorem val_tuple (es : Exprs) : (evalE O n sc (.tuple es)).val L cur s =
    if es.hasStar then
      thenE (evalStar O n sc es [] L cur s) fun l s => some (O.opc .listToTuple [l] cur s)
    else thenE (evalEs O n sc es L cur s) fun vs s => some (.ok (.tup vs), s) := by
  simp only [evalE, EvE.of]
  split
  · simp only [em_bind]; eta
  · simp only [em_bind]; rfl
@[bc] theorem val_absent : (evalE O n sc .absent).val L cur s = some (.ok noneV, s) := by
  simp only [evalE, EvE.of]; rfl
@[bc] theorem val_yield (e : Expr) : (evalE O n sc (.yield e)).val L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => some (O.opc .yield [v] cur s) := by
  simp only [evalE, EvE.of, em_bind] <;> eta
/-- Forms whose truth value is that of their value. -/
theorem cond_of (e : Expr) (h : (evalE O n sc e).cond = fun L cur => do let v ← (evalE O n sc e).val L cur; O.truth v cur) :
    (evalE O n sc e).cond L cur s = thenE ((evalE O n sc e).val L cur s) fun v s => some (O.truthOf v cur s) := by
  rw [h]; simp only [em_bind]; eta
@[bc] theorem cond_name (x : Name) : (evalE O n sc (.name x)).cond L cur s =
    thenE ((evalE O n sc (.name x)).val L cur s) fun v s => some (O.truthOf v cur s) :=
  cond_of _ _ _ _ _ _ _ (by simp only [evalE, EvE.of])
@[bc] theorem cond_attr (e : Expr) (a : Name) : (evalE O n sc (.attr e a)).cond L cur s =
    thenE ((evalE O n sc (.attr e a)).val L cur s) fun v s => some (O.truthOf v cur s) :=
  cond_of _ _ _ _ _ _ _ (by simp only [evalE, EvE.of])
@[bc] theorem cond_call (f : Expr) (args : Exprs) (ks : List Name) (kvs : Exprs) :
    (evalE O n sc (.call f args ks kvs)).cond L cur s =
    thenE ((evalE O n sc (.call f args ks kvs)).val L cur s) fun v s => some (O.truthOf v cur s) :=
  cond_of _ _ _ _ _ _ _ (by simp only [evalE, EvE.of])
@[bc] theorem cond_subscript (e i : Expr) : (evalE O n sc (.subscript e i)).cond L cur s =
    thenE ((evalE O n sc (.subscript e i)).val L cur s) fun v s => some (O.truthOf v cur s) :=
  cond_of _ _ _ _ _ _ _ (by cases i <;> simp only [evalE, EvE.of])

@[bc] theorem es_nil : evalEs O n sc .nil L cur s = some (.ok [], s) := by simp only [evalEs]; rfl
@[bc] theorem es_cons (e : Expr) (es : Exprs) : evalEs O n sc (.cons e es) L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => thenE (evalEs O n sc es L cur s) fun vs s =>
      some (.ok (v :: vs), s) := by
  simp only [evalEs, em_bind]
  congr 1; funext v s; simp only [em_bind]; rfl

@[bc] theorem cmp_is (a b : V) : O.cmp .is a b cur s = some (.ok (boolV (O.is_ a b)), s) := rfl
@[bc] theorem cmp_isNot (a b : V) : O.cmp .isNot a b cur s = some (.ok (boolV !O.is_ a b), s) := rfl
@[bc] theorem cmp_in (a b : V) : O.cmp .isIn a b cur s =
    thenE (some (O.test .contains [a, b] cur s)) fun b s => some (.ok (boolV b), s) := by
  simp only [Ops.cmp, em_bind]; rfl
@[bc] theorem cmp_notIn (a b : V) : O.cmp .notIn a b cur s =
    thenE (some (O.test .contains [a, b] cur s)) fun b s => some (.ok (boolV !b), s) := by
  simp only [Ops.cmp, em_bind]; rfl
@[bc] theorem cmp_eq (a b : V) : O.cmp .eq a b cur s = some (O.opc (.compare .eq) [a, b] cur s) := rfl
@[bc] theorem cmp_ne (a b : V) : O.cmp .ne a b cur s = some (O.opc (.compare .ne) [a, b] cur s) := rfl
@[bc] theorem cmp_lt (a b : V) : O.cmp .lt a b cur s = some (O.opc (.compare .lt) [a, b] cur s) := rfl
@[bc] theorem cmp_le (a b : V) : O.cmp .le a b cur s = some (O.opc (.compare .le) [a, b] cur s) := rfl
@[bc] theorem cmp_gt (a b : V) : O.cmp .gt a b cur s = some (O.opc (.compare .gt) [a, b] cur s) := rfl
@[bc] theorem cmp_ge (a b : V) : O.cmp .ge a b cur s = some (O.opc (.compare .ge) [a, b] cur s) := rfl

@[bc] theorem cmps_one (a : V) (o : CmpOp) (r : Expr) : evalCmp O n sc a [o] (.cons r .nil) L cur s =
    thenE ((evalE O n sc r).val L cur s) fun b s => O.cmp o a b cur s := by simp only [evalCmp, em_bind] <;> eta
@[bc] theorem cmps_more (a : V) (o o' : CmpOp) (os : List CmpOp) (r : Expr) (rs : Exprs) :
    evalCmp O n sc a (o :: o' :: os) (.cons r rs) L cur s =
    thenE ((evalE O n sc r).val L cur s) fun b s => thenE (O.cmp o a b cur s) fun c s =>
      thenE (some (O.truthOf c cur s)) fun t s => if t then evalCmp O n sc b (o' :: os) rs L cur s else some (.ok c, s) := by
  rw [evalCmp]
  · simp only [em_bind]
    congr 1; funext b s; simp only [em_bind]
    congr 1; funext c s; simp only [em_bind]
    congr 1; funext t s; split <;> rfl
  · simp
@[bc] theorem cmpsC_one (a : V) (o : CmpOp) (r : Expr) : evalCmpC O n sc a [o] (.cons r .nil) L cur s =
    thenE ((evalE O n sc r).val L cur s) fun b s => thenE (O.cmp o a b cur s) fun c s => some (O.truthOf c cur s) := by
  simp only [evalCmpC, em_bind]
  congr 1; funext b s; simp only [em_bind] <;> eta
@[bc] theorem cmpsC_more (a : V) (o o' : CmpOp) (os : List CmpOp) (r : Expr) (rs : Exprs) :
    evalCmpC O n sc a (o :: o' :: os) (.cons r rs) L cur s =
    thenE ((evalE O n sc r).val L cur s) fun b s => thenE (O.cmp o a b cur s) fun c s =>
      thenE (some (O.truthOf c cur s)) fun t s => if t then evalCmpC O n sc b (o' :: os) rs L cur s else some (.ok false, s) := by
  rw [evalCmpC]
  · simp only [em_bind]
    congr 1; funext b s; simp only [em_bind]
    congr 1; funext c s; simp only [em_bind]
    congr 1; funext t s; split <;> rfl
  · simp

@[bc] theorem bool_one (b : Bool) (e : Expr) : evalBool O n sc b (.cons e .nil) L cur s =
    (evalE O n sc e).val L cur s := by simp only [evalBool]
@[bc] theorem bool_more (b : Bool) (e e' : Expr) (es : Exprs) :
    evalBool O n sc b (.cons e (.cons e' es)) L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => thenE (some (O.truthOf v cur s)) fun t s =>
      if t = b then some (.ok v, s) else evalBool O n sc b (.cons e' es) L cur s := by
  rw [evalBool]
  · simp only [em_bind]
    congr 1; funext v s; simp only [em_bind]
    congr 1; funext t s; split <;> rfl
  · simp
@[bc] theorem boolC_one (b : Bool) (e : Expr) : evalBoolC O n sc b (.cons e .nil) L cur s =
    (evalE O n sc e).cond L cur s := by simp only [evalBoolC]
@[bc] theorem boolC_more (b : Bool) (e e' : Expr) (es : Exprs) :
    evalBoolC O n sc b (.cons e (.cons e' es)) L cur s =
    thenE ((evalE O n sc e).cond L cur s) fun t s =>
      if t = b then some (.ok t, s) else evalBoolC O n sc b (.cons e' es) L cur s := by
  rw [evalBoolC]
  · simp only [em_bind]
    congr 1; funext t s; split <;> rfl
  · simp

/-- Reading a plain local variable with the contents `v`. -/
def readLocal (O : Ops Obj St) (x : Name) (cur : Option V) (v : Option V) (s : St) : RE V :=
  match v with
  | some v => some (.ok v, s)
  | none => some (raised (O.opc (.unbound x) [] cur s))
@[bc] theorem read_some (x : Name) (v : V) : readLocal O x cur (some v) s = some (.ok v, s) := rfl
@[bc] theorem load_fast (x : Name) (h : sc.kind x = .fast) :
    O.loadName sc x L cur s = readLocal O x cur (L x) s := by
  unfold Ops.loadName readLocal; rw [h]
  cases L x
  · simp only [raise_app]
  · rfl
@[bc] theorem load_global (x : Name) (h : sc.kind x = .global) :
    O.loadName sc x L cur s = some (O.opc (.global x) [] cur s) := by
  unfold Ops.loadName; rw [h]; rfl

/-! ### Statements, applied to a state -/

@[bc] theorem ss_nil : evalSs O n sc .nil cur L s = some (.ok .go, L, s) := by simp only [evalSs]; rfl

/-- After a statement: go on with the block, or leave it. -/
def next (k : PyBC.Env Obj → St → RS (Flow Obj)) (f : Flow Obj) (L : PyBC.Env Obj) (s : St) : RS (Flow Obj) :=
  match f with
  | .go => k L s
  | .ret v => some (.ok (.ret v), L, s)
@[bc ↓] theorem next_go (k : PyBC.Env Obj → St → RS (Flow Obj)) : next k .go L s = k L s := rfl
@[bc ↓] theorem next_ret (k : PyBC.Env Obj → St → RS (Flow Obj)) (v : V) :
    next k (.ret v) L s = some (.ok (.ret v), L, s) := rfl

@[bc] theorem ss_cons (st : Stmt) (ss : Stmts) : evalSs O n sc (.cons st ss) cur L s =
    thenS (evalS O n sc st cur L s) (next fun L s => evalSs O n sc ss cur L s) := by
  simp only [evalSs, sm_bind]
  congr 1; funext f L s; cases f <;> rfl

@[bc] theorem s_expr (e : Expr) : evalS O n sc (.expr e) cur L s =
    thenS (withL L ((evalE O n sc e).val L cur s)) fun _ L s => some (.ok .go, L, s) := by
  simp only [evalS, sm_bind, sm_lift]; rfl
@[bc] theorem s_assign (ts : Exprs) (e : Expr) : evalS O n sc (.assign ts e) cur L s =
    thenS (withL L ((evalE O n sc e).val L cur s)) fun v L s =>
      thenS (storeEach O n sc v cur ts L s) fun _ L s => some (.ok .go, L, s) := by
  simp only [evalS, sm_bind, sm_lift]
  congr 1; funext v L s; simp only [sm_bind]; rfl
/-- `e.a op= v`. -/
@[bc] theorem s_aug_attr (t : Expr) (a : Name) (o : BinOp) (e : Expr) :
    evalS O n sc (.aug (.attr t a) o e) cur L s =
    thenS (withL L ((evalE O n sc t).val L cur s)) fun w L s =>
      thenS (withL L (some (O.opc (.attr a) [w] cur s))) fun v L s =>
        thenS (withL L ((evalE O n sc e).val L cur s)) fun b L s =>
          thenS (withL L (some (O.opc (.binary o true) [v, b] cur s))) fun r L s =>
            thenS (withL L (some (O.opc (.storeAttr a) [r, w] cur s))) fun _ L s => some (.ok .go, L, s) := by
  simp only [evalS, sm_bind, sm_lift]
  congr 1; funext v L s; simp only [sm_bind, sm_lift]
  congr 1; funext v L s; simp only [sm_bind, sm_lift]
  congr 1; funext v L s; simp only [sm_bind, sm_lift]
  congr 1; funext v L s; simp only [sm_bind, sm_lift]
  eta
/-- `x op= v`. -/
@[bc] theorem s_aug_name (x : Name) (o : BinOp) (e : Expr) (h : sc.kind x = .fast) :
    evalS O n sc (.aug (.name x) o e) cur L s =
    thenS (withL L (O.loadName sc x L cur s)) fun v L s =>
      thenS (withL L ((evalE O n sc e).val L cur s)) fun b L s =>
        thenS (withL L (some (O.opc (.binary o true) [v, b] cur s))) fun r L s =>
          some (.ok .go, PyBC.Env.set L x (some r), s) := by
  simp only [evalS, sm_bind, sm_lift]
  congr 1; funext v L s; simp only [sm_bind, sm_lift]
  congr 1; funext v L s; simp only [sm_bind, sm_lift]
  congr 1; funext v L s; simp only [sm_bind, Ops.bindName, h]
  rfl
@[bc] theorem s_ite (c : Expr) (a b : Stmts) : evalS O n sc (.ite c a b) cur L s =
    thenS (withL L ((evalE O n sc c).cond L cur s)) fun t L s =>
      if t then evalSs O n sc a cur L s else evalSs O n sc b cur L s := by
  simp only [evalS, sm_bind, sm_lift] <;> eta
@[bc] theorem s_ret (e : Expr) : evalS O n sc (.ret e) cur L s =
    thenS (withL L ((evalE O n sc e).val L cur s)) fun v L s => some (.ok (.ret v), L, s) := by
  simp only [evalS, sm_bind, sm_lift]; rfl
@[bc] theorem s_pass : evalS O n sc .pass cur L s = some (.ok .go, L, s) := by simp only [evalS]; rfl
theorem s_raise (e : Expr) (h : e ≠ .absent) : evalS O n sc (.raise e .absent) cur L s =
    thenS (withL L ((evalE O n sc e).val L cur s)) fun v L s =>
      withL L ((O.raise .raise [v] cur : EM Obj St (Flow Obj)) s) := by
  rw [evalS]
  · simp only [sm_bind, sm_lift]
    congr 1; funext v L s; simp only [sm_lift]
  · exact h
@[bc] theorem s_raise_call (f : Expr) (args : Exprs) (ks : List Name) (kvs : Exprs) :
    evalS O n sc (.raise (.call f args ks kvs) .absent) cur L s =
    thenS (withL L ((evalE O n sc (.call f args ks kvs)).val L cur s)) fun v L s =>
      withL L (some (raised (O.opc .raise [v] cur s))) := by
  rw [s_raise _ _ _ _ _ _ _ (by simp)]; simp only [raise_app]
/-- `raise ... from x`: the cause is evaluated and has no other effect. -/
@[bc] theorem s_raise_from (f : Expr) (args : Exprs) (ks : List Name) (kvs : Exprs) (x : Name) :
    evalS O n sc (.raise (.call f args ks kvs) (.name x)) cur L s =
    thenS (withL L ((evalE O n sc (.call f args ks kvs)).val L cur s)) fun v L s =>
      thenS (withL L (O.loadName sc x L cur s)) fun w L s =>
        withL L (some (raised (O.opc .raise [v, w] cur s))) := by
  rw [evalS]
  · simp only [sm_bind, sm_lift]
    congr 1; funext v L s
    simp only [sm_bind, sm_lift, val_name]
    congr 1; funext v L s
    simp only [sm_lift, raise_app]
  · simp
  · simp
@[bc] theorem s_reraise (c : Expr) (e : V) : evalS O n sc (.raise .absent c) (some e) L s = some (.error e, L, s) := by
  simp only [evalS]; rfl
@[bc] theorem s_with (items : Items) (body : Stmts) : evalS O n sc (.with_ items body) cur L s =
    evalWith O n sc items (evalSs O n sc body cur) cur L s := by simp only [evalS]

@[bc] theorem each_nil (v : V) : storeEach O n sc v cur .nil L s = some (.ok (), L, s) := by
  simp only [storeEach]; rfl
@[bc] theorem each_cons (v : V) (t : Expr) (ts : Exprs) : storeEach O n sc v cur (.cons t ts) L s =
    thenS (store O n sc t v cur L s) fun _ L s => storeEach O n sc v cur ts L s := by
  simp only [storeEach, sm_bind]
@[bc] theorem store_name (x : Name) (v : V) (h : sc.kind x = .fast) :
    store O n sc (.name x) v cur L s = some (.ok (), PyBC.Env.set L x (some v), s) := by
  simp only [store, Ops.bindName, h]
@[bc] theorem store_attr (e : Expr) (a : Name) (v : V) : store O n sc (.attr e a) v cur L s =
    thenS (withL L ((evalE O n sc e).val L cur s)) fun o L s =>
      thenS (withL L (some (O.opc (.storeAttr a) [v, o] cur s))) fun _ L s => some (.ok (), L, s) := by
  simp only [store, sm_bind, sm_lift]
  congr 1; funext v L s; simp only [sm_bind, sm_lift]; rfl
/-- Unpacking of a value to the targets `es`; `star` is the position of a starred target. -/
def unpackTo (es : Exprs) (star : Option Nat) (v : V) : RS Unit :=
  let r := match star with
    | none => O.unpackOf es.count none v cur s
    | some i => O.unpackOf i (some (es.count - i - 1)) v cur s
  thenS (withL L (some r)) fun f L s => storeAll O n sc es f 0 cur L s
@[bc] theorem store_tuple (es : Exprs) (v : V) :
    store O n sc (.tuple es) v cur L s = unpackTo O n sc L cur s es es.starPos v := by
  unfold unpackTo
  cases h : es.starPos <;> simp only [store, h, sm_bind, sm_lift, em_prim]
@[bc] theorem unpackTo_none (es : Exprs) (v : V) : unpackTo O n sc L cur s es none v =
    thenS (withL L (some (O.unpackOf es.count none v cur s))) fun f L s => storeAll O n sc es f 0 cur L s := rfl
@[bc] theorem unpackTo_some (es : Exprs) (i : Nat) (v : V) : unpackTo O n sc L cur s es (some i) v =
    thenS (withL L (some (O.unpackOf i (some (es.count - i - 1)) v cur s))) fun f L s =>
      storeAll O n sc es f 0 cur L s := rfl
@[bc] theorem unpack_tup (k : Nat) (vs : List V) : O.unpackOf k none (.tup vs) cur s =
    if vs.length = k then (.ok fun i => (vs[i]?).getD noneV, s) else O.unpack k none (.tup vs) cur s := rfl
@[bc] theorem unpack_star (k a : Nat) (v : V) : O.unpackOf k (some a) v cur s = O.unpack k (some a) v cur s := by
  unfold Ops.unpackOf; split <;> simp_all
@[bc] theorem unpack_lit (k : Nat) (c : Const) (a : Option Nat) :
    O.unpackOf k a (.lit c) cur s = O.unpack k a (.lit c) cur s := rfl
@[bc] theorem unpack_obj (k : Nat) (x : Obj) (a : Option Nat) :
    O.unpackOf k a (.obj x) cur s = O.unpack k a (.obj x) cur s := rfl
@[bc] theorem all_nil (f : Nat → V) (i : Nat) : storeAll O n sc .nil f i cur L s = some (.ok (), L, s) := by
  simp only [storeAll]; rfl
@[bc] theorem all_cons (t : Expr) (ts : Exprs) (f : Nat → V) (i : Nat) :
    storeAll O n sc (.cons t ts) f i cur L s =
      thenS (store O n sc t (f i) cur L s) fun _ L s => storeAll O n sc ts f (i + 1) cur L s := by
  simp only [storeAll, sm_bind]
end

end BCRun
