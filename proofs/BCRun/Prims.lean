import BCRun.Eval

set_option autoImplicit false

/-!
Rewriting rules for the primitives in a live process, and evaluation of closed look-ups.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Part Ref)

/-- `callRaw` with its parameters bound. -/
def callBound (run : Runner) (f : Fn) (vs : Option (List V)) (s : St) : Res St :=
  match vs with
  | none => throwC .TypeError s
  | some vs =>
    match f.info.deco with
    | .manager => (.ok (.obj (.manager f vs)), s)
    | _ => run f none noYield vs [] s

/-- The name of `f` denotes `f` itself, not `guarded`. -/
def _root_.PyBC.Gen.Fn.plain (f : Fn) : Bool :=
  match f.info.deco with
  | .guard | .star => false
  | _ => true

section
open Lean Meta Simp

/-- Evaluate a term whose head constructor is decided by literals: a look-up of a literal key, the
kind of a name in a scope. The kernel repeats the evaluation. -/
def evalHead (e : Lean.Expr) : SimpM Step := do
  let r ← withDefault (whnf e)
  unless ← isConstructorApp r do return .continue
  return .visit {expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r))}

/-- Take the branch of a function whose first `match` is decided by constructors. -/
def evalCase (e : Lean.Expr) : SimpM Step := do
  let some e' ← delta? e | return .continue
  -- the local definitions before the `match`
  let mut body := e'.headBeta
  for _ in [0:4] do
    if let .letE _ _ v b _ := body then body := (b.instantiate1 v).headBeta
  let .reduced r ← reduceMatcher? body | return .continue
  let r := r.headBeta
  return .visit {expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r))}

/-- The elements of a list of a known length, at most 64. -/
def spine (l : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let mut l := l
  let mut out := #[]
  for _ in [0:64] do
    match (← whnf l).getAppFnArgs with
    | (``List.nil, _) => return some out
    | (``List.cons, #[_, x, xs]) => out := out.push x; l := xs
    | _ => return none
  return none

simproc [bc] reduceKind (PyBC.Scope.kind _ _) := evalHead
simproc [bc] reduceLookup (List.lookup _ _) := evalHead
simproc [bc] reduceStarPos (Exprs.starPos _) := evalHead
simproc [bc] reduceImport (PyBC.Scope.isImport _ _) := evalHead
/-- The parameters of a call: `bindArgs` on lists of a known length. -/
simproc [bc] reduceBindArgs (bindArgs _ _ _) := fun e => do
  let some (α, l) := (match (← withDefault (whnf e)).getAppFnArgs with
    | (``Option.some, #[α, l]) => some (α, l)
    | _ => none) | return .continue
  let some xs ← withDefault (spine l) | return .continue
  let .app _ β := α | return .continue
  let r ← mkAppM ``Option.some #[← mkListLit β xs.toList]
  return .visit {expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r))}

simproc [bc] reduceUnder (Cls.under _ _) := evalHead
simproc [bc] reduceStatic (isStatic _) := evalHead
simproc [bc] reduceDrawn (drawn _ _) := evalHead
simproc [bc] reduceInfo (PyBC.Gen.Fn.info _) := evalHead
simproc [bc] red_opM (opM _ _ _ _ _ _ _) := evalCase
simproc [bc] red_testM (testM _ _ _) := evalCase
simproc [bc] red_unpackM (unpackM _ _ _ _) := evalCase
simproc [bc] red_nextV (nextV _ _) := evalCase
simproc [bc] red_iterV (iterV _ _) := evalCase
simproc [bc] red_callV (callV _ _ _ _ _ _) := evalCase
simproc [bc] red_helper (helper _ _ _ _) := evalCase
simproc [bc] red_methodCall (methodCall _ _ _ _ _) := evalCase
simproc [bc] red_attrV (attrV _ _ _) := evalCase
simproc [bc] red_methodV (methodV _ _ _) := evalCase
simproc [bc] red_binaryV (binaryV _ _ _ _) := evalCase
simproc [bc] red_compareV (compareV _ _ _ _) := evalCase
simproc [bc] red_sliceV (sliceV _ _ _ _) := evalCase
simproc [bc] red_subscrV (subscrV _ _ _) := evalCase
simproc [bc] red_storeSubscrV (storeSubscrV _ _ _ _) := evalCase
simproc [bc] red_storeAttrV (storeAttrV _ _ _ _) := evalCase
simproc [bc] red_containsV (containsV _ _ _) := evalCase
simproc [bc] red_enterV (enterV _ _ _) := evalCase
simproc [bc] red_exitV (exitV _ _ _ _ _) := evalCase
simproc [bc] red_construct (construct _ _ _ _ _) := evalCase
simproc [bc] red_truthV (truthV _ _) := evalCase
simproc [bc] red_clsOf (clsOf _ _) := evalCase
simproc [bc] red_elems (elems _ _) := evalCase
simproc [bc] red_drain (drain _ _) := evalCase
simproc [bc] red_field (field _ _ _) := evalCase
simproc [bc] red_connectV (connectV _ _) := evalCase
simproc [bc] red_classes (classes _) := evalCase
simproc [bc] red_sameV (sameV _ _) := evalCase
simproc [bc] red_intOf (intOf _) := evalCase
simproc [bc] red_bytesOf (bytesOf _) := evalCase
simproc [bc] red_roleOf (roleOf _) := evalCase
simproc [bc] red_placeOf (placeOf _) := evalCase
simproc [bc] red_partOf (partOf _) := evalCase
simproc [bc] red_storeIn (storeIn _ _) := evalCase
simproc [bc] red_filled (filled _ _) := evalCase
simproc [bc] red_present (present _ _) := evalCase
simproc [bc] red_onList (onList _ _ _) := evalCase
simproc [bc] red_eqTop (eqTop _ _ _) := evalCase
simproc [bc] red_bound (bound _ _) := evalCase
simproc [bc] red_closeConn (closeConn _ _) := evalCase
simproc [bc] red_closeCoreV (closeCoreV _ _ _) := evalCase
simproc [bc] red_collect (collect _ _ _) := evalCase
simproc [bc] red_search (search _ _ _ _) := evalCase
simproc [bc] red_callBound (callBound _ _ _ _) := evalCase
simproc [bc] red_dflt (dflt _) := evalCase
end

attribute [bc] Bool.false_eq_true Exprs.hasStar Exprs.count List.length_nil List.length_cons
  Option.toList_none Option.toList_some List.append_nil List.nil_append List.cons_append

attribute [bc] constVal constVals nat bytesV textV strV boolV noneV clsV namedV siteV strs List.map_cons
  List.map_nil constEq Bool.not_true Bool.not_false List.isEmpty_nil List.isEmpty_cons Option.isSome_some
  Option.isSome_none Option.isNone_some Option.isNone_none decide_eq_true_eq decide_eq_false_iff_not
  Bool.not_eq_true' Bool.not_eq_false' eq_self Bool.true_eq_false Int.ofNat_lt Int.ofNat_le

@[bc] theorem eqV_lit (a b : Const) : eqV (.lit a) (.lit b) = some (constEq a b) := by unfold eqV; rfl
@[bc] theorem eqV_tup (a b : List V) : eqV (.tup a) (.tup b) = eqVs a b := by rw [eqV]
@[bc] theorem eqV_inst (c d : Cls) (a b : List V) :
    eqV (.obj (.inst c a)) (.obj (.inst d b)) = if c = d then eqVs a b else some false := by rw [eqV]
@[bc] theorem eqV_named (x y : Bool) (a b : Nat) :
    eqV (.obj (.named x a)) (.obj (.named y b)) = some (decide (a = b)) := by unfold eqV; rfl
@[bc] theorem eqVs_nil : eqVs [] [] = some true := by unfold eqVs; rfl
/-- Go on with the next elements if these are equal. -/
def andEq (r k : Option Bool) : Option Bool :=
  match r with
  | some true => k
  | r => r
@[bc] theorem andEq_some (b : Bool) (k : Option Bool) : andEq (some b) k = if b then k else some false := by
  cases b <;> rfl
@[bc] theorem eqVs_cons (a b : V) (as bs : List V) :
    eqVs (a :: as) (b :: bs) = andEq (eqV a b) (eqVs as bs) := by rw [eqVs]; rfl

section
variable (O : Ops Obj St) (cur : Option V) (s : St)
@[bc] theorem truth_none : O.truthOf (.lit .none) cur s = (.ok false, s) := rfl
@[bc] theorem truth_bool (b : Bool) : O.truthOf (.lit (.bool b)) cur s = (.ok b, s) := rfl
@[bc] theorem truth_int (n : Nat) : O.truthOf (.lit (.int n)) cur s = O.test .truth [.lit (.int n)] cur s := rfl
@[bc] theorem truth_str (n : Nat) : O.truthOf (.lit (.str n)) cur s = O.test .truth [.lit (.str n)] cur s := rfl
@[bc] theorem truth_bytes (n : Nat) :
    O.truthOf (.lit (.bytes n)) cur s = O.test .truth [.lit (.bytes n)] cur s := rfl
@[bc] theorem truth_tup (vs : List V) : O.truthOf (.tup vs) cur s = O.test .truth [.tup vs] cur s := rfl
@[bc] theorem truth_obj (x : Obj) : O.truthOf (.obj x) cur s = O.test .truth [.obj x] cur s := rfl
@[bc] theorem is_none (v : V) : O.is_ v (.lit .none) = Ops.isNone v := by
  unfold Ops.is_; cases h : Ops.isNone v <;> simp [Ops.isNone]
@[bc] theorem isNone_none : Ops.isNone (.lit .none : V) = true := rfl
@[bc] theorem isNone_bool (b : Bool) : Ops.isNone (.lit (.bool b) : V) = false := rfl
@[bc] theorem isNone_int (n : Nat) : Ops.isNone (.lit (.int n) : V) = false := rfl
@[bc] theorem isNone_str (n : Nat) : Ops.isNone (.lit (.str n) : V) = false := rfl
@[bc] theorem isNone_bytes (n : Nat) : Ops.isNone (.lit (.bytes n) : V) = false := rfl
@[bc] theorem isNone_tup (vs : List V) : Ops.isNone (.tup vs : V) = false := rfl
@[bc] theorem isNone_obj (x : Obj) : Ops.isNone (.obj x : V) = false := rfl
end

/-- One local variable. -/
@[bc] theorem env_set (L : PyBC.Env Obj) (x y : Name) (v : Option V) :
    PyBC.Env.set L x v y = if y = x then v else L y := rfl
@[bc] theorem bind_cons (x y : Name) (xs : List Name) (v : V) (vs : List V) :
    bindAll (x :: xs) (v :: vs) y = if y = x then some v else bindAll xs vs y := rfl

section
variable (C : Crypto) (run : Runner) (f : Fn) (y : Yield) (s : St) (cur : Option V)

@[bc] theorem prims_op (o : Op) (vs : List V) :
    (prims C run f y).op o vs cur s = gate (opM C run f y o vs) s := rfl
@[bc] theorem prims_test (t : Test) (vs : List V) :
    (prims C run f y).test t vs cur s = gate (testM t vs) s := rfl
@[bc] theorem prims_next (v : V) : (prims C run f y).next v cur s = gate (nextV v) s := rfl
@[bc] theorem prims_method (a : Name) (v : V) :
    (prims C run f y).method a v cur s = gate (methodV a v) s := rfl
@[bc] theorem prims_enter (v : V) : (prims C run f y).enter v cur s = gate (enterV run v) s := rfl
@[bc] theorem prims_unpack (n : Nat) (a : Option Nat) (v : V) :
    (prims C run f y).unpack n a v cur s = gate (unpackM n a v) s := rfl
@[bc] theorem prims_same (a b : V) : (prims C run f y).same a b = sameV a b := rfl

theorem opc_other (o : Op) (vs : List V) (h : ∀ b, o ≠ .binary b false) :
    (prims C run f y).opc o vs cur s = gate (opM C run f y o vs) s := by
  unfold Ops.opc
  split
  · rename_i b _ _ _; exact absurd rfl (h b)
  · rfl
@[bc] theorem opc_global (x : Name) (vs : List V) :
    (prims C run f y).opc (.global x) vs cur s = gate (opM C run f y (.global x) vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_attr (x : Name) (vs : List V) :
    (prims C run f y).opc (.attr x) vs cur s = gate (opM C run f y (.attr x) vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_storeAttr (x : Name) (vs : List V) :
    (prims C run f y).opc (.storeAttr x) vs cur s = gate (opM C run f y (.storeAttr x) vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_subscr (vs : List V) :
    (prims C run f y).opc .subscr vs cur s = gate (opM C run f y .subscr vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_slice (vs : List V) :
    (prims C run f y).opc .slice vs cur s = gate (opM C run f y .slice vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_storeSubscr (vs : List V) :
    (prims C run f y).opc .storeSubscr vs cur s = gate (opM C run f y .storeSubscr vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_binary (b : BinOp) (vs : List V) :
    (prims C run f y).opc (.binary b true) vs cur s = gate (opM C run f y (.binary b true) vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_compare (c : CmpOp) (vs : List V) :
    (prims C run f y).opc (.compare c) vs cur s = gate (opM C run f y (.compare c) vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_iter (vs : List V) :
    (prims C run f y).opc .iter vs cur s = gate (opM C run f y .iter vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_list (vs : List V) :
    (prims C run f y).opc .list vs cur s = gate (opM C run f y .list vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_listExtend (vs : List V) :
    (prims C run f y).opc .listExtend vs cur s = gate (opM C run f y .listExtend vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_listAppend (vs : List V) :
    (prims C run f y).opc .listAppend vs cur s = gate (opM C run f y .listAppend vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_listToTuple (vs : List V) :
    (prims C run f y).opc .listToTuple vs cur s = gate (opM C run f y .listToTuple vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_set (vs : List V) :
    (prims C run f y).opc .set vs cur s = gate (opM C run f y .set vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_setAdd (vs : List V) :
    (prims C run f y).opc .setAdd vs cur s = gate (opM C run f y .setAdd vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_dict (vs : List V) :
    (prims C run f y).opc .dict vs cur s = gate (opM C run f y .dict vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_mapAdd (vs : List V) :
    (prims C run f y).opc .mapAdd vs cur s = gate (opM C run f y .mapAdd vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_dictUpdate (vs : List V) :
    (prims C run f y).opc .dictUpdate vs cur s = gate (opM C run f y .dictUpdate vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_format (vs : List V) :
    (prims C run f y).opc .format vs cur s = gate (opM C run f y .format vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_formatSpec (vs : List V) :
    (prims C run f y).opc .formatSpec vs cur s = gate (opM C run f y .formatSpec vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_joinStr (vs : List V) :
    (prims C run f y).opc .joinStr vs cur s = gate (opM C run f y .joinStr vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_call (vs : List V) :
    (prims C run f y).opc .call vs cur s = gate (opM C run f y .call vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_callKw (vs : List V) :
    (prims C run f y).opc .callKw vs cur s = gate (opM C run f y .callKw vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_callEx (vs : List V) :
    (prims C run f y).opc .callEx vs cur s = gate (opM C run f y .callEx vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_exitExc (vs : List V) :
    (prims C run f y).opc .exitExc vs cur s = gate (opM C run f y .exitExc vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_mkFun (vs : List V) :
    (prims C run f y).opc .mkFun vs cur s = gate (opM C run f y .mkFun vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_setFunAttr (k : Nat) (vs : List V) :
    (prims C run f y).opc (.setFunAttr k) vs cur s = gate (opM C run f y (.setFunAttr k) vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_raise (vs : List V) :
    (prims C run f y).opc .raise vs cur s = gate (opM C run f y .raise vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_unbound (x : Name) (vs : List V) :
    (prims C run f y).opc (.unbound x) vs cur s = gate (opM C run f y (.unbound x) vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_stopIter (vs : List V) :
    (prims C run f y).opc .stopIter vs cur s = gate (opM C run f y .stopIter vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem opc_yield (vs : List V) :
    (prims C run f y).opc .yield vs cur s = gate (opM C run f y .yield vs) s := opc_other _ _ _ _ _ _ _ _ (by simp)
@[bc] theorem callRaw_bound (f : Fn) (args : List V) (kw : List (Name × V)) (s : St) :
    callRaw run f args kw s = callBound run f (bindArgs f.info args kw) s := rfl
omit C y cur in
theorem callFn_plain (f : Fn) (args : List V) (kw : List (Name × V)) (s : St) (h : f.plain = true) :
    callFn run f args kw s = callBound run f (bindArgs f.info args kw) s := by
  unfold Fn.plain at h; unfold callFn
  split <;> first | rfl | (rename_i e; rw [e] at h; exact absurd h (by simp))
/-- Arithmetic on two literals is the evaluator's own. -/
@[bc] theorem opc_add (a b : Nat) :
    (prims C run f y).opc (.binary .add false) [.lit (.int a), .lit (.int b)] cur s = (.ok (nat (a + b)), s) := rfl
@[bc] theorem opc_mult (a b : Nat) :
    (prims C run f y).opc (.binary .mult false) [.lit (.int a), .lit (.int b)] cur s = (.ok (nat (a * b)), s) := rfl
@[bc] theorem opc_sub (vs : List V) :
    (prims C run f y).opc (.binary .sub false) vs cur s = gate (opM C run f y (.binary .sub false) vs) s := by
  unfold Ops.opc
  split
  · rename_i h1 _; injection h1 with h1; subst h1; rfl
  · rfl
@[bc] theorem opc_values (b : BinOp) (vs : List V) (h : Ops.intLits vs = none) :
    (prims C run f y).opc (.binary b false) vs cur s = gate (opM C run f y (.binary b false) vs) s := by
  unfold Ops.opc
  rw [h]; rfl
attribute [bc] Ops.intLits

open Lean Meta Simp in
/-- A call of a function that its name denotes itself. The kernel evaluates `Fn.plain`. -/
simproc [bc] red_callFn (callFn _ _ _ _ _) := fun e => do
  let #[run, f, args, kw, s] := e.getAppArgs | return .continue
  unless (← withDefault (whnf (mkApp (mkConst ``Fn.plain) f))).isConstOf ``Bool.true do return .continue
  let p := mkAppN (mkConst ``callFn_plain) #[run, f, args, kw, s, ← mkEqRefl (mkConst ``Bool.true)]
  let some (_, _, r) := (← inferType p).eq? | return .continue
  return .visit {expr := r, proof? := some p}

variable {s} (h : s.mode = .live)
include h
@[bc] theorem gate_live {A : Type} (k : St → Except V A × St) : gate k s = k s := by unfold gate; rw [h]
end

end BCRun
