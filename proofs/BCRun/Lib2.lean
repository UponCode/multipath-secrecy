import BCRun.Lib3

set_option autoImplicit false

/-!
General rules: labels as numbers, `for` loops, generator expressions under `any` and `all`.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Role Bytes Crypto long number)

/-! ### Identity -/

section
variable (O : Ops Obj St)
@[bc] theorem is_obj (a b : Obj) : O.is_ (.obj a) (.obj b) = O.same (.obj a) (.obj b) := rfl
@[bc] theorem is_bool (a b : Bool) : O.is_ (.lit (.bool a)) (.lit (.bool b)) = O.same (.lit (.bool a)) (.lit (.bool b)) := rfl
@[bc] theorem is_obj_bool (a : Obj) (b : Bool) : O.is_ (.obj a) (.lit (.bool b)) = O.same (.obj a) (.lit (.bool b)) := rfl
end

section
variable (C : Crypto) (run : Runner) (f : Fn) (y : Yield) (cur : Option V) (s : St)
/-- The sum of two strings. -/
@[bc] theorem opc_add_str (a b : Nat) (h : s.mode = .live) :
    (prims C run f y).opc (.binary .add false) [.lit (.str a), .lit (.str b)] cur s =
      (.ok (.lit (.str (catText a b))), s) := by
  show gate _ s = _
  rw [gate_live h]; rfl
/-- The sum of a string and the text of an exception. -/
@[bc] theorem opc_add_message (a : Nat) (h : s.mode = .live) :
    (prims C run f y).opc (.binary .add false) [.lit (.str a), .obj .message] cur s = (.ok (.obj .message), s) := by
  show gate _ s = _
  rw [gate_live h]; rfl
end

/-! ### Labels -/

theorem number_snoc (a : Bytes) (x : UInt8) : number (a ++ [x]) = 256 * number a + x.toNat := by
  unfold number; rw [List.foldl_append]; rfl

theorem encB_number (b : Bytes) : encB b = 256 ^ b.length + number b := by
  induction b using snoc_induction with
  | nil => rfl
  | snoc a x ih => rw [encB_snoc, number_snoc, ih, List.length_append, List.length_singleton, Nat.pow_succ]; omega

/-- Every number below `256 ^ k` is that of a string of `k` bytes. -/
theorem bytes_of_number (k : Nat) : ∀ n, n < 256 ^ k → ∃ b : Bytes, b.length = k ∧ number b = n := by
  induction k with
  | zero => intro n h; exact ⟨[], rfl, by simp at h; subst h; rfl⟩
  | succ k ih =>
    intro n h
    rw [Nat.pow_succ] at h
    obtain ⟨b, hb, hn⟩ := ih (n / 256) (by omega)
    refine ⟨b ++ [UInt8.ofNat (n % 256)], by simp [hb], ?_⟩
    rw [number_snoc, hn, UInt8.toNat_ofNat']
    omega

theorem number_inj : ∀ {a b : Bytes}, a.length = b.length → number a = number b → a = b := by
  intro a b h k
  exact encB_inj (by rw [encB_number, encB_number, h, k])

theorem long_length (n : Nat) : (long n).length = 8 := by simp [long]

theorem number_long (n : Nat) (h : n < 18446744073709551616) : number (long n) = n := by
  simp only [long, number, List.range, List.range.loop, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    UInt8.toNat_ofNat']
  omega

/-- The bytes of a label have its number, and they are eight only below `2^64`. -/
theorem labelBytes_spec (n : Nat) : number (labelBytes n) = n ∧
    ((labelBytes n).length = 8 ↔ n < 18446744073709551616) := by
  unfold labelBytes
  split
  · next h => exact ⟨number_long n h, by simp [long_length, h]⟩
  · next h =>
    have hl : 64 ≤ n.log2 := by
      apply Nat.le_of_not_lt; intro c
      have := (Nat.log2_lt (by omega)).mp c
      omega
    have hk : n < 256 ^ (n.log2 / 8 + 1) := by
      have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
      have h2 : 2 ^ (n.log2 + 1) ≤ 2 ^ (8 * (n.log2 / 8 + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_mul] at h2
      exact Nat.lt_of_lt_of_le h1 h2
    obtain ⟨b, hb, hn⟩ := bytes_of_number _ n hk
    have e : n + 256 ^ (n.log2 / 8 + 1) = encB b := by rw [encB_number, hb, hn]; omega
    have hf : b.length ≤ n + 1 := by
      rw [hb]
      have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
      have h2 := @Nat.lt_two_pow_self n.log2
      omega
    rw [e, decGo_encB b [] _ hf, List.append_nil]
    exact ⟨hn, by rw [hb]; omega⟩

@[bc] theorem labelBytes_length (n : Nat) : ((labelBytes n).length = 8) = (n < 18446744073709551616) :=
  propext (labelBytes_spec n).2

@[bc] theorem labelBytes_eq (a b : Nat) : (labelBytes a = labelBytes b) = (a = b) :=
  propext ⟨fun h => by rw [← (labelBytes_spec a).1, h, (labelBytes_spec b).1], fun h => by rw [h]⟩

@[bc] theorem labelV_eq (n : Nat) : labelV n = .lit (.bytes (encB (labelBytes n))) := rfl

@[bc] theorem labelOf_bytes (n : Nat) : labelOf (.lit (.bytes (encB (labelBytes n)))) =
    if n < 18446744073709551616 then some n else none := by
  unfold labelOf
  simp only [bytesOf_enc, (labelBytes_spec n).2, (labelBytes_spec n).1]

theorem number_cons (x : UInt8) (b : Bytes) : number (x :: b) = x.toNat * 256 ^ b.length + number b := by
  induction b using snoc_induction with
  | nil => simp [number]
  | snoc a y ih =>
    rw [← List.cons_append, number_snoc, number_snoc, ih, List.length_append, List.length_singleton, Nat.pow_succ,
      Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 256 x.toNat, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_comm 256 (256 ^ _), Nat.add_assoc]

/-- Strings of the same length are ordered like their numbers. -/
theorem lexLess_number : ∀ {a b : Bytes}, a.length = b.length → lexLess a b = decide (number a < number b)
  | [], [], _ => by simp [lexLess]
  | x :: a, y :: b, h => by
    have h : a.length = b.length := by simpa using h
    have la := number_lt a
    have lb := number_lt b
    rw [number_cons, number_cons, h]
    rw [h] at la
    unfold lexLess
    by_cases e : x = y
    · rw [ite_eq_left e, lexLess_number h, e]
      simp
    · rw [ite_eq_right e]
      have ne : x.toNat ≠ y.toNat := fun z => e (UInt8.toNat_inj.mp z)
      generalize 256 ^ b.length = m at *
      by_cases l : x.toNat < y.toNat
      · have : (x.toNat + 1) * m ≤ y.toNat * m := Nat.mul_le_mul_right _ l
        rw [Nat.succ_mul] at this
        simp [UInt8.lt_iff_toNat_lt, l]; omega
      · have : (y.toNat + 1) * m ≤ x.toNat * m := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        simp [UInt8.lt_iff_toNat_lt, l]; omega

theorem lexLess_label {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    lexLess (labelBytes a) (labelBytes b) = decide (a < b) := by
  rw [lexLess_number (((labelBytes_spec a).2.mpr ha).trans ((labelBytes_spec b).2.mpr hb).symm), (labelBytes_spec a).1,
    (labelBytes_spec b).1]

attribute [bc] Classical.not_not

/-! ### Memory that only grows -/

section
variable {A : List Nat} {s t : St}
theorem Grow.alloc (h : Grow A s t) (c : Cell) : Grow A s (t.alloc c) :=
  ⟨Nat.le_succ_of_le h.next, fun i a b => by
    rw [cell_alloc, ite_eq_right (by have := h.next; omega)]; exact h.cells i a b, h.txns, h.out, h.saves⟩
theorem Grow.setCell (h : Grow A s t) (i : Nat) (c : Cell) (k : s.next ≤ i ∨ i ∈ A) : Grow A s (t.setCell i c) :=
  ⟨h.next, fun j a b => by
    rw [cell_setCell, ite_eq_right (by rintro rfl; rcases k with k | k; omega; exact b k)]
    exact h.cells j a b, h.txns, h.out, h.saves⟩
theorem Grow.setEnv (h : Grow A s t) (e : HEnv) : Grow A s (t.setEnv e) := ⟨h.next, h.cells, h.txns, h.out, h.saves⟩
theorem Grow.setWorld (h : Grow A s t) (w : World) : Grow A s (t.setWorld w) :=
  ⟨h.next, h.cells, h.txns, h.out, h.saves⟩
end

/-- Closes `Grow A s t` for a written out `t`. -/
macro "grows" : tactic => `(tactic| repeat' (first
  | assumption
  | exact Grow.refl _ _
  | refine Grow.alloc ?_ _
  | refine Grow.setEnv ?_ _
  | refine Grow.setWorld ?_ _
  | (refine Grow.setCell ?_ _ _ (by first
      | exact .inl (by first | omega | (simp only [bc]; omega))
      | exact .inr (by simp only [List.mem_cons, true_or, or_true])))))

/-! ### Calls -/

section
open Lean Elab Tactic Meta

/-- `callee`, with the rest of the caller computed by abstraction of the call. After `=>` stands a proof that
what an exception of the callee leaves is what the caller must leave. -/
elab "mcall" h:term "=>" leaves:term : tactic => withMainContext do
  let e ← Tactic.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  let c := ty.consumeMData.appArg!
  let target ← instantiateMVars (← getMainTarget)
  let o := target.consumeMData.appArg!
  let body ← kabstract o c
  unless body.hasLooseBVars do throwError "the call is not in the goal{indentExpr c}"
  let F := Lean.mkLambda `out .default (← inferType c) body
  let F ← Term.exprToSyntax F
  let e ← Term.exprToSyntax e
  evalTactic (← `(tactic| focus (
    first
      | refine Done.callee (F := $F) $e ?_ ?_ ?_ ?_ ?_
      | refine Done.congr (hm_bind_pure _).symm (Done.callee (F := $F) $e ?_ ?_ ?_ ?_ ?_)
    · first | rfl | assumption
    · left
    rotate_left
    · exact fun _ _ _ _ _ hx hE => ⟨_, rfl, hx, $leaves hE⟩
    · intro _ _ _; exact ⟨_, rfl⟩
    skip)))
end
macro "mcall" h:term : tactic => `(tactic| mcall $h => id)

/-! ### Membership -/

/-- Go on with the other elements unless this one is equal. -/
def orEq (r k : Option Bool) : Option Bool :=
  match r with
  | some true => some true
  | some false => k
  | none => none
@[bc] theorem orEq_some (b k : Bool) : orEq (some b) (some k) = some (b || k) := by cases b <;> rfl
@[bc] theorem memV_nil (x : V) : memV x [] = some false := rfl
@[bc] theorem memV_cons (x v : V) (vs : List V) : memV x (v :: vs) = orEq (eqV x v) (memV x vs) := rfl
@[bc] theorem memV_names (b : Bool) (x : Nat) (xs : List Nat) :
    memV (.obj (.named b x)) (xs.map namedV) = some (xs.contains x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons, memV_cons, ih, List.contains_cons]
    simp only [namedV, eqV_named, orEq_some]
    by_cases h : x = y <;> simp [h]

/-- The answer of a membership test. -/
def contOf (r : Option Bool) (s : St) : Except V Bool × St :=
  match r with
  | some b => (.ok b, s)
  | none => odd "in" s
@[bc] theorem contOf_some (b : Bool) (s : St) : contOf (some b) s = (.ok b, s) := rfl
@[bc] theorem containsV_tup (x : V) (vs : List V) (s : St) : containsV x (.tup vs) s = contOf (memV x vs) s := rfl

/-! ### Roles -/

@[bc] theorem eqTop_alice (s : St) (r : Role) :
    eqTop s (roleV r) (.lit (.str 1517942301541)) = some (decide (r = .alice)) := by
  cases r <;> simp only [roleV, strV, eqTop, eqV_lit, constEq] <;> rfl
@[bc] theorem eqTop_bob (s : St) (r : Role) :
    eqTop s (roleV r) (.lit (.str 23228258)) = some (decide (r = .bob)) := by
  cases r <;> simp only [roleV, strV, eqTop, eqV_lit, constEq] <;> rfl

/-! ### Loops -/

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

/-- One round of a `for` loop: the target takes the element, the body runs. -/
def round (t : Expr) (body : Stmts) (x : V) : SM Obj St (Flow Obj) := fun L s =>
  thenS (store O n sc t x cur L s) fun _ L s => evalSs O n sc body cur L s
@[bc] theorem round_app (t : Expr) (body : Stmts) (x : V) : round O n sc cur t body x L s =
    thenS (store O n sc t x cur L s) fun _ L s => evalSs O n sc body cur L s := rfl

/-- After an element is asked for. -/
def lap (it : V) (body : V → SM Obj St (Flow Obj)) (n : Nat) (r : Option V) (L : PyBC.Env Obj) (s : St) :
    RS (Flow Obj) :=
  match r with
  | none => some (.ok .go, L, s)
  | some v => thenS (body v L s) (next fun L s => O.loop cur it body n L s)
@[bc] theorem lap_none (it : V) (body : V → SM Obj St (Flow Obj)) : lap O cur it body n none L s = some (.ok .go, L, s) := rfl
@[bc] theorem lap_some (it v : V) (body : V → SM Obj St (Flow Obj)) : lap O cur it body n (some v) L s =
    thenS (body v L s) (next fun L s => O.loop cur it body n L s) := rfl

@[bc] theorem loop_succ (it : V) (body : V → SM Obj St (Flow Obj)) : O.loop cur it body (n + 1) L s =
    thenS (withL L (some (O.next it cur s))) (lap O cur it body n) := by
  simp only [Ops.loop, sm_bind, sm_lift, em_prim]
  congr 1; funext r L s
  cases r with
  | none => rfl
  | some v =>
    simp only [lap, sm_bind]
    congr 1; funext f L s; cases f <;> rfl

@[bc] theorem s_for (t it : Expr) (body : Stmts) : evalS O n sc (.forIn t it body) cur L s =
    thenS (withL L ((evalE O n sc it).val L cur s)) fun v L s =>
      thenS (withL L (some (O.opc .iter [v] cur s))) fun i L s => O.loop cur i (round O n sc cur t body) n L s := by
  simp only [evalS, sm_bind, sm_lift]
  congr 1; funext v L s
  simp only [sm_bind, sm_lift, call_app]
  congr 1; funext i L s
  congr 1; funext x; funext L s; simp only [sm_bind]; rfl
end

/-! ### Displays with `*` -/

/-- The expression has no star. The rules about it are not proved by `rfl`: `simp` cannot discharge a hypothesis
of a rule with rules that hold by definition only. -/
def plainE : Expr → Bool
  | .starred _ => false
  | _ => true
@[bc] theorem plainE_name (x : Name) : plainE (.name x) = true := by simp only [plainE]
@[bc] theorem plainE_const (c : Const) : plainE (.const c) = true := by simp only [plainE]
@[bc] theorem plainE_attr (e : Expr) (a : Name) : plainE (.attr e a) = true := by simp only [plainE]
@[bc] theorem plainE_call (f : Expr) (es : Exprs) (ks : List Name) (kvs : Exprs) : plainE (.call f es ks kvs) = true := by simp only [plainE]
@[bc] theorem plainE_subscript (e i : Expr) : plainE (.subscript e i) = true := by simp only [plainE]
@[bc] theorem plainE_binop (o : BinOp) (a b : Expr) : plainE (.binop o a b) = true := by simp only [plainE]
@[bc] theorem plainE_tuple (es : Exprs) : plainE (.tuple es) = true := by simp only [plainE]

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)
@[bc] theorem star_nil (acc : List V) : evalStar O n sc .nil acc L cur s = some (O.opc .list acc cur s) := by
  rw [evalStar]; rfl
@[bc] theorem star_star (e : Expr) (es : Exprs) (acc : List V) : evalStar O n sc (.cons (.starred e) es) acc L cur s =
    thenE (some (O.opc .list acc cur s)) fun l s => thenE ((evalE O n sc e).val L cur s) fun v s =>
      thenE (some (O.opc .listExtend [l, v] cur s)) fun _ s => evalMore O n sc es l L cur s := by
  rw [evalStar]; simp only [em_bind]
  refine congrArg (thenE _) (funext fun l => funext fun s => ?_)
  simp only [em_bind]
  refine congrArg (thenE _) (funext fun v => funext fun s => ?_)
  simp only [em_bind]; rfl
@[bc] theorem star_cons (e : Expr) (es : Exprs) (acc : List V) (h : plainE e = true) :
    evalStar O n sc (.cons e es) acc L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => evalStar O n sc es (acc ++ [v]) L cur s := by
  rw [evalStar]
  · simp only [em_bind]
  · intro e' h'; subst h'; cases h
@[bc] theorem more_nil (l : V) : evalMore O n sc .nil l L cur s = some (.ok l, s) := by rw [evalMore]; rfl
@[bc] theorem more_star (e : Expr) (es : Exprs) (l : V) : evalMore O n sc (.cons (.starred e) es) l L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => thenE (some (O.opc .listExtend [l, v] cur s)) fun _ s =>
      evalMore O n sc es l L cur s := by
  rw [evalMore]; simp only [em_bind]
  refine congrArg (thenE _) (funext fun v => funext fun s => ?_)
  simp only [em_bind]; rfl
@[bc] theorem more_cons (e : Expr) (es : Exprs) (l : V) (h : plainE e = true) :
    evalMore O n sc (.cons e es) l L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => thenE (some (O.opc .listAppend [l, v] cur s)) fun _ s =>
      evalMore O n sc es l L cur s := by
  rw [evalMore]
  · simp only [em_bind]
    refine congrArg (thenE _) (funext fun v => funext fun s => ?_)
    simp only [em_bind]; rfl
  · intro e' h'; subst h'; cases h
end

/-- `onList` with the contents of the cell. -/
def listOp (c : Option Cell) (i : Nat) (k : Nat → List V → Res St) (s : St) : Res St :=
  match c with
  | some (.list vs) => k i vs
  | _ => odd "list" s
@[bc] theorem listOp_list (vs : List V) (i : Nat) (k : Nat → List V → Res St) (s : St) :
    listOp (some (.list vs)) i k s = k i vs := rfl
@[bc] theorem onList_ref (i : Nat) (k : Nat → List V → Res St) (s : St) :
    onList (.obj (.ref i)) k s = listOp (s.cell i) i k s := rfl

attribute [bc] List.nil_append List.cons_append

end BCRun
