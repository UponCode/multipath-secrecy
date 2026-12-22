import Lean
import Python.Enc
set_option autoImplicit false

/-! Rewriting rules for the semantics on encoded values. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

attribute [simp] raise_bind

theorem enc_nat_def (n : Nat) : (enc n : Val) = .int n := by simp [enc,encNat]

@[simp] theorem andThen_next (l : Locals) (g : Option Out) (k : Locals → Option Out → M Out) :
    (Out.next l g).andThen k = k l g := rfl
@[simp] theorem andThen_ret (v : Val) (k : Locals → Option Out → M Out) :
    (Out.ret v).andThen k = pure (.ret v) := rfl
@[simp] theorem andThen_pure (o : Out) : o.andThen (fun l g => pure (.next l g)) = pure o := by
  cases o <;> rfl
@[simp] theorem andThen_ite (c : Prop) (h : Decidable c) (a b : Out) (k : Locals → Option Out → M Out) :
    (@ite Out c h a b).andThen k = @ite (M Out) c h (a.andThen k) (b.andThen k) := by
  cases h <;> rfl

@[simp] theorem bindExc_none (loc : Locals) : bindExc loc none = loc := rfl
@[simp] theorem bindExc_some (loc : Locals) (x : String) :
    bindExc loc (some x) = loc.set x (.obj .other) := rfl
@[simp] theorem dropExc_next (x : String) (l : Locals) (g : Option Out) :
    Out.dropExc (some x) (.next l g) = .next (l.del x) g := rfl
@[simp] theorem dropExc_ret (x : Option String) (v : Val) : Out.dropExc x (.ret v) = .ret v := by
  cases x <;> rfl
@[simp] theorem dropExc_none (o : Out) : Out.dropExc none o = o := by cases o <;> rfl

@[simp] theorem value_next (l : Locals) (g : Option Out) : (Out.next l g).value = .none := rfl
@[simp] theorem value_ret (v : Val) : (Out.ret v).value = v := rfl
variable [Stop] in
@[simp] theorem gotM_some (l : Locals) (g : Out) : (Out.next l (some g)).gotM = pure g := rfl
variable [Stop] in
@[simp] theorem gotM_none (l : Locals) : (Out.next l none).gotM = raise := rfl
variable [Stop] in
@[simp] theorem gotM_ret (v : Val) : (Out.ret v).gotM = bad := rfl

@[simp] theorem truthy_bool (b : Bool) : (Val.bool b).truthy = b := rfl
@[simp] theorem enc_bool (b : Bool) : (enc b : Val) = .bool b := rfl
@[simp] theorem enc_ref (r : Ref) : (enc r : Val) = .obj (.ref r) := rfl
@[simp] theorem enc_bytes (b : Bytes) : (enc b : Val) = .bytes b := rfl
@[simp] theorem enc_list {α : Type} [Enc α] (xs : List α) :
    (@Enc.enc (List α) instEncList xs : Val) = .list (xs.map enc) := rfl
@[simp] theorem enc_none {α : Type} [Enc α] : (enc (none : Option α) : Val) = .none := rfl
@[simp] theorem enc_some {α : Type} [Enc α] (a : α) : (enc (some a) : Val) = enc a := rfl
@[simp] theorem enc_unit (u : Unit) : (enc u : Val) = .none := rfl
@[simp] theorem enc_unit_fun : (enc : Unit → Val) = fun _ => .none := rfl
@[simp] theorem enc_prod {α β : Type} [Enc α] [Enc β] (a : α) (b : β) :
    (enc (a, b) : Val) = .tuple [enc a, enc b] := rfl

variable [Stop] in
@[simp] theorem decM_enc_simp {α : Type} [Enc α] [Dec α] [Round α] (a : α) : decM (enc a) = pure a :=
  decM_enc a
variable [Stop] in
/-- A natural number read back as a Python integer. -/
@[simp] theorem decM_nat_int (n : Nat) : (decM (enc n) : M Int) = pure (n : Int) := by
  simp [decM,enc,encNat,Dec.dec]

variable [Stop] in
@[simp] theorem decM_list {α : Type} [Enc α] [Dec α] [Round α] (xs : List α) :
    (decM (.list (xs.map enc)) : M (List α)) = pure xs := decM_enc xs
variable [Stop] in
/-- A list of bytes with one more element appended, as `list.append` leaves it. -/
@[simp] theorem decM_list_snoc (xs : List Bytes) (x : Bytes) :
    (decM (.list (xs.map enc ++ [Val.bytes x])) : M (List Bytes)) = pure (xs ++ [x]) := by
  have := decM_enc (xs ++ [x])
  simpa [enc_list] using this

variable [Stop] in
@[simp] theorem decM_list_nil {α : Type} [Dec α] : (decM (.list []) : M (List α)) = pure [] := rfl
variable [Stop] in
@[simp] theorem decM_list_cons_bytes (b : Bytes) (vs : List Val) :
    (decM (.list (Val.bytes b :: vs)) : M (List Bytes)) =
      (List.cons b) <$> (decM (.list vs) : M (List Bytes)) := by
  simp only [decM,Dec.dec,List.mapM_cons]
  cases h : vs.mapM (Dec.dec (α := Bytes)) <;> simp [] <;> rfl

variable [Stop] in
@[simp] theorem decM_bool (b : Bool) : (decM (.bool b) : M Bool) = pure b := decM_enc b
variable [Stop] in
@[simp] theorem decM_ref (r : Ref) : (decM (.obj (.ref r)) : M Ref) = pure r := decM_enc r
variable [Stop] in
@[simp] theorem decM_bytes (b : Bytes) : (decM (.bytes b) : M Bytes) = pure b := decM_enc b

variable [Stop] in
@[simp] theorem cmp_lt (a b : Nat) : cmpSem .lt (enc a) (enc b) = pure (decide (a < b)) := by
  simp [enc_nat_def,cmpSem]
variable [Stop] in
@[simp] theorem cmp_le (a b : Nat) : cmpSem .le (enc a) (enc b) = pure (decide (a ≤ b)) := by
  simp [enc_nat_def,cmpSem]
variable [Stop] in
@[simp] theorem cmp_gt (a b : Nat) : cmpSem .gt (enc a) (enc b) = pure (decide (a > b)) := by
  simp [enc_nat_def,cmpSem]
variable [Stop] in
@[simp] theorem cmp_ge (a b : Nat) : cmpSem .ge (enc a) (enc b) = pure (decide (a ≥ b)) := by
  simp [enc_nat_def,cmpSem]
variable [Stop] in
@[simp] theorem cmp_eq (a b : Nat) : cmpSem .eq (enc a) (enc b) = pure (decide (a = b)) := by
  simp only [enc_nat_def,cmpSem,eqSem,Val.plain,Val.numBytes,Bool.and_self,Bool.not_false,↓reduceIte]
  exact congrArg pure (by by_cases h : a = b <;> simp [h] <;> omega)
variable [Stop] in
@[simp] theorem cmp_ne (a b : Nat) : cmpSem .ne (enc a) (enc b) = pure (decide (a ≠ b)) := by
  simp only [enc_nat_def,cmpSem,eqSem,Val.plain,Val.numBytes,Bool.and_self,Bool.not_false,↓reduceIte]
  exact congrArg pure (by by_cases h : a = b <;> simp [h] <;> omega)

variable [Stop] in
@[simp] theorem bin_add (a b : Nat) : binSem .add (enc a) (enc b) = pure (enc (a + b)) := by
  simp [enc_nat_def,binSem]
variable [Stop] in
@[simp] theorem bin_mul (a b : Nat) : binSem .mul (enc a) (enc b) = pure (enc (a * b)) := by
  simp [enc_nat_def,binSem]
variable [Stop] in
/-- Python subtraction is on integers; it is the natural subtraction when no borrow occurs. -/
@[simp] theorem bin_sub (a b : Nat) (h : b ≤ a) : binSem .sub (enc a) (enc b) = pure (enc (a - b)) := by
  simp only [enc_nat_def,binSem]
  exact congrArg (fun i => pure (Val.int i)) (by omega)

@[simp] theorem natCast_lt_zero (n : Nat) : ((n : Int) < 0) ↔ False :=
  ⟨fun h => absurd h (by omega), False.elim⟩

theorem slice_python (b : Bytes) (i j : Nat) :
    (b.drop (min i b.length)).take (min j b.length - min i b.length) = slice b i j := by
  unfold slice
  by_cases hi : b.length ≤ i
  · simp [List.drop_eq_nil_of_le hi, Nat.min_eq_right hi]
  · have hi' : min i b.length = i := Nat.min_eq_left (by omega)
    rw [hi']
    by_cases hj : b.length ≤ j
    · rw [Nat.min_eq_right hj, List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
    · rw [Nat.min_eq_left (by omega)]

variable [Stop] in
@[simp] theorem slice_nat (b : Bytes) (i j : Nat) :
    sliceSem (.bytes b) (enc i) (enc j) = pure (.bytes (slice b i j)) := by
  simp [sliceSem,sliceBound,enc_nat_def,slice_python]

variable [Stop] in
@[simp] theorem slice_from (b : Bytes) (i : Nat) :
    sliceSem (.bytes b) (enc i) .none = pure (.bytes (b.drop i)) := by
  have h := slice_python b i b.length
  rw [Nat.min_self] at h
  have h2 : slice b i b.length = b.drop i := List.take_of_length_le (by simp)
  simp [sliceSem,sliceBound,enc_nat_def,h,h2]

variable [Stop] in
@[simp] theorem slice_to (b : Bytes) (j : Nat) :
    sliceSem (.bytes b) .none (enc j) = pure (.bytes (slice b 0 j)) := by
  have := slice_python b 0 j
  simp at this
  simp [sliceSem,sliceBound,enc_nat_def,this]

@[simp] theorem truthy_nat (n : Nat) : (enc n : Val).truthy = (n != 0) := by
  simp only [enc_nat_def,Val.truthy]
  cases n with
  | zero => rfl
  | succ k => rfl

@[simp] theorem ite_pure_bool {α : Type} (c : Prop) (h : Decidable c) (a b : α) :
    (@ite (M α) c h (pure a) (pure b)) = pure (@ite α c h a b) := by
  cases h <;> rfl

@[simp] theorem ite_bind {α β : Type} (c : Prop) (h : Decidable c) (a b : M α) (f : α → M β) :
    ((@ite (M α) c h a b) >>= f) = @ite (M β) c h (a >>= f) (b >>= f) := by
  cases h <;> rfl

@[simp] theorem map_ite {α β : Type} (c : Prop) (h : Decidable c) (a b : M α) (f : α → β) :
    (f <$> (@ite (M α) c h a b)) = @ite (M β) c h (f <$> a) (f <$> b) := by
  cases h <;> rfl

/-- A test repeated inside its own branch is decided. -/
@[simp] theorem ite_ite_left {α : Type} (c : Prop) (h1 h2 : Decidable c) (x y z : α) :
    (@ite α c h1 (@ite α c h2 x y) z) = @ite α c h1 x z := by
  cases h1 <;> cases h2 <;> simp_all

@[simp] theorem ite_ite_right {α : Type} (c : Prop) (h1 h2 : Decidable c) (x y z : α) :
    (@ite α c h1 x (@ite α c h2 y z)) = @ite α c h1 x z := by
  cases h1 <;> cases h2 <;> simp_all

/-- A disjunctive test as nested tests, as the Python code writes it. -/
@[simp] theorem ite_or {α : Type} (p q : Prop) [Decidable p] [Decidable q] (h : Decidable (p ∨ q))
    (a b : α) : (@ite α (p ∨ q) h a b) = if p then a else if q then a else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem bind_ext {α β : Type} {x : M α} {f g : α → M β} (h : ∀ a, f a = g a) :
    (x >>= f) = (x >>= g) := by rw [funext h]

@[simp] theorem map_raise {α β : Type} (f : α → β) : (f <$> (raise : M α)) = raise := rfl

@[simp] theorem plain_nat (n : Nat) : (enc n : Val).plain = true := by
  simp [enc_nat_def]
variable [Stop] in
@[simp] theorem test_nat (n : Nat) : (enc n : Val).test = pure (enc n : Val).truthy := by
  rw [enc_nat_def,test_int]

/-- Equality of encoded values of a type whose encoding is injective and not `None`, and whose values
have a known `==`. -/
class EqEnc (α : Type) [Enc α] [DecidableEq α] : Prop where
  eq : ∀ a b : α, eqSem (enc a) (enc b) = decide (a = b)
  plain : ∀ a : α, (enc a : Val).plain = true
  mix : ∀ a b : α, Val.numBytes (enc a) (enc b) = false

instance : EqEnc Role := ⟨fun a b => by cases a <;> cases b <;> rfl,fun a => by cases a <;> rfl,fun a b => by cases a <;> cases b <;> rfl⟩
instance : EqEnc Bool := ⟨fun a b => by cases a <;> cases b <;> rfl,fun _ => rfl,fun a b => by cases a <;> cases b <;> rfl⟩
instance : EqEnc Ref := ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
instance : EqEnc Word := ⟨fun a b => by cases a <;> cases b <;> rfl,fun a => by cases a <;> rfl,fun a b => by cases a <;> cases b <;> rfl⟩
instance : EqEnc Bytes := ⟨fun a b => by
  show (a == b) = decide (a = b)
  by_cases h : a = b <;> simp [h],fun _ => rfl,fun _ _ => rfl⟩

variable [Stop] in
@[simp] theorem cmp_eq_enc {α : Type} [Enc α] [DecidableEq α] [EqEnc α] (a b : α) :
    cmpSem .eq (enc a) (enc b) = pure (decide (a = b)) := by
  simp only [cmpSem,EqEnc.plain a,EqEnc.plain b,EqEnc.mix a b,EqEnc.eq a b]
  simp
variable [Stop] in
@[simp] theorem cmp_ne_enc {α : Type} [Enc α] [DecidableEq α] [EqEnc α] (a b : α) :
    cmpSem .ne (enc a) (enc b) = pure (decide (a ≠ b)) := by
  simp only [cmpSem,EqEnc.plain a,EqEnc.plain b,EqEnc.mix a b,EqEnc.eq a b]
  simp

variable [Stop] in
/-- `x is None` and `x is not None` on an optional value whose present values are not `None`. -/
@[simp] theorem cmp_is_none_bytes (o : Option Bytes) :
    cmpSem .is_ (enc o) .none = pure o.isNone := by cases o <;> rfl
variable [Stop] in
@[simp] theorem cmp_isnot_none_bytes (o : Option Bytes) :
    cmpSem .isNot (enc o) .none = pure o.isSome := by cases o <;> rfl
variable [Stop] in
@[simp] theorem cmp_is_none_nat (o : Option Nat) :
    cmpSem .is_ (enc o) .none = pure o.isNone := by
  cases o <;> simp [enc,encNat,cmpSem,eqSem]
variable [Stop] in
@[simp] theorem cmp_isnot_none_nat (o : Option Nat) :
    cmpSem .isNot (enc o) .none = pure o.isSome := by
  cases o <;> simp [enc,encNat,cmpSem,eqSem]

end Py

open Lean Elab Tactic Meta in
/-- Case split on a local of type `Option _` or `Bool`; otherwise do nothing. -/
elab "py_cases " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← whnfR d.type
  if ty.isAppOfArity ``Option 1 || ty.isConstOf ``Bool then
    evalTactic (← `(tactic| cases $h:ident))

/-- Close an equality of two programs that agree up to tests and optional values: descend
through common binds and tests, splitting optional and boolean results. -/
syntax "py_close" : tactic
macro_rules
  | `(tactic| py_close) => `(tactic| first
      | rfl
      | (apply Py.bind_ext; intro a; py_cases a <;> (try simp) <;> py_close)
      | (split <;> (try simp [*]) <;> py_close)
      | skip)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
