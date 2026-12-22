import BCRun.Lib2
import HostDevice

set_option autoImplicit false

/-!
The decision functions of `stream_rules.py` as the machine has them (`receiveAction`, `answerAction`) and as the
translation has them (`rule` of a decision tree).

Python subtracts in the integers, the translation in the natural numbers: `left` can be negative only in a store that
says more uses than it allows, and both give the same decision then.
-/
namespace BCRun
open PyBC hiding cleanup
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (rule Bytes)
open Retry.Renewal.Onward.Lifetime.Transition.Stream (Dispatch.answerDecisionTree Dispatch.receiveDecisionTree)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

@[bc] theorem intOf_intV (z : Int) : intOf (intV z) = some z := by
  rcases z with n | n <;> rfl

attribute [bc_proc] Nat.reduceLeDiff Nat.reduceLT Nat.reduceEqDiff

attribute [bc] List.getD_cons_zero List.getD_cons_succ
attribute [bc] ge_iff_le Option.any_none Option.any_some Option.isSome_none Option.isSome_some

/-- The count is used up. -/
theorem answer_off {cap ans : Nat} (h : ¬ans < cap) (a b : Int) : answerAction (cap - ans) a b = 0 := by
  unfold answerAction; rw [ite_eq_right (by omega)]
theorem answer_on {cap ans : Nat} (h : ans < cap) (a b : Bool) :
    answerAction (cap - ans) a.toNat b.toNat = if a then (if b then 3 else 2) else 1 := by
  unfold answerAction; rw [ite_eq_left (by omega)]; cases a <;> cases b <;> rfl
theorem answer_first {cap ans : Nat} (h : ans < cap) (b : Int) : answerAction (cap - ans) ((0 : Nat) : Int) b = 1 := by
  unfold answerAction; rw [ite_eq_left (by omega)]; rfl

theorem rule_answer_off {cap ans : Nat} (h : ¬ans < cap) : rule Dispatch.answerDecisionTree (cap - ans) 0 0 0 0 = 0 := by
  have := Host.answer_rule (cap - ans) false false
  rwa [ite_eq_left (by omega)] at this
theorem rule_answer_first {cap ans : Nat} (h : ans < cap) : rule Dispatch.answerDecisionTree (cap - ans) 0 0 0 0 = 1 := by
  have := Host.answer_rule (cap - ans) false false
  rw [ite_eq_right (by omega)] at this
  exact this
theorem rule_answer_on {cap ans : Nat} (h : ans < cap) (a b : Bool) :
    rule Dispatch.answerDecisionTree (cap - ans) a.toNat b.toNat 0 0 = if a then (if b then 3 else 2) else 1 := by
  rw [Host.answer_rule, ite_eq_right (by omega)]

theorem receive_off {cap n : Nat} (h : ¬n < cap) (a c d e : Int) : receiveAction a (cap - n) c d e = 0 := by
  unfold receiveAction; rw [ite_eq_right (by omega)]
theorem receive_on {cap n : Nat} (h : n < cap) (floor name : Nat) (m t : Bool) :
    receiveAction floor (cap - n) name m.toNat t.toNat =
      if name ≤ floor ∨ m = false then 1 else if t then 3 else 2 := by
  unfold receiveAction; rw [ite_eq_left (by omega)]
  by_cases f : name ≤ floor
  · rw [ite_eq_right (by omega), ite_eq_left (.inl f)]
  · rw [ite_eq_left (by omega)]
    cases m <;> cases t <;> simp [f]
/-- The first question: may anything be received under this name? -/
theorem receive_first {cap n : Nat} (h : n < cap) (floor name : Nat) :
    receiveAction floor (cap - n) name ((1 : Nat) : Int) ((1 : Nat) : Int) = if name ≤ floor then 1 else 3 := by
  have := receive_on h floor name true true
  simpa using this
theorem rule_receive_off {cap n : Nat} (h : ¬n < cap) (floor name : Nat) :
    rule Dispatch.receiveDecisionTree floor (cap - n) name 1 1 = 0 := by
  have := Host.receive_rule floor (cap - n) name true true
  rwa [ite_eq_left (by omega)] at this
theorem rule_receive_on {cap n : Nat} (h : n < cap) (floor name : Nat) (m t : Bool) :
    rule Dispatch.receiveDecisionTree floor (cap - n) name m.toNat t.toNat =
      if name ≤ floor ∨ m = false then 1 else if t then 3 else 2 := by
  rw [Host.receive_rule, ite_eq_right (by omega)]
theorem rule_receive_first {cap n : Nat} (h : n < cap) (floor name : Nat) :
    rule Dispatch.receiveDecisionTree floor (cap - n) name 1 1 = if name ≤ floor then 1 else 3 := by
  have := rule_receive_on h floor name true true
  simpa using this

/-- `a + b` of byte strings. -/
@[bc] theorem catText_encB (a b : Bytes) : catText (encB a) (encB b) = encB (a ++ b) := by
  unfold catText; rw [decB_encB, decB_encB]
@[bc] theorem decB_one : decB 1 = [] := rfl

/-- The tag of a round, with its two tests one after the other. -/
@[bc] theorem tagV_round (C : Host.Crypto) (key pad x : Bytes) (s : St) :
    tagV C key 1088 16 pad x s =
      if pad.length = 16 then
        if x.length = 1088 then (.ok (bytesV (C.roundTag key pad x)), s) else throwC .ValueError s
      else throwC .ValueError s := by
  unfold tagV
  by_cases a : pad.length = 16 <;> by_cases b : x.length = 1088 <;> simp [a, b]

/-- The paths of a store and of its anchor, as a row has them. -/
@[bc] theorem places_same {σ : Type} (p : Host.Ref) (k : Host.Ref → Ans σ) :
    Ans.places (.obj (.pathStr (.store p false))) (.obj (.pathStr (.anchor p false))) k = k p := by
  unfold Ans.places; exact ite_eq_left rfl

/-! ### The record of a transition -/

/-- `recordV` by the record of the store. -/
def recordOf (o : Option Host.Handover) (s : St) : Res St :=
  match o with
  | none => (.ok noneV, s)
  | some h => new (dictV
      [(n!"role", strV (if h.issuer then n!"issuer" else n!"taker")), (n!"new_session", labelV h.next),
       (n!"identifiers", .obj .unknown), (n!"document", bytesV h.document), (n!"digest", .obj .unknown),
       (n!"new_store", pathV (.store h.place false)), (n!"new_anchor", pathV (.anchor h.place false))]) s
@[bc] theorem recordV_eq (x : Host.Store) (s : St) : recordV x s = recordOf x.dev.record s := by
  unfold recordV recordOf; cases x.dev.record <;> rfl
@[bc] theorem recordOf_none (s : St) : recordOf none s = (.ok noneV, s) := rfl
@[bc] theorem recordOf_some (h : Host.Handover) (s : St) : recordOf (some h) s =
    (.ok (.obj (.ref s.next)), s.alloc (dictV
      [(n!"role", strV (if h.issuer then n!"issuer" else n!"taker")), (n!"new_session", labelV h.next),
       (n!"identifiers", .obj .unknown), (n!"document", bytesV h.document), (n!"digest", .obj .unknown),
       (n!"new_store", pathV (.store h.place false)), (n!"new_anchor", pathV (.anchor h.place false))])) := rfl
attribute [bc] placeRow dictV profileName List.map_cons List.map_nil

@[bc] theorem eqV_path (a b : Place) : eqV (.obj (.path a)) (.obj (.path b)) = some (decide (a = b)) := by
  unfold eqV; rfl

/-! ### Set displays -/

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)
/-- A set display with a star. -/
def setOther (es : Exprs) : RE V := (evalE O n sc (.set es)).val L cur s
@[bc] theorem val_set (es : Exprs) : (evalE O n sc (.set es)).val L cur s =
    if es.hasStar then setOther O n sc L cur s es
    else thenE (evalEs O n sc es L cur s) fun vs s => some (O.opc .set vs cur s) := by
  by_cases h : es.hasStar = true
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    simp only [evalE, EvE.of, h, Bool.false_eq_true, ite_false, em_bind]
    eta
end

/-- One element is compared with the elements before it. -/
def distinctStep (r : Option Bool) (v : V) (acc vs : List V) : Option (List V) :=
  match r with
  | some true => distinct acc vs
  | some false => distinct (acc ++ [v]) vs
  | none => none
@[bc] theorem distinct_nil (acc : List V) : distinct acc [] = some acc := rfl
@[bc] theorem distinct_cons (acc : List V) (v : V) (vs : List V) :
    distinct acc (v :: vs) = distinctStep (memV v acc) v acc vs := rfl
@[bc] theorem distinctStep_new (v : V) (acc vs : List V) :
    distinctStep (some false) v acc vs = distinct (acc ++ [v]) vs := rfl
@[bc] theorem distinctStep_old (v : V) (acc vs : List V) : distinctStep (some true) v acc vs = distinct acc vs := rfl
attribute [bc] List.nil_append List.cons_append

/-- `andThen` after its first operation. -/
def andNext (r : Res St) (b : St → Res St) : Res St :=
  match r with
  | (.ok _, s) => b s
  | r => r
@[bc] theorem andThen_eq (a b : St → Res St) (s : St) : andThen a b s = andNext (a s) b := rfl
@[bc] theorem andNext_ok (v : V) (s : St) (b : St → Res St) : andNext (.ok v, s) b = b s := rfl
@[bc] theorem andNext_error (v : V) (s : St) (b : St → Res St) : andNext (.error v, s) b = (.error v, s) := rfl

@[bc] theorem eqTop_roles (s : St) (a b : Host.Role) : eqTop s (roleV a) (roleV b) = some (decide (a = b)) := by
  cases a <;> cases b <;> simp only [roleV, strV, eqTop, eqV_lit, constEq] <;> rfl

end BCRun
