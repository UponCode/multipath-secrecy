import BCRun.Run
import BCRun.Controller
import BCRun.StatusUse

set_option autoImplicit false

/-! The arguments of the commands: values of any type stand for `Loose.other`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Loose Request serialOf)

section
variable {A : Type} (f : A → V)
@[bc] theorem looseV_val (a : A) : looseV f (.val a) = f a := rfl
@[bc] theorem looseV_other : looseV f .other = .obj .foreign := rfl
end
@[bc] theorem intV_cast (n : Nat) : intV (n : Int) = .lit (.int n) := rfl
@[bc] theorem intV_ofNat (n : Nat) : intV (.ofNat n) = .lit (.int n) := rfl
@[bc] theorem intV_neg (n : Nat) : intV (.negSucc n) = .obj (.neg n) := rfl
/-- Every integer has the type `int`. -/
theorem clsOf_int (s : St) (i : Int) : clsOf s (intV i) = .int := by cases i <;> rfl
@[bc] theorem eqTop_inst_none (s : St) (c : Cls) (as : List V) : eqTop s (.obj (.inst c as)) (.lit .none) = some false := by
  show eqV (.obj (.inst c as)) (.lit .none) = _
  unfold eqV; rfl
theorem requestV_val (r : Request) : requestV (.val r) = .obj (.inst .Request [looseV siteV r.pair, looseV namedV r.client,
    looseV namedV r.purpose, looseV intV r.epoch, looseV intV r.serial]) := rfl
theorem requestV_other : requestV .other = .obj .foreign := rfl

/-- The power of two literals. -/
@[bc] theorem opc_pow (C : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Crypto) (run : Runner) (f : Fn) (y : Yield)
    (cur : Option V) (s : St) (a b : Nat) :
    (prims C run f y).opc (.binary .pow false) [.lit (.int a), .lit (.int b)] cur s = (.ok (.lit (.int (a ^ b))), s) := rfl

section
variable (a : Bool)
@[bc] theorem is_val_tt : (Loose.val true).is true = true := rfl
@[bc] theorem is_val_ft : (Loose.val false).is true = false := rfl
@[bc] theorem is_val_tf : (Loose.val true).is false = false := rfl
@[bc] theorem is_val_ff : (Loose.val false).is false = true := rfl
@[bc] theorem is_other_bool : (Loose.other : Loose Bool).is a = false := by cases a <;> rfl
end

theorem positionV_val (p : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Position) : positionV (.val p) =
    .obj (.inst .StreamPosition [looseV labelV p.session, looseV intV p.generation, looseV intV p.name]) := rfl
theorem positionV_other : positionV .other = .obj .foreign := rfl

/-- A request that `_authorize` accepts. -/
structure Asked (req : Loose Request) (serial : Nat) : Prop where
  fields : ∃ p c u e, req = .val ⟨p, c, u, e, .val (serial : Int)⟩
  small : serial < 9223372036854775808

/-- `req.serial` of an accepted request. -/
theorem Asked.serial {req : Loose Request} (h : Asked req (serialOf req)) (s : St) :
    attrV n!"serial" (requestV req) s = (.ok (.lit (.int (serialOf req))), s) := by
  obtain ⟨p, c, u, e, hr⟩ := h.fields
  rw [hr]; rfl

/-- `type(x) is not str`. -/
def notStr (v : V) : Bool := match v with | .obj (.named _ _) => false | _ => true
@[bc] theorem notStr_named (b : Bool) (n : Nat) : notStr (.obj (.named b n)) = false := rfl
@[bc] theorem notStr_foreign : notStr (.obj .foreign) = true := rfl
@[bc] theorem eqV_int (i : Int) (n : Nat) : eqV (intV i) (.lit (.int n)) = some (decide (i = (n : Int))) := by
  cases i with
  | ofNat m => simp only [intV_ofNat, eqV_lit, constEq, Option.some.injEq]; simp; omega
  | negSucc m => simp only [intV_neg]; simp [eqV]
attribute [bc] List.any_cons List.any_nil
/-- An argument that should be a string. -/
theorem clsOf_text (x : Loose Nat) (b : Bool) (s : St) :
    decide (clsOf s (looseV (fun n => .obj (.named b n)) x) = .str) = !notStr (looseV (fun n => .obj (.named b n)) x) := by
  cases x <;> rfl

/-- Nothing of `r` has changed. -/
theorem Marked.same {r : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Ref}
    {w w' : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.World} (hs : w'.store r = w.store r)
    (hh : w'.handle r = w.handle r) : Marked r w w' :=
  ⟨fun x h => ⟨x.mark, hs.trans h⟩, ⟨_, hh⟩⟩

/-- The endpoint `r` has a store, and only its mark has changed. -/
structure Kept (r : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Ref)
    (w w' : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.World) : Prop where
  marked : Marked r w w'
  there : ∃ z, w.store r = some z

theorem Kept.handle {r : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Ref}
    {w w' : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.World} (k : Kept r w w') :
    ∃ m, w'.handle r = {w.handle r with mark := m} := k.marked.handle
/-- What holds of the device before holds of it after. -/
theorem Kept.dev {r : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Ref}
    {w w' : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.World} (k : Kept r w w')
    {P : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Device → Prop} (h : ∀ z, w.store r = some z → P z.dev) :
    ∀ z, w'.store r = some z → P z.dev := by
  obtain ⟨z0, h0⟩ := k.there
  intro z hz
  rw [k.marked.dev h0 hz]; exact h z0 h0

end BCRun
