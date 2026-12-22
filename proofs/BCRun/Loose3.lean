import BCRun.CoreObj
import BCRun.Gens2
import BCRun.Run

set_option autoImplicit false

/-! `isinstance(x, bytes)` and `isinstance(x, (tuple, list))` for the arguments that the caller may give in any type. -/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
@[bc] theorem bytes_isBytes : [Cls.bytes].any Cls.bytes.under = true := rfl
@[bc] theorem foreign_isBytes : [Cls.bytes].any Cls.other.under = false := rfl
@[bc] theorem tuple_isSeq : [Cls.tuple, Cls.list].any Cls.tuple.under = true := rfl
@[bc] theorem foreign_isSeq : [Cls.tuple, Cls.list].any Cls.other.under = false := rfl

/-- The routes of a round. -/
def routesV (xs : List Host.Bytes) : V := .tup (xs.map bytesV)
/-- `RoundFrames(b"", routes)`, or `None`. -/
def roundV : Option (List Host.Bytes) → V
  | none => noneV
  | some xs => .obj (.inst .RoundFrames [bytesV [], routesV xs])
/-- `if ep.pending:` on both sides. -/
theorem pending_isEmpty {kvs : List (V × V)} {p : List (Nat × Host.Material)} (h : Pending kvs p) : kvs.isEmpty = p.isEmpty := by
  have := h.empty
  cases kvs <;> cases p <;> simp_all

theorem intV_sub {a b : Nat} (h : b ≤ a) : intV ((a : Int) - (b : Int)) = nat (a - b) := by
  rw [show (a : Int) - (b : Int) = ((a - b : Nat) : Int) by omega]; rfl

@[bc high] theorem isinstance_seq (C : Host.Crypto) (v : V) (s : St) :
    helper C .isinstance [v, .tup [.obj (.cls .tuple), .obj (.cls .list)]] s =
      (.ok (boolV ([Cls.tuple, Cls.list].any (clsOf s v).under)), s) := rfl

/-- `not isinstance(f, bytes)` for a frame. -/
def notBytes (v : V) : Bool := match v with | .lit (.bytes _) => false | _ => true

def frames_gen (C : Host.Crypto) (k : Nat) (s : St) (xs : List (Host.Loose Host.Bytes)) :
    GenOf C .Core_receive 0 [] k s (xs.map (looseV bytesV)) (fun v => boolV (notBytes v)) where
  tgt := .name n!"f"
  itr := .name n!"routes"
  elt := Core_receive_0_elt
  cx := Core_receive_0_around
  c := Core_receive_0_code
  same := Core_receive_0_same
  code := rfl
  sc := ⟨[dot0, n!"f"], [], [n!"self", n!"routes", n!"ep"], Core_receive_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"f" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    cases i <;> simp only [bc, Core_receive_0_elt, ht, notBytes, looseV, foreignV]

theorem any_notBytes (xs : List (Host.Loose Host.Bytes)) : (xs.map (looseV bytesV)).any notBytes = xs.any Host.Loose.bad := by
  rw [List.any_map]; congr 1; funext x; cases x <;> rfl

end BCRun
