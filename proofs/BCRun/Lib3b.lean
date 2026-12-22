import BCRun.Lib2

set_option autoImplicit false

/-! General lemmas that use the lemmas about labels. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Role Bytes long number)

@[bc] theorem number_label (n : Nat) : number (labelBytes n) = n := (labelBytes_spec n).1

/-- `n.to_bytes(8, "big")`. -/
theorem wordBytes_label (n : Nat) (h : n < 18446744073709551616) : wordBytes 8 n = labelBytes n := by
  unfold labelBytes; rw [ite_eq_left h]; rfl

attribute [bc] List.length_map

@[bc] theorem natsOf_map (ns : List Nat) : natsOf (ns.map nat) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    show (natsOf (ns.map nat)).map (n :: ·) = _
    rw [ih]; rfl

end BCRun
