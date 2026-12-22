import BCRun.Lib3

set_option autoImplicit false

/-! `oem_pilot.Material.from_raw`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Material)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def fromRaw_sc : Scope := ⟨[n!"cls", n!"raw", n!"block", n!"tag"], [], [], fromRaw_around.imports⟩

/-- `Material.from_raw(raw, block, tag)`: the same four parts, and an exception for a wrong length. It
changes nothing. -/
theorem raw_fromRaw (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (raw : Bytes) (block tag : Nat) :
    Ends q s.txns (Host.fromRaw raw block tag) w (supply s.env)
      (fun x v s' w' => v = materialV x ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 1) .fromRaw none y [clsV .Material, bytesV raw, nat block, nat tag] [] s) := by
  refine of_tree fromRaw_same C d .fromRaw none rfl y _ _ s fromRaw_sc
    [n!"cls", n!"raw", n!"block", n!"tag"] false 0 rfl rfl rfl rfl rfl rfl ?_
  ev [fromRaw_src, Src.eval, fromRaw_body, h]
  simp only [Host.fromRaw, tr]
  splits
  · exact .raises h hq (isExc _ _) .raise ⟨rfl, rfl⟩
  · exact .returns h hq (.pure _) ⟨by rw [slice_drop (i := block + 3 * tag) ‹_›], rfl, rfl⟩

end BCRun
