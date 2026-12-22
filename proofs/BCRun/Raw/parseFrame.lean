import BCRun.Trans

set_option autoImplicit false

/-! `oem_pilot.parse_frame`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def parseFrame_sc : Scope := ⟨[n!"frame", n!"payload_size", n!"name"], [], [], parseFrame_around.imports⟩

/-- The code object of `parse_frame` on a byte string and a number returns what the translation
returns, and raises where it raises. It changes nothing. -/
theorem raw_parseFrame (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (b : Bytes) (k : Nat) :
    Ends q s.txns (Host.parseFrame b k) w (supply s.env)
      (fun x v s' w' => v = .tup [nat x.1, bytesV x.2] ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 1) .parseFrame none y [bytesV b, nat k] [] s) := by
  refine of_tree parseFrame_same C d .parseFrame none rfl y _ _ s parseFrame_sc
    [n!"frame", n!"payload_size"] false 0 rfl rfl rfl rfl rfl rfl ?_
  ev [parseFrame_src, Src.eval, parseFrame_body, h]
  unfold Host.parseFrame
  refine .ite (fun c => ?_) (fun c => ?_)
  · go
    exact .raises h hq (isExc _ _) .raise ⟨rfl, rfl⟩
  · go
    refine .ite (fun c1 => ?_) (fun c1 => ?_)
    · go
      exact .raises h hq (isExc _ _) .raise ⟨rfl, rfl⟩
    · go
      exact .returns h hq (.pure _) ⟨rfl, rfl, rfl⟩

end BCRun
