import BCRun.Came
import BCRun.WithCore

set_option autoImplicit false

/-! `Core.__init__` touches the store of its own endpoint only. -/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open BCRun
namespace Own
theorem closeHandle (r : Ref) : Aside r (closeHandle r) := by
  unfold Host.closeHandle; exact Aside.memory _ fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.closeHandle _)
theorem dropStaged (r p : Ref) : Aside r (dropStaged p) := by unfold Host.dropStaged; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.dropStaged _ _)
theorem sweep (r : Ref) : Aside r (Endpoint.sweep r) := by unfold Endpoint.sweep; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.sweep _)
theorem sessionLimits (r : Ref) : Aside r (Endpoint.sessionLimits r) := by unfold Endpoint.sessionLimits; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.sessionLimits _)
theorem reload (r : Ref) (a : Nat) (x : Nat × Bytes × Bytes) : Aside r (Endpoint.reload r a x) := by unfold Endpoint.reload; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.reload _ _ _)
theorem endpointOpen (r : Ref) (n : Nat) : Aside r (Endpoint.open r n) := by unfold Endpoint.open; asidely
macro_rules | `(tactic| aside_leaf) => `(tactic| with_reducible exact Own.endpointOpen _ _)
theorem coreOpen (r : Ref) (n : Nat) : Aside r (Core.open r n) := by unfold Core.open; asidely
end Own
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref OnlyAt)
theorem Ran.onlyAt {α : Type} {q : Prop} {t : HM α} {w w' : World} {r : Ref} (h : Ran q t w w')
    (a : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Aside r t) : OnlyAt r w w' := by
  obtain ⟨_, _, _, k⟩ := h
  exact k.onlyAt a
end BCRun
