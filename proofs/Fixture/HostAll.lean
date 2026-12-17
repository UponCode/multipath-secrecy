import Fixture.E0
import Fixture.E1
import Fixture.E2
import Fixture.E3
import Fixture.Bnd0
import Fixture.Bnd1
import Fixture.Bnd2
import Fixture.SimAll
set_option autoImplicit false

/-!
The four host epochs (`run0` to `run3`, `host_all`) and the bound of `four_epochs` for the fixed
client without the premise `ok` (`fixture_four_epochs`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

theorem run0 : HostRun 0 := by
  intro seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre d f
  obtain ⟨p',adv,d',f'⟩ := epoch0 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre d f
  exact ⟨p',adv.trans rfl,fun _ => bnd0 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p' d' f'⟩

theorem run1 : HostRun 1 := by
  intro seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre d f
  obtain ⟨p',adv,d',f'⟩ := epoch1 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre d f
  exact ⟨p',adv.trans rfl,fun _ => bnd1 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p' d' f'⟩

theorem run2 : HostRun 2 := by
  intro seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre d f
  obtain ⟨p',adv,d',f'⟩ := epoch2 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre d f
  exact ⟨p',adv.trans rfl,fun _ => bnd2 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p' d' f'⟩

theorem run3 : HostRun 3 := by
  intro seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre d f
  obtain ⟨p',adv,d',f'⟩ := epoch3 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre d f
  exact ⟨p',adv.trans rfl,fun h => absurd h (by decide)⟩

/-- Every host epoch of the fixed client behaves as `HostRun` states. -/
theorem host_all : ∀ e, e ≤ 3 → HostRun e
  | 0, _ => run0
  | 1, _ => run1
  | 2, _ => run2
  | 3, _ => run3
  | _+4, h => absurd h (by omega)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution Host.HashBridge Counting
open WC (mass Tape)

/-- The same scale as in `Online.lean`. -/
local notation "D" => (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)))

/-- The conclusion of `four_epochs` for the fixed client, without the premise `ok`: the host
side is the translated controller run by the fixed driver, the game side is `byteMachine`. -/
theorem fixture_four_epochs
    (test : Log → Bool) :
    D * hostScore Fixture.system 4 test ≤ D * (byteMachine Fixture.system.cfg Fixture.system.p Fixture.system.f test).score 4 true [] +
      (4 *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge Fixture.system.cfg 6 0 +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) ∧
    D * (byteMachine Fixture.system.cfg Fixture.system.p Fixture.system.f test).score 4 true [] ≤ D * hostScore Fixture.system 4 test +
      (4 *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge Fixture.system.cfg 6 0 +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) + (4 *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge Fixture.system.cfg 6 0 +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) :=
  four_epochs_of_run Host.Fix.host_all test

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
