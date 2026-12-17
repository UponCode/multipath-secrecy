import Fixture.SimStep
set_option autoImplicit false

/-!
The first path to the bound: `online_privacy` with the simulation `fixture_sim`.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution Host.HashBridge Counting
open WC (mass Tape)
open Host.Fix (HostRun fixture_sim)

/-- The same scale as in `Online.lean`. -/
local notation "D" => (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)))

/-- The bound of `four_epochs`, obtained through `online_privacy`, provided each host epoch
behaves as `HostRun` states. -/
theorem four_epochs_of_run (run : ∀ e, e ≤ 3 → HostRun e)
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
  online_privacy Fixture.system (fixture_sim run) rfl Fixture.increasing 4 test

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
