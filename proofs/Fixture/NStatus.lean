import Fixture.NFinal
set_option autoImplicit false

/-!
# Status of the results for `n` epochs

Each `example` compares a result for `n` epochs with the four-epoch result at `n = 4`, or checks
the boundary of the admissible session caps. The `#print axioms` commands put the axioms of the
main results into the build log; the module `Audit` checks every declaration of the project.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution Counting
open WC (Tape)
open Host.Fix (Adm)

/-- The four-epoch fixture has an admissible session cap. -/
theorem adm_four : Adm 4 := by unfold Adm; decide

/-- At `n = 4`, `fixtureN_all 4` proves the statement of `fixture_all`. -/
example : ∀ k ∈ fullKeys, ∀ cs ∈ tapes 6 0 4,
    check Fixture.system (initial Fixture.system k) k cs = true := by
  rw [← Fixture.systemN_four]; exact fixtureN_all 4 adm_four

/-- At `n = 4`, `fixtureN_bound` has the type of `fixture_bound`. -/
example (test : Log → Bool) : type_of% (fixtureN_bound 4 adm_four test) =
    type_of% (fixture_bound test) := by
  rw [Fixture.systemN_four]

/-- The admissible session caps run from 1 to `(2^63 - 3) / 21`. -/
example : ¬ Adm 0 := by unfold Adm; decide
example : Adm 1 := by unfold Adm; decide
example : Adm 439208192231179800 := by unfold Adm; decide
example : ¬ Adm 439208192231179801 := by unfold Adm; decide

#print axioms fixtureN_all
#print axioms fixtureN_link
#print axioms fixtureN_bound
#print axioms epoch_slack_small
#print axioms fixtureN_support_pos

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
