import Fixture.Link
import Fixture.Numbers
set_option autoImplicit false

/-!
# Exact statements of the fixture results

Each `example` restates a result with its type written out, or compares its type by `rfl` with
the type of the theorem it comes from. The `#print axioms` commands put the axioms of the main
results into the build log; the module `Audit` checks every declaration of the project.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution Host.HashBridge Counting
open WC (Tape)

/-- `fixture_all` is the premise `ok` of `four_epochs`, written out. -/
example : ∀ k ∈ fullKeys, ∀ cs ∈ tapes 6 0 4,
    check Fixture.system (initial Fixture.system k) k cs = true := fixture_all

/-- `fixture_bound` has the type of `four_epochs fixture_all`. -/
example (test : Log → Bool) :
    type_of% (four_epochs fixture_all test) = type_of% (fixture_bound test) := rfl

/-- `fixture_four_epochs` has the conclusion of `four_epochs`, for any premise. -/
example (ok : ∀ k ∈ fullKeys, ∀ cs ∈ tapes 6 0 4,
      check Fixture.system (initial Fixture.system k) k cs = true) (test : Log → Bool) :
    type_of% (four_epochs ok test) = type_of% (fixture_four_epochs test) := rfl

/-- `fixture_link` is `to_experiment` for the fixed client, with its premise from
`fixture_all`. -/
example (k : Full) (hk : k ∈ fullKeys) (cs : Tape (Coins 6 0) 4) (hcs : cs ∈ tapes 6 0 4) :
    type_of% (fixture_link k hk cs hcs) =
      type_of% (to_experiment Fixture.system k cs (fixture_all k hk cs hcs)) := rfl

/-- `fixture_bound` in terms of `fixtureScale` and `fixtureSlack`. The comparison is by rewriting
with their definitions, so that no number of the bound has to be evaluated. -/
example (test : Log → Bool) :
    type_of% (fixture_bound test) =
      (fixtureScale (WC.words 512).length * hostScore Fixture.system 4 test ≤
        fixtureScale (WC.words 512).length *
          (byteMachine Fixture.system.cfg Fixture.system.p Fixture.system.f test).score 4 true [] +
        fixtureSlack (WC.words 512).length *
          (fullKeys.length * (WC.tapes (randoms 6 0) 4).length) ∧
      fixtureScale (WC.words 512).length *
          (byteMachine Fixture.system.cfg Fixture.system.p Fixture.system.f test).score 4 true [] ≤
        fixtureScale (WC.words 512).length * hostScore Fixture.system 4 test +
        fixtureSlack (WC.words 512).length *
          (fullKeys.length * (WC.tapes (randoms 6 0) 4).length) +
        fixtureSlack (WC.words 512).length *
          (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) := by
  rw [fixtureScale_def, fixtureSlack_def]

#print axioms fixture_all
#print axioms fixture_bound
#print axioms fixture_four_epochs
#print axioms fixture_link
#print axioms fixture_slack_small

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
