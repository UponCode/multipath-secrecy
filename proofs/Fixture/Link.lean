import Fixture.FixAll
set_option autoImplicit false

/-!
The pointwise link between the host experiment and the real side of the game.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution Host.HashBridge Counting
open WC (mass Tape)

/-- For every key of the support and every tape of four epochs, the host experiment of the
fixed client (the translated controller run by the fixed driver from the provisioned pair)
finishes with a trace `xs`, the real side of `byteMachine` on the same key and tape returns
exactly what any test returns on the visible part of `xs`, and the issued identifiers are
distinct. This is `to_experiment` with its premise discharged by `fixture_all`. -/
theorem fixture_link (k : Full) (hk : k ∈ fullKeys) (cs : Tape (Coins 6 0) 4)
    (hcs : cs ∈ tapes 6 0 4) :
    ∃ t xs, experiment (withSeed Fixture.system.b (Host.Transfer.pack k)) (driver Fixture.system.d)
        (supply Fixture.system.order cs) = some (t,xs) ∧
      (∀ test : Log → Bool,
          (byteMachine Fixture.system.cfg Fixture.system.p Fixture.system.f test).run
        false k [] cs = test (visibleLog Fixture.system.d.right xs)) ∧
      ((batchesOf (xs.filterMap id)).flatMap (·.identifiers)).Nodup :=
  to_experiment Fixture.system k cs (fixture_all k hk cs hcs)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
