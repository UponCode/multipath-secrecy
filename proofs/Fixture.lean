import Fixture.Status

/-!
# Four epochs of the fixed client

The translated controller of `HostSource.lean`, driven by the fixed client
`Dispatch.Fixture.system` of `Online.lean`, compared with the game `byteMachine`. The main
results are in the namespace `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch`:

* `fixture_all` (`Fixture.FixAll`): `check` returns `true` for every key of `fullKeys` and every
  tape of four random bundles. This is the premise `ok` of `four_epochs`.
* `fixture_bound` (`Fixture.FixAll`): `four_epochs fixture_all`, the two-sided bound between
  `hostScore` and the ideal side of `byteMachine`.
* `fixture_four_epochs` (`Fixture.HostAll`): the same bound through `online_privacy` and the
  simulation `Fix.fixture_sim`, without `check`.
* `fixture_link` (`Fixture.Link`): for every key and tape of the support, the host experiment
  finishes, every test takes on its network log the value of the real side of `byteMachine`, and
  the issued identifiers are distinct.
* `fixture_slack_small` (`Fixture.Numbers`): twice the additive term of the bound, relative to the
  factor of the scores, is below `2^-121`.

`Fixture.Status` restates these results with their exact types.

## Proof map

* `Fixture.Eval`, `Fixture.EvalL`, `Fixture.Xor`, `Fixture.Slices`: evaluation of the translated
  controller by rewriting, and byte identities.
* `Fixture.Model`, `Fixture.Steps`, `Fixture.E0S` to `Fixture.E3S`: an abstract description of the
  host process (`Desc`, snapshots) and the frame for the places of later epochs (`FarC`).
* `Fixture.E0P0` to `Fixture.E3P5`, `Fixture.E0` to `Fixture.E3`, `Fixture.Bnd0` to
  `Fixture.Bnd2`, `Fixture.BootF`: the 92 commands of the four epochs, one step lemma per command,
  and the epoch boundaries.
* `Fixture.Outs`, `Fixture.Bridge`: the results that the host shows and their bytes.
* `Fixture.Game`, `Fixture.GameRun`, `Fixture.GamePlan`, `Fixture.GameEpoch`, `Fixture.GameOk`:
  one epoch of the game on the fixed client; the game never refuses its round.
* `Fixture.SimBase`, `Fixture.SimStep`, `Fixture.SimAll`, `Fixture.HostAll`: the invariant, the
  simulation and the bound through `online_privacy`.
* `Fixture.FixAll`, `Fixture.Link`: `check`, `four_epochs` and the pointwise link.
-/
