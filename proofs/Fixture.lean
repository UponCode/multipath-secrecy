import Fixture.Status
import Fixture.NStatus

/-!
# The fixed client: four epochs and any admissible number of epochs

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

The same results for a pair provisioned with any admissible session cap `n` (`Fix.Adm n`), the
fixed client running all `n` epochs: `fixtureN_all`, `fixtureN_link`, `fixtureN_bound`
(`Fixture.NFinal`), `epoch_slack_small` and `fixtureN_support_pos`. `Fixture.NStatus` compares
`fixtureN_all` and `fixtureN_bound` at `n = 4` with the four-epoch results.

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
* `Fixture.NBase`, `Fixture.NClient`, `Fixture.NStep0` to `Fixture.NStep5`, `Fixture.NLast`,
  `Fixture.NBoot`, `Fixture.NChain`, `Fixture.NEpoch`, `Fixture.NEpochL`, `Fixture.NHost`: the
  client of `n` epochs and one set of step lemmas for a symbolic epoch, composed into every
  epoch (`Fix.hostRunN`).
* `Fixture.NGame`, `Fixture.NSim`, `Fixture.NFinal`: the game side, the simulation and the
  results for `n` epochs.
-/
