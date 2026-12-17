import Online
set_option autoImplicit false
set_option exponentiation.threshold 30000

/-!
# The size of the four-epoch bound

`fixture_bound` multiplies both scores by `fixtureScale w` and adds `fixtureSlack w` times the
number of key and tape pairs, at `w = (WC.words 512).length`. Divided by that factor and that
number, the scores become probabilities of `test` over a uniform key of `fullKeys` and a uniform
tape of four bundles: `H` for the host, `I` for the ideal side. Then `H ≤ I + ε` and
`I ≤ H + 2ε`, with `ε = fixtureSlack w / fixtureScale w`.

`fixture_charge` evaluates the charge of the fixed client, which gives
`ε = 4 (13/2^128 + 6/2^8704 + 8/2^512)`. `fixture_slack_small` states `2ε < 2^-121` in integers.
`fixture_support_pos` states that the number of pairs is positive.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Counting

/-- The number of key and tape pairs of four epochs is positive. -/
theorem fixture_support_pos : 0 < fullKeys.length * (tapes 6 0 4).length := by
  have aux (n : Nat) : 0 < 2^n := Nat.pow_pos (by decide)
  have t (w n : Nat) : 0 < (WC.tapes (WC.words w) n).length := by
    rw [WC.tapes_length,WC.words_length]
    exact Nat.pow_pos (aux w)
  have a : 0 < (randoms 6 0).length := by
    rw [randoms,pairs_length,pairs_length]
    exact Nat.mul_pos (t _ _) (Nat.mul_pos (t _ _) (t _ _))
  rw [tapes,WC.tapes_length]
  exact Nat.mul_pos full_pos (Nat.pow_pos a)

/-- The additive coefficient of `fixture_bound` at word count `w`. -/
def fixtureSlack (w : Nat) := 4 *
  ((2^128 * Retry.Renewal.R 1024 16 * w) * charge Fixture.system.cfg 6 0 +
  scale * (Retry.Renewal.R 1024 16 * w + 8*(2^128*Retry.Renewal.R 1024 16)))

/-- The factor of both scores in `fixture_bound` at word count `w`. -/
def fixtureScale (w : Nat) := scale * (2^128 * Retry.Renewal.R 1024 16 * w)

/-- `fixtureScale` written out, for rewriting. -/
theorem fixtureScale_def (w : Nat) :
    fixtureScale w = scale * (2^128 * Retry.Renewal.R 1024 16 * w) := rfl

/-- `fixtureSlack` written out, for rewriting. -/
theorem fixtureSlack_def (w : Nat) : fixtureSlack w = 4 *
    ((2^128 * Retry.Renewal.R 1024 16 * w) * charge Fixture.system.cfg 6 0 +
    scale * (Retry.Renewal.R 1024 16 * w + 8*(2^128*Retry.Renewal.R 1024 16))) := rfl

/-- The charge of one epoch of the fixed client: `12 R + 6 N` with `R = 2^8704`, `N = 2^128`. -/
theorem fixture_charge : charge Fixture.system.cfg 6 0 = 12 * 2^8704 + 6 * 2^128 := by
  decide +kernel

/-- The scale of the lifetime bounds: `N R = 2^128 * 2^8704`. -/
theorem fixture_scale : scale = 2^128 * 2^8704 := by
  decide +kernel

private def small (w : Nat) := 2 * fixtureSlack w * 2^121 < fixtureScale w

private theorem small_at : small (2^512) := by
  unfold small fixtureSlack fixtureScale
  decide +kernel

/-- Twice the additive coefficient, times `2^121`, is below the factor of the scores: `2ε < 2^-121`
for `ε = fixtureSlack w / fixtureScale w` at `w = (WC.words 512).length`. -/
theorem fixture_slack_small :
    2 * fixtureSlack (WC.words 512).length * 2^121 < fixtureScale (WC.words 512).length :=
  Eq.mpr (congrArg small (WC.words_length 512)) small_at

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
