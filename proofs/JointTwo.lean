import FreshMade

set_option autoImplicit false

/-!
# Issued keys in two sessions of the joint game (stage M60)

`Fresh.joint_spare` compares the issued keys with random strings in the last session of the
joint game `Joint.veilJ`: the adversary chooses the routes to read according to what has
already been read, brings late answers to the sender and records what was read. Here is the
same comparison for two sessions, in the first of which the blocks are composed by the device
and which is followed by a rollover. The assembly is the same as in `Handout.lean`
(`Handout.SpareTwo`, `two_plain`, `two_share`), but the rollover step of the game without a late
answer is replaced by the step of the joint game `Mark.wait_joint_made`, and the last session by
the bound `Mark.wait_joint_carry_sec`. The rollover step applies only to value sets without
tickets. For the other sets there is no comparison: their fraction is bounded by the number of
variants, and the bound includes the addition `t1 · k / 2^d` (`k` is the number of tickets,
`d = 8(s+1)`); for this, a bound on the number of variants of the joint game is proved here
(`veilJ_le`).
The comparison world is written both as an average over the value sets of the spare blocks and
as an explicit game of two sessions (`jointAsk`), as in `FreshMade.lean`.

## What is proved

* `veilJ_le`, `jointMade_le`, `jointGame_le`: the count of the joint game is at most the number
  of variants multiplied by the payoff bound. There are no conditions on the stream, the marks
  or the strategy.
* `veilJ_mass`, `veilJ_cells`: the count of the joint game is linear in the leaf payoff and in
  both continuations.
* `jointNext`, `jointTwo`: two sessions of the joint game: the first is `Joint.jointMade` on a
  stream with spare blocks, the second is the last session of the joint game, which starts in
  a leaf of the first after the rollover.
* `next_two_tilt`: the last session with spare blocks: the bound `Mark.wait_joint_carry_sec`
  for the streams `codesB0 ++ zeros` and `codesB1 ++ ys` in both directions.
* `joint_spare_two`: the pair `Handout.SpareTwo`. For each set without tickets in the first
  session and any set in the second, the two worlds are bounded against each other by the number
  `2 · (19r + 3q) + ((19r₂ + 3q₂ + 4 · (p₂ + 3r₂)) + γ) + 2 · (5r + q) + 2 · (6r + q) +
  2 · (p + 3r) + 2 · (p + 3r)`, that is, with the addition `4 · (p + 3r)` for the late answers
  of the first session. The count of both worlds is at most the number of variants for any
  values of the required length.
* `pilot3_joint_two`: for `IC-PILOT-3`: this pair with the number
  `60r + 10q + 19r₂ + 3q₂ + 1 + 4 · (p + 3r) + 4 · (8 + 3r₂)`, where `8` is the number `p₂` of
  shared masks of the second session that the profile sets, and, when the fraction of tickets
  among all blocks is at most `2^-64`, a comparison with the values on all blocks: the "yes"
  fractions differ by at most
  `(60r + 10q + 19r₂ + 3q₂ + 1 + 4 · (p + 3r) + 4 · (8 + 3r₂) + t1) / 2^64` in both
  directions. The comparison with the sets without tickets is `Handout.two_plain` applied to the
  first statement.
* `freeX_annotate`, `askJ_text`: the annotation carries over the condition `Fresh.FreeX`; the
  equality `Fresh.askJ_spares` for any block selection rule with spare places.
* `jointNextAsk`, `jleaf_sum`, `jointAsk`, `joint_world_two`, `joint_two_tilt`: the explicit game
  of two sessions of the joint game: in the first session the `k`-th request for a spare place
  consumes the `k`-th string of the list `ys1`, in the second, of the list `ys2`. The sum over
  the sets of spare blocks of both sessions of the counts `jointTwo`, added up over the secrets
  of the first session (`secSum`), equals exactly the sum over the lists of strings of the counts
  `jointAsk`, and the comparisons `Handout.AllTilt` with the average and with the explicit game
  are equivalent.
* `pilot3_joint_two_ask`: the second statement of `pilot3_joint_two` against the explicit game,
  with the same number.
* `jointBadLast`, `jointBadTwo`, `joint_two_bad`, `pilot3_joint_two_bad`: the bad outcome of two
  sessions of the joint game with key issue: the fraction of variants in which the bad outcome
  occurred in the first or in the second session is at most
  `(2 · (19r + 3q) + ((11r₂ + 2q₂ + 2 · (p₂ + 3r₂)) + γ) + 2 · (5r + q) + 2 · (6r + q) +
  (p + 3r) + (p + 3r)) / 2^(w+1)`, and for `IC-PILOT-3`
  `(60r + 10q + 11r₂ + 2q₂ + 1 + 2 · (p + 3r) + 2 · (8 + 3r₂)) / 2^64`. This is
  `Handout.made_two_bad` with the rollover step `Mark.wait_joint_made_bad` and the last session
  `Mark.wait_joint_last_bad`. The payoffs `D`, `D2` after a matching late answer are parameters
  within bounds: a matching late answer is included in the bad outcome to the extent that they
  count it.
* `freeX_example`: the condition `FreeX` is non-empty and carries over to an annotated strategy,
  including one with a ticket mark before the request. There is no numerical example for
  `jointNext`, `jointTwo`, `jointNextAsk`, `jointAsk`, `jointBadLast` and `jointBadTwo`: the
  games of two sessions are defined for blocks of a whole number of bytes and the Toeplitz hash.

## Assumptions

For `joint_spare_two` and the explicit game. For the first session, the assumptions of
`Mark.wait_joint_made`: in each sending the strategy reads at most `m` routes out of `m + 1`
(`XPlan.Incomplete`; the number of reads itself is set in the step `start` before the first read,
which is how the type `Routes.XPlan` is built); it does not request blocks beyond the request
places (`XPlan.SkipsFrom`), makes no deliveries under the numbers `R` and `R + 1`
(`XPlan.Reserved`) and does not place a step `confirm i` after a step `early i`
(`Joint.XTame`); the payoffs are bounded, and the continuations `C` and `D` do not read the rest
of the strategy or the attempts in flight (`Routes.Flat`); the assumptions of `Late.late_made`
on the device, the layout and the streams. The ticket marks (`link0`, `link1`, `tkIn`) refer to
the streams without spare blocks; the zero block is not a ticket (`hz`). For the second session,
the assumptions of `Mark.wait_joint_carry_sec` for each log of the first session and each
receipt: `XPlan.Incomplete`, `Joint.XTame`, the payoffs after the stop are bounded by the number
`M` and do not read the rest of the strategy or the attempts in flight. The streams of each
session without spare blocks have one length.

The log of the first session that the strategy, the verdict and the continuations of the second
session receive is the log after the rollover (`Rollover.rollLeaf`): the round observations are
erased from it, and the second session sees what the adversary read in the first session only
through the records that its own strategy made (`Joint.recordX`). This is how the definition
`Rollover.rollLeaf` sets it (it hands the second session the log `Veil.strip`), as in
`Handout.lean`. For the explicit game there is additionally `Fresh.FreeX` for the strategy of
the first session and for each strategy of the second: each spare place is requested at most
once on each path, the number is crossed out even after a request that issued nothing; the other
numbers are arbitrary.

For `joint_two_bad` the assumptions are different. For the first session, the assumptions of
`Mark.wait_joint_made_bad`: the same assumptions on the strategy and on the device and layout
(`Late.late_made`) as above; `tkIn` and `hz` as above, `sk` is counted from the length of the
stream with spare blocks; one condition `link` for the stream without spare blocks; the payoff
`D` after a matching late answer is bounded by the number of variants of the second session
`veilSize^e₂` and does not read the rest of the strategy or the attempts in flight. For the
second, the assumptions of `Mark.wait_joint_last_bad` for each log of the first session and each
receipt: `XPlan.Incomplete`, `Joint.XTame`, the payoff `D2` is at most one and `Routes.Flat`.
The stream of the second session is any function of the log after the rollover and the receipt;
there are no assumptions on it.

The explicit game is not free of the key, as in `Ask.lean`: the sender's record of the
ciphertext is a string shifted by the pad part of the piece; the receiver, having opened the
delivered packet with its own copy, puts it into the history, and a rollover rule that reads the
history may fire depending on the piece. The addition `t1 / 2^64` in the average bounds from
above the fraction of sets with a ticket in the place of a spare block; that in the explicit
game it bounds the fraction of strings whose shift is a ticket is a reading, not a theorem.

## What is not here

* Chains of three or more sessions as one theorem for the joint game: it is in the module
  `JointChain.lean` (stage M62).
* A rollover step for the game on a stream (without device tickets) in the joint game: it is in
  the module `JointChain.lean` (stage M62).
* An explicit game for comparison with value sets without tickets (`Handout.two_plain`): the
  explicit game `jointAsk` is given for the comparison with the values on all blocks. If there
  are tickets, the first part of the packet under a spare block in the comparison world without
  tickets depends on the piece; that there is no game with a string independent of the piece for
  this comparison is an argument, not stated as a theorem. An example with small parameters is
  `JointChain.spy2_plain_not_fresh`, `quiet2_plain_fresh` (stage M62): in the example the
  identity is violated by a strategy that reads all the channels, and satisfied by a strategy
  that does not read a channel; the argument is not confirmed by them, the question is open.
* Everything that is named in the "What is not here" sections of the modules `Handout.lean`,
  `Joint.lean`, `Mark.lean`, `Fresh.lean` and `FreshMade.lean`, except the items on the
  comparison of issued keys in a session with a rollover for the joint game (`Fresh.lean`) and
  for the joint game in general (`Joint.lean`): for two sessions, the first of which is a device
  game with a rollover, this module closes them. The item of `Handout.lean` "there is nothing
  new in the bad-outcome bound" is not entirely true here: in the joint game the payoff after a
  matching late answer is new.

The bounds refer to the model, not to the code of the bench.
-/

namespace Retry
namespace JointTwo

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr cellsSum_mass cellsSum_len cellsSum_append cellsSum_at cellsSum_const
  cellsSum_scale)
open Retry.Data
open Retry.Resume
open Retry.Defer (takeA takeFly)
open Retry.Publish
open Retry.Fidelity (Watch Common)
open Retry.LateAck (without)
open Retry.Await (mayStart inAir awaits confTest onHist)
open Retry.Veil
open Retry.Conceal
open Retry.Carry
open Retry.Supply
open Retry.Stage
open Retry.Chain
open Retry.Transfer
open Retry.Rule
open Retry.Ticket
open Retry.Rollover
open Retry.ChainBad
open Retry.Late
open Retry.LateAcc
open Retry.Routes
open Retry.Settle
open Retry.Known
open Retry.Joint
open Retry.Mark
open Retry.Spare (link_app zeros_len zeros_plain leaf_le ticketCount)
open Retry.Handout (SpareTwo AllTilt two_share two_plain PlainTilt)
open Retry.Fresh (spareText FreeX askJ askJ_exact askJ_spares)
open Retry.FreshMade (madeBase made_spare)
open Retry.FreshTwo (twoLeaf cells3_swap)
open Retry.Ask (setAll setAll_range)

/-! ## The number of variants of the joint game -/

section Bound

variable {K : Type} {d v w c m : Nat}

/-- The count of the joint game is at most the number of variants multiplied by `B`, if the
leaf payoff is at most `B` per variant and the continuations `Cf` and `Mf` are bounded by the
number `B`. The block selection rule is arbitrary. -/
theorem veilJ_le (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist,
      Lf e s air lost g st hist ≤ B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
    (hC : Bounded B Cf) (hM : Bounded B Mf) (k : K) :
    ∀ {e r q : Nat} (P : XPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c),
      veilJ hash h txt Lf Cf Mf k s mm air lost g st hist P pool fl pa mu pb ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _, _, _, _ => hL _ s air lost g st hist
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    refine feed_le _ _ _ _ (fun x => ?_)
      (veilJ_le hash h txt B Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st hist pool fl
        pa mu pb)
    split
    · exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st hist
        pool fl pa mu pb
    · exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k _ s mm air lost g _ hist pool fl pa mu pb
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k _ s mm air lost g _ _ pool fl pa mu pb
  | _, _, _, .start (e := e) i n rule next refused, s, mm, air, lost, g, st, hist, pool, fl,
      pa, mu, pb => by
    simp only [veilJ]
    split
    · refine feed_le _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine Nat.le_trans (mass_mono _ (fun P => mass_mono _ (fun sm =>
        veilJ_le hash h txt B Lf Cf Mf hL hC hM k _ s mm (i :: air) lost g st hist _ _ pa
          _ pb))) ?_
      rw [mass_const, mass_const, WC.tapes_length, WC.tapes_length, WC.words_length,
        WC.words_length]
      show (2^(((d + v) + c) + (w + w)))^(m+1) * ((2^w)^m *
          (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)) ≤
        B * ((veilSize (((d + v) + c) + (w + w)) w m)^e *
          ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^m))
      exact Nat.le_of_eq (by ac_rfl)
    · exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k refused s mm air lost g st hist pool fl
        pa mu pb
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu, pb => by
    simp only [veilJ]
    split
    · refine feed_le _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k _ _ _ _ _ _ _ hist _ _ _ _ _
    · exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k absent s mm air lost g st hist pool fl
        pa mu pb
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    split
    · refine feed_le _ _ _ _ (fun f => ?_)
        (veilJ_le hash h txt B Lf Cf Mf hL hC hM k next s mm air (i :: lost) g st hist pool fl
          pa mu pb)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist _ pool fl
      · exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k next s mm air (i :: lost) g st hist
          pool fl pa mu pb
    · refine feed_le _ _ _ _ (fun y => ?_) ?_
      · split
        · exact hM _ _ _ (.early i z) k s mm air lost g st hist _ pool fl
        · refine feed_le _ _ _ _ (fun x => ?_)
            (veilJ_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist pool fl pa
              mu _)
          split
          · exact hM _ _ _ (.early i z) k s mm air lost g st hist _ pool fl
          · exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist pool
              fl _ mu _
      · refine feed_le _ _ _ _ (fun x => ?_)
          (veilJ_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist pool fl pa mu
            pb)
        split
        · exact hM _ _ _ (.early i z) k s mm air lost g st hist _ pool fl
        · exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist pool fl
            _ mu pb
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    exact feed_le _ _ _ _
      (fun ok => veilJ_le hash h txt B Lf Cf Mf hL hC hM k _ _ mm air lost _ st hist pool fl
        pa mu pb)
      (veilJ_le hash h txt B Lf Cf Mf hL hC hM k (next false) s mm air lost g st hist pool fl
        pa mu pb)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air air g st hist pool fl [] mu
      []
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    exact veilJ_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist pool fl pa mu
      pb
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    exact trySolo_le _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist _ pool fl)
      (fun rest => veilJ_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist rest
        fl pa mu pb)

end Bound

/-! ## Linearity of the joint game in the payoffs -/

section Linear

variable {K : Type} {d v w c m : Nat}

/-- The count of the joint game is linear in the leaf payoff and in both continuations: the sum
of the counts over the list `xs` equals the count of the game with the sums of the payoffs
(`Supply.sumLeaf`, `sumCont`). -/
theorem veilJ_mass {X : Type} (xs : List X)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (L : X → LeafPay d v w c m) (C Mc : X → Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : XPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c),
      mass xs (fun x => veilJ hash h txt (L x) (C x) (Mc x) k s mm air lost g st hist P pool fl
          pa mu pb) =
        veilJ hash h txt (sumLeaf xs L) (sumCont xs C) (sumCont xs Mc) k s mm air lost g st hist
          P pool fl pa mu pb
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    refine (Supply.mass_feed xs _ _ _).trans ?_
    refine feed_congr _ (fun x' => ?_)
      (veilJ_mass xs hash h txt L C Mc k (next (0, 0)) s mm air lost g st hist pool fl pa mu pb)
    refine (Supply.mass_ite xs _ _ _).trans ?_
    split
    · exact veilJ_mass xs hash h txt L C Mc k (next (0, 0)) s mm air lost g st hist pool fl pa
        mu pb
    · exact veilJ_mass xs hash h txt L C Mc k _ s mm air lost g _ hist pool fl pa mu pb
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    exact veilJ_mass xs hash h txt L C Mc k _ s mm air lost g _ _ pool fl pa mu pb
  | _, _, _, .start i n rule next refused, s, mm, air, lost, g, st, hist, pool, fl, pa, mu,
      pb => by
    simp only [veilJ]
    refine (Supply.mass_ite xs _ _ _).trans ?_
    split
    · refine (Supply.mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun a => ?_) (Supply.mass_zero xs)
      refine (mass_swap xs _ _).trans ?_
      refine mass_congr _ (fun P => ?_)
      refine (mass_swap xs _ _).trans ?_
      refine mass_congr _ (fun sm => ?_)
      exact veilJ_mass xs hash h txt L C Mc k _ s mm (i :: air) lost g st hist _ _ pa _ pb
    · exact veilJ_mass xs hash h txt L C Mc k refused s mm air lost g st hist pool fl pa mu pb
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu, pb => by
    simp only [veilJ]
    refine (Supply.mass_ite xs _ _ _).trans ?_
    split
    · refine (Supply.mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun f => ?_) (Supply.mass_zero xs)
      exact veilJ_mass xs hash h txt L C Mc k _ _ _ _ _ _ _ hist _ _ _ _ _
    · exact veilJ_mass xs hash h txt L C Mc k absent s mm air lost g st hist pool fl pa mu pb
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    refine (Supply.mass_ite xs _ _ _).trans ?_
    split
    · refine (Supply.mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun f => ?_)
        (veilJ_mass xs hash h txt L C Mc k next s mm air (i :: lost) g st hist pool fl pa mu pb)
      refine (Supply.mass_ite xs _ _ _).trans ?_
      split
      · rfl
      · exact veilJ_mass xs hash h txt L C Mc k next s mm air (i :: lost) g st hist pool fl pa
          mu pb
    · refine (Supply.mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun y => ?_) ?_
      · refine (Supply.mass_ite xs _ _ _).trans ?_
        split
        · rfl
        · refine (Supply.mass_feed xs _ _ _).trans ?_
          refine feed_congr _ (fun x' => ?_)
            (veilJ_mass xs hash h txt L C Mc k next _ mm air lost g st hist pool fl pa mu _)
          refine (Supply.mass_ite xs _ _ _).trans ?_
          split
          · rfl
          · exact veilJ_mass xs hash h txt L C Mc k next _ mm air lost g st hist pool fl _ mu _
      · refine (Supply.mass_feed xs _ _ _).trans ?_
        refine feed_congr _ (fun x' => ?_)
          (veilJ_mass xs hash h txt L C Mc k next _ mm air lost g st hist pool fl pa mu pb)
        refine (Supply.mass_ite xs _ _ _).trans ?_
        split
        · rfl
        · exact veilJ_mass xs hash h txt L C Mc k next _ mm air lost g st hist pool fl _ mu pb
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    refine (Supply.mass_feed xs _ _ _).trans ?_
    exact feed_congr _
      (fun ok => veilJ_mass xs hash h txt L C Mc k _ _ mm air lost _ st hist pool fl pa mu pb)
      (veilJ_mass xs hash h txt L C Mc k (next false) s mm air lost g st hist pool fl pa mu pb)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    exact veilJ_mass xs hash h txt L C Mc k next _ mm air air g st hist pool fl [] mu []
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    exact veilJ_mass xs hash h txt L C Mc k next _ mm air lost g st hist pool fl pa mu pb
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ]
    refine (Supply.mass_trySolo xs _ _ _ _ _ _ _).trans ?_
    exact trySolo_congr _ _ _ _ _ rfl
      (fun rest => veilJ_mass xs hash h txt L C Mc k next _ mm air lost g st hist rest fl pa mu
        pb)

/-- Linearity of the count of the joint game in the payoffs for a sum over value sets. -/
theorem veilJ_cells {S C : Type} (conc : S → List C)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (k : K) :
    ∀ (ss : List S) (L : List C → LeafPay d v w c m) (Cn Mn : List C → Cont K d v w c m)
      {e r q : Nat} (P : XPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c),
      cellsSum conc ss (fun xs =>
          veilJ hash h txt (L xs) (Cn xs) (Mn xs) k s mm air lost g st hist P pool fl pa mu pb) =
        veilJ hash h txt (cellsLeaf conc ss L) (cellsCont conc ss Cn) (cellsCont conc ss Mn) k s
          mm air lost g st hist P pool fl pa mu pb
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | c0 :: cs, L, Cn, Mn, _, _, _, P, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    show mass (conc c0) (fun x => cellsSum conc cs (fun xs =>
      veilJ hash h txt (L (x :: xs)) (Cn (x :: xs)) (Mn (x :: xs)) k s mm air lost g st hist P
        pool fl pa mu pb)) = _
    refine (mass_congr _ (fun x => veilJ_cells conc hash h txt k cs (fun xs => L (x :: xs))
      (fun xs => Cn (x :: xs)) (fun xs => Mn (x :: xs)) P s mm air lost g st hist pool fl pa mu
      pb)).trans ?_
    exact veilJ_mass (conc c0) hash h txt (fun x => cellsLeaf conc cs (fun xs => L (x :: xs)))
      (fun x => cellsCont conc cs (fun xs => Cn (x :: xs)))
      (fun x => cellsCont conc cs (fun xs => Mn (x :: xs))) k P s mm air lost g st hist pool fl
      pa mu pb

end Linear

/-! ## The number of variants of the device game in the joint game -/

section Count

variable {s w m : Nat}

/-- The count of the joint game of the device is at most the number of variants multiplied by
`N`, if the leaf payoff is at most `N` per variant, the continuations of the following stages
are bounded by one, and the payoff `D` after a matching late answer by the number `N`. There are
no conditions on the stream, the marks or the strategy. -/
theorem jointMade_le (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (hL : ∀ kd e' sy air lost g st hist, L kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hC : ∀ kd i, Bounded 1 (C kd i))
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (kd k : List Bool)
    (pool : List (MCell (w+1))) :
    jointMade codes p T NS L N C D A kd k pool ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e :=
  veilJ_le (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Compose.madeText codes p T) N (L kd)
    (afterMark (afters NS (codes.length + 2^(8 * (s+1))) (sumCont (List.range N) (C kd))))
    (D kd) (hL kd)
    (fun e r q stop k sy mm air lost g st hist next pool fl =>
      afters_bounded N _ (fun e r q stop k sy mm air lost g st hist next pool fl => by
        show mass (List.range N)
          (fun i => C kd i e stop k sy mm air lost g st hist next pool fl) ≤ _
        have each := mass_mono (List.range N)
          (fun i => hC kd i e r q stop k sy mm air lost g st hist next pool fl)
        rw [mass_const, List.length_range, Nat.one_mul] at each
        exact each) NS (codes.length + 2^(8 * (s+1))) e r q stop k sy mm air lost g st hist
        (thenMark next) pool fl)
    (hD kd) k A (init p) [] [] [] Watch.start State.start [] pool (fun _ => none) [] [] []

/-- The count of the last session of the joint game on the stream `codes` with the leaf
`leafX M (onHist (seenV T))` is at most the number of variants multiplied by `M`, if the
continuations `C` and `D` are bounded by the number `M`. -/
theorem jointGame_le (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C D : Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hC : Bounded M C) (hD : Bounded M D) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (kd k : List Bool)
    (pool : List (MCell (w+1))) :
    jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
        (leafX M (onHist (seenV T))) C D k p A pool ≤
      M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e :=
  veilJ_le (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes) M
    (leafX M (onHist (seenV T))) C D
    (fun _ _ _ _ _ _ _ => Nat.mul_le_mul_left M (verdict_le _ _)) hC hD k A (init p) [] [] []
    Watch.start State.start [] pool (fun _ => none) [] [] []

end Count

/-! ## Two sessions of the joint game with key issue -/

section Two

variable {s w m m2 : Nat}

/-- The second session is the last session of the joint game on the stream `codesB`: for the
log of the first session `ℓ` and the receipt `z`, the strategy is `X2 ℓ z`, the verdict is
`V ℓ z`, and the payoffs after the stop are `C2 ℓ z` and `D2 ℓ z`; the data hash key is the
secret cut out at the rollover. The log `ℓ` is the log after the rollover: the round
observations of the first session are erased from it, and what the adversary read there the
second session sees only through the records of its strategy (`Joint.recordX`). -/
def jointNext (codesB : List (BitVec (8 * (s+1)))) (M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (C2 D2 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    (p2 : Nat) {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2) :
    Log s w m → List Bool → FromSecret w :=
  fun ℓ z kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
    (streamText codesB) (leafX M (onHist (seenV (V ℓ z)))) (C2 ℓ z kd) (D2 ℓ z kd) k p2
    (X2 ℓ z) pool

/-- Two sessions of the joint game: the first is the joint game of the device `Joint.jointMade`
on the stream `codesA ++ xs` (the spare blocks `xs` are appended to the stream, the request
places of the device come right after them), in a leaf of which after the rollover the second
begins: the joint game `jointNext` on the stream `codesB ++ ys`. The rollover rule, the ticket,
the receipt, the guesses, the leaf payoffs and the continuations `C` are as in
`Handout.madeTwo`; the ticket marks are `Compose.tkMade base` with the number `base` of the
first request place. New compared with `madeTwo` are two parameters: the payoff `D` of the first
session after a matching late answer and the continuation `C2` of the second session; in
`madeTwo` the second session has one continuation, here there are two (`C2`, `D2`). -/
def jointTwo (codesA codesB xs ys : List (BitVec (8 * (s+1)))) (base R tr p : Nat)
    (kind : Nat → Bool) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (C2 D2 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  jointMade (codesA ++ xs) p T (List.range R)
    (fun kd => badLeaf (B kd) (splitLeaf (A kd)
      (rollLeaf ctl (List.range R) p tr (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H
        (nextPay p2 (benchBits s w p2 rest) F (jointNext (codesB ++ ys) M V C2 D2 p2 X2)) Rf)))
    (secondSize s w m2 M e2) C D
    (annotateX R (Compose.tkMade base (8 * (s+1)) kind tk0) X0)

/-- The last session of the joint game with spare blocks: for each set `ys` of `t2` blocks the
pair "stream `codesB0` with zero spare blocks, stream `codesB1` with the values `ys`" is bounded
by the number `Mark.wait_joint_carry_sec`. -/
theorem next_two_tilt (codesB0 codesB1 : List (BitVec (8 * (s+1))))
    (hlenB : codesB0.length = codesB1.length) (t2 : Nat) (ys : List (BitVec (8 * (s+1))))
    (hy : ys.length = t2) (M : Nat) (V : Log s w m → List Bool → Log s w m2 → Bool)
    (C20 C21 D20 D21 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    (c0 : ∀ ℓ z kd, Bounded M (C20 ℓ z kd)) (c1 : ∀ ℓ z kd, Bounded M (C21 ℓ z kd))
    (d0 : ∀ ℓ z kd, Bounded M (D20 ℓ z kd)) (d1 : ∀ ℓ z kd, Bounded M (D21 ℓ z kd))
    (fc0 : ∀ ℓ z kd, Flat (C20 ℓ z kd)) (fc1 : ∀ ℓ z kd, Flat (C21 ℓ z kd))
    (fd0 : ∀ ℓ z kd, Flat (D20 ℓ z kd)) (fd1 : ∀ ℓ z kd, Flat (D21 ℓ z kd))
    (p2 : Nat) {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (X2 ℓ z).Incomplete) (tm2 : ∀ ℓ z, XTame (X2 ℓ z)) (ℓ : Log s w m)
    (z : List Bool) :
    SecTilt s w p2
        (jointNext (codesB0 ++ zeros (8 * (s+1)) t2) M V C20 D20 p2 X2 ℓ z)
        (jointNext (codesB1 ++ ys) M V C21 D21 p2 X2 ℓ z)
        (secondSize s w m2 M e2) (19 * r2 + 3 * q2 + 4 * (p2 + 3 * r2)) ∧
      SecTilt s w p2
        (jointNext (codesB1 ++ ys) M V C21 D21 p2 X2 ℓ z)
        (jointNext (codesB0 ++ zeros (8 * (s+1)) t2) M V C20 D20 p2 X2 ℓ z)
        (secondSize s w m2 M e2) (19 * r2 + 3 * q2 + 4 * (p2 + 3 * r2)) := by
  have hl : (codesB0 ++ zeros (8 * (s+1)) t2).length = (codesB1 ++ ys).length := by
    rw [List.length_append, List.length_append, zeros_len, hlenB, hy]
  exact ⟨wait_joint_carry_sec _ _ (sameShape_of_length _ _ hl) p2 (X2 ℓ z) (inc2 ℓ z)
      (tm2 ℓ z) (V ℓ z) M (C20 ℓ z) (C21 ℓ z) (D20 ℓ z) (D21 ℓ z) (c0 ℓ z) (c1 ℓ z) (d0 ℓ z)
      (d1 ℓ z) (fc0 ℓ z) (fc1 ℓ z) (fd0 ℓ z) (fd1 ℓ z),
    wait_joint_carry_sec _ _ (sameShape_of_length _ _ hl.symm) p2 (X2 ℓ z) (inc2 ℓ z)
      (tm2 ℓ z) (V ℓ z) M (C21 ℓ z) (C20 ℓ z) (D21 ℓ z) (D20 ℓ z) (c1 ℓ z) (c0 ℓ z) (d1 ℓ z)
      (d0 ℓ z) (fc1 ℓ z) (fc0 ℓ z) (fd1 ℓ z) (fd0 ℓ z)⟩

end Two

/-! ## The pair of worlds of two sessions of the joint game -/

section Pair

variable {s w m m2 : Nat}

/-- The keys of another cipher in two sessions of the joint game, in the first of which the
blocks are composed by the device. In both sessions the adversary chooses the routes to read
according to what has been read, brings late answers to the sender and records what was read.
`t1` spare blocks are appended to the stream of the first session, `t2` to the stream of the
second.

* The real world: the spare blocks are zero; a request for a spare block gives the strategy the
  pad part of the piece.
* The comparison world: the values `xs` and `ys` stand in the places of the spare blocks.

The statement is the pair `Handout.SpareTwo`: for each set in which the first session has `t1`
blocks without tickets and the second `t2` arbitrary blocks, the two worlds are bounded against
each other by the number
`2 · (19r + 3q) + ((19r₂ + 3q₂ + 4 · (p₂ + 3r₂)) + γ) + 2 · (5r + q) + 2 · (6r + q) +
2 · (p + 3r) + 2 · (p + 3r)`, the bound of `Mark.wait_joint_made` in which the bound for the
next stage is `Mark.wait_joint_carry_sec`. The count of both worlds is at most the number of
variants for any values of the required length, with tickets or without (`jointMade_le`). The
comparisons with the sets without tickets and with the values on all blocks give from this
`Handout.two_plain` and `Handout.two_share`.

The assumptions are those of `Mark.wait_joint_made` for the first session, where the bound `N`
is `secondSize s w m2 M e2`, and of `Mark.wait_joint_carry_sec` for the second for each log of
the first session and each receipt, with these differences. The conditions `link0`, `link1`,
`tkIn` refer to the streams of the first session without spare blocks; the condition `sk`
refers to the stream with spare blocks: the request places come right after them. The zero block
is not a ticket (`hz`). The streams of each session without spare blocks have one length
(`hlenA`, `hlenB`). The text function, the strategies, the rollover rule, the guesses, the
payoff `Rf` and the verdict of the second session are the same in the two worlds; the streams
without spare blocks, the payoffs `H`, `A`, `B` and the continuations are each its own. The log
of the first session that the second receives is the log after the rollover, without the round
observations (`jointNext`). -/
theorem joint_spare_two (codesA0 codesA1 : List (BitVec (8 * (s+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1)))
    (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false)
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codesA1.length + t1 + 2^(8 * (s+1))))
    (res : X0.Reserved R) (tm : XTame X0)
    (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (M : Nat) (V : Log s w m → List Bool → Log s w m2 → Bool)
    (C20 C21 D20 D21 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    (c20 : ∀ ℓ z kd, Bounded M (C20 ℓ z kd)) (c21 : ∀ ℓ z kd, Bounded M (C21 ℓ z kd))
    (d20 : ∀ ℓ z kd, Bounded M (D20 ℓ z kd)) (d21 : ∀ ℓ z kd, Bounded M (D21 ℓ z kd))
    (fc20 : ∀ ℓ z kd, Flat (C20 ℓ z kd)) (fc21 : ∀ ℓ z kd, Flat (C21 ℓ z kd))
    (fd20 : ∀ ℓ z kd, Flat (D20 ℓ z kd)) (fd21 : ∀ ℓ z kd, Flat (D21 ℓ z kd))
    {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (X2 ℓ z).Incomplete) (tm2 : ∀ ℓ z, XTame (X2 ℓ z))
    (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize s w m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize s w m2 M e2)
    (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize s w m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (d0 : ∀ kd, Bounded (secondSize s w m2 M e2) (D0 kd))
    (d1 : ∀ kd, Bounded (secondSize s w m2 M e2) (D1 kd))
    (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    SpareTwo s w p
      (jointTwo codesA0 codesB0 (zeros (8 * (s+1)) t1) (zeros (8 * (s+1)) t2)
        (codesA1.length + t1) R tr p kind tk0 ctl T p2 rest F gs H0 Rf A0 B0 M V C20 D20 X2 C0
        D0 X0)
      (fun xs ys => jointTwo codesA1 codesB1 xs ys (codesA1.length + t1) R tr p kind tk0 ctl T
        p2 rest F gs H1 Rf A1 B1 M V C21 D21 X2 C1 D1 X0)
      ctl t1 t2
      (secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2 + 4 * (p2 + 3 * r2)) + γ) + 2 * (5 * r + q) +
        2 * (6 * r + q) + 2 * (p + 3 * r) + 2 * (p + 3 * r)) := by
  have tkIn0 : ∀ j, tk0 j = true → j < codesA0.length := fun j hj => by
    rw [hlenA]; exact tkIn j hj
  have l0z : (codesA0 ++ zeros (8 * (s+1)) t1).length = codesA1.length + t1 := by
    rw [List.length_append, zeros_len, hlenA]
  have fwd : ∀ xs ys : List (BitVec (8 * (s+1))), xs.length = t1 →
      (∀ y, y ∈ xs → ctl y = false) → ys.length = t2 →
      SecTilt s w p
        (jointTwo codesA0 codesB0 (zeros (8 * (s+1)) t1) (zeros (8 * (s+1)) t2)
          (codesA1.length + t1) R tr p kind tk0 ctl T p2 rest F gs H0 Rf A0 B0 M V C20 D20 X2
          C0 D0 X0)
        (jointTwo codesA1 codesB1 xs ys (codesA1.length + t1) R tr p kind tk0 ctl T p2 rest F gs
          H1 Rf A1 B1 M V C21 D21 X2 C1 D1 X0)
        (secondSize s w m2 M e2 *
          (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2 + 4 * (p2 + 3 * r2)) + γ) +
          2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r) + 2 * (p + 3 * r)) := by
    intro xs ys hx hp hy
    have l1 : (codesA1 ++ xs).length = codesA1.length + t1 := by
      rw [List.length_append, hx]
    have key := wait_joint_made (codesA0 ++ zeros (8 * (s+1)) t1) (codesA1 ++ xs)
      (by rw [l0z, l1]) R tr ht p hw tk0 ctl kind T hT
      (link_app codesA0 ctl tk0 link0 tkIn0 _ (zeros_plain ctl hz t1))
      (link_app codesA1 ctl tk0 link1 tkIn xs hp)
      (fun j hj => by rw [l1]; exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _))
      hr X0 inc (by rw [l1]; exact sk) res tm p2 rest κ fit F hF gs a γ len hγ
      (jointNext (codesB0 ++ zeros (8 * (s+1)) t2) M V C20 D20 p2 X2)
      (jointNext (codesB1 ++ ys) M V C21 D21 p2 X2) (secondSize s w m2 M e2)
      (19 * r2 + 3 * q2 + 4 * (p2 + 3 * r2))
      (fun ℓ z => (next_two_tilt codesB0 codesB1 hlenB t2 ys hy M V C20 C21 D20 D21 c20 c21 d20 d21
        fc20 fc21 fd20 fd21 p2 X2 inc2 tm2 ℓ z).1)
      H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1
    rw [l1] at key
    exact key
  have bwd : ∀ xs ys : List (BitVec (8 * (s+1))), xs.length = t1 →
      (∀ y, y ∈ xs → ctl y = false) → ys.length = t2 →
      SecTilt s w p
        (jointTwo codesA1 codesB1 xs ys (codesA1.length + t1) R tr p kind tk0 ctl T p2 rest F gs
          H1 Rf A1 B1 M V C21 D21 X2 C1 D1 X0)
        (jointTwo codesA0 codesB0 (zeros (8 * (s+1)) t1) (zeros (8 * (s+1)) t2)
          (codesA1.length + t1) R tr p kind tk0 ctl T p2 rest F gs H0 Rf A0 B0 M V C20 D20 X2
          C0 D0 X0)
        (secondSize s w m2 M e2 *
          (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2 + 4 * (p2 + 3 * r2)) + γ) +
          2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r) + 2 * (p + 3 * r)) := by
    intro xs ys hx hp hy
    have l1 : (codesA1 ++ xs).length = codesA1.length + t1 := by
      rw [List.length_append, hx]
    have key := wait_joint_made (codesA1 ++ xs) (codesA0 ++ zeros (8 * (s+1)) t1)
      (by rw [l0z, l1]) R tr ht p hw tk0 ctl kind T hT
      (link_app codesA1 ctl tk0 link1 tkIn xs hp)
      (link_app codesA0 ctl tk0 link0 tkIn0 _ (zeros_plain ctl hz t1))
      (fun j hj => by rw [l0z]; exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _))
      hr X0 inc (by rw [l0z]; exact sk) res tm p2 rest κ fit F hF gs a γ len hγ
      (jointNext (codesB1 ++ ys) M V C21 D21 p2 X2)
      (jointNext (codesB0 ++ zeros (8 * (s+1)) t2) M V C20 D20 p2 X2) (secondSize s w m2 M e2)
      (19 * r2 + 3 * q2 + 4 * (p2 + 3 * r2))
      (fun ℓ z => (next_two_tilt codesB0 codesB1 hlenB t2 ys hy M V C20 C21 D20 D21 c20 c21 d20 d21
        fc20 fc21 fd20 fd21 p2 X2 inc2 tm2 ℓ z).2)
      H1 H0 h1 h0 Rf hR A1 A0 B1 B0 a1 a0 bb1 bb0 C1 C0 b1 b0 D1 D0 d1 d0 fc1 fc0 fd1 fd0
    rw [l0z] at key
    exact key
  refine ⟨fwd, bwd, fun kd k pool => ?_, fun xs ys hx hy kd k pool => ?_⟩
  · exact (fwd (zeros (8 * (s+1)) t1) (zeros (8 * (s+1)) t2) (zeros_len _ _)
      (zeros_plain ctl hz t1) (zeros_len _ _)).le0 kd k pool
  · exact jointMade_le (codesA1 ++ xs) p T (List.range R) _ (secondSize s w m2 M e2)
      (leaf_le ctl R p tr _ gs A1 B1 H1 _ Rf (secondSize s w m2 M e2) a1 bb1 h1
        (fun ℓ _ => jointGame_le _ p2 _ M _ _ (c21 ℓ _ _) (d21 ℓ _ _) (X2 ℓ _) _ _ _) hR)
      C1 b1 D1 d1 _ kd k pool

end Pair

/-! ## The explicit game of two sessions of the joint game -/

section Spares

variable {K : Type} {d v w c m : Nat}

/-- The annotation `Routes.annotateX` adds only deliveries of service packets; the condition
`Fresh.FreeX` carries over to it. -/
theorem freeX_annotate (L t N : Nat) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (U : List Nat) (P : XPlan d v w c m e r q), FreeX L t U P →
      FreeX L t U (annotateX N tk P)
  | _, _, _, _, .done, _ => trivial
  | _, _, _, U, .send n j next, h => by
    rw [annotateX]
    split
    · exact fun _ => ⟨h.1, fun p => freeX_annotate L t N tk _ (next p) (h.2 p)⟩
    · exact ⟨h.1, fun p => freeX_annotate L t N tk _ (next p) (h.2 p)⟩
  | _, _, _, _, .deliver _ _ next, h => fun ok => freeX_annotate L t N tk _ (next ok) (h ok)
  | _, _, _, _, .start _ _ _ next refused, h =>
    ⟨fun vals => freeX_annotate L t N tk _ (next vals) (h.1 vals),
      freeX_annotate L t N tk _ refused h.2⟩
  | _, _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => fun _ => freeX_annotate L t N tk _ (next acc rp) (h.1 acc rp),
      freeX_annotate L t N tk _ absent h.2⟩
  | _, _, _, _, .early _ _ next, h => freeX_annotate L t N tk _ next h
  | _, _, _, U, .confirm i next, h => by
    rw [annotateX]
    intro b
    cases b with
    | true => exact fun _ => freeX_annotate L t N tk _ (next true) (h true)
    | false => exact freeX_annotate L t N tk _ (next false) (h false)
  | _, _, _, _, .restartA next, h => freeX_annotate L t N tk _ next h
  | _, _, _, _, .restartB next, h => freeX_annotate L t N tk _ next h
  | _, _, _, _, .solo _ _ _ next, h => freeX_annotate L t N tk _ next h

/-- The sum over all sets `t` of values at the spare places of `L` counts of the joint game
with any block selection rule equals the sum over all sets `t` of strings of the counts of the
explicit joint game `Fresh.askJ`, if the strategy satisfies `FreeX` for all spare places. The
equality is exact. This is `Fresh.askJ_spares` for the rule `Fresh.spareText`, not only for the
stream. -/
theorem askJ_text (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (L t : Nat) (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) {e r q : Nat}
    (P : XPlan d v w c m e r q) (ho : FreeX L t (List.range t) P)
    (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
    (pb : Pending c) :
    cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun xs =>
        veilJ hash h (spareText txt L t xs) Lf Cf Mf k s mm air lost g st hist P pool fl pa mu
          pb) =
      cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun ys =>
        askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist P pool fl pa mu pb) := by
  have key := askJ_exact hash h txt L t Lf Cf Mf k P (List.range t) (List.replicate t 0) ho
    List.nodup_range
    (fun u hu => by rw [List.length_replicate]; exact List.mem_range.mp hu)
    (List.length_replicate) s mm air lost g st hist pool fl pa mu pb
  rw [List.length_range] at key
  refine Eq.trans ?_ key
  refine cellsSum_len _ _ (fun xs hl => ?_)
  rw [List.length_replicate] at hl
  have e1 : setAll (List.replicate t (0 : BitVec d)) (List.range t) xs = xs := by
    have := setAll_range (List.replicate t (0 : BitVec d)) xs []
      (by rw [List.length_replicate]; exact hl)
    rw [List.nil_append, List.length_nil, List.length_replicate, List.nil_append] at this
    rw [List.range_eq_range']
    exact this
  rw [e1]

end Spares

section AskTwo

variable {s w m m2 : Nat}

/-- The explicit second session: the explicit joint game `Fresh.askGame` on the stream `codesB`
with `t2` spare places after it; the `k`-th request for a spare place consumes the `k`-th string
of the list `ys`. The rest is as in `jointNext`. -/
def jointNextAsk (codesB : List (BitVec (8 * (s+1)))) (t2 M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (C2 D2 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    (p2 : Nat) {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (ys : List (BitVec (8 * (s+1)))) : Log s w m → List Bool → FromSecret w :=
  fun ℓ z kd k pool => Fresh.askGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
    (streamText codesB) codesB.length t2 (leafX M (onHist (seenV (V ℓ z)))) (C2 ℓ z kd)
    (D2 ℓ z kd) k p2 ys (X2 ℓ z) pool

/-- In a leaf of the first session, the sum over the sets of spare blocks of the second session
of the payoff with the second session `jointNext` equals the sum over the sets of strings of the
payoff with the explicit second session `jointNextAsk`. The condition is `FreeX` for each
strategy of the second session. -/
theorem jleaf_sum (codesB : List (BitVec (8 * (s+1)))) (t2 M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (C2 D2 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    (p2 : Nat) {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (hB : ∀ ℓ z, FreeX codesB.length t2 (List.range t2) (X2 ℓ z))
    (ctl : BitVec (8 * (s+1)) → Bool) (R tr p rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (kd : List Bool)
    (e : Nat) (sy : Sys) (air lost : List Nat) (g : Watch)
    (st : State (8 * (s+1)) (w+1) (w+1) (w+1) m) (hist : List (BitVec (8 * (s+1)))) :
    cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        twoLeaf ctl R tr p p2 rest F gs H Rf A B (jointNext (codesB ++ ys) M V C2 D2 p2 X2) kd e
          sy air lost g st hist) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        twoLeaf ctl R tr p p2 rest F gs H Rf A B (jointNextAsk codesB t2 M V C2 D2 p2 X2 ys) kd
          e sy air lost g st hist) := by
  simp only [twoLeaf, badLeaf, splitLeaf, rollLeaf]
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => ?_)
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => ?_)
  rw [cellsSum_scale, cellsSum_scale]
  congr 1
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => ?_) (fun _ => rfl)
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => ?_)
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => ?_) (fun _ => rfl)
  simp only [nextPay, jointNext, jointNextAsk, jointGame, Fresh.askGame]
  exact askJ_spares _ _ codesB t2 _ _ _ _ _ (hB _ _) _ _ _ _ _ _ _ _ _ _ _ _

/-- The explicit game of two sessions of the joint game. The first session is the explicit
joint game `Fresh.askJ` on the rule `FreshMade.madeBase codesA t1 p T`: at the request places the
block is composed by the device, and the `k`-th request for a spare place consumes the `k`-th
string of the list `ys1`. The second session is the explicit joint game with the strings `ys2`
(`jointNextAsk`). The rest is as in `jointTwo`. -/
def jointAsk (codesA codesB : List (BitVec (8 * (s+1)))) (t1 t2 : Nat)
    (ys1 ys2 : List (BitVec (8 * (s+1)))) (base R tr p : Nat)
    (kind : Nat → Bool) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (C2 D2 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => askJ (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (madeBase codesA t1 p T)
    codesA.length t1
    (twoLeaf ctl R tr p p2 rest F gs H Rf A B (jointNextAsk codesB t2 M V C2 D2 p2 X2 ys2) kd)
    (afterMark (afters (List.range R) (codesA.length + t1 + 2^(8 * (s+1)))
      (sumCont (List.range (secondSize s w m2 M e2)) (C kd)))) (D kd) k ys1 (init p) [] [] []
    Watch.start State.start [] (annotateX R (Compose.tkMade base (8 * (s+1)) kind tk0) X0) pool
    (fun _ => none) [] [] []

/-- The comparison world of two sessions of the joint game is written as an explicit game: the
sum over the sets of spare blocks of both sessions of the counts `jointTwo`, added up over the
secrets of the first session, equals the sum over the lists of strings of both sessions of the
counts `jointAsk`. Assumptions: the strategy of the first session and each strategy of the
second request each of their spare places at most once (`Fresh.FreeX`). The equality is
exact. -/
theorem joint_world_two (codesA codesB : List (BitVec (8 * (s+1)))) (t1 t2 : Nat)
    (base R tr p : Nat) (kind : Nat → Bool) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (C2 D2 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (hB : ∀ ℓ z, FreeX codesB.length t2 (List.range t2) (X2 ℓ z))
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (hA : FreeX codesA.length t1 (List.range t1) X0) :
    cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (jointTwo codesA codesB xs ys base R tr p kind tk0 ctl T p2 rest F gs H Rf
            A B M V C2 D2 X2 C D X0))) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun ys1 =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys2 =>
          secSum s w p (jointAsk codesA codesB t1 t2 ys1 ys2 base R tr p kind tk0 ctl T p2 rest F
            gs H Rf A B M V C2 D2 X2 C D X0))) := by
  have hA' := freeX_annotate codesA.length t1 R (Compose.tkMade base (8 * (s+1)) kind tk0) _ X0
    hA
  unfold secSum
  simp only [cellsSum_mass]
  refine mass_congr _ (fun kd => mass_congr _ (fun k => ?_))
  conv => lhs; rw [cells3_swap]
  conv => rhs; rw [cells3_swap]
  refine cellsSum_congr _ _ (fun pool => ?_)
  let Cf : Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m :=
    afterMark (afters (List.range R) (codesA.length + t1 + 2^(8 * (s+1)))
      (sumCont (List.range (secondSize s w m2 M e2)) (C kd)))
  let L0 : List (BitVec (8 * (s+1))) → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m := fun ys =>
    twoLeaf ctl R tr p p2 rest F gs H Rf A B (jointNext (codesB ++ ys) M V C2 D2 p2 X2) kd
  let L1 : List (BitVec (8 * (s+1))) → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m := fun ys =>
    twoLeaf ctl R tr p p2 rest F gs H Rf A B (jointNextAsk codesB t2 M V C2 D2 p2 X2 ys) kd
  have hL : cellsLeaf (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) L0 =
      cellsLeaf (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) L1 := by
    funext e sy air lost g st hist
    exact jleaf_sum codesB t2 M V C2 D2 p2 X2 hB ctl R tr p rest F gs H Rf A B kd e sy air lost
      g st hist
  have step : ∀ xs : List (BitVec (8 * (s+1))), xs.length = (List.replicate t1 (0 : Nat)).length →
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        jointTwo codesA codesB xs ys base R tr p kind tk0 ctl T p2 rest F gs H Rf A B M V C2 D2
          X2 C D X0 kd k pool) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        veilJ (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (spareText (madeBase codesA t1 p T) codesA.length t1 xs) (L1 ys) Cf (D kd) k (init p)
          [] [] [] Watch.start State.start []
          (annotateX R (Compose.tkMade base (8 * (s+1)) kind tk0) X0) pool (fun _ => none) []
          [] []) := by
    intro xs hl
    rw [List.length_replicate] at hl
    have hlen : (codesA ++ xs).length = codesA.length + t1 := by
      rw [List.length_append, hl]
    have htxt : Compose.madeText (v := w+1) (w := w+1) (c := w+1) (m := m) (codesA ++ xs) p T =
        spareText (madeBase codesA t1 p T) codesA.length t1 xs := by
      rw [made_spare, hl]
    have e1 : cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          jointTwo codesA codesB xs ys base R tr p kind tk0 ctl T p2 rest F gs H Rf A B M V C2 D2
            X2 C D X0 kd k pool) =
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          veilJ (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (spareText (madeBase codesA t1 p T) codesA.length t1 xs) (L0 ys) ((fun _ => Cf) ys)
            ((fun _ => D kd) ys) k (init p) [] [] [] Watch.start State.start []
            (annotateX R (Compose.tkMade base (8 * (s+1)) kind tk0) X0) pool (fun _ => none) []
            [] []) := by
      refine cellsSum_congr _ _ (fun ys => ?_)
      show veilJ (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (Compose.madeText (codesA ++ xs) p T) (L0 ys)
          (afterMark (afters (List.range R) ((codesA ++ xs).length + 2^(8 * (s+1)))
            (sumCont (List.range (secondSize s w m2 M e2)) (C kd)))) (D kd) k (init p) [] [] []
          Watch.start State.start [] (annotateX R (Compose.tkMade base (8 * (s+1)) kind tk0) X0)
          pool (fun _ => none) [] [] [] = _
      rw [hlen, htxt]
    rw [e1, veilJ_cells, hL, ← veilJ_cells]
  rw [cellsSum_len _ _ step, Supply.cellsSum_swap]
  conv => rhs; rw [Supply.cellsSum_swap]
  refine cellsSum_congr _ _ (fun ys2 => ?_)
  exact askJ_text (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (madeBase codesA t1 p T)
    codesA.length t1 (L1 ys2) Cf (D kd) k
    (annotateX R (Compose.tkMade base (8 * (s+1)) kind tk0) X0) hA' (init p) [] [] []
    Watch.start State.start [] pool (fun _ => none) [] [] []

/-- The comparison with the values on all blocks (`Handout.AllTilt`) for two sessions of the
joint game is the same whether the comparison world is written as an average (`jointTwo`) or as
an explicit game (`jointAsk`): for any real world `Γ0` and any numbers, one statement holds if
and only if the other holds. The assumptions are the same as for `joint_world_two`. -/
theorem joint_two_tilt {p : Nat} (Γ0 : FromSecret w) (N num : Nat)
    (codesA codesB : List (BitVec (8 * (s+1)))) (t1 t2 : Nat) (base R tr : Nat)
    (kind : Nat → Bool) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (C2 D2 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (hB : ∀ ℓ z, FreeX codesB.length t2 (List.range t2) (X2 ℓ z))
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (hA : FreeX codesA.length t1 (List.range t1) X0) :
    AllTilt s w p Γ0 (fun xs ys => jointTwo codesA codesB xs ys base R tr p kind tk0 ctl T p2
        rest F gs H Rf A B M V C2 D2 X2 C D X0) t1 t2 N num ↔
      AllTilt s w p Γ0 (fun ys1 ys2 => jointAsk codesA codesB t1 t2 ys1 ys2 base R tr p kind tk0
        ctl T p2 rest F gs H Rf A B M V C2 D2 X2 C D X0) t1 t2 N num := by
  unfold AllTilt
  rw [joint_world_two codesA codesB t1 t2 base R tr p kind tk0 ctl T p2 rest F gs H Rf A B M V
    C2 D2 X2 hB C D X0 hA]

end AskTwo

/-! ## The bad outcome of two sessions of the joint game with key issue -/

section Bad

variable {s w m m2 : Nat}

/-- The bad outcome of the last session of the joint game: for the log of the first session
`ℓ` and the receipt `z`, the joint game on the stream `codes2 ℓ z` with the strategy `X2 ℓ z`
counts the leaf and the stop in which the receiver accepted an own sending or a data packet of the
adversary, an early answer matched, or the copies of the piece diverged (`badSplit`); the payoff
after a matching late answer is `D2 ℓ z`. The stream of the second session `codes2 ℓ z` is any
function of the log of the first session after the rollover and of the receipt. The secret of
the session (`kd`, `k`, `pool`) is cut out at the rollover (`Rollover.nextPay`). -/
def jointBadLast (codes2 : Log s w m → List Bool → List (BitVec (8 * (s+1)))) (p2 : Nat)
    (D2 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2) :
    Log s w m → List Bool → FromSecret w :=
  fun ℓ z kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
    (streamText (codes2 ℓ z)) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit))
    (D2 ℓ z kd) k p2 (X2 ℓ z) pool

/-- The bad outcome of two sessions of the joint game with key issue: the joint game of the
device `Joint.jointMade` on the stream `codes ++ zeros t1` (`t1` zero spare blocks are appended
to the stream, the request places come right after them) with a strategy annotated by
`Routes.annotateX R (Compose.tkMade (codes.length + t1) …)`, and with the payoffs of the game
`Mark.wait_joint_made_bad`, as in `Compose.badMade`. The stop, the leaf with a forgery of the
data and the leaf with diverged copies are counted in full. If Alice's device holds the required
number of unused pieces and the adversary named the receipt before it was issued, the leaf is
counted in full. If it holds them, the receipt is not named, the receiver opened the control
block and its copies of the named pieces are in place, the bad variants of the next stage `Γ`
are counted. The rest is not counted. The payoff `D` after a matching late answer is a
parameter. -/
def jointBadTwo (codes : List (BitVec (8 * (s+1)))) (t1 R tr p : Nat) (kind : Nat → Bool)
    (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (Γ : Log s w m → List Bool → FromSecret w) (N : Nat)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  jointMade (codes ++ zeros (8 * (s+1)) t1) p T (List.range R)
    (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p tr (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
    N (fun _ _ => allCont) D
    (annotateX R (Compose.tkMade (codes.length + t1) (8 * (s+1)) kind tk0) X0)

/-- The bad outcome in two sessions of the joint game with key issue. In both sessions the
adversary chooses the routes to read according to what has been read, brings late answers to the
sender and records what was read. `t1` zero spare blocks are appended to the stream of the first
session, in which the blocks are composed by the device, and `t2` to the stream of the second;
a sending step with the number of a spare block shows the adversary the pad part of the piece.
The fraction of variants in which the bad outcome occurred in the first or in the second session
is at most
`(2 · (19r + 3q) + ((11r₂ + 2q₂ + 2 · (p₂ + 3r₂)) + γ) + 2 · (5r + q) + 2 · (6r + q) +
(p + 3r) + (p + 3r)) / 2^(w+1)`: the bound of `Handout.made_two_bad` without a late answer,
with the additions `2 · (p + 3r)` and `2 · (p₂ + 3r₂)` for the late answers of both sessions.
The bad outcome is what `Mark.wait_joint_made_bad` and `Mark.wait_joint_last_bad` count: the
receiver accepted an own sending or a data packet of the adversary (including a ticket or a grant),
an early answer matched, the copies of the piece diverged, and in the first session also the
adversary named the receipt before it was issued. After a matching late answer the game pays `D`
and `D2`, which are any payoffs within the bounds that do not read the rest of the strategy or
the attempts in flight (they may read Alice's wait marks); if they count such an outcome in
full, the bad outcome includes a matching late answer too. The stream of the second session
`codes2 ℓ z` is any function of the log of the first session after the rollover and of the
receipt.

The assumptions are those of `Mark.wait_joint_made_bad` for the first session and
`Mark.wait_joint_last_bad` for the second for each log of the first session and each receipt,
with these differences. The conditions `link`, `tkIn` refer to the stream of the first session
without spare blocks; the condition `sk` refers to the stream with spare blocks: the request
places come right after them. The zero block is not a ticket (`hz`). The payoff `D` of the first
session after a matching late answer is bounded by the number of variants of the second session
`veilSize^e₂`, the payoff `D2` of the second by one; both do not read the rest of the strategy
or the attempts in flight (`Routes.Flat`). The log of the first session that the second receives
is the log after the rollover without the round observations (`Rollover.rollLeaf`). -/
theorem joint_two_bad (codes : List (BitVec (8 * (s+1)))) (t1 : Nat) (R tr : Nat) (ht : tr ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes.length + t1 + 2^(8 * (s+1))))
    (res : X0.Reserved R) (tm : XTame X0)
    (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (codes2 : Log s w m → List Bool → List (BitVec (8 * (s+1)))) (t2 : Nat)
    (D2 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    (d2 : ∀ ℓ z kd, Bounded 1 (D2 ℓ z kd)) (fd2 : ∀ ℓ z kd, Flat (D2 ℓ z kd))
    {e2 r2 q2 : Nat}
    (X2 : Log s w m → List Bool → XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (X2 ℓ z).Incomplete) (tm2 : ∀ ℓ z, XTame (X2 ℓ z))
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2) (D kd))
    (fd : ∀ kd, Flat (D kd)) :
    SecBound s w p
      (jointBadTwo codes t1 R tr p kind tk0 ctl T p2 rest F gs
        (jointBadLast (fun ℓ z => codes2 ℓ z ++ zeros (8 * (s+1)) t2) p2 D2 X2)
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2) D X0)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2 + 2 * (p2 + 3 * r2)) + γ) + 2 * (5 * r + q) +
        2 * (6 * r + q) + (p + 3 * r) + (p + 3 * r)) := by
  have l : (codes ++ zeros (8 * (s+1)) t1).length = codes.length + t1 := by
    rw [List.length_append, zeros_len]
  have key := wait_joint_made_bad (codes ++ zeros (8 * (s+1)) t1) R tr ht p hw tk0 ctl kind T hT
    (link_app codes ctl tk0 link tkIn _ (zeros_plain ctl hz t1))
    (fun j hj => by rw [l]; exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _))
    hr X0 inc (by rw [l]; exact sk) res tm p2 rest κ fit F hF gs a γ len hγ
    (jointBadLast (fun ℓ z => codes2 ℓ z ++ zeros (8 * (s+1)) t2) p2 D2 X2) _
    (11 * r2 + 2 * q2 + 2 * (p2 + 3 * r2))
    (fun ℓ z => wait_joint_last_bad (codes2 ℓ z ++ zeros (8 * (s+1)) t2) p2 (X2 ℓ z) (inc2 ℓ z)
      (tm2 ℓ z) (D2 ℓ z) (d2 ℓ z) (fd2 ℓ z))
    D hD fd
  rw [l] at key
  exact key

end Bad

/-! ## The `IC-PILOT-3` profile -/

section Profile

set_option exponentiation.threshold 8192 in
/-- The keys of another cipher in two sessions of the joint game `IC-PILOT-3`, in the first
of which the blocks are composed by the device: `joint_spare_two` at the numbers of the profile.
The first statement is the pair `Handout.SpareTwo` with the number
`60r + 10q + 19r₂ + 3q₂ + 1 + 4 · (p + 3r) + 4 · (8 + 3r₂)`: to the bound for two sessions
without a late answer, `4 · (p + 3r)` is added for the late answers of the first session and
`4 · (p₂ + 3r₂)` for the second, where the second session has `p₂ = 8` shared masks. The second
is, when the fraction of tickets among all blocks is at most `2^-64`, the comparison with the
values on all blocks (`Handout.AllTilt`): the "yes" fractions of the two worlds differ by at
most `(60r + 10q + 19r₂ + 3q₂ + 1 + 4 · (p + 3r) + 4 · (8 + 3r₂) + t1) / 2^64` in both
directions. The assumptions are those of `joint_spare_two` at `tr = 3`, `p₂ = 8`, `rest = 7104`,
`κ = 192`, `a = 8`, `γ = 1`. -/
theorem pilot3_joint_two {m m2 : Nat} (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk0 : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codesA1.length + t1 + 2^(8 * (1023+1))))
    (res : X0.Reserved R) (tm : XTame X0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (V : Log 1023 63 m → List Bool → Log 1023 63 m2 → Bool)
    (C20 C21 D20 D21 : Log 1023 63 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    (c20 : ∀ ℓ z kd, Bounded M (C20 ℓ z kd)) (c21 : ∀ ℓ z kd, Bounded M (C21 ℓ z kd))
    (d20 : ∀ ℓ z kd, Bounded M (D20 ℓ z kd)) (d21 : ∀ ℓ z kd, Bounded M (D21 ℓ z kd))
    (fc20 : ∀ ℓ z kd, Flat (C20 ℓ z kd)) (fc21 : ∀ ℓ z kd, Flat (C21 ℓ z kd))
    (fd20 : ∀ ℓ z kd, Flat (D20 ℓ z kd)) (fd21 : ∀ ℓ z kd, Flat (D21 ℓ z kd))
    {e2 r2 q2 : Nat}
    (X2 : Log 1023 63 m → List Bool → XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (X2 ℓ z).Incomplete) (tm2 : ∀ ℓ z, XTame (X2 ℓ z))
    (H0 H1 : Log 1023 63 m → List (BitVec (8 * (1023+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize 1023 63 m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize 1023 63 m2 M e2)
    (Rf : Log 1023 63 m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 63 m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (D0 D1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (d0 : ∀ kd, Bounded (secondSize 1023 63 m2 M e2) (D0 kd))
    (d1 : ∀ kd, Bounded (secondSize 1023 63 m2 M e2) (D1 kd))
    (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    SpareTwo 1023 63 p
      (jointTwo codesA0 codesB0 (zeros (8 * (1023+1)) t1) (zeros (8 * (1023+1)) t2)
        (codesA1.length + t1) R 3 p kind tk0 ctl T 8 7104 F gs H0 Rf A0 B0 M V C20 D20 X2 C0
        D0 X0)
      (fun xs ys => jointTwo codesA1 codesB1 xs ys (codesA1.length + t1) R 3 p kind tk0 ctl T
        8 7104 F gs H1 Rf A1 B1 M V C21 D21 X2 C1 D1 X0)
      ctl t1 t2
      (secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e)
      (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + 4 * (p + 3 * r) + 4 * (8 + 3 * r2)) ∧
    (ticketCount ctl * 2^64 ≤ 2^(8 * (1023+1)) →
      AllTilt 1023 63 p
        (jointTwo codesA0 codesB0 (zeros (8 * (1023+1)) t1) (zeros (8 * (1023+1)) t2)
          (codesA1.length + t1) R 3 p kind tk0 ctl T 8 7104 F gs H0 Rf A0 B0 M V C20 D20 X2 C0
          D0 X0)
        (fun xs ys => jointTwo codesA1 codesB1 xs ys (codesA1.length + t1) R 3 p kind tk0 ctl
          T 8 7104 F gs H1 Rf A1 B1 M V C21 D21 X2 C1 D1 X0)
        t1 t2
        (secondSize 1023 63 m2 M e2 *
          (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e)
        (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + 4 * (p + 3 * r) + 4 * (8 + 3 * r2) + t1)) := by
  have h := joint_spare_two (s := 1023) (w := 63) codesA0 codesA1 hlenA t1 codesB0 codesB1
    hlenB t2 R 3 hR3 p hw tk0 ctl hz kind T hT link0 link1 tkIn hr X0 inc sk res tm 8 7104 192
    pilot3_roll_fit F hF gs 8 1 len (gamma_one 63 192 (by decide)) M V C20 C21 D20 D21 c20 c21
    d20 d21 fc20 fc21 fd20 fd21 X2 inc2 tm2 H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1
    b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2 + 4 * (8 + 3 * r2)) + 1) +
      2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r) + 2 * (p + 3 * r) =
      60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + 4 * (p + 3 * r) + 4 * (8 + 3 * r2) := by omega
  rw [eq] at h
  refine ⟨h, fun hk => ?_⟩
  have a := two_share h (2^64) 1 (Nat.mul_one _).symm hk
  rw [Nat.one_mul] at a
  exact a

set_option exponentiation.threshold 8192 in
/-- The second statement of `pilot3_joint_two` against the explicit game of two sessions of the
joint game (`jointAsk`): in the first session the `k`-th request for a spare place consumes the
`k`-th string of the list `ys1`, in the second, of the list `ys2`; the strategy receives the
string together with its tag under the tag mask of the real piece, if the sender has the piece,
it is unused and the ledger permits the sending, and otherwise a zero packet; the count is
summed over all lists of `t1` and of `t2` strings. The "yes" fractions differ by at most
`(60r + 10q + 19r₂ + 3q₂ + 1 + 4 · (p + 3r) + 4 · (8 + 3r₂) + t1) / 2^64` in both directions.
The assumptions are those of `pilot3_joint_two`, the fraction of tickets among all blocks at
most `2^-64` (`hk`), and two more: the strategy of the first session and each strategy of the
second request each of their spare places at most once (`Fresh.FreeX`; the other numbers are
arbitrary). The explicit game is not free of the key: the sender's record of the ciphertext is a
shifted string, the receiver puts it into the history, and the rollover rule reads it. -/
theorem pilot3_joint_two_ask {m m2 : Nat} (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk0 : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (hk : ticketCount ctl * 2^64 ≤ 2^(8 * (1023+1)))
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codesA1.length + t1 + 2^(8 * (1023+1))))
    (res : X0.Reserved R) (tm : XTame X0)
    (hA : FreeX codesA1.length t1 (List.range t1) X0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (V : Log 1023 63 m → List Bool → Log 1023 63 m2 → Bool)
    (C20 C21 D20 D21 : Log 1023 63 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    (c20 : ∀ ℓ z kd, Bounded M (C20 ℓ z kd)) (c21 : ∀ ℓ z kd, Bounded M (C21 ℓ z kd))
    (d20 : ∀ ℓ z kd, Bounded M (D20 ℓ z kd)) (d21 : ∀ ℓ z kd, Bounded M (D21 ℓ z kd))
    (fc20 : ∀ ℓ z kd, Flat (C20 ℓ z kd)) (fc21 : ∀ ℓ z kd, Flat (C21 ℓ z kd))
    (fd20 : ∀ ℓ z kd, Flat (D20 ℓ z kd)) (fd21 : ∀ ℓ z kd, Flat (D21 ℓ z kd))
    {e2 r2 q2 : Nat}
    (X2 : Log 1023 63 m → List Bool → XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (X2 ℓ z).Incomplete) (tm2 : ∀ ℓ z, XTame (X2 ℓ z))
    (hB : ∀ ℓ z, FreeX codesB1.length t2 (List.range t2) (X2 ℓ z))
    (H0 H1 : Log 1023 63 m → List (BitVec (8 * (1023+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize 1023 63 m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize 1023 63 m2 M e2)
    (Rf : Log 1023 63 m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 63 m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (D0 D1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (d0 : ∀ kd, Bounded (secondSize 1023 63 m2 M e2) (D0 kd))
    (d1 : ∀ kd, Bounded (secondSize 1023 63 m2 M e2) (D1 kd))
    (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    AllTilt 1023 63 p
      (jointTwo codesA0 codesB0 (zeros (8 * (1023+1)) t1) (zeros (8 * (1023+1)) t2)
        (codesA1.length + t1) R 3 p kind tk0 ctl T 8 7104 F gs H0 Rf A0 B0 M V C20 D20 X2 C0
        D0 X0)
      (fun ys1 ys2 => jointAsk codesA1 codesB1 t1 t2 ys1 ys2 (codesA1.length + t1) R 3 p kind
        tk0 ctl T 8 7104 F gs H1 Rf A1 B1 M V C21 D21 X2 C1 D1 X0)
      t1 t2
      (secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e)
      (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + 4 * (p + 3 * r) + 4 * (8 + 3 * r2) + t1) := by
  have h := (pilot3_joint_two codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2 R hR3 p hw tk0
    ctl hz kind T hT link0 link1 tkIn hr X0 inc sk res tm F hF gs len M V C20 C21 D20 D21 c20
    c21 d20 d21 fc20 fc21 fd20 fd21 X2 inc2 tm2 H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0
    C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1).2 hk
  exact (joint_two_tilt _ _ _ codesA1 codesB1 t1 t2 (codesA1.length + t1) R 3 kind tk0 ctl T 8 7104
    F gs H1 Rf A1 B1 M V C21 D21 X2 hB C1 D1 X0 hA).mp h

set_option exponentiation.threshold 8192 in
/-- The bad outcome in two sessions of the joint game `IC-PILOT-3` with key issue, the blocks
of the first session composed by the device: `joint_two_bad` at the numbers of the profile. The
fraction of variants in which the bad outcome occurred in the first or in the second session is
at most `(60r + 10q + 11r₂ + 2q₂ + 1 + 2 · (p + 3r) + 2 · (8 + 3r₂)) / 2^64`: the bound of
`Handout.pilot3_made_bad` with additions for the late answers of both sessions; `8` is the
number `p₂` of shared masks of the second session that the profile sets. The assumptions are
those of `joint_two_bad` at `tr = 3`, `p₂ = 8`, `rest = 7104`, `κ = 192`, `a = 8`, `γ = 1`. -/
theorem pilot3_joint_two_bad {m m2 : Nat} (codes : List (BitVec (8 * (1023+1)))) (t1 : Nat)
    (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes.length + t1 + 2^(8 * (1023+1))))
    (res : X0.Reserved R) (tm : XTame X0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codes2 : Log 1023 63 m → List Bool → List (BitVec (8 * (1023+1)))) (t2 : Nat)
    (D2 : Log 1023 63 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    (d2 : ∀ ℓ z kd, Bounded 1 (D2 ℓ z kd)) (fd2 : ∀ ℓ z kd, Flat (D2 ℓ z kd))
    {e2 r2 q2 : Nat}
    (X2 : Log 1023 63 m → List Bool → XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (X2 ℓ z).Incomplete) (tm2 : ∀ ℓ z, XTame (X2 ℓ z))
    (D : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (hD : ∀ kd, Bounded
      ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2) (D kd))
    (fd : ∀ kd, Flat (D kd)) :
    2^64 * secSum 1023 63 p
        (jointBadTwo codes t1 R 3 p kind tk0 ctl T 8 7104 F gs
          (jointBadLast (fun ℓ z => codes2 ℓ z ++ zeros (8 * (1023+1)) t2) 8 D2 X2)
          ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2) D
          X0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 + 2 * (p + 3 * r) + 2 * (8 + 3 * r2)) *
        ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
          secCount 1023 63 p) := by
  have h := (joint_two_bad (s := 1023) (w := 63) codes t1 R 3 hR3 p hw tk0 ctl hz kind T hT link
    tkIn hr X0 inc sk res tm 8 7104 192 pilot3_roll_fit F hF gs 8 1 len
    (gamma_one 63 192 (by decide)) codes2 t2 D2 d2 fd2 X2 inc2 tm2 D hD fd).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2 + 2 * (8 + 3 * r2)) + 1) +
      2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) + (p + 3 * r) =
      60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 + 2 * (p + 3 * r) + 2 * (8 + 3 * r2) := by omega
  rw [eq] at h
  exact h

end Profile

/-! ## Example -/

section Small

/-- The condition `Fresh.FreeX` is non-empty and carries over to an annotated strategy: the
strategy `Fresh.askAt 0` requests the only spare place once, and so does its annotation, both
without marks and with a ticket mark before each request (the annotation then inserts a delivery
before the sending). There is no numerical example for `jointNext`, `jointTwo`, `jointNextAsk`
and `jointAsk`: the games of two sessions are defined for blocks of a whole number of bytes and
the Toeplitz hash. -/
theorem freeX_example :
    FreeX 0 1 [0] (Fresh.askAt 0) ∧
      FreeX 0 1 [0] (annotateX 3 (fun _ => false) (Fresh.askAt 0)) ∧
      FreeX 0 1 [0] (annotateX 3 (fun _ => true) (Fresh.askAt 0)) :=
  ⟨Fresh.fresh_free.1, freeX_annotate 0 1 3 _ _ _ Fresh.fresh_free.1,
    freeX_annotate 0 1 3 _ _ _ Fresh.fresh_free.1⟩

end Small


end JointTwo
end Retry
