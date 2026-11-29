import JointTwo

set_option autoImplicit false

/-!
# Chains of any number of sessions of the common game; the rollover step on the stream (stage M62)

Before this module, the following had been written out for the common game `Joint.veilJ`, in
which the adversary chooses the routes to read by what has been read, brings the sender late
answers and records what was read: the last session, one rollover step in which the device
composes the blocks (`Mark.wait_joint_made`, `Mark.wait_joint_made_bad`), and two sessions
(`JointTwo.lean`). This module has three things.

1. The rollover step by a ticket that stands in the stream, for the games with a late answer:
   the ladder `Late` → `LateAcc` → `Settle`/`Mark` → `Joint`, the same path as for the device
   step, with the step `Rollover.roll_next` at the base and the transfers
   `Late.stream_late_tilt`, `Late.stream_late_bound`.
2. Chains of any number of sessions of the common game, for the comparison of two worlds, for a
   bad outcome and for the key supply: the links are the last session, a session with a
   rollover in which the device composes the blocks, and a session with a rollover by a ticket
   in the stream.
3. An example with small parameters about the game with fresh strings, for the comparison with
   a subset of the values of the spare block: the identity that `Ask.ask_spares` gives for all
   values is false for a subset under a strategy that reads all the channels, and true in the
   same example under a strategy that does not read the channel. The example does not prove that
   there is no such game for the strategies of the model.

## What is proved

* `lateRoll`, `accRoll`, `faithRoll`, `jointRoll`: the games of a session with a rollover on
  the stream, in the games `Late.veilL`, `LateAcc.veilA`, `Settle.faithGame` and in the common
  game.
* `late_roll`, `late_roll_bad`, `acc_roll`, `acc_roll_bad`, `wait_roll_eq`, `wait_roll`,
  `wait_roll_bad`, `joint_roll_faith`: the layers of the ladder, one for each device step
  (`Late.late_made`, `LateAcc.acc_made`, `Mark.wait_made_eq`, `Mark.wait_made`,
  `Mark.joint_made_faith` and their variants for the bad outcome).
* `wait_joint_roll`, `wait_joint_roll_bad`: the rollover step on the stream in the common game:
  the numbers are those of the device step, `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) +
  2 · (6r + q) + 2 · (p + 3r) + 2 · (p + 3r)` for the comparison of two worlds and
  `… + (p + 3r) + (p + 3r)` for the bad outcome.
* `jointRoll_le`: the count of the common game with a rollover on the stream is at most the
  number of variants of randomness times the payoff bound.
* `JointSessions`, `joint_sessions`, `joint_sessions_swap`, `joint_sessions_both`: the
  comparison of two worlds along the whole chain: the fraction of "yes" in the first world is at
  most the fraction in the second plus `β / 2^(w+1)`, where `β` is the sum over the links
  (`joint_sessions`, a one-sided inequality); a chain with the worlds swapped is also a chain
  (`joint_sessions_swap`), so the bound holds in both directions (`joint_sessions_both`).
* `JointBadChain`, `joint_chain_bad`, `joint_bad_spare`, `joint_bad_spare_roll`: the bad
  outcome along the whole chain; links with zero spare blocks in the stream.
* `JointSpare`, `joint_spare_valid`, `joint_spare_le`, `joint_spare_chain`,
  `joint_spare_mixed`: the key supply in a chain of any number of sessions: for every valid tuple
  of values, the pair of worlds is a chain `JointSessions`; the comparison with a list of valid
  tuples and with a list that also contains invalid ones (with their share in the bound).
* `stop2`, `spyKey2`, `quietKey2`, `asked2`, `askd2`, `spy2_counts`, `quiet2_counts`,
  `bv2_cases`, `spy2_reads`, `spy2_plain_not_fresh`, `quiet2_plain_fresh`: an example on a
  two-bit block, one session of the game `Carry.veilG`: for the strategy `spyKey2`, which
  violates the reading condition, the average over the subset `{0, 1, 2}` is not equal to the
  game with fresh strings for any non-empty list of strings; for the strategy `quietKey2`,
  which satisfies it, the average over any non-empty list of values equals the game with
  strings taken one from each of all the values. Both strategies request the spare block once
  (`spy2_once`).
* `joint_sessions_three`, `joint_bad_three`, `joint_spare_three`: the definitions of the chains
  are not empty: chains of three sessions of `IC-PILOT-3` with links of all three kinds (in
  these examples no rollover takes place).

## Assumptions

In each link, the assumptions of the corresponding bound: for the last session,
`Mark.wait_joint_carry_sec` (`Mark.wait_joint_last_bad`); for a session with a device rollover,
`Mark.wait_joint_made` (`…_bad`); for a session with a rollover on the stream,
`wait_joint_roll` (`…_bad`): the assumptions of `Rollover.roll_next` on the streams, the ticket
marks `tk`, the layout and the strategy (it requests no blocks beyond the stream and brings no
packets under the reserved marking numbers `R` and `R + 1`), `XPlan.Incomplete`, `Joint.XTame`;
the payoffs are bounded, and the continuations `C`, `D` do not read the rest of the strategy or
the attempts in flight (`Routes.Flat`). Chains that follow one session under different logs and
receipt values share the number of sessions, the number of routes of the first of them, the
number of initial masks, the count bound `N` and the bound; chains `JointSpare` additionally
share the conditions `V` and `Sh` on the tuples. The count bound is the number of variants of
randomness of the game times the payoff bound: the count of each game under any secret is at
most this (`Rollover.SecTilt`). The log of each session with a rollover that the next one
receives is the log after the rollover without the observations of the rounds
(`Rollover.rollLeaf`): the next session sees what the adversary read only through the records
of the strategy itself (`Joint.recordX`), as in `JointTwo.lean`.

What the strategy type `Routes.XPlan` does not allow: all reads happen when an attempt is sent,
the number of reads is named before the first read, and there is no read of a route after
sending (as in the section "What is not here" of the module `Joint.lean`).

The payoffs after a matched late answer (`D`) are parameters within the bounds: in the bounds
for the bad outcome, a matched late answer is counted to the extent that they count it.

## What is not here

* An explicit comparison sum with values on all blocks for three or more sessions: there is
  `joint_spare_mixed`, in which the share of invalid tuples enters the bound as it is.
* Forms for the profile `IC-PILOT-3` for chains: the numbers are added over the links.
* Examples in which a rollover takes place: in the non-emptiness examples
  `joint_sessions_three`, `joint_bad_three`, `joint_spare_three` the streams are empty and the
  strategies have no steps, and there is no rollover either at the device or on the stream.
* An explicit game of the comparison world for chains: the comparison world here is the average
  over the tuples.
* An answer to the question whether, for the strategies of the model (the reading condition
  holds), there is a game with a string that does not depend on the piece, for the comparison
  with tuples without tickets. The example on a two-bit block shows only that the identity for a
  subset of values fails under a strategy that reads all the channels
  (`spy2_plain_not_fresh`), and that in the same example it holds under a strategy that does
  not read the channel (`quiet2_plain_fresh`). The earlier argument "the packet under a spare
  block depends on the piece" is neither confirmed nor refuted by this: in the example the
  dependence on the piece is visible to `spyKey2` because it reads the pad part; whether it is
  visible to the strategies of the model in another way (through the receiver, which opens a
  delivered packet with its own copy, and through the rollover rule, which reads the history)
  has not been investigated. The example says nothing about an approximate comparison; for two
  sessions of `IC-PILOT-3` there is one, through the values on all blocks with a share of
  tickets at most `2^-64` and the condition `Fresh.FreeX`, with the addition `t1 / 2^64`
  (`JointTwo.pilot3_joint_two_ask`); for chains there is none.
* Everything that is named in the sections "What is not here" of the modules `JointTwo.lean`,
  `Handout.lean`, `Mark.lean` and `Joint.lean`, except the items about a chain of any number of
  sessions and about the rollover step on the stream for the common game: this module closes
  those.

The bounds refer to the model, not to the code of the bench.
-/

namespace Retry
namespace JointChain

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr cellsSum_mass cellsSum_len cellsSum_append cellsSum_at cellsSum_const)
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
open Retry.Spare (Spares link_app zeros_len zeros_plain leaf_le spare_back)
open Retry.Handout (tilt_mixed)
open Retry.JointTwo (jointMade_le jointGame_le)

/-! ## The rollover step on the stream in the games with a late answer -/

section Stream

variable {s w m : Nat}

/-- The game `Late.veilL` of a session with a rollover on the stream: `Rollover.chainGame`, in
which the move is the game with a late answer after a refusal. `D` is the payoff after a
matched late answer. The handing out of the pieces at the end (`afters NS codes.length`) starts
at the number immediately after the stream; in the device game (`Late.lateMade`) it starts at
the number `codes.length + 2^(8(s+1))`, after the request places. The game is intended for the
marked strategy `annotate R tk P` (the ticket marks `tk` are in the theorems). -/
def lateRoll (codes : List (BitVec (8 * (s+1)))) (p : Nat) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => lateGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
    (L kd) (afterMark (afters NS codes.length (sumCont (List.range N) (C kd)))) (D kd) k p P
    pool

/-- The same in the game `LateAcc.veilA` (a late answer also after acceptance). -/
def accRoll (codes : List (BitVec (8 * (s+1)))) (p : Nat) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => accGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
    (L kd) (afterMark (afters NS codes.length (sumCont (List.range N) (C kd)))) (D kd) k p P
    pool

/-- The same in the game `Settle.faithGame`. -/
def faithRoll (codes : List (BitVec (8 * (s+1)))) (p : Nat) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
    (L kd) (afterMark (afters NS codes.length (sumCont (List.range N) (C kd)))) (D kd) k p P
    pool

/-- The common game of a session with a rollover on the stream: `Rollover.chainGame`, in which
the move is the common game of a strategy with a choice of route; `D` is the payoff after a
matched late answer. The tickets stand in the stream and are not composed by the device; the
handing out of the pieces at the end starts at the number immediately after the stream, as in
`lateRoll`. The game is intended for the marked strategy `annotateX R tk X` (the ticket marks
`tk` are in the theorems). -/
def jointRoll (codes : List (BitVec (8 * (s+1)))) (p : Nat) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (X : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
    (L kd) (afterMark (afters NS codes.length (sumCont (List.range N) (C kd)))) (D kd) k p X
    pool

/-- A session with a rollover by a ticket on the stream in the game with a late answer
`Late.veilL`: comparison of two worlds. This is `Late.late_made` for a game on the stream: the
rollover step `Rollover.roll_next` and the transfer `Late.stream_late_tilt`. The number is the
bound of `roll_next` with the addition `2 · (p + 3r)` for the late answers after a refusal; the
next stage is any pair of games with a bound `β`. The assumptions are those of `roll_next` (the
ticket marks `tk` on the stream, the strategy requests no blocks beyond the stream and brings
no packets under the reserved marking numbers `R` and `R + 1`), and the payoffs `D` are at most
`N`. -/
theorem late_roll (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0)
    (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ0 Γ1 : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecTilt s w p2 (Γ0 ℓ z) (Γ1 ℓ z) N β)
    (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
    (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ N)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd)) :
    SecTilt s w p
      (lateRoll codes0 p (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
        (annotate R tk P0))
      (lateRoll codes1 p (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1
        (annotate R tk P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r)) :=
  stream_late_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    codes0 codes1 p _
    (annotate_incomplete R _ P0 inc) _ _
    (fun kd => afterMark (afters (List.range R) codes0.length
      (sumCont (List.range N) (C0 kd))))
    (fun kd => afterMark (afters (List.range R) codes1.length
      (sumCont (List.range N) (C1 kd)))) D0 D1 N _
    (Spare.leaf_le ctl R p t _ gs A0 B0 H0 _ Rf N a0 bb0 h0 (fun ℓ _ => (hΓ ℓ _).le0 _ _ _) hR)
    (Spare.leaf_le ctl R p t _ gs A1 B1 H1 _ Rf N a1 bb1 h1 (fun ℓ _ => (hΓ ℓ _).le1 _ _ _) hR)
    (fun kd => chainCont_bounded N _ _ (C0 kd) (b0 kd))
    (fun kd => chainCont_bounded N _ _ (C1 kd) (b1 kd)) d0 d1
    (roll_next codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr
      P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1 B0 B1
      a0 a1 bb0 bb1 C0 C1 b0 b1)



/-- The same for the bad outcome: the bound `ChainBad.roll_bad` with the addition `p + 3r`. -/
theorem late_roll_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat)
    (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes.length P0)
    (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecBound s w p2 (Γ ℓ z) N β)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) :
    SecBound s w p
      (lateRoll codes p (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
          (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
        N (fun _ _ => allCont) D
        (annotate R tk P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r)) :=
  stream_late_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    codes p _ (annotate_incomplete R _ P0 inc) _
    (fun _ => afterMark (afters (List.range R) codes.length
      (sumCont (List.range N) (fun _ => allCont)))) D N _
    (Spare.leaf_le ctl R p t _ gs (fun _ => allLeaf N) (fun _ => allLeaf N) (fun _ _ => N) _
      (fun _ => 0) N (fun _ _ _ _ _ _ _ _ => Nat.le_refl _)
      (fun _ _ _ _ _ _ _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
      (fun ℓ _ => (hΓ ℓ _).le _ _ _) (fun _ => Nat.zero_le _))
    (fun _ => chainCont_bounded N _ _ (fun _ => allCont) (fun _ => allCont_bounded)) hD
    (ChainBad.roll_bad codes R t ht p hw tk ctl link tkIn hr P0 inc sk res p2 rest
      κ fit F hF gs a γ len hγ Γ N β hΓ)



/-- A session with a rollover on the stream in the game `LateAcc.veilA` (a late answer also
after acceptance): any bound `β` for a pair of games `lateRoll` gives the bound
`β + 2 · (p + 3r)` for the pair of games `accRoll`. This is `LateAcc.acc_made` for a game on
the stream. Assumptions: the strategy reads at most `m` channels out of `m + 1` in each
sending (`VPlan.Incomplete`); the leaf payoffs and the payoffs `D` are at most `N`, and the
payoffs `C` are at most one. -/
theorem acc_roll (codes0 codes1 : List (BitVec (8 * (s+1)))) (p : Nat)
    (NS : List Nat)
    (L0 L1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (hL0 : ∀ kd e' sy air lost g st hist, L0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hL1 : ∀ kd e' sy air lost g st hist, L1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
    (ht : SecTilt s w p (lateRoll codes0 p NS L0 N C0 D0 P)
      (lateRoll codes1 p NS L1 N C1 D1 P)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecTilt s w p (accRoll codes0 p NS L0 N C0 D0 P) (accRoll codes1 p NS L1 N C1 D1 P)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + 2 * (p + 3 * r)) :=
  acc_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (streamText codes0) (streamText codes1) p P inc L0 L1
    (fun kd => afterMark (afters NS codes0.length
      (sumCont (List.range N) (C0 kd))))
    (fun kd => afterMark (afters NS codes1.length
      (sumCont (List.range N) (C1 kd)))) D0 D1 N β hL0 hL1
    (fun kd => chainCont_bounded N _ _ (C0 kd) (b0 kd))
    (fun kd => chainCont_bounded N _ _ (C1 kd) (b1 kd)) d0 d1 ht



/-- The same for an upper bound: a bound `β` for the game `lateRoll` gives `β + (p + 3r)` for
the game `accRoll`. The assumptions are those of `acc_roll`. -/
theorem acc_roll_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (hL : ∀ kd e' sy air lost g st hist, L kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (b : ∀ kd i, Bounded 1 (C kd i)) (hD : ∀ kd, Bounded N (D kd))
    (hb : SecBound s w p (lateRoll codes p NS L N C D P)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecBound s w p (accRoll codes p NS L N C D P)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + (p + 3 * r)) :=
  acc_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (streamText codes) p P inc L
    (fun kd => afterMark (afters NS codes.length
      (sumCont (List.range N) (C kd)))) D N β hL
    (fun kd => chainCont_bounded N _ _ (C kd) (b kd)) hD hb



/-- The game `Settle.faithGame` on the stream with a rollover is the game `LateAcc.accGame` of
the strategy with marks (`Mark.late`) with the payoffs lifted. This is `Mark.wait_made_eq` for a
game on the stream. Assumptions: `Settle.Tame`; the number `M` is at least the delivery bound
`r` and the reserved marking number `R`, and the strategy makes no deliveries under the numbers
from `M + 2` on (`Mark.Below`); the payoffs `C` of the next stages and the payoff `D` do not
read the rest of the strategy (`Deaf`). -/
theorem wait_roll_eq (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (R M : Nat) (tk : Nat → Bool) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : Tame P) (hr : r ≤ M)
    (hR : R ≤ M) (hb : Below M P)
    (dc : ∀ kd i, Deaf (C kd i)) (dd : ∀ kd, Deaf (D kd)) :
    faithRoll codes p NS L N C D (annotate R tk P) =
      accRoll codes p NS (fun kd => liftL M (L kd)) N (fun kd i => liftC M (C kd i))
        (fun kd => liftC M (D kd)) (annotate R tk (late M [] [] [] P)) :=
  funext fun kd => funext fun k => funext fun pool => by
    show faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
        (L kd)
        (afterMark (afters NS codes.length (sumCont (List.range N) (C kd))))
        (D kd) k p (annotate R tk P) pool =
      accGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
        (liftL M (L kd))
        (afterMark (afters NS codes.length
          (sumCont (List.range N) (fun i => liftC M (C kd i)))))
        (liftC M (D kd)) k p (annotate R tk (late M [] [] [] P)) pool
    rw [← lift_chain M NS _ (List.range N) (C kd), ← late_annotate M R tk [] [] [] P]
    exact wait_game (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
      M (blind_stream codes) (fun _ _ _ _ _ => rfl) (L kd) _ (D kd)
      (deaf_afterMark _ (deaf_afters _ (deaf_sumCont _ _ (dc kd)) NS _)) (dd kd) k p
      (annotate R tk P) (tame_annotate R tk P tm) hr (below_annotate M R hR tk P hb) pool



/-- A session with a rollover on the stream in the game `Settle.faithGame`: comparison of two
worlds for payoffs that may read Alice's wait marks. This is `Mark.wait_made` for a game on the
stream. The number is the bound of `late_roll` with one more addition `2 · (p + 3r)`. The
assumptions are those of `late_roll`, `Settle.Tame`, and the payoffs `C`, `D` do not read the
rest of the strategy (`Deaf`). -/
theorem wait_roll (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0)
    (res : Reserved R P0) (tm : Tame P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ0 Γ1 : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecTilt s w p2 (Γ0 ℓ z) (Γ1 ℓ z) N β)
    (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
    (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ N)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
    (fc0 : ∀ kd i, Deaf (C0 kd i)) (fc1 : ∀ kd i, Deaf (C1 kd i))
    (fd0 : ∀ kd, Deaf (D0 kd)) (fd1 : ∀ kd, Deaf (D1 kd)) :
    SecTilt s w p
      (faithRoll codes0 p (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
        (annotate R tk P0))
      (faithRoll codes1 p (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1
        (annotate R tk P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r) +
        2 * (p + 3 * r)) := by
  obtain ⟨N0, hN0⟩ := below_exists P0
  have hb : Below (N0 + R) P0 := below_mono N0 _ (Nat.le_add_right _ _) P0 hN0
  have hRM : R ≤ N0 + R := Nat.le_add_left _ _
  have e0 := wait_roll_eq codes0 p (List.range R)
    (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
        (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0 R (N0 + R)
    tk P0 tm (Nat.le_trans hr hRM) hRM hb
    fc0 fd0
  have l0 : (fun kd => liftL (N0 + R) (badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf)))) =
      (fun kd => badLeaf (liftL (N0 + R) (B0 kd)) (splitLeaf (liftL (N0 + R) (A0 kd))
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) (fun ℓ => H0 (Recall.unmark (N0 + R) ℓ))
          (nextPay p2 (benchBits s w p2 rest) (fun ℓ => F (Recall.unmark (N0 + R) ℓ))
            (fun ℓ => Γ0 (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ))))) :=
    funext fun kd => lift_roll (N0 + R) (A0 kd) (B0 kd) ctl _ p t _ gs H0 _ Rf
  have e1 := wait_roll_eq codes1 p (List.range R)
    (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
        (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1 R (N0 + R)
    tk P0 tm (Nat.le_trans hr hRM) hRM hb
    fc1 fd1
  have l1 : (fun kd => liftL (N0 + R) (badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf)))) =
      (fun kd => badLeaf (liftL (N0 + R) (B1 kd)) (splitLeaf (liftL (N0 + R) (A1 kd))
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) (fun ℓ => H1 (Recall.unmark (N0 + R) ℓ))
          (nextPay p2 (benchBits s w p2 rest) (fun ℓ => F (Recall.unmark (N0 + R) ℓ))
            (fun ℓ => Γ1 (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ))))) :=
    funext fun kd => lift_roll (N0 + R) (A1 kd) (B1 kd) ctl _ p t _ gs H1 _ Rf
  rw [e0, e1, l0, l1]
  exact acc_roll codes0 codes1 p (List.range R) _ _ N _
    (fun kd i => liftC (N0 + R) (C0 kd i)) (fun kd i => liftC (N0 + R) (C1 kd i))
    (fun kd => liftC (N0 + R) (D0 kd)) (fun kd => liftC (N0 + R) (D1 kd)) _
    (annotate_incomplete R _ _ (late_incomplete (N0 + R) [] [] [] P0 inc))
    (Spare.leaf_le ctl R p t _ (fun ℓ => gs (Recall.unmark (N0 + R) ℓ))
      (fun kd => liftL (N0 + R) (A0 kd)) (fun kd => liftL (N0 + R) (B0 kd))
      (fun ℓ => H0 (Recall.unmark (N0 + R) ℓ)) _ (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ)) N
      (fun kd e' _ air lost g _ hist => a0 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => bb0 kd e' _ air lost g _ hist)
      (fun _ ys => h0 _ ys) (fun _ _ => (hΓ _ _).le0 _ _ _) (fun _ => hR _))
    (Spare.leaf_le ctl R p t _ (fun ℓ => gs (Recall.unmark (N0 + R) ℓ))
      (fun kd => liftL (N0 + R) (A1 kd)) (fun kd => liftL (N0 + R) (B1 kd))
      (fun ℓ => H1 (Recall.unmark (N0 + R) ℓ)) _ (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ)) N
      (fun kd e' _ air lost g _ hist => a1 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => bb1 kd e' _ air lost g _ hist)
      (fun _ ys => h1 _ ys) (fun _ _ => (hΓ _ _).le1 _ _ _) (fun _ => hR _))
    (fun kd i => bounded_lift (N0 + R) 1 _ (b0 kd i))
    (fun kd i => bounded_lift (N0 + R) 1 _ (b1 kd i))
    (fun kd => bounded_lift (N0 + R) N _ (d0 kd)) (fun kd => bounded_lift (N0 + R) N _ (d1 kd))
    (late_roll codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr
      (late (N0 + R) [] [] [] P0) (late_incomplete (N0 + R) [] [] [] P0 inc)
      (late_skipsFrom (N0 + R) _ [] [] [] P0 sk) (late_reserved (N0 + R) R hRM [] [] [] P0 res)
      p2 rest κ fit (fun ℓ => F (Recall.unmark (N0 + R) ℓ)) (fun _ x => hF _ x)
      (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) a γ (fun _ => len _) hγ
      (fun ℓ => Γ0 (Recall.unmark (N0 + R) ℓ)) (fun ℓ => Γ1 (Recall.unmark (N0 + R) ℓ)) N β
      (fun _ z => hΓ _ z)
      (fun ℓ => H0 (Recall.unmark (N0 + R) ℓ)) (fun ℓ => H1 (Recall.unmark (N0 + R) ℓ))
      (fun _ ys => h0 _ ys) (fun _ ys => h1 _ ys)
      (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ)) (fun _ => hR _)
      (fun kd => liftL (N0 + R) (A0 kd)) (fun kd => liftL (N0 + R) (A1 kd))
      (fun kd => liftL (N0 + R) (B0 kd)) (fun kd => liftL (N0 + R) (B1 kd))
      (fun kd e' _ air lost g _ hist => a0 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => a1 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => bb0 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => bb1 kd e' _ air lost g _ hist)
      (fun kd i => liftC (N0 + R) (C0 kd i)) (fun kd i => liftC (N0 + R) (C1 kd i))
      (fun kd i => bounded_lift (N0 + R) 1 _ (b0 kd i))
      (fun kd i => bounded_lift (N0 + R) 1 _ (b1 kd i))
      (fun kd => liftC (N0 + R) (D0 kd)) (fun kd => liftC (N0 + R) (D1 kd))
      (fun kd => bounded_lift (N0 + R) N _ (d0 kd))
      (fun kd => bounded_lift (N0 + R) N _ (d1 kd)))



/-- The same for the bad outcome: the bound `late_roll_bad` with one more addition
`p + 3r`. -/
theorem wait_roll_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat)
    (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes.length P0)
    (res : Reserved R P0) (tm : Tame P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecBound s w p2 (Γ ℓ z) N β)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) (fd : ∀ kd, Deaf (D kd)) :
    SecBound s w p
      (faithRoll codes p (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
          (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
        N (fun _ _ => allCont) D
        (annotate R tk P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) +
        (p + 3 * r)) := by
  obtain ⟨N0, hN0⟩ := below_exists P0
  have hb : Below (N0 + R) P0 := below_mono N0 _ (Nat.le_add_right _ _) P0 hN0
  have hRM : R ≤ N0 + R := Nat.le_add_left _ _
  have e0 := wait_roll_eq codes p (List.range R)
    (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0)))) N
    (fun _ _ => allCont) D R (N0 + R) tk P0 tm
    (Nat.le_trans hr hRM) hRM hb (fun _ _ => deaf_allCont) fd
  have l0 : (fun (_ : List Bool) => liftL (N0 + R) (badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
          (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))) =
      (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) (fun _ _ => N)
          (nextPay p2 (benchBits s w p2 rest) (fun ℓ => F (Recall.unmark (N0 + R) ℓ))
            (fun ℓ => Γ (Recall.unmark (N0 + R) ℓ))) (fun _ => 0)))) :=
    funext fun _ => lift_roll (N0 + R) (allLeaf N) (allLeaf N) ctl _ p t _ gs (fun _ _ => N) _
      (fun _ => 0)
  have c0 : (fun (_ : List Bool) (_ : Nat) => liftC (N0 + R)
        (allCont (K := List Bool) (d := 8 * (s+1)) (v := w+1) (w := w+1) (c := w+1)
          (m := m))) = (fun _ _ => allCont) := rfl
  rw [e0, l0, c0]
  exact acc_roll_bad codes p (List.range R) _ N _ _ (fun kd => liftC (N0 + R) (D kd)) _
    (annotate_incomplete R _ _ (late_incomplete (N0 + R) [] [] [] P0 inc))
    (Spare.leaf_le ctl R p t _ (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) (fun _ => allLeaf N)
      (fun _ => allLeaf N) (fun _ _ => N) _ (fun _ => 0) N
      (fun _ _ _ _ _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ _ _ _ _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _) (fun _ _ => (hΓ _ _).le _ _ _) (fun _ => Nat.zero_le _))
    (fun _ _ => allCont_bounded) (fun kd => bounded_lift (N0 + R) N _ (hD kd))
    (late_roll_bad codes R t ht p hw tk ctl link tkIn hr
      (late (N0 + R) [] [] [] P0) (late_incomplete (N0 + R) [] [] [] P0 inc)
      (late_skipsFrom (N0 + R) _ [] [] [] P0 sk) (late_reserved (N0 + R) R hRM [] [] [] P0 res)
      p2 rest κ fit (fun ℓ => F (Recall.unmark (N0 + R) ℓ)) (fun _ x => hF _ x)
      (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) a γ (fun _ => len _) hγ
      (fun ℓ => Γ (Recall.unmark (N0 + R) ℓ)) N β (fun _ z => hΓ _ z)
      (fun kd => liftC (N0 + R) (D kd)) (fun kd => bounded_lift (N0 + R) N _ (hD kd)))



/-- The common game of the marked strategy on the stream with a rollover is the same function
as `Settle.faithGame` of its translation `echoFix noTab (tr X)`. This is
`Mark.joint_made_faith` for a game on the stream. Assumption: the continuations `C` and `D` do
not read the rest of the strategy or the attempts in flight (`Routes.Flat`). -/
theorem joint_roll_faith (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (R : Nat) (tk : Nat → Bool) {e r q : Nat}
    (X : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (fc : ∀ kd i, Flat (C kd i)) (fd : ∀ kd, Flat (D kd)) :
    jointRoll codes p NS L N C D (annotateX R tk X) =
      faithRoll codes p NS L N C D (annotate R tk (echoFix noTab (tr X))) :=
  funext fun kd => funext fun k => funext fun pool => by
    show jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
        (L kd)
        (afterMark (afters NS codes.length (sumCont (List.range N) (C kd))))
        (D kd) k p (annotateX R tk X) pool =
      faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes)
        (L kd)
        (afterMark (afters NS codes.length (sumCont (List.range N) (C kd))))
        (D kd) k p (annotate R tk (echoFix noTab (tr X))) pool
    rw [joint_faith _ _ _ _ _ _
      (flat_afterMark _ (flat_afters _ (flat_sumCont _ _ (fc kd)) NS _)) (fd kd), tr_annotate,
      echoFix_annotate]



/-- A session with a rollover by a ticket on the stream in the common game: comparison of two
worlds. The adversary chooses the routes to read by what has been read, brings the sender late
answers and records what was read; the payoffs may read Alice's wait marks. This is
`Mark.wait_joint_made` for a game on the stream in which the tickets stand in the stream
(`Rollover.roll_next`) and are not composed by the device. The number is the same:
`2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q) + 2 · (p + 3r) + 2 · (p + 3r)`.
The assumptions are those of `Rollover.roll_next` on the streams, the marks and the layout, and
on the strategies `X0`: `XPlan.Incomplete`, `XPlan.SkipsFrom` (the strategy requests no blocks
beyond the stream), `XPlan.Reserved` (it brings no packets under the numbers `R` and `R + 1`),
`Joint.XTame`; the payoffs `C`, `D` are bounded and do not read the rest of the strategy or the
attempts in flight (`Routes.Flat`). -/
theorem wait_joint_roll (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom codes1.length)
    (res : X0.Reserved R) (tm : XTame X0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ0 Γ1 : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecTilt s w p2 (Γ0 ℓ z) (Γ1 ℓ z) N β)
    (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
    (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ N)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
    (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    SecTilt s w p
      (jointRoll codes0 p (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
        (annotateX R tk X0))
      (jointRoll codes1 p (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1
        (annotateX R tk X0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r) +
        2 * (p + 3 * r)) := by
  have e0 := joint_roll_faith codes0 p (List.range R)
    (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
        (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0 R
    tk X0 fc0 fd0
  have e1 := joint_roll_faith codes1 p (List.range R)
    (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
        (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1 R
    tk X0 fc1 fd1
  rw [e0, e1]
  exact wait_roll codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr
    (echoFix noTab (tr X0)) (echoFix_incomplete _ _ (tr_incomplete X0 inc))
    (echoFix_skipsFrom _ _ _ (skipsFrom_tr _ X0 sk))
    (echoFix_reserved R _ _ (reserved_tr R X0 res)) (echoFix_tame _ _ (tame_tr X0 tm))
    p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0
    bb1 C0 C1 b0 b1 D0 D1 d0 d1 (fun kd i => deaf_of_flat _ (fc0 kd i))
    (fun kd i => deaf_of_flat _ (fc1 kd i)) (fun kd => deaf_of_flat _ (fd0 kd))
    (fun kd => deaf_of_flat _ (fd1 kd))



/-- The same for the bad outcome: the number of `ChainBad.roll_bad` with the additions
`(p + 3r) + (p + 3r)`. The payoff `D` after a matched late answer is a parameter within the
bound that does not read the rest of the strategy or the attempts in flight. -/
theorem wait_joint_roll_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat)
    (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom codes.length)
    (res : X0.Reserved R) (tm : XTame X0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecBound s w p2 (Γ ℓ z) N β)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) (fd : ∀ kd, Flat (D kd)) :
    SecBound s w p
      (jointRoll codes p (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
          (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
        N (fun _ _ => allCont) D
        (annotateX R tk X0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) +
        (p + 3 * r)) := by
  have e0 := joint_roll_faith codes p (List.range R)
    (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0)))) N
    (fun _ _ => allCont) D R tk X0
    (fun _ _ => flat_allCont) fd
  rw [e0]
  exact wait_roll_bad codes R t ht p hw tk ctl link tkIn hr
    (echoFix noTab (tr X0)) (echoFix_incomplete _ _ (tr_incomplete X0 inc))
    (echoFix_skipsFrom _ _ _ (skipsFrom_tr _ X0 sk))
    (echoFix_reserved R _ _ (reserved_tr R X0 res)) (echoFix_tame _ _ (tame_tr X0 tm))
    p2 rest κ fit F hF gs a γ len hγ Γ N β hΓ D hD (fun kd => deaf_of_flat _ (fd kd))

/-- The count of the common game of a session with a rollover on the stream, for all `kd`, `k`,
`pool`, is at most `N · veilSize^e`, the number of variants of randomness of the game times the
payoff bound `N`, like `JointTwo.jointMade_le`. Assumptions: the leaf payoff is at most `N`
per variant, the payoffs `C` are at most one, and the payoff `D` is at most `N`. -/
theorem jointRoll_le (codes : List (BitVec (8 * (s+1)))) (p : Nat) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (hL : ∀ kd e' sy air lost g st hist, L kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hC : ∀ kd i, Bounded 1 (C kd i))
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (kd k : List Bool)
    (pool : List (MCell (w+1))) :
    jointRoll codes p NS L N C D A kd k pool ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e :=
  JointTwo.veilJ_le (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (streamText codes) N (L kd)
    (afterMark (afters NS codes.length (sumCont (List.range N) (C kd))))
    (D kd) (hL kd)
    (fun e r q stop k sy mm air lost g st hist next pool fl =>
      afters_bounded N _ (fun e r q stop k sy mm air lost g st hist next pool fl => by
        show mass (List.range N)
          (fun i => C kd i e stop k sy mm air lost g st hist next pool fl) ≤ _
        have each := mass_mono (List.range N)
          (fun i => hC kd i e r q stop k sy mm air lost g st hist next pool fl)
        rw [mass_const, List.length_range, Nat.one_mul] at each
        exact each) NS codes.length e r q stop k sy mm air lost g st hist
        (thenMark next) pool fl)
    (hD kd) k A (init p) [] [] [] Watch.start State.start [] pool (fun _ => none) [] [] []

end Stream

/-! ## A chain of any number of sessions of the common game: comparison of two worlds -/

section Sessions

variable {s w : Nat}

/-- A chain of sessions of the common game for the comparison of two worlds: a pair of games
from the secret, one for each world, the number of sessions `n`, the count bound `N` (the count
of each game under any secret is at most `N`: the number of variants of randomness times the
payoff bound) and a bound `β`. In each session the adversary chooses the routes to read by what
has been read, brings the sender late answers and records what was read.

* `last`: the last session: the common game on the stream `codes0` or `codes1` of the same
  shape; the bound is `19r + 3q + 4 · (p + 3r)` (`Mark.wait_joint_carry_sec`).
* `device`: a session with a rollover in which the device composes the blocks: the common game
  of the device `Joint.jointMade` in each world; it is followed by a chain of `n` sessions, a
  separate one (`next`) for each log of this session after the rollover and each receipt value.
  All these chains share the same number of sessions `n`, number of routes of the first of them
  `m'`, number of initial masks `p2`, count bound `N` and bound `β`. The assumptions are those
  of `Mark.wait_joint_made`. The bound is
  `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q) + 2 · (p + 3r) + 2 · (p + 3r)`.
* `roll`: a session with a rollover by a ticket that stands in the stream (marks `tk`): the
  common game on the stream `jointRoll`; the assumptions are those of `wait_joint_roll`
  (`Rollover.roll_next` on the streams and the strategy, and `Mark.wait_joint_made` on the
  payoffs); the bound is the same as for `device`. -/
inductive JointSessions (s w : Nat) :
    Nat → Nat → Nat → FromSecret w → FromSecret w → Nat → Nat → Prop
  | last {m : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
      (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
      (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
      (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
      (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
      (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
      (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
      JointSessions s w 1 m p
        (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p A pool)
        (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p A pool)
        (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (19 * r + 3 * q + 4 * (p + 3 * r))
  | device {m m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
      (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
      (kind : Nat → Bool)
      (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
      (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
      (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk0 j)
      (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk0 j)
      (tkIn : ∀ j, tk0 j = true → j < codes1.length)
      {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
      (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes1.length + 2^(8 * (s+1))))
      (res : X0.Reserved R) (tm : XTame X0)
      (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
      (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
      (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
      (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
      (Γ0 Γ1 : Log s w m → List Bool → FromSecret w) (N β : Nat)
      (next : ∀ ℓ z, JointSessions s w n m' p2 (Γ0 ℓ z) (Γ1 ℓ z) N β)
      (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
      (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
      (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ N)
      (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
      (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
      (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
      (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
      JointSessions s w (n+1) m p
        (jointMade codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
            (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
          (annotateX R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0))
        (jointMade codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
            (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1
          (annotateX R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0))
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) +
          2 * (p + 3 * r) + 2 * (p + 3 * r))
  | roll {m m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
      (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
      (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
      (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
      (tkIn : ∀ j, tk j = true → j < codes1.length)
      {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
      (inc : X0.Incomplete) (sk : X0.SkipsFrom codes1.length)
      (res : X0.Reserved R) (tm : XTame X0)
      (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
      (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
      (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
      (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
      (Γ0 Γ1 : Log s w m → List Bool → FromSecret w) (N β : Nat)
      (next : ∀ ℓ z, JointSessions s w n m' p2 (Γ0 ℓ z) (Γ1 ℓ z) N β)
      (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
      (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
      (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ N)
      (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
      (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
      (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
      (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
      JointSessions s w (n+1) m p
        (jointRoll codes0 p (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
            (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
          (annotateX R tk X0))
        (jointRoll codes1 p (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
            (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1
          (annotateX R tk X0))
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) +
          2 * (p + 3 * r) + 2 * (p + 3 * r))

/-- Comparison of two worlds along the whole chain of sessions of the common game, in one
direction. For every chain `JointSessions`, the fraction of "yes" in the first world is at most
the fraction in the second plus `β / 2^(w+1)`, where `β` is the sum over the sessions:
`19r + 3q + 4 · (p + 3r)` for the last one and `60r + 10q + γ + 4 · (p + 3r)` for each
session with a rollover, whatever the rollover. The inequality is one-sided; the other
direction is given by `joint_sessions_both`. This is `Rollover.sessions_tilt` and
`Compose.made_sessions` for the common game; the assumptions are, in each session, those of its
link: `Mark.wait_joint_carry_sec` for the last one, `Mark.wait_joint_made` for a session with a
device rollover, `wait_joint_roll` for a session with a rollover by a ticket in the stream. -/
theorem joint_sessions : ∀ {n m p : Nat} {Γ0 Γ1 : FromSecret w} {N β : Nat},
    JointSessions s w n m p Γ0 Γ1 N β → SecTilt s w p Γ0 Γ1 N β
  | _, _, _, _, _, _, _, .last codes0 codes1 same p A inc tm T M C0 C1 D0 D1 b0 b1 d0 d1 fc0 fc1
      fd0 fd1 =>
    wait_joint_carry_sec codes0 codes1 same p A inc tm T M C0 C1 D0 D1 b0 b1 d0 d1 fc0 fc1 fd0
      fd1
  | _, _, _, _, _, _, _, .device codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1
      tkIn hr X0 inc sk res tm p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β next H0 H1 h0 h1 Rf
      hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1 =>
    wait_joint_made codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1 tkIn hr X0 inc
      sk res tm p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β (fun ℓ z => joint_sessions (next ℓ z))
      H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1
  | _, _, _, _, _, _, _, .roll codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr X0 inc
      sk res tm p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β next H0 H1 h0 h1 Rf hR A0 A1 B0 B1
      a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1 =>
    wait_joint_roll codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr X0 inc sk res tm
      p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β (fun ℓ z => joint_sessions (next ℓ z)) H0 H1 h0
      h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1

/-- A chain with the worlds swapped is also a chain `JointSessions`, with the same number of
sessions, count bound and bound: the links of all three kinds are symmetric in the worlds (for
`device` and `roll`, the marks, the count `sk` and `tkIn` carry over to the other stream through
the equality of lengths `hlen`). -/
theorem joint_sessions_swap : ∀ {n m p : Nat} {Γ0 Γ1 : FromSecret w} {N β : Nat},
    JointSessions s w n m p Γ0 Γ1 N β → JointSessions s w n m p Γ1 Γ0 N β
  | _, _, _, _, _, _, _, .last codes0 codes1 same p A inc tm T M C0 C1 D0 D1 b0 b1 d0 d1 fc0 fc1
      fd0 fd1 =>
    .last codes1 codes0 (fun j => (same j).symm) p A inc tm T M C1 C0 D1 D0 b1 b0 d1 d0 fc1 fc0
      fd1 fd0
  | _, _, _, _, _, _, _, .device codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1
      tkIn hr X0 inc sk res tm p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β next H0 H1 h0 h1 Rf
      hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1 => by
    have tkIn' : ∀ j, tk0 j = true → j < codes0.length := fun j h => by
      rw [hlen]; exact tkIn j h
    have sk' : X0.SkipsFrom (codes0.length + 2^(8 * (s+1))) := by
      rw [hlen]; exact sk
    have c := JointSessions.device codes1 codes0 hlen.symm R t ht p hw tk0 ctl kind T hT link1
      link0 tkIn' hr X0 inc sk' res tm p2 rest κ fit F hF gs a γ len hγ Γ1 Γ0 N β
      (fun ℓ z => joint_sessions_swap (next ℓ z)) H1 H0 h1 h0 Rf hR A1 A0 B1 B0 a1 a0 bb1 bb0
      C1 C0 b1 b0 D1 D0 d1 d0 fc1 fc0 fd1 fd0
    rw [hlen] at c
    exact c
  | _, _, _, _, _, _, _, .roll codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr X0 inc
      sk res tm p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β next H0 H1 h0 h1 Rf hR A0 A1 B0 B1
      a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1 => by
    have tkIn' : ∀ j, tk j = true → j < codes0.length := fun j h => by
      rw [hlen]; exact tkIn j h
    have sk' : X0.SkipsFrom codes0.length := by
      rw [hlen]; exact sk
    exact JointSessions.roll codes1 codes0 hlen.symm R t ht p hw tk ctl link1 link0 tkIn' hr X0
      inc sk' res tm p2 rest κ fit F hF gs a γ len hγ Γ1 Γ0 N β
      (fun ℓ z => joint_sessions_swap (next ℓ z)) H1 H0 h1 h0 Rf hR A1 A0 B1 B0 a1 a0 bb1 bb0
      C1 C0 b1 b0 D1 D0 d1 d0 fc1 fc0 fd1 fd0

/-- Comparison of two worlds along the whole chain of sessions of the common game, in both
directions: `joint_sessions` for the chain and for the chain with the worlds swapped
(`joint_sessions_swap`). The fractions of "yes" of the two worlds differ by at most
`β / 2^(w+1)` in both directions; the assumptions are the same as for `joint_sessions`. -/
theorem joint_sessions_both {n m p : Nat} {Γ0 Γ1 : FromSecret w} {N β : Nat}
    (c : JointSessions s w n m p Γ0 Γ1 N β) :
    SecTilt s w p Γ0 Γ1 N β ∧ SecTilt s w p Γ1 Γ0 N β :=
  ⟨joint_sessions c, joint_sessions (joint_sessions_swap c)⟩

end Sessions

/-! ## A chain of any number of sessions of the common game: bad outcome -/

section Bad

variable {s w : Nat}

/-- A chain of sessions of the common game for the bad outcome: a game from the secret of the
first session, the number of sessions `n`, the count bound `N` (the count of the game under any
secret is at most `N`) and a bound `β`.

* `last`: the last session: the common game on the stream `codes` that counts the bad outcome
  (`badSplit`), the payoff `D` after a matched late answer is at most one; the bound is
  `11r + 2q + 2 · (p + 3r)` (`Mark.wait_joint_last_bad`).
* `device`: a session with a rollover in which the device composes the blocks, with the payoffs
  of the game `Mark.wait_joint_made_bad`; it is followed by a chain of `n` sessions, a separate
  one (`next`) for each log of this session after the rollover and each receipt value, with a
  common number of sessions, number of routes of the first of them, number of initial masks,
  count bound `N` and bound `β`. The assumptions are those of `Mark.wait_joint_made_bad`. The
  bound is `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q) + (p + 3r) + (p + 3r)`.
* `roll`: the same for a session with a rollover by a ticket that stands in the stream
  (`jointRoll`); the assumptions are those of `wait_joint_roll_bad`; the bound is the same.

After a matched late answer the game pays the payoff `D`, a parameter within the bound. -/
inductive JointBadChain (s w : Nat) : Nat → Nat → Nat → FromSecret w → Nat → Nat → Prop
  | last {m : Nat} (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
      (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
      (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (hD : ∀ kd, Bounded 1 (D kd)) (fd : ∀ kd, Flat (D kd)) :
      JointBadChain s w 1 m p
        (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p
          A pool)
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (11 * r + 2 * q + 2 * (p + 3 * r))
  | device {m m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R)
      (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
      (ctl : BitVec (8 * (s+1)) → Bool) (kind : Nat → Bool)
      (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
      (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
      (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
      (tkIn : ∀ j, tk0 j = true → j < codes.length)
      {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
      (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes.length + 2^(8 * (s+1))))
      (res : X0.Reserved R) (tm : XTame X0)
      (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
      (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
      (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
      (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
      (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
      (next : ∀ ℓ z, JointBadChain s w n m' p2 (Γ ℓ z) N β)
      (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (hD : ∀ kd, Bounded N (D kd)) (fd : ∀ kd, Flat (D kd)) :
      JointBadChain s w (n+1) m p
        (jointMade codes p T (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
          (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
            (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
          N (fun _ _ => allCont) D
          (annotateX R (Compose.tkMade codes.length (8 * (s+1)) kind tk0) X0))
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) +
          (p + 3 * r))
  | roll {m m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R)
      (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool)
      (ctl : BitVec (8 * (s+1)) → Bool)
      (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
      (tkIn : ∀ j, tk j = true → j < codes.length)
      {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
      (inc : X0.Incomplete) (sk : X0.SkipsFrom codes.length)
      (res : X0.Reserved R) (tm : XTame X0)
      (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
      (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
      (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
      (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
      (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
      (next : ∀ ℓ z, JointBadChain s w n m' p2 (Γ ℓ z) N β)
      (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (hD : ∀ kd, Bounded N (D kd)) (fd : ∀ kd, Flat (D kd)) :
      JointBadChain s w (n+1) m p
        (jointRoll codes p (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
          (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
            (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
          N (fun _ _ => allCont) D
          (annotateX R tk X0))
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) +
          (p + 3 * r))

/-- The bad outcome along the whole chain of sessions of the common game. For every chain
`JointBadChain`, the fraction of variants in which a bad outcome happened somewhere is at most
`β / 2^(w+1)`, where `β` is the sum over the sessions: `11r + 2q + 2 · (p + 3r)` for the last
one and `60r + 10q + γ + 2 · (p + 3r)` for each session with a rollover, whatever the rollover.
This is `ChainBad.chain_bad` and `Compose.made_chain_bad` for the common game; the assumptions
are, in each session, those of its link: `Mark.wait_joint_last_bad` for the last one,
`Mark.wait_joint_made_bad` for a session with a device rollover, `wait_joint_roll_bad` for a
session with a rollover by a ticket in the stream. A matched late answer is counted to the
extent that the payoffs `D` count it. -/
theorem joint_chain_bad : ∀ {n m p : Nat} {Γ : FromSecret w} {N β : Nat},
    JointBadChain s w n m p Γ N β → SecBound s w p Γ N β
  | _, _, _, _, _, _, .last codes p A inc tm D hD fd => wait_joint_last_bad codes p A inc tm D hD fd
  | _, _, _, _, _, _, .device codes R t ht p hw tk0 ctl kind T hT link tkIn hr X0 inc sk res tm
      p2 rest κ fit F hF gs a γ len hγ Γ N β next D hD fd =>
    wait_joint_made_bad codes R t ht p hw tk0 ctl kind T hT link tkIn hr X0 inc sk res tm p2
      rest κ fit F hF gs a γ len hγ Γ N β (fun ℓ z => joint_chain_bad (next ℓ z)) D hD fd
  | _, _, _, _, _, _, .roll codes R t ht p hw tk ctl link tkIn hr X0 inc sk res tm p2 rest κ fit
      F hF gs a γ len hγ Γ N β next D hD fd =>
    wait_joint_roll_bad codes R t ht p hw tk ctl link tkIn hr X0 inc sk res tm p2 rest κ fit F
      hF gs a γ len hγ Γ N β (fun ℓ z => joint_chain_bad (next ℓ z)) D hD fd

/-- A session with a rollover in which the device composes the blocks, with zero spare blocks in
the stream: a link of the chain `JointBadChain` (`device`). The request places follow
immediately after the spare blocks, starting at the number `codes.length + t1`. The conditions
`link`, `tkIn` refer to the stream without spare blocks; the zero block is not a ticket (`hz`).
For a chain of any number of sessions with a key supply, the bound for the bad outcome is given
by `joint_chain_bad`. -/
theorem joint_bad_spare {m m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (t1 : Nat)
    (R t : Nat) (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes.length + t1 + 2^(8 * (s+1))))
    (res : X0.Reserved R) (tm : XTame X0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (next : ∀ ℓ z, JointBadChain s w n m' p2 (Γ ℓ z) N β)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) (fd : ∀ kd, Flat (D kd)) :
    JointBadChain s w (n+1) m p
      (jointMade (codes ++ zeros (8 * (s+1)) t1) p T (List.range R)
        (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
          (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
            (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
        N (fun _ _ => allCont) D
        (annotateX R (Compose.tkMade (codes.length + t1) (8 * (s+1)) kind tk0) X0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) +
        (p + 3 * r)) := by
  have l : (codes ++ zeros (8 * (s+1)) t1).length = codes.length + t1 := by
    rw [List.length_append, zeros_len]
  have c := JointBadChain.device (codes ++ zeros (8 * (s+1)) t1) R t ht p hw tk0 ctl kind T hT
    (link_app codes ctl tk0 link tkIn (zeros (8 * (s+1)) t1) (zeros_plain ctl hz t1))
    (fun j hj => by
      rw [l]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _))
    hr X0 inc (by rw [l]; exact sk) res tm p2 rest κ fit F hF gs a γ len hγ Γ N β next D hD fd
  rw [l] at c
  exact c

/-- A session of the common game with a rollover by a ticket that stands in the stream, with
zero spare blocks: a link of the chain `JointBadChain` (`roll`). The conditions `link`, `tkIn`
refer to the stream without spare blocks; the zero block is not a ticket (`hz`). For a chain of
any number of sessions with a key supply, the bound for the bad outcome is given by
`joint_chain_bad`. -/
theorem joint_bad_spare_roll {m m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (t1 : Nat)
    (R t : Nat) (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes.length + t1))
    (res : X0.Reserved R) (tm : XTame X0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (next : ∀ ℓ z, JointBadChain s w n m' p2 (Γ ℓ z) N β)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) (fd : ∀ kd, Flat (D kd)) :
    JointBadChain s w (n+1) m p
      (jointRoll (codes ++ zeros (8 * (s+1)) t1) p (List.range R)
        (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
          (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
            (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
        N (fun _ _ => allCont) D
        (annotateX R tk X0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) +
        (p + 3 * r)) := by
  have l : (codes ++ zeros (8 * (s+1)) t1).length = codes.length + t1 := by
    rw [List.length_append, zeros_len]
  have c := JointBadChain.roll (codes ++ zeros (8 * (s+1)) t1) R t ht p hw tk ctl
    (link_app codes ctl tk link tkIn (zeros (8 * (s+1)) t1) (zeros_plain ctl hz t1))
    (fun j hj => by
      rw [l]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _))
    hr X0 inc (by rw [l]; exact sk) res tm p2 rest κ fit F hF gs a γ len hγ Γ N β next D hD fd
  exact c

end Bad

/-! ## A chain of any number of sessions of the common game with a key supply -/

section Spare

variable {s w : Nat}

/-- A chain of sessions of the common game with spare blocks in the streams. This is
`Handout.MadeSpare` for the common game: the sessions with a rollover are the common game of the
device (`device`) or the common game on the stream with a rollover by a ticket in the stream
(`roll`); the last one is the common game on the stream.

There is one first world: in each session, `t` zero blocks are appended to the stream `codes0`.
A sending step with the number of a spare block seals the zero block under the named piece, and
the packet shows the pad part of this piece: this is a key supply. The second world depends on
the tuple of values `xss`: `t` values of the spare blocks of this session (`xss.headD []`) are
appended to the stream `codes1`, and the following sessions get the rest of the tuple. The request
places at which the device composes blocks itself follow immediately after the spare blocks,
starting at the number `codes1.length + t`.

* `last`: the last session, the common game on the stream: the assumptions of
  `Mark.wait_joint_carry_sec`, where in place of the same shape of the streams (`SameShape`)
  there are streams without spare blocks of equal length (`hlen`), as in
  `Spare.SpareChain.last`.
* `device`: a session with a rollover, the common game of the device: the assumptions of
  `Mark.wait_joint_made`, with the differences as in `Handout.MadeSpare.device`: the marks
  (`link0`, `link1`, `tkIn`) are on the streams without spare blocks, `sk` is on the stream with
  them, and the zero block is not a ticket (`hz`).
* `roll`: a session with a rollover by a ticket that stands in the stream (`jointRoll`): the
  assumptions of `wait_joint_roll` with the same differences as in `Spare.SpareChain.roll`;
  there are no request places of the device, and the strategy requests no blocks beyond the
  spare ones.

Two conditions on the tuples. `V` is a valid tuple: in a session with a rollover, `t` blocks
without tickets; in the last one, `t` arbitrary blocks. `Sh` is a tuple of the required shape: in
each session, `t` blocks, arbitrary. For the chains that follow one session under different
logs and receipt values, both conditions are the same; the values of the spare blocks of the
following sessions do not depend on the log and the receipt. The text function, the strategies,
the rollover rule, the guesses and the verdicts are the same in the two worlds; the streams
without spare blocks, the leaf payoffs and the continuations are separate. -/
inductive JointSpare (s w : Nat) :
    Nat → Nat → Nat → FromSecret w → (Spares s → FromSecret w) → (Spares s → Prop) →
      (Spares s → Prop) → Nat → Nat → Prop
  | last {m : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (t : Nat) (p : Nat) {e r q : Nat}
      (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
      (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
      (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
      (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
      (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
      (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
      JointSpare s w 1 m p
        (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText (codes0 ++ zeros (8 * (s+1)) t)) (leafX M (onHist (seenV T))) (C0 kd)
          (D0 kd) k p A pool)
        (fun xss kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText (codes1 ++ xss.headD [])) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k
          p A pool)
        (fun xss => (xss.headD []).length = t)
        (fun xss => (xss.headD []).length = t)
        (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (19 * r + 3 * q + 4 * (p + 3 * r))
  | device {m m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (t : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat)
      (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
      (hz : ctl 0 = false) (kind : Nat → Bool)
      (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
      (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
      (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk0 j)
      (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk0 j)
      (tkIn : ∀ j, tk0 j = true → j < codes1.length)
      {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
      (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes1.length + t + 2^(8 * (s+1))))
      (res : X0.Reserved R) (tm : XTame X0)
      (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
      (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
      (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
      (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
      (Γ0 : Log s w m → List Bool → FromSecret w)
      (Γ1 : Spares s → Log s w m → List Bool → FromSecret w)
      (Vn Sn : Spares s → Prop) (N β : Nat)
      (next : ∀ ℓ z, JointSpare s w n m' p2 (Γ0 ℓ z) (fun xss => Γ1 xss ℓ z) Vn Sn N β)
      (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
      (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
      (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ N)
      (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
      (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
      (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
      (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
      JointSpare s w (n+1) m p
        (jointMade (codes0 ++ zeros (8 * (s+1)) t) p T (List.range R)
          (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
            (rollLeaf ctl (List.range R) p tr
              (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
              (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
          (annotateX R (Compose.tkMade (codes1.length + t) (8 * (s+1)) kind tk0) X0))
        (fun xss => jointMade (codes1 ++ xss.headD []) p T (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p tr
              (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
              (nextPay p2 (benchBits s w p2 rest) F (Γ1 xss.tail)) Rf))) N C1 D1
          (annotateX R (Compose.tkMade (codes1.length + t) (8 * (s+1)) kind tk0) X0))
        (fun xss => (xss.headD []).length = t ∧ (∀ y, y ∈ xss.headD [] → ctl y = false) ∧
          Vn xss.tail)
        (fun xss => (xss.headD []).length = t ∧ Sn xss.tail)
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) +
          2 * (p + 3 * r) + 2 * (p + 3 * r))
  | roll {m m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (t : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat)
      (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
      (hz : ctl 0 = false)
      (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
      (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
      (tkIn : ∀ j, tk j = true → j < codes1.length)
      {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
      (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes1.length + t))
      (res : X0.Reserved R) (tm : XTame X0)
      (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
      (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
      (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
      (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
      (Γ0 : Log s w m → List Bool → FromSecret w)
      (Γ1 : Spares s → Log s w m → List Bool → FromSecret w)
      (Vn Sn : Spares s → Prop) (N β : Nat)
      (next : ∀ ℓ z, JointSpare s w n m' p2 (Γ0 ℓ z) (fun xss => Γ1 xss ℓ z) Vn Sn N β)
      (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
      (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
      (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ N)
      (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
      (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
      (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
      (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
      (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
      JointSpare s w (n+1) m p
        (jointRoll (codes0 ++ zeros (8 * (s+1)) t) p (List.range R)
          (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
            (rollLeaf ctl (List.range R) p tr
              (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
              (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
          (annotateX R tk X0))
        (fun xss => jointRoll (codes1 ++ xss.headD []) p (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p tr
              (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
              (nextPay p2 (benchBits s w p2 rest) F (Γ1 xss.tail)) Rf))) N C1 D1
          (annotateX R tk X0))
        (fun xss => (xss.headD []).length = t ∧ (∀ y, y ∈ xss.headD [] → ctl y = false) ∧
          Vn xss.tail)
        (fun xss => (xss.headD []).length = t ∧ Sn xss.tail)
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) +
          2 * (p + 3 * r) + 2 * (p + 3 * r))

/-- A chain of the common game with spare blocks, for every valid tuple of values, is a chain
`JointSessions`, with the same count bound and bound, in both orders of the worlds. -/
theorem joint_spare_valid : ∀ {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V Sh : Spares s → Prop} {N β : Nat}, JointSpare s w n m p Γ0 Γ1 V Sh N β →
    ∀ xss : Spares s, V xss →
      JointSessions s w n m p Γ0 (Γ1 xss) N β ∧ JointSessions s w n m p (Γ1 xss) Γ0 N β
  | _, _, _, _, _, _, _, _, _, .last codes0 codes1 hlen t p A inc tm T M C0 C1 D0 D1 b0 b1 d0 d1
      fc0 fc1 fd0 fd1, xss, hv => by
    have hv' : (xss.headD []).length = t := hv
    have e0 : (codes0 ++ zeros (8 * (s+1)) t).length = (codes1 ++ xss.headD []).length := by
      rw [List.length_append, List.length_append, zeros_len, hlen, hv']
    exact ⟨.last _ _ (sameShape_of_length _ _ e0) p A inc tm T M C0 C1 D0 D1 b0 b1 d0 d1 fc0
        fc1 fd0 fd1,
      .last _ _ (sameShape_of_length _ _ e0.symm) p A inc tm T M C1 C0 D1 D0 b1 b0 d1 d0 fc1
        fc0 fd1 fd0⟩
  | _, _, _, _, _, _, _, _, _, .device codes0 codes1 hlen t R tr ht p hw tk0 ctl hz kind T hT
      link0 link1 tkIn hr X0 inc sk res tm p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 Vn Sn N β
      next H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1,
      xss, hv => by
    have hv' : (xss.headD []).length = t ∧ (∀ y, y ∈ xss.headD [] → ctl y = false) ∧
        Vn xss.tail := hv
    have ih := fun ℓ z => joint_spare_valid (next ℓ z) xss.tail hv'.2.2
    have l0 : (codes0 ++ zeros (8 * (s+1)) t).length = codes1.length + t := by
      rw [List.length_append, zeros_len, hlen]
    have l1 : (codes1 ++ xss.headD []).length = codes1.length + t := by
      rw [List.length_append, hv'.1]
    have tkIn0 : ∀ j, tk0 j = true → j < codes0.length := fun j hj => by
      rw [hlen]
      exact tkIn j hj
    have k0 := link_app codes0 ctl tk0 link0 tkIn0 (zeros (8 * (s+1)) t)
      (zeros_plain ctl hz t)
    have k1 := link_app codes1 ctl tk0 link1 tkIn (xss.headD []) hv'.2.1
    have in0 : ∀ j, tk0 j = true → j < (codes0 ++ zeros (8 * (s+1)) t).length := fun j hj => by
      rw [l0]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
    have in1 : ∀ j, tk0 j = true → j < (codes1 ++ xss.headD []).length := fun j hj => by
      rw [l1]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
    have sk0 : X0.SkipsFrom ((codes0 ++ zeros (8 * (s+1)) t).length + 2^(8 * (s+1))) := by
      rw [l0]
      exact sk
    have sk1 : X0.SkipsFrom ((codes1 ++ xss.headD []).length + 2^(8 * (s+1))) := by
      rw [l1]
      exact sk
    have c1 := JointSessions.device (codes0 ++ zeros (8 * (s+1)) t) (codes1 ++ xss.headD [])
      (l0.trans l1.symm) R tr ht p hw tk0 ctl kind T hT k0 k1 in1 hr X0 inc sk1 res tm p2 rest κ
      fit F hF gs a γ len hγ Γ0 (Γ1 xss.tail) N β (fun ℓ z => (ih ℓ z).1) H0 H1 h0 h1 Rf hR
      A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1
    have c2 := JointSessions.device (codes1 ++ xss.headD []) (codes0 ++ zeros (8 * (s+1)) t)
      (l1.trans l0.symm) R tr ht p hw tk0 ctl kind T hT k1 k0 in0 hr X0 inc sk0 res tm p2 rest κ
      fit F hF gs a γ len hγ (Γ1 xss.tail) Γ0 N β (fun ℓ z => (ih ℓ z).2) H1 H0 h1 h0 Rf hR
      A1 A0 B1 B0 a1 a0 bb1 bb0 C1 C0 b1 b0 D1 D0 d1 d0 fc1 fc0 fd1 fd0
    rw [l1] at c1
    rw [l0] at c2
    exact ⟨c1, c2⟩
  | _, _, _, _, _, _, _, _, _, .roll codes0 codes1 hlen t R tr ht p hw tk ctl hz
      link0 link1 tkIn hr X0 inc sk res tm p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 Vn Sn N β
      next H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1,
      xss, hv => by
    have hv' : (xss.headD []).length = t ∧ (∀ y, y ∈ xss.headD [] → ctl y = false) ∧
        Vn xss.tail := hv
    have ih := fun ℓ z => joint_spare_valid (next ℓ z) xss.tail hv'.2.2
    have l0 : (codes0 ++ zeros (8 * (s+1)) t).length = codes1.length + t := by
      rw [List.length_append, zeros_len, hlen]
    have l1 : (codes1 ++ xss.headD []).length = codes1.length + t := by
      rw [List.length_append, hv'.1]
    have tkIn0 : ∀ j, tk j = true → j < codes0.length := fun j hj => by
      rw [hlen]
      exact tkIn j hj
    have k0 := link_app codes0 ctl tk link0 tkIn0 (zeros (8 * (s+1)) t)
      (zeros_plain ctl hz t)
    have k1 := link_app codes1 ctl tk link1 tkIn (xss.headD []) hv'.2.1
    have in0 : ∀ j, tk j = true → j < (codes0 ++ zeros (8 * (s+1)) t).length := fun j hj => by
      rw [l0]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
    have in1 : ∀ j, tk j = true → j < (codes1 ++ xss.headD []).length := fun j hj => by
      rw [l1]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
    have sk0 : X0.SkipsFrom (codes0 ++ zeros (8 * (s+1)) t).length := by
      rw [l0]
      exact sk
    have sk1 : X0.SkipsFrom (codes1 ++ xss.headD []).length := by
      rw [l1]
      exact sk
    have c1 := JointSessions.roll (codes0 ++ zeros (8 * (s+1)) t) (codes1 ++ xss.headD [])
      (l0.trans l1.symm) R tr ht p hw tk ctl k0 k1 in1 hr X0 inc sk1 res tm p2 rest κ
      fit F hF gs a γ len hγ Γ0 (Γ1 xss.tail) N β (fun ℓ z => (ih ℓ z).1) H0 H1 h0 h1 Rf hR
      A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1
    have c2 := JointSessions.roll (codes1 ++ xss.headD []) (codes0 ++ zeros (8 * (s+1)) t)
      (l1.trans l0.symm) R tr ht p hw tk ctl k1 k0 in0 hr X0 inc sk0 res tm p2 rest κ
      fit F hF gs a γ len hγ (Γ1 xss.tail) Γ0 N β (fun ℓ z => (ih ℓ z).2) H1 H0 h1 h0 Rf hR
      A1 A0 B1 B0 a1 a0 bb1 bb0 C1 C0 b1 b0 D1 D0 d1 d0 fc1 fc0 fd1 fd0
    exact ⟨c1, c2⟩

/-- The counts of the games of a chain of the common game with spare blocks are at most the
count bound `N`: in the first world, and in the second world for any tuple of the required shape,
with tickets or without (`JointTwo.veilJ_le`). -/
theorem joint_spare_le : ∀ {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V Sh : Spares s → Prop} {N β : Nat}, JointSpare s w n m p Γ0 Γ1 V Sh N β →
    (∀ kd k pool, Γ0 kd k pool ≤ N) ∧
      ∀ xss : Spares s, Sh xss → ∀ kd k pool, Γ1 xss kd k pool ≤ N
  | _, _, _, _, _, _, _, _, _, .last codes0 codes1 hlen t p A inc tm T M C0 C1 D0 D1 b0 b1 d0 d1
      fc0 fc1 fd0 fd1 =>
    ⟨fun kd k pool => jointGame_le _ p T M _ _ (b0 kd) (d0 kd) A kd k pool,
      fun xss _ kd k pool => jointGame_le _ p T M _ _ (b1 kd) (d1 kd) A kd k pool⟩
  | _, _, _, _, _, _, _, _, _, .device codes0 codes1 hlen t R tr ht p hw tk0 ctl hz kind T hT
      link0 link1 tkIn hr X0 inc sk res tm p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 Vn Sn N β
      next H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0
      fd1 => by
    have ih := fun ℓ z => joint_spare_le (next ℓ z)
    refine ⟨fun kd k pool => ?_, fun xss hs kd k pool => ?_⟩
    · exact jointMade_le _ p T (List.range R) _ N
        (leaf_le ctl R p tr _ gs A0 B0 H0 _ Rf N a0 bb0 h0
          (fun ℓ _ => (ih ℓ _).1 _ _ _) hR) C0 b0 D0 d0 _ kd k pool
    · have hs' : (xss.headD []).length = t ∧ Sn xss.tail := hs
      exact jointMade_le _ p T (List.range R) _ N
        (leaf_le ctl R p tr _ gs A1 B1 H1 _ Rf N a1 bb1 h1
          (fun ℓ _ => (ih ℓ _).2 xss.tail hs'.2 _ _ _) hR) C1 b1 D1 d1 _ kd k pool
  | _, _, _, _, _, _, _, _, _, .roll codes0 codes1 hlen t R tr ht p hw tk ctl hz link0 link1
      tkIn hr X0 inc sk res tm p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 Vn Sn N β next H0 H1 h0
      h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0 d1 fc0 fc1 fd0 fd1 => by
    have ih := fun ℓ z => joint_spare_le (next ℓ z)
    refine ⟨fun kd k pool => ?_, fun xss hs kd k pool => ?_⟩
    · exact jointRoll_le _ p (List.range R) _ N
        (leaf_le ctl R p tr _ gs A0 B0 H0 _ Rf N a0 bb0 h0
          (fun ℓ _ => (ih ℓ _).1 _ _ _) hR) C0 b0 D0 d0 _ kd k pool
    · have hs' : (xss.headD []).length = t ∧ Sn xss.tail := hs
      exact jointRoll_le _ p (List.range R) _ N
        (leaf_le ctl R p tr _ gs A1 B1 H1 _ Rf N a1 bb1 h1
          (fun ℓ _ => (ih ℓ _).2 xss.tail hs'.2 _ _ _) hR) C1 b1 D1 d1 _ kd k pool

/-- Keys of another cipher in a chain of any number of sessions of the common game. For a
chain `JointSpare` and any list of valid tuples of values, the fraction of "yes" in the world
where the spare blocks are zero and the packets under them show the pad parts of the pieces,
and the average fraction over the list in the worlds with values, differ by at most
`β / 2^(w+1)` in both directions: `19r + 3q + 4 · (p + 3r)` for the last session and
`60r + 10q + γ + 4 · (p + 3r)` for each session with a rollover. This is
`Handout.made_spare_chain` for the common game. -/
theorem joint_spare_chain {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V Sh : Spares s → Prop} {N β : Nat} (hc : JointSpare s w n m p Γ0 Γ1 V Sh N β)
    (xs : List {xss : Spares s // V xss}) :
    2^(w+1) * (xs.length * secSum s w p Γ0) ≤
        2^(w+1) * mass xs (fun x => secSum s w p (Γ1 x.val)) +
          xs.length * (β * (N * secCount s w p)) ∧
      2^(w+1) * mass xs (fun x => secSum s w p (Γ1 x.val)) ≤
        2^(w+1) * (xs.length * secSum s w p Γ0) +
          xs.length * (β * (N * secCount s w p)) :=
  ⟨spare_tilt xs p Γ0 (fun x => Γ1 x.val) N β
      (fun x => joint_sessions (joint_spare_valid hc x.val x.property).1),
    spare_back xs p Γ0 (fun x => Γ1 x.val) N β
      (fun x => joint_sessions (joint_spare_valid hc x.val x.property).2)⟩

/-- The same for a list that contains invalid tuples: the list is split into valid tuples `gs` and
arbitrary tuples of the required shape `bs` (which may contain tickets). The share of the list
`bs` among all is added to the bound `β / 2^(w+1)`, in both directions. This is
`Handout.made_spare_mixed` for the common game. -/
theorem joint_spare_mixed {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V Sh : Spares s → Prop} {N β : Nat} (hc : JointSpare s w n m p Γ0 Γ1 V Sh N β)
    (gs : List {xss : Spares s // V xss}) (bs : List {xss : Spares s // Sh xss}) :
    2^(w+1) * ((gs.length + bs.length) * secSum s w p Γ0) ≤
        2^(w+1) * (mass gs (fun x => secSum s w p (Γ1 x.val)) +
            mass bs (fun y => secSum s w p (Γ1 y.val))) +
          ((gs.length + bs.length) * (β * (N * secCount s w p)) +
            2^(w+1) * (bs.length * (N * secCount s w p))) ∧
      2^(w+1) * (mass gs (fun x => secSum s w p (Γ1 x.val)) +
          mass bs (fun y => secSum s w p (Γ1 y.val))) ≤
        2^(w+1) * ((gs.length + bs.length) * secSum s w p Γ0) +
          ((gs.length + bs.length) * (β * (N * secCount s w p)) +
            2^(w+1) * (bs.length * (N * secCount s w p))) :=
  tilt_mixed p Γ0 (fun x : {xss : Spares s // V xss} => Γ1 x.val)
    (fun y : {xss : Spares s // Sh xss} => Γ1 y.val) N β
    (fun x => joint_sessions (joint_spare_valid hc x.val x.property).1)
    (fun x => joint_sessions (joint_spare_valid hc x.val x.property).2)
    (joint_spare_le hc).1 (fun y => (joint_spare_le hc).2 y.val y.property) gs bs

end Spare

/-! ## The explicit game and the comparison with a subset of values: an example with small
parameters -/

section Edge

/-- A continuation that counts nothing, for a two-bit block. -/
def stop2 : Cont Unit 2 0 1 1 0 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => 0

/-- Like `Supply.spyKey`, for a two-bit block: the only channel of the attempt is read in flight
(the condition "at most `m` channels out of `m + 1`" is violated), the strategy receives the
packet of the spare block under the piece 0 and announces whether its first part matched the pad
part of the packet that was read (the two high bits). -/
def spyKey2 : VPlan 2 0 1 1 0 1 1 0 :=
  .start 0 (.cons true .nil) (fun ko _ =>
    .land 0 (untouched (((2 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .send 0 0 (fun pkt => say 5 (decide (pkt.1.getMsbD 0 = (Retry.Supply.seenOne ko).getMsbD 0 ∧
          pkt.1.getMsbD 1 = (Retry.Supply.seenOne ko).getMsbD 1)))))
      .done) .done

/-- The count of the game with a continuation on the stream `xs` for a two-bit block: like
`Supply.asked0`. -/
def asked2 {e r q : Nat} (xs : List (BitVec 2)) (P : VPlan 2 0 1 1 0 e r q) : Nat :=
  carrySum [()] (fun (_ : Unit) (_ : BitVec (((2 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) xs 1 (heard 5) stop2 1 P

/-- The count of the explicit game `Ask.askG` on the empty stream with strings `ys` for a
two-bit block: like `Ask.askd0`. -/
def askd2 {e r q : Nat} (ys : List (BitVec 2)) (P : VPlan 2 0 1 1 0 e r q) : Nat :=
  Ask.askSum [()] (fun (_ : Unit) (_ : BitVec (((2 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) [] 1 (heard 5) stop2 1 ys P

set_option maxRecDepth 100000 in
/-- The numbers of the example: a two-bit block, 64 variants, the strategy `spyKey2`. The value
`0` in the place of the spare block (the real world: the key is issued) gives a match in all 64
variants, and the values `1`, `2`, `3` in none; in the explicit game, 16 of 64 for each
string. -/
theorem spy2_counts :
    asked2 [0] spyKey2 = 64 ∧ asked2 [1] spyKey2 = 0 ∧ asked2 [2] spyKey2 = 0 ∧
      asked2 [3] spyKey2 = 0 ∧
      askd2 [0] spyKey2 = 16 ∧ askd2 [1] spyKey2 = 16 ∧ askd2 [2] spyKey2 = 16 ∧
      askd2 [3] spyKey2 = 16 := by
  decide +kernel

/-- Each string of two bits is one of the four values. -/
theorem bv2_cases (y : BitVec 2) : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by
  revert y
  decide

/-- An example with small parameters: an identity of the form `Ask.ask_spares` for a subset of
values is false for a strategy that violates the reading condition. The game is `Carry.veilG`
of one session (the counts `asked2`, `askd2`), not the common game; a two-bit block; the role
of the blocks without tickets is played by the subset `{0, 1, 2}` of values of the spare block
(the value `3` is a "ticket"). The strategy `spyKey2` reads the only channel of the attempt
(the condition "at most `m` channels out of `m + 1`" does not hold, `spy2_reads`) and compares
the packet under the spare block with the pad part of the packet that was read.

* With values on all blocks, the sum of the counts over the four values equals four counts of
  the explicit game: `64 + 0 + 0 + 0 = 4 · 16`. This is a special case of the identity
  `Ask.ask_sum` (empty stream, one spare block), which holds for any strategy with the
  condition `Ask.Once`, including one that reads all the channels; the condition for `spyKey2`
  is `spy2_once`, and the equality itself is checked here by counting.
* With the subset `{0, 1, 2}`, the sum over the three values is `64`, while the explicit game
  `Ask.askG` gives `16` for each string. Therefore, for any non-empty list of strings `Y` (a
  repeated string works as a weight) the average of the explicit game over `Y` is not equal to
  the average over the subset: `3 · (|Y| · 16) ≠ |Y| · 64`.

This refutes an identity of the form `Ask.ask_sum` for a subset of values as a statement about
all strategies with the condition `Ask.Once`. About the strategies that do not read all the
channels the example says nothing: in the same example, the strategy `quietKey2`, which does not
read the channel, satisfies the identity for any non-empty list of values
(`quiet2_plain_fresh`), and other strategies are not enumerated. Whether there is a game with a
string that does not depend on the piece, for the comparison with tuples without tickets under the
strategies of the model, is not decided by this. -/
theorem spy2_plain_not_fresh :
    asked2 [0] spyKey2 + asked2 [1] spyKey2 + asked2 [2] spyKey2 + asked2 [3] spyKey2 =
        4 * askd2 [0] spyKey2 ∧
      ∀ Y : List (BitVec 2), Y ≠ [] →
        3 * mass Y (fun y => askd2 [y] spyKey2) ≠
          Y.length * (asked2 [0] spyKey2 + asked2 [1] spyKey2 + asked2 [2] spyKey2) := by
  obtain ⟨a0, a1, a2, a3, k0, k1, k2, k3⟩ := spy2_counts
  refine ⟨by rw [a0, a1, a2, a3, k0], fun Y hY => ?_⟩
  have each : ∀ y : BitVec 2, askd2 [y] spyKey2 = 16 := fun y => by
    rcases bv2_cases y with h | h | h | h <;> subst h
    · exact k0
    · exact k1
    · exact k2
    · exact k3
  have hm : mass Y (fun y => askd2 [y] spyKey2) = Y.length * 16 := by
    rw [mass_congr Y (fun y => each y), mass_const]
  rw [hm, a0, a1, a2]
  have hl : 0 < Y.length := List.length_pos_iff.mpr hY
  omega

/-- Like `spyKey2`, but the only channel of the attempt is not read (the condition "at most `m`
channels out of `m + 1`" holds for `m = 0`): the strategy receives the packet of the spare block
under the piece 0 and announces whether its first part is equal to zero. -/
def quietKey2 : VPlan 2 0 1 1 0 1 1 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((2 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .send 0 0 (fun pkt => say 5 (decide (pkt.1 = 0)))))
      .done) .done

/-- The strategy `spyKey2` violates the reading condition, `quietKey2` satisfies it. -/
theorem spy2_reads : ¬ spyKey2.Incomplete ∧ quietKey2.Incomplete := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : tapped (Tape.cons true Tape.nil) ≤ 0 := h.1
    exact absurd h1 (by decide)
  · exact ⟨by decide, fun _ _ => ⟨fun _ _ _ _ _ => trivial, trivial⟩, trivial⟩

set_option maxRecDepth 100000 in
/-- The numbers of the example for the strategy `quietKey2`: for each value of the spare block,
the answer "yes" (the first part of the packet under the block is equal to zero) is in 16
variants of 64, since the packet is sealed by the pad part of the piece, which the strategy does
not see; in the explicit game, in 64 for the string `0` and in none for the others. -/
theorem quiet2_counts :
    asked2 [0] quietKey2 = 16 ∧ asked2 [1] quietKey2 = 16 ∧ asked2 [2] quietKey2 = 16 ∧
      asked2 [3] quietKey2 = 16 ∧
      askd2 [0] quietKey2 = 64 ∧ askd2 [1] quietKey2 = 0 ∧ askd2 [2] quietKey2 = 0 ∧
      askd2 [3] quietKey2 = 0 := by
  decide +kernel

/-- Both strategies of the example request the spare block `0` once: the condition `Ask.Once`
of the identity `Ask.ask_sum` for the empty stream and one spare block. -/
theorem spy2_once : Ask.Once 0 [0] spyKey2 ∧ Ask.Once 0 [0] quietKey2 :=
  ⟨⟨fun _ _ => ⟨fun _ _ _ => ⟨Or.inr (List.mem_singleton.mpr rfl), fun _ _ => trivial⟩,
      trivial⟩, trivial⟩,
    ⟨fun _ _ => ⟨fun _ _ _ => ⟨Or.inr (List.mem_singleton.mpr rfl), fun _ _ => trivial⟩,
      trivial⟩, trivial⟩⟩

/-- For the strategy `quietKey2`, which does not read the only channel, the identity between the
average over any non-empty list of values of the spare block `S` (including the subset
`{0, 1, 2}`; a repeated value works as a weight) and the average of the explicit game over the
strings taken one from each of the four values holds: `|S| · (64 + 0 + 0 + 0) = 4 · (16 · |S|)`.
For an empty `S` both sides are zero. The example is one session of the game `Carry.veilG` on a
two-bit block; it says nothing about other strategies. -/
theorem quiet2_plain_fresh (S : List (BitVec 2)) :
    S.length * (askd2 [0] quietKey2 + askd2 [1] quietKey2 + askd2 [2] quietKey2 +
        askd2 [3] quietKey2) =
      4 * mass S (fun y => asked2 [y] quietKey2) := by
  obtain ⟨a0, a1, a2, a3, k0, k1, k2, k3⟩ := quiet2_counts
  have each : ∀ y : BitVec 2, asked2 [y] quietKey2 = 16 := fun y => by
    rcases bv2_cases y with h | h | h | h <;> subst h
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  rw [mass_congr S (fun y => each y), mass_const, k0, k1, k2, k3]
  omega

end Edge

/-! ## The definitions of the chains are not empty -/

section Examples

/-- The chain `JointSessions` is not empty: three sessions of `IC-PILOT-3` on three routes: a
session with a rollover in which the device composes the blocks, a session with a rollover by a
ticket in the stream, and the last session; three named pieces, eight masks of the next
session, a receipt mask of 192 bits, at most eight guesses. The streams are empty, the
strategies have no steps, and there are no tickets or guesses, so no rollover takes place in
this example: it shows only that the definition has elements, that the links of all three kinds
fit together, and that the bounds add up. The bound here is `98 / 2^64`: `4 · 8` for the last
session and `1 + 4 · 8` for each session with a rollover (`p = 8` masks in each session,
`r = q = 0`). -/
theorem joint_sessions_three : ∃ (Γ0 Γ1 : FromSecret 63) (N β : Nat),
    JointSessions 1023 63 3 2 8 Γ0 Γ1 N β ∧ β = 98 := by
  have nb : ∀ M : Nat, Bounded M
      (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1) (c := 63+1)
        (m := 2)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have nf : Flat (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1)
      (c := 63+1) (m := 2)) := flat_noCont
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := Rollover.pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    JointSessions.last (s := 1023) (w := 63) (m := 2) [] [] (fun _ => rfl) 8
      (.done : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial trivial
      (fun _ => true) 1 (fun _ => noCont) (fun _ => noCont) (fun _ => noCont) (fun _ => noCont)
      (fun _ => nb 1) (fun _ => nb 1) (fun _ => nb 1) (fun _ => nb 1) (fun _ => nf)
      (fun _ => nf) (fun _ => nf) (fun _ => nf)
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    JointSessions.roll (s := 1023) (w := 63) (m := 2) [] [] rfl 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ _ lastS
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1) (fun _ => noCont) (fun _ => noCont)
      (fun _ => nb _) (fun _ => nb _) (fun _ _ => nf) (fun _ _ => nf) (fun _ => nf)
      (fun _ => nf)
  exact ⟨_, _, _, _,
    JointSessions.device (s := 1023) (w := 63) (m := 2) [] [] rfl 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) (fun _ => false) (fun _ _ _ _ => 0) (fun _ _ _ _ => rfl)
      (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ _ midS
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1) (fun _ => noCont) (fun _ => noCont)
      (fun _ => nb _) (fun _ => nb _) (fun _ _ => nf) (fun _ _ => nf) (fun _ => nf)
      (fun _ => nf), rfl⟩


/-- The chain `JointBadChain` is not empty: the same three sessions of `IC-PILOT-3` as in
`joint_sessions_three` (a session with a device rollover, a session with a rollover by a ticket
in the stream, the last session), and in this example no rollover takes place. The bound is
`50 / 2^64`: `2 · 8` for the last session and `1 + 2 · 8` for each session with a
rollover. -/
theorem joint_bad_three : ∃ (Γ : FromSecret 63) (N β : Nat),
    JointBadChain 1023 63 3 2 8 Γ N β ∧ β = 50 := by
  have nb : ∀ M : Nat, Bounded M
      (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1) (c := 63+1)
        (m := 2)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have nf : Flat (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1)
      (c := 63+1) (m := 2)) := flat_noCont
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := Rollover.pow_room 1023
  have lastB := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    JointBadChain.last (s := 1023) (w := 63) (m := 2) [] 8
      (.done : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial trivial
      (fun _ => noCont) (fun _ => nb 1) (fun _ => nf)
  have midB := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    JointBadChain.roll (s := 1023) (w := 63) (m := 2) [] 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ lastB
      (fun _ => noCont) (fun _ => nb _) (fun _ => nf)
  exact ⟨_, _, _,
    JointBadChain.device (s := 1023) (w := 63) (m := 2) [] 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) (fun _ => false) (fun _ _ _ _ => 0) (fun _ _ _ _ => rfl)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ midB
      (fun _ => noCont) (fun _ => nb _) (fun _ => nf), rfl⟩

/-- The chain `JointSpare` is not empty: the same three sessions of `IC-PILOT-3`, with one spare
block in each (`t = 1`); in this example no rollover takes place. The bound is `98 / 2^64`, as
in `joint_sessions_three`. -/
theorem joint_spare_three : ∃ (Γ0 : FromSecret 63) (Γ1 : Spares 1023 → FromSecret 63)
    (V Sh : Spares 1023 → Prop) (N β : Nat),
    JointSpare 1023 63 3 2 8 Γ0 Γ1 V Sh N β ∧ β = 98 := by
  have nb : ∀ M : Nat, Bounded M
      (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1) (c := 63+1)
        (m := 2)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have nf : Flat (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1)
      (c := 63+1) (m := 2)) := flat_noCont
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := Rollover.pow_room 1023
  have lastP := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    JointSpare.last (s := 1023) (w := 63) (m := 2) [] [] rfl 1 8
      (.done : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial trivial
      (fun _ => true) 1 (fun _ => noCont) (fun _ => noCont) (fun _ => noCont) (fun _ => noCont)
      (fun _ => nb 1) (fun _ => nb 1) (fun _ => nb 1) (fun _ => nb 1) (fun _ => nf)
      (fun _ => nf) (fun _ => nf) (fun _ => nf)
  have midP := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    JointSpare.roll (s := 1023) (w := 63) (m := 2) [] [] rfl 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ _ h => by simp at h)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide))
      _ _ _ _ _ _ lastP
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1) (fun _ => noCont) (fun _ => noCont)
      (fun _ => nb _) (fun _ => nb _) (fun _ _ => nf) (fun _ _ => nf) (fun _ => nf)
      (fun _ => nf)
  exact ⟨_, _, _, _, _, _,
    JointSpare.device (s := 1023) (w := 63) (m := 2) [] [] rfl 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ => false) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => rfl) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide))
      _ _ _ _ _ _ midP
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1) (fun _ => noCont) (fun _ => noCont)
      (fun _ => nb _) (fun _ => nb _) (fun _ _ => nf) (fun _ _ => nf) (fun _ => nf)
      (fun _ => nf), rfl⟩

end Examples

end JointChain
end Retry
