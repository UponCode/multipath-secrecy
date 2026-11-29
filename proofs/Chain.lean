import Stage
import Agree

set_option autoImplicit false

/-!
# Two sessions: the second starts from a secret cut out of the keys of the first (stages M38, M39)

The bench can start the next session from a secret cut out of the unused data keys of the
current one. `Stage.lean` adds up the bounds of two stages under a condition on the second stage
and leaves the second session outside Lean. Here the second session is written as a game, the
condition for it is derived, and a theorem about two sessions is obtained. For the second session
the same is said as for the first (incomplete reading of the channels, bounded continuations), and
one more thing: the cutting of the secret is uniform. The strategy, the check and the
continuations of the second session are functions of the log of the first session without the
observations of rounds; its streams and sizes are named before the game. Which pieces of the first
session become keys of the second, and in which order, is named by a rule: any function of the
same log.

## The game

The first session is the game with reading in flight `Carry.veilG` on the stream `codes0` or
`codes1` of the same length. The hash key of the data tag, the hash key of the round and the stock
of `p` shared masks are uniform and unknown to the adversary; in each sending the strategy `P`
reads at most `m` of the `m + 1` channels. A leaf of the strategy is the end of the first session.
At the leaf, keys are taken from the state of the game. Which pieces, and in which order, is named
by the rule `sel`: from the log of the first session without the observations of rounds it gives a
list of numbers. The list is valid (`OkSel`) if it has exactly `t` numbers, no repeats, and all
numbers come from the list of candidates `NS` named before the game. The number of a piece in the
model is the ordinal number of the delivery of an attempt to the receiver. There are three cases.

* Some piece in the state, any piece and not only one named by the rule, has both copies, and they
  differ (`Agree.splitV`). The payoff of the leaf is its own in each world (`splitLeaf`): in the
  world whose count is bounded from above it is at most the number of variants, in the other it is
  arbitrary. The theorem promises nothing about these variants; their share enters the bound.
* Otherwise, if the list is valid and for each of its numbers the ledger of the devices does not
  forbid the step under this piece (the prohibition: the sender by the ledger is Alice and the key
  of the piece has not been supplied to her; this is the condition of the step `send` of the game)
  and both copies of the piece are in place (the sender has the piece and it is unused, the
  receiver has the piece and it is unused; `takeKeys`), the second session (`second`) starts. This
  is the game `Carry.carryGame` from the beginning: a new ledger, a new state, a stream `codesB0`
  or `codesB1` of the same shape. Its secret, consisting of the hash key of the data tag, the hash
  key of the round and the stock of shared masks, is cut out of the pad parts of the taken pieces
  in the order of the list. The values are taken from the sender's copies, and both parties use
  this secret in the game. That without a divergence the receiver's copies equal the sender's
  copies is the separate lemma `copies_equal`; it is not part of the statement of the theorem. The
  strategy of the second session and the check at its leaf are any functions of the log of the
  first session without the observations of rounds; they do not receive the keys. The
  continuations after a stop of the second session also depend on this log, and they receive the
  keys as every continuation of `Carry.carryGame` does: the hash key of the data tag as an
  argument, the hash key of the round, the stock of masks and the state at the point of the stop.
* Otherwise there is no second session. The payoff is a number `R` of the log of the first
  session, the same in both worlds.

After a stop of the first session (an early answer matched, or the receiver accepted a packet of
the adversary) the count is handed to the sum of `secondSize` continuations, its own in each
world. Each is bounded by one: the new randomness after the stop has as many variants as the
second session. A continuation receives the state of the game together with the pieces.

## What is proved

* `veilG_thenMark`, `veilG_sub_inv`, `veilG_inv`, `veilG_tilt`: auxiliary lemmas about the game:
  the strategy with a mark at the end; inequalities and equalities of payoffs need only be
  checked at the leaves whose state has a property that holds at the start of the game and is
  preserved by its steps.
* `inv_send`, `inv_check`, `inv_grow`, `both_inv`: from the log without the observations of
  rounds one sees which copies of the pieces are in place (`flags`); this property is preserved
  by all steps of the game.
* `mark_real`, `real_chain`: the game of two sessions is the two-stage game `Stage.realCount` in
  which all candidates are supplied after the mark and the second stage reads the log
  (`readLog`): the records of packets after the mark are the supply, and under the numbers named
  by the rule they are read as keys exactly when the keys exist by the state. These are two items
  from the list of `Stage.lean`: the second stage reads exactly the strings shown; when a piece is
  absent it does not start.
* `coord_free`, `pick_uniform`: the strings at the places of the chosen numbers are uniform and
  independent, whatever numbers are chosen and in whatever order. Hence a choice by the log does
  not change the bound, and the bound does not depend on the number of candidates.
* `mark_ideal`, `ideal_tilt`: the condition `second` of the theorem `Stage.two_stage` follows
  from the bound of the second stage on uniform keys.
* `words_rbits`, `lists_take`, `lists_mask`, `lists_pool`, `cut_uniform`: the cutting of the first
  bits is uniform: each secret is obtained from the same number of sets of keys.
* `second_tilt`: the second session with a uniformly cut secret is bounded by the theorem
  `Carry.toeplitz_carry`.
* `split_gap`, `agree_sum`: the variants with a divergence of copies enter the bound as a summand
  `Agree.toeplitz_agree`, one for each world.
* `toeplitz_chain`, `toeplitz_two`, `pilot3_two`: the theorem about two sessions: the share of
  "yes" in one world is at most the share in the other plus `(48r + 8q + 19r₂ + 3q₂) / 2^(w+1)`,
  where `r`, `q` are the bounds of the strategy of the first session and `r₂`, `q₂` those of the
  second; for `IC-PILOT-3` the denominator is `2^64`. The coefficient is `2 · (19r + 3q)` for the
  first session, `2 · (5r + q)` for the divergence of copies, and `19r₂ + 3q₂` for the second.
* `chain_counts`, `second_counts`, `cut_example`, `pilot3_fit`: examples with small parameters:
  taking keys in two orders, a rule that depends on the log, an invalid list and a refusal; a
  second session without a single attempt; cutting; the condition on lengths for `IC-PILOT-3` is
  satisfiable. The branch of the divergence of copies is not shown by an example.

## What is not here

* A correspondence between the names of the bench and the numbers of the model. In the model the
  number of a piece is the ordinal number of the delivery of an attempt to the receiver; on the
  bench a data key is called by the name of the round, and the order of delivery is controlled by
  the adversary. A delivery under the number of an existing piece is not suitable for recording
  names: it uses up a copy of the receiver (the example `chain_counts`). The places of masks
  written by steps `deliver` under a number that is not among the pieces, the names of the bench
  by them, the rule of the bench as a rule `sel`, and a theorem with it are in the module
  `Transfer.lean` (V5.12); what else is not proved is stated there as well.
* A list of candidates that certainly covers all pieces. The rule chooses only from `NS`. That in
  a game with a strategy with the bound `r` there are at most `r` pieces is proved, in the form
  of a count, in `Transfer.lean` (`Transfer.cells_bound`).
* The ticket and the receipt of the bench as steps of the game. In the game the second session
  starts only if both parties have the pieces. On the bench (since V5.11, section 13.1 of
  `pilot/SPEC.md`) the sender issues a ticket, a control block that names the profile, the
  parties, both sessions and the pieces, under one more one-time key of the old session, and the
  receiver takes the keys only if the tag of the ticket is correct and the fields name this
  transition. The device seals blocks of this kind only at the supply. That an accepted ticket was
  issued by this supply is a property of the one-time tag: for the scheme in abstract form it is
  `WC.adaptive_bound` and `WC.impersonation_count`, and for a session of the bench it is an
  argument not substituted into the theorems of this module. A block whose content depends on the
  course of the session cannot be expressed in the game: the stream in the game is named in
  advance. The sender opens its new store on the receipt: since V5.12 these are three Toeplitz
  tags over the fields of the transition and the whole new secret, under the spare bytes of the
  pad parts behind the secret and the tag masks of the named pieces. On the bench these masks are
  used only for the receipt, and the tags of the receipt are the only thing visible of them. In
  the game the tag masks of the supplied pieces enter the packets shown at the supply
  (`Supply.handPacket`): the model shows the adversary more than the bench does. The keys are
  supplied by Alice and taken by Bob. The case in which the sender has started a new session and
  the receiver has no pieces is not in the game; nor is the cancellation of the rollover by the
  sender after which its old session continues (it existed in V5.12; the bench has not done it
  since V5.13).
* The first session after the keys are taken. A leaf of the strategy is its end. After a rollover
  the bench closes the store of the old session; this is a rule of the bench, not a step of the
  game. The parties of the bench take the keys at different moments, the sender earlier, and each
  writes the new store before the old one records the spending; repeating the command after a
  failure completes the same transition. Neither these moments nor the repetition are steps of the
  game.
* Keys loaded into the devices without rounds: in the game there are no pieces outside rounds. The
  bench since V5.13 makes no such keys: the stock when a pair is issued is ordinary rounds between
  two stores.
* A rollover in which the keys are supplied by Bob, and supply of keys to another cipher in
  the same session. In the game, under each piece the sender is Alice, and the supply of
  `Supply.lean` is not in the game of this module.
* Three or more sessions. The second session is the game `Carry.carryGame`, not a game of two
  sessions; a chain of any length is set out in `Rollover.lean` (`sessions_tilt`).
* Streams and sizes of the second session that depend on the first. The streams `codesB0`,
  `codesB1`, the number `M` and the number of masks `p2` are named before the game; only the choice
  of pieces, the strategy, the check and the continuations of the second session depend on the log
  of the first.
* The observations of rounds of the first session as input to the second. The choice rule, the
  strategy, the check and the continuations of the second session receive the log of the first
  without what was read in flight. The strategy of the first session can write into the log what
  it has read, by steps `deliver` (as `Conceal.say`); that any adversary is covered by this is a
  reading of the definition, not formalized as a lemma.
* Arbitrary continuations after a stop of the first session. A continuation receives the rest of
  the strategy with a mark and the supply of all candidates appended (`afterMark`,
  `Supply.afters`); that any bounded continuation can be represented this way is not proved. Nor
  is it formalized that a continuation bounded by the number `secondSize` decomposes into a sum of
  `secondSize` continuations each bounded by one.
* The cutting of the bytes of the bench. Here the secret is the first bits of the pad parts of the
  taken pieces in a row (`cutD`, `cutK`, `cutP`), and the lengths of the hash keys are one bit
  shorter than the byte lengths of the bench: for `IC-PILOT-3` these are 8255 and 8511 bits
  against 1032 and 1064 bytes. The layout of the bench, bytes in order, most significant bit
  first, with the last bit of each hash key left unread, is written down and proved uniform in
  `Transfer.lean` (`Transfer.cut_uniform_bench`).
* The condition `SkipsFrom`: the strategy of the first session does not request blocks with
  numbers from the length of the stream onward. There is no lemma that removes such requests.
* A gain in the bound. This is a remark about formulas, not a theorem: the coefficient of `r` for
  two sessions is `48` and `19`, whereas one session without a change of keys with the same
  `r + r₂` and `q + q₂` has the bound `Carry.toeplitz_carry` with coefficients `19` and `3`.
* Everything named as absent in `Carry.lean`, `Supply.lean`, `Agree.lean` and `Stage.lean`: the
  steps before the stop are steps of the model, `r` and `q` are bounds on the strategy in the
  model, and the devices after the stop are not modelled.

The bounds refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Chain

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize cellsSum_congr
  cellsSum_mass cellsSum_len)
open Retry.Data
open Retry.Resume (Sys Memo Slot Hold Ev look step init memoFind gives holdsA aliceSends)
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
open Retry.Agree (splitV splitH splitCell toeplitz_agree)

/-! ## A mark in the log before the supply -/

section Marks

variable {K : Type} {d v w c m : Nat}

/-- A strategy `P` in each leaf of which a zero packet under the piece number `0` is brought to
the receiver at the end. The strategy is not told the answer: a leaf follows it. The log keeps
a record of the receiver's answer; it separates everything before the leaf from the records of
the supply. -/
def thenMark : {e r q : Nat} → VPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, .done => .deliver 0 (0, 0) (fun _ => .done)
  | _, _, _, .send n j next => .send n j (fun p => thenMark (next p))
  | _, _, _, .deliver n p next => .deliver n p (fun ok => thenMark (next ok))
  | _, _, _, .start i taps next refused =>
    .start i taps (fun ko to => thenMark (next ko to)) (thenMark refused)
  | _, _, _, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo (fun acc rp => thenMark (next acc rp)) (thenMark absent)
  | _, _, _, .early i z next => .early i z (thenMark next)
  | _, _, _, .confirm i next => .confirm i (fun b => thenMark (next b))
  | _, _, _, .restartA next => .restartA (thenMark next)
  | _, _, _, .restartB next => .restartB (thenMark next)
  | _, _, _, .solo i key tg next => .solo i key tg (thenMark next)

/-- A mark at the end does not change how many channels the strategy reads in each sending. -/
theorem thenMark_incomplete : ∀ {e r q : Nat} (P : VPlan d v w c m e r q),
    P.Incomplete → (thenMark P).Incomplete
  | _, _, _, .done, _ => fun _ => trivial
  | _, _, _, .send _ _ next, h => fun p => thenMark_incomplete (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => thenMark_incomplete (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨h.1, fun ko to => thenMark_incomplete (next ko to) (h.2.1 ko to),
      thenMark_incomplete refused h.2.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => thenMark_incomplete (next acc rp) (h.1 acc rp),
      thenMark_incomplete absent h.2⟩
  | _, _, _, .early _ _ next, h => thenMark_incomplete next h
  | _, _, _, .confirm _ next, h => fun b => thenMark_incomplete (next b) (h b)
  | _, _, _, .restartA next, h => thenMark_incomplete next h
  | _, _, _, .restartB next, h => thenMark_incomplete next h
  | _, _, _, .solo _ _ _ next, h => thenMark_incomplete next h

/-- A mark at the end adds no requests for blocks. -/
theorem thenMark_skips (j : Nat) : ∀ {e r q : Nat} (P : VPlan d v w c m e r q),
    Skips j P → Skips j (thenMark P)
  | _, _, _, .done, _ => fun _ => trivial
  | _, _, _, .send _ _ next, h => ⟨h.1, fun p => thenMark_skips j (next p) (h.2 p)⟩
  | _, _, _, .deliver _ _ next, h => fun ok => thenMark_skips j (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => thenMark_skips j (next ko to) (h.1 ko to), thenMark_skips j refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => thenMark_skips j (next acc rp) (h.1 acc rp), thenMark_skips j absent h.2⟩
  | _, _, _, .early _ _ next, h => thenMark_skips j next h
  | _, _, _, .confirm _ next, h => fun b => thenMark_skips j (next b) (h b)
  | _, _, _, .restartA next, h => thenMark_skips j next h
  | _, _, _, .restartB next, h => thenMark_skips j next h
  | _, _, _, .solo _ _ _ next, h => thenMark_skips j next h

/-- The payoff of a leaf after a mark: what the step `deliver` of the game does, followed by
a leaf. -/
def markLeaf (h : BitVec d → BitVec v) (Lf : LeafPay d v w c m) : LeafPay d v w c m :=
  fun e s air lost g st hist =>
    Lf e s air lost g (stepCheck h 0 (0, 0) st).2 (note hist (opened h 0 (0, 0) st))

/-- A continuation to which the rest of the strategy is passed together with a mark at the end. -/
def afterMark (Cf : Cont K d v w c m) : Cont K d v w c m :=
  fun e _ _ stop k s mm air lost g st hist next pool fl =>
    Cf e stop k s mm air lost g st hist (thenMark next) pool fl

/-- The game with a strategy that puts a mark at the end is the game with the original strategy
whose leaf payoff is computed after the mark and whose continuation at the point of the stop
receives the rest of the strategy together with the mark (`afterMark`). -/
theorem veilG_thenMark (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q)
      (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
        (hist : List (BitVec d)) (pool : List (MCell w))
        (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilG hash h codes Lf Cf k s mm air lost g st hist (thenMark P) pool fl =
        veilG hash h codes (markLeaf h Lf) (afterMark Cf) k s mm air lost g st hist P pool fl
  | _, _, _, .done, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenMark, veilG]
    rfl
  | _, _, _, .send n' j' next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenMark, veilG]
    refine feed_congr _ (fun x' => ?_)
      (veilG_thenMark hash h codes Lf Cf k (next (0, 0)) s mm air lost g st hist pool fl)
    split
    · exact veilG_thenMark hash h codes Lf Cf k (next (0, 0)) s mm air lost g st hist pool fl
    · exact veilG_thenMark hash h codes Lf Cf k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n' p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenMark, veilG]
    exact veilG_thenMark hash h codes Lf Cf k _ s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenMark, veilG]
    split
    · refine feed_congr _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact veilG_thenMark hash h codes Lf Cf k _ s mm (i :: air) lost g st hist _ _
    · exact veilG_thenMark hash h codes Lf Cf k refused s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [thenMark, veilG]
    split
    · refine feed_congr _ (fun f => ?_) rfl
      exact veilG_thenMark hash h codes Lf Cf k _ _ _ _ _ _ _ hist _ _
    · exact veilG_thenMark hash h codes Lf Cf k absent s mm air lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenMark, veilG]
    split
    · refine feed_congr _ (fun f => ?_)
        (veilG_thenMark hash h codes Lf Cf k next s mm air (i :: lost) g st hist pool fl)
      split
      · rfl
      · exact veilG_thenMark hash h codes Lf Cf k next s mm air (i :: lost) g st hist pool fl
    · exact veilG_thenMark hash h codes Lf Cf k next s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenMark, veilG]
    exact feed_congr _
      (fun ok => veilG_thenMark hash h codes Lf Cf k _ _ mm air lost _ st hist pool fl)
      (veilG_thenMark hash h codes Lf Cf k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenMark, veilG]
    exact veilG_thenMark hash h codes Lf Cf k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenMark, veilG]
    exact veilG_thenMark hash h codes Lf Cf k next _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenMark, veilG]
    exact trySolo_congr _ _ _ _ _ rfl
      (fun rest => veilG_thenMark hash h codes Lf Cf k next _ mm air lost g st hist rest fl)

end Marks

/-! ## A property of the state preserved by the steps of the game -/

section Invariant

variable {K : Type} {d v w c m : Nat}

/-- The zero payoff of a leaf. -/
def noLeaf : LeafPay d v w c m := fun _ _ _ _ _ _ _ => 0

/-- The zero payoff at the point of a stop. -/
def noCont : Cont K d v w c m := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => 0

/-- `Carry.veilG_sub` with a condition only on the leaves with the property `I`. Let the
property `I` of the state of the game with its data be preserved by the sender's step, the
receiver's step and the appearance of a piece. If in each leaf whose state has the property
`I` the payoff of the first game is at most the sum of the payoffs of the second and the third,
and at the points of a stop this holds always, then from a state with the property `I` the
count of the first game is at most the sum of the counts of the second and the third. -/
theorem veilG_sub_inv (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (I : State d v w c m → Prop)
    (hS : ∀ n x st, I st → I (stepSend h n x st).2)
    (hK : ∀ n p st, I st → I (stepCheck h n p st).2)
    (hG : ∀ st ack acc ca cb rp, I st → I (vGrow st ack acc ca cb rp))
    (La Lb Lc : LeafPay d v w c m) (Ca Cb Cc : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist, I st →
      La e s air lost g st hist ≤ Lb e s air lost g st hist + Lc e s air lost g st hist)
    (hC : ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g st hist
        (next : VPlan d v w c m e r q) pool fl,
      Ca e stop k s mm air lost g st hist next pool fl ≤
        Cb e stop k s mm air lost g st hist next pool fl +
          Cc e stop k s mm air lost g st hist next pool fl)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m), I st →
      veilG hash h codes La Ca k s mm air lost g st hist P pool fl ≤
        veilG hash h codes Lb Cb k s mm air lost g st hist P pool fl +
          veilG hash h codes Lc Cc k s mm air lost g st hist P pool fl
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _, hI => hL _ s air lost g st hist hI
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    refine feed_le_add _ _ _ _ _ _ _ (fun x => ?_)
      (veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k (next (0, 0)) s mm air
        lost g st hist pool fl hI)
    split
    · exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k (next (0, 0)) s mm
        air lost g st hist pool fl hI
    · exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k _ s mm air lost g _
        hist pool fl (hS n x st hI)
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k _ s mm air lost g _ _
      pool fl (hK n p st hI)
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k _ s mm (i :: air)
        lost g st hist _ _ hI
    · exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k refused s mm air
        lost g st hist pool fl hI
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, hI => by
    simp only [veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k _ _ _ _ _ _ _ hist
        _ _ (hG st _ _ _ _ _ hI)
    · exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k absent s mm air
        lost g st hist pool fl hI
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k next s mm air
          (i :: lost) g st hist pool fl hI)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k next s mm air
          (i :: lost) g st hist pool fl hI
    · exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k next s mm air lost
        g st hist pool fl hI
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k _ _ mm air
        lost _ st hist pool fl hI)
      (veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k (next false) s mm air
        lost g st hist pool fl hI)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k next _ mm air air g
      st hist pool fl hI
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k next _ mm air lost g
      st hist pool fl hI
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest => veilG_sub_inv hash h codes I hS hK hG La Lb Lc Ca Cb Cc hL hC k next _ mm
        air lost g st hist rest fl hI)

/-- A game with zero payoffs has zero count. -/
theorem veilG_none (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (k : K) {e r q : Nat}
    (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    veilG hash h codes noLeaf noCont k s mm air lost g st hist P pool fl = 0 := by
  have le := veilG_le hash h codes 0 (noLeaf (d := d) (v := v) (w := w) (c := c) (m := m))
    (noCont (K := K)) (fun _ _ _ _ _ _ _ => Nat.zero_le _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _) k P s mm air lost g st hist pool fl
  rw [Nat.zero_mul] at le
  exact Nat.le_zero.mp le

/-- Leaf payoffs that are equal in all leaves whose state has the property `I` give equal counts,
if the steps of the game preserve `I` and it holds in the initial state. -/
theorem veilG_inv (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (I : State d v w c m → Prop)
    (hS : ∀ n x st, I st → I (stepSend h n x st).2)
    (hK : ∀ n p st, I st → I (stepCheck h n p st).2)
    (hG : ∀ st ack acc ca cb rp, I st → I (vGrow st ack acc ca cb rp))
    (La Lb : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist, I st →
      La e s air lost g st hist = Lb e s air lost g st hist)
    (k : K) {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m) (hI : I st) :
    veilG hash h codes La Cf k s mm air lost g st hist P pool fl =
      veilG hash h codes Lb Cf k s mm air lost g st hist P pool fl := by
  have ab := veilG_sub_inv hash h codes I hS hK hG La Lb noLeaf Cf Cf noCont
    (fun e s air lost g st hist hi => Nat.le_of_eq (hL e s air lost g st hist hi))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _) k P s mm air lost g st hist pool fl hI
  have ba := veilG_sub_inv hash h codes I hS hK hG Lb La noLeaf Cf Cf noCont
    (fun e s air lost g st hist hi => Nat.le_of_eq (hL e s air lost g st hist hi).symm)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _) k P s mm air lost g st hist pool fl hI
  rw [veilG_none, Nat.add_zero] at ab ba
  exact Nat.le_antisymm ab ba

end Invariant

/-! ## Copies of pieces by the log -/

section Flags

variable {d v w c m : Nat}

/-- Which copies of a piece are in place: the sender's and the receiver's. -/
def present (cell : Cell d v) : Bool × Bool := (cell.snd.isSome, cell.rcv.isSome)

/-- A mark: the sender's copy under the number `n` is used up. -/
def dropA : Nat → List (Bool × Bool) → List (Bool × Bool)
  | _, [] => []
  | 0, f :: fs => (false, f.2) :: fs
  | n+1, f :: fs => f :: dropA n fs

/-- A mark: the receiver's copy under the number `n` is used up. -/
def dropB : Nat → List (Bool × Bool) → List (Bool × Bool)
  | _, [] => []
  | 0, f :: fs => (f.1, false) :: fs
  | n+1, f :: fs => f :: dropB n fs

/-- Which copies of the pieces are in place, by the log (from new to old). A record of an attempt
adds a piece: the sender's copy exists if the sender received the confirmation, the receiver's
copy if the receiver accepted the attempt. A record of a packet under the number `n` uses up the
sender's copy, a record of the receiver's answer the receiver's copy. The function does not read
the observations of rounds. This is how the log of the game `Carry.veilG` is read, where a piece
appears by the step `Veil.vGrow` and the sender under each piece is Alice (`inv_grow`). -/
def flags : List (Event d v w c m) → List (Bool × Bool)
  | [] => []
  | .inl t :: log => flags log ++ [(t.ack, t.view.2.2)]
  | .inr (.sent n _) :: log => dropA n (flags log)
  | .inr (.checked n _ _) :: log => dropB n (flags log)

theorem present_send (h : BitVec d → BitVec v) (x : BitVec d) :
    ∀ (n : Nat) (l : List (Cell d v)),
      (modifyAt (sendCell h x) (0, 0) n l).2.map present = dropA n (l.map present)
  | 0, [] => rfl
  | _+1, [] => rfl
  | 0, a :: as => by
    have e : present (sendCell h x a).2 = (false, (present a).2) := by
      rcases a with ⟨snd, rcv, msg⟩
      cases snd <;> rfl
    show present (sendCell h x a).2 :: as.map present = (false, (present a).2) :: as.map present
    rw [e]
  | n+1, a :: as => by
    show present a :: (modifyAt (sendCell h x) (0, 0) n as).2.map present =
      present a :: dropA n (as.map present)
    rw [present_send h x n as]

theorem present_check (h : BitVec d → BitVec v) (p : Packet d v) :
    ∀ (n : Nat) (l : List (Cell d v)),
      (modifyAt (checkCell h p) (false, false) n l).2.map present = dropB n (l.map present)
  | 0, [] => rfl
  | _+1, [] => rfl
  | 0, a :: as => by
    have e : present (checkCell h p a).2 = ((present a).1, false) := by
      rcases a with ⟨snd, rcv, msg⟩
      cases rcv <;> rfl
    show present (checkCell h p a).2 :: as.map present = ((present a).1, false) :: as.map present
    rw [e]
  | n+1, a :: as => by
    show present a :: (modifyAt (checkCell h p) (false, false) n as).2.map present =
      present a :: dropB n (as.map present)
    rw [present_check h p n as]

/-- The log correctly says which copies of the pieces are in place. -/
def Inv (st : State d v w c m) : Prop := st.cells.map present = flags st.log

theorem inv_start : Inv (State.start : State d v w c m) := rfl

theorem inv_send (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d) (st : State d v w c m)
    (hI : Inv st) : Inv (stepSend h n x st).2 := by
  show (modifyAt (sendCell h x) (0, 0) n st.cells).2.map present = dropA n (flags st.log)
  rw [present_send, hI]

theorem inv_check (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (st : State d v w c m)
    (hI : Inv st) : Inv (stepCheck h n p st).2 := by
  show (modifyAt (checkCell h p) (false, false) n st.cells).2.map present =
    dropB n (flags st.log)
  rw [present_check, hI]

theorem inv_grow (st : State d v w c m) (ack acc : Bool) (ca cb : BitVec (d + v))
    (rp : Option (BitVec c)) (hI : Inv st) : Inv (vGrow st ack acc ca cb rp) := by
  show (st.cells ++ [newChunk true ack acc ca cb]).map present = flags st.log ++ [(ack, acc)]
  rw [List.map_append, hI]
  cases ack <;> cases acc <;> rfl

/-- Removing the observations of rounds from the log does not change what the log says about the
copies. -/
theorem flags_strip : ∀ log : List (Event d v w c m), flags (log.map stripEv) = flags log
  | [] => rfl
  | .inl t :: log => by
    show flags (log.map stripEv) ++ [(t.ack, t.view.2.2)] = flags log ++ [(t.ack, t.view.2.2)]
    rw [flags_strip log]
  | .inr (.sent n p) :: log => by
    show dropA n (flags (log.map stripEv)) = dropA n (flags log)
    rw [flags_strip log]
  | .inr (.checked n p ok) :: log => by
    show dropB n (flags (log.map stripEv)) = dropB n (flags log)
    rw [flags_strip log]

theorem look_image {α β : Type} (f : α → β) (dflt : α) : ∀ (n : Nat) (l : List α),
    look (f dflt) n (l.map f) = f (look dflt n l)
  | 0, [] => rfl
  | _+1, [] => rfl
  | 0, _ :: _ => rfl
  | n+1, _ :: l => look_image f dflt n l

/-- The receiver's copy of the piece under the number `n`, if the receiver has it and it is
unused. -/
def rcvKey (n : Nat) (st : State d v w c m) : Option (BitVec (d + v)) :=
  (look (⟨none, none, none⟩ : Cell d v) n st.cells).rcv

/-- By a list of marks: both copies of the piece `n` are in place. -/
def both (n : Nat) (fl : List (Bool × Bool)) : Bool :=
  (look (false, false) n fl).1 && (look (false, false) n fl).2

theorem both_inv (n : Nat) (st : State d v w c m) (hI : Inv st) :
    both n (flags st.log) = ((heldKey n st).isSome && (rcvKey n st).isSome) := by
  have e : look (false, false) n (st.cells.map present) =
      present (look (⟨none, none, none⟩ : Cell d v) n st.cells) :=
    look_image present (⟨none, none, none⟩ : Cell d v) n st.cells
  rw [← hI]
  show ((look (false, false) n (st.cells.map present)).1 &&
    (look (false, false) n (st.cells.map present)).2) = _
  rw [e]
  rfl

theorem checkCell_snd (h : BitVec d → BitVec v) (p : Packet d v) (cell : Cell d v) :
    (checkCell h p cell).2.snd = cell.snd := by
  rcases cell with ⟨snd, rcv, msg⟩
  cases rcv <;> rfl

/-- The receiver's step does not change the sender's copies. -/
theorem heldKey_stepCheck (h : BitVec d → BitVec v) (n n' : Nat) (p : Packet d v)
    (st : State d v w c m) : heldKey n' (stepCheck h n p st).2 = heldKey n' st := by
  show (look (⟨none, none, none⟩ : Cell d v) n'
    (modifyAt (checkCell h p) (false, false) n st.cells).2).snd = _
  rw [Fidelity.modifyAt_snd, Resume.look_upd _ _ rfl]
  by_cases e : n' = n
  · rw [ite_eq_left e]
    exact checkCell_snd h p _
  · rw [ite_eq_right e]
    rfl

end Flags

/-! ## Keys of the next session: by the state and by the log -/

section Keys

variable {d v w c m : Nat}

/-- The pad part of the piece `n`, if both of its copies are in place: the sender has the piece
and it is unused, and the receiver has the piece and it is unused. The value is taken from the
sender's copy. -/
def padBoth (n : Nat) (st : State d v w c m) : Option (BitVec d) :=
  match heldKey n st, rcvKey n st with
  | some a, some _ => some (outOf a)
  | _, _ => none

/-- The pad parts of the pieces with numbers from the list, in the order of the list. The result
exists only if for each number the ledger of the devices does not forbid the step under this
piece and both copies of the piece are in place (`padBoth`). The prohibition of the ledger is
the condition of the step `send` of the game: the sender under the piece by the ledger is Alice,
and the key of the piece has not been supplied to her. The state does not change; if a number
repeated in the list, the same piece would be taken twice, so the choice rule must give a list
without repeats (`OkSel`). -/
def takeKeys : List Nat → Sys → State d v w c m → Option (List (BitVec d))
  | [], _, _ => some []
  | n :: ns, s, st =>
    if !holdsA s n && aliceSends toBob s n then none
    else (padBoth n st).bind (fun y => (takeKeys ns s st).map (fun ys => y :: ys))

/-- The list of numbers named by the choice rule is valid: it has no repeats, it has exactly `t`
numbers, and all of them are from the list of candidates `NS`. -/
def OkSel (NS : List Nat) (t : Nat) (L : List Nat) : Prop :=
  L.Nodup ∧ L.length = t ∧ ∀ n, n ∈ L → n ∈ NS

instance (NS : List Nat) (t : Nat) (L : List Nat) : Decidable (OkSel NS t L) := by
  unfold OkSel
  infer_instance

/-- A log record of a packet under a piece number. -/
def sentEv (np : Nat × Packet d v) : Event d v w c m := .inr (.sent np.1 np.2)

/-- The records of packets at the beginning of the log (the newest), up to the first record of
another kind. -/
def handed : List (Event d v w c m) → List (Nat × Packet d v)
  | .inr (.sent n p) :: log => (n, p) :: handed log
  | _ => []

/-- The log without the records of packets at the beginning. -/
def below : List (Event d v w c m) → List (Event d v w c m)
  | .inr (.sent _ _) :: log => below log
  | log => log

/-- The first packet under the number `n` among the records. -/
def findSent (n : Nat) : List (Nat × Packet d v) → Option (Packet d v)
  | [] => none
  | np :: es => if np.1 == n then some np.2 else findSent n es

/-- Reading keys from the records of the supply. For each number of the list, in the order of the
list: by the marks `fl` both copies of the piece are in place, and among the records there is a
packet under this number; the key is the first part of the packet. If this fails for at least
one number, there is no result. -/
def pickKeys (fl : List (Bool × Bool)) (es : List (Nat × Packet d v)) :
    List Nat → Option (List (BitVec d))
  | [] => some []
  | n :: L =>
    if both n fl then
      (findSent n es).bind (fun p => (pickKeys fl es L).map (fun ys => p.1 :: ys))
    else none

theorem handed_sent (B : List (Event d v w c m)) :
    ∀ X : List (Nat × Packet d v), handed (X.map sentEv ++ B) = X ++ handed B
  | [] => rfl
  | x :: X => by
    show (x.1, x.2) :: handed (X.map sentEv ++ B) = x :: (X ++ handed B)
    rw [handed_sent B X]

theorem below_sent (B : List (Event d v w c m)) :
    ∀ X : List (Nat × Packet d v), below (X.map sentEv ++ B) = below B
  | [] => rfl
  | _ :: X => below_sent B X

/-- The payoff by the log for the second stage. The log is read as follows: the records of packets
at its beginning are the supply; the record below them is the mark; everything below the mark is
the log of the first session. The rule `sel` names the numbers of the pieces by the log of the
first session. If the list is valid (`OkSel`) and the records of the supply are read as keys with
these numbers (`pickKeys` with the marks by the log of the first session), the payoff is `G` of
the log of the first session and the keys; otherwise it is `R` of the log of the first session. -/
def readLog (NS : List Nat) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (log : List (Event d v w c m)) : Nat :=
  if OkSel NS t (sel (below log).tail) then
    feed (pickKeys (flags (below log).tail) (handed log).reverse (sel (below log).tail))
      (G (below log).tail) (R (below log).tail)
  else R (below log).tail

/-- The payoff of a leaf of two sessions. The rule `sel` names the numbers of the pieces by the
log of the first session without the observations of rounds. If the list is valid (`OkSel`) and
the keys are taken (`takeKeys`), the payoff is `G` of this log and of the keys; otherwise it is
`R` of the same log. It is multiplied by the number of variants of the remaining sendings of the
first session. -/
def chainLeaf (NS : List Nat) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) : LeafPay d v w c m :=
  fun e s _ _ _ st _ =>
    (if OkSel NS t (sel (strip st).log) then
      feed (takeKeys (sel (strip st).log) s st) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e

/-- The packets that get into the log when the sender seals the zero blocks in order with the
pieces `ns`; a step that the ledger forbids gives no packet. -/
def shown (h : BitVec d → BitVec v) :
    List Nat → Sys → State d v w c m → List (Nat × Packet d v)
  | [], _, _ => []
  | n :: ns, s, st =>
    if !holdsA s n && aliceSends toBob s n then shown h ns s st
    else (n, handPacket h outOf (heldKey n st)) :: shown h ns s (stepSend h n 0 st).2

/-- The log after the supply: the packets `shown` are appended to the previous log. -/
theorem sealLeafs_log (h : BitVec d → BitVec v) (Ψ : List (Event d v w c m) → Nat) (e : Nat)
    (s : Sys) (air lost : List Nat) (g : Watch) (hist : List (BitVec d)) :
    ∀ (ns : List Nat) (st : State d v w c m),
      sealLeafs h ns (zeros d ns.length) (payLeaf Ψ) e s air lost g st hist =
        Ψ ((shown h ns s st).reverse.map sentEv ++ (strip st).log) *
          (veilSize (((d + v) + c) + (w + w)) w m)^e
  | [], _ => rfl
  | n :: ns, st => by
    have hd : shown h (n :: ns) s st =
        if !holdsA s n && aliceSends toBob s n then shown h ns s st
        else (n, handPacket h outOf (heldKey n st)) :: shown h ns s (stepSend h n 0 st).2 :=
      rfl
    show (if !holdsA s n && aliceSends toBob s n then
        sealLeafs h ns (zeros d ns.length) (payLeaf Ψ) e s air lost g st hist
      else sealLeafs h ns (zeros d ns.length) (payLeaf Ψ) e s air lost g
        (stepSend h n 0 st).2 hist) = _
    rw [hd]
    by_cases hr : (!holdsA s n && aliceSends toBob s n) = true
    · rw [ite_eq_left hr, ite_eq_left hr]
      exact sealLeafs_log h Ψ e s air lost g hist ns st
    · rw [ite_eq_right hr, ite_eq_right hr,
        sealLeafs_log h Ψ e s air lost g hist ns (stepSend h n 0 st).2]
      have lg : (strip (stepSend h n 0 st).2).log =
          sentEv (n, handPacket h outOf (heldKey n st)) :: (strip st).log := by
        show (stepSend h n 0 st).2.log.map stripEv = _
        rw [zero_log]
        rfl
      rw [lg, List.reverse_cons, List.map_append, List.append_assoc]
      rfl

/-- Under a number that is not in the list there is nothing among the packets of the supply. -/
theorem findSent_shown_none (h : BitVec d → BitVec v) (s : Sys) (n : Nat) :
    ∀ (ns : List Nat) (st : State d v w c m), n ∉ ns → findSent n (shown h ns s st) = none
  | [], _, _ => rfl
  | k :: ns, st, hn => by
    have hn' : n ∉ ns := fun mem => hn (List.mem_cons_of_mem k mem)
    have kn : (k == n) = false :=
      beq_eq_false_iff_ne.mpr (fun e => hn (e ▸ List.mem_cons_self))
    show findSent n (if !holdsA s k && aliceSends toBob s k then shown h ns s st
      else (k, handPacket h outOf (heldKey k st)) :: shown h ns s (stepSend h k 0 st).2) = none
    split
    · exact findSent_shown_none h s n ns st hn'
    · show (if k == n then some (handPacket h outOf (heldKey k st))
        else findSent n (shown h ns s (stepSend h k 0 st).2)) = none
      rw [kn]
      exact findSent_shown_none h s n ns _ hn'

/-- A packet of the supply under a number from the list: it does not exist if the ledger forbids
the step; otherwise it is assembled from the sender's copy in the state `st0`. Conditions: the
list has no repeats; the sender's copies under the numbers of the list in the current state are
the same as in `st0`. -/
theorem findSent_shown (h : BitVec d → BitVec v) (s : Sys) (st0 : State d v w c m) :
    ∀ (ns : List Nat) (st : State d v w c m), ns.Nodup →
      (∀ k, k ∈ ns → heldKey k st = heldKey k st0) → ∀ n, n ∈ ns →
      findSent n (shown h ns s st) =
        if !holdsA s n && aliceSends toBob s n then none
        else some (handPacket h outOf (heldKey n st0))
  | [], _, _, _, _, hn => nomatch hn
  | k :: ns, st, nd, H, n, hn => by
    have nd' : ns.Nodup := (List.nodup_cons.mp nd).2
    have nin : k ∉ ns := (List.nodup_cons.mp nd).1
    by_cases hr : (!holdsA s k && aliceSends toBob s k) = true
    · have e1 : shown h (k :: ns) s st = shown h ns s st := ite_eq_left hr
      rw [e1]
      by_cases e : n = k
      · rw [e, findSent_shown_none h s k ns st nin, ite_eq_left hr]
      · exact findSent_shown h s st0 ns st nd'
          (fun k' hk' => H k' (List.mem_cons_of_mem k hk')) n
          ((List.mem_cons.mp hn).resolve_left e)
    · have e1 : shown h (k :: ns) s st =
          (k, handPacket h outOf (heldKey k st)) :: shown h ns s (stepSend h k 0 st).2 :=
        ite_eq_right hr
      rw [e1]
      by_cases e : n = k
      · rw [e]
        show (if k == k then some (handPacket h outOf (heldKey k st))
          else findSent k (shown h ns s (stepSend h k 0 st).2)) = _
        rw [beq_self_eq_true, ite_eq_right hr, H k List.mem_cons_self]
        rfl
      · have kn : (k == n) = false := beq_eq_false_iff_ne.mpr (fun e' => e e'.symm)
        show (if k == n then some (handPacket h outOf (heldKey k st))
          else findSent n (shown h ns s (stepSend h k 0 st).2)) = _
        rw [kn]
        exact findSent_shown h s st0 ns _ nd'
          (fun k' hk' => by
            have ne : k' ≠ k := fun e' => nin (e' ▸ hk')
            rw [heldKey_stepSend, ite_eq_right ne]
            exact H k' (List.mem_cons_of_mem k hk'))
          n ((List.mem_cons.mp hn).resolve_left e)

/-- The records of the supply are read as keys exactly when the keys exist by the state. The
pieces `ns` (without repeats) are supplied, the numbers of the list `L` are read, all from `ns`;
the sender's copies under the numbers `ns` in the current state are the same as in the state
`st0`; the marks `fl` are correct for `st0`. -/
theorem pick_shown (h : BitVec d → BitVec v) (fl : List (Bool × Bool)) (s : Sys)
    (st0 : State d v w c m)
    (hfl : ∀ n, both n fl = ((heldKey n st0).isSome && (rcvKey n st0).isSome))
    (ns : List Nat) (st : State d v w c m) (nd : ns.Nodup)
    (H : ∀ k, k ∈ ns → heldKey k st = heldKey k st0) :
    ∀ (L : List Nat), (∀ n, n ∈ L → n ∈ ns) →
      pickKeys fl (shown h ns s st) L = takeKeys L s st0
  | [], _ => rfl
  | n :: L, hL => by
    have ih := pick_shown h fl s st0 hfl ns st nd H L
      (fun k hk => hL k (List.mem_cons_of_mem n hk))
    show (if both n fl then
        (findSent n (shown h ns s st)).bind
          (fun p => (pickKeys fl (shown h ns s st) L).map (fun ys => p.1 :: ys))
      else none) =
      (if !holdsA s n && aliceSends toBob s n then none
        else (padBoth n st0).bind (fun y => (takeKeys L s st0).map (fun ys => y :: ys)))
    rw [ih, findSent_shown h s st0 ns st nd H n (hL n List.mem_cons_self), hfl n]
    unfold padBoth
    by_cases hr : (!holdsA s n && aliceSends toBob s n) = true
    · rw [ite_eq_left hr, ite_eq_left hr]
      cases heldKey n st0 <;> cases rcvKey n st0 <;> rfl
    · rw [ite_eq_right hr, ite_eq_right hr]
      cases heldKey n st0 <;> cases rcvKey n st0 <;> rfl

/-- After the mark and the supply of all candidates, reading the log gives the same payoff as
taking the keys by the state before the mark. Conditions: the list of candidates has no repeats;
the log correctly says which copies there are (`Inv`). -/
theorem mark_real (h : BitVec d → BitVec v) (NS : List Nat) (nd : NS.Nodup) (t : Nat)
    (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (hI : Inv st) :
    markLeaf h (sealLeafs h NS (zeros d NS.length) (payLeaf (readLog NS t sel G R))) e s air
        lost g st hist =
      chainLeaf NS t sel G R e s air lost g st hist := by
  show sealLeafs h NS (zeros d NS.length) (payLeaf (readLog NS t sel G R)) e s air lost g
    (stepCheck h 0 (0, 0) st).2 (note hist (opened h 0 (0, 0) st)) = _
  rw [sealLeafs_log]
  have lg : (strip (stepCheck h 0 (0, 0) st).2).log =
      .inr (.checked 0 (0, 0) (stepCheck h 0 (0, 0) st).1) :: (strip st).log := rfl
  rw [lg]
  unfold readLog
  rw [below_sent, handed_sent]
  show (if OkSel NS t (sel (strip st).log) then
      feed (pickKeys (flags (st.log.map stripEv))
        ((shown h NS s (stepCheck h 0 (0, 0) st).2).reverse ++ []).reverse
        (sel (strip st).log)) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * _ =
    (if OkSel NS t (sel (strip st).log) then
      feed (takeKeys (sel (strip st).log) s st) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * _
  rw [List.append_nil, List.reverse_reverse, flags_strip]
  by_cases ok : OkSel NS t (sel (strip st).log)
  · rw [pick_shown h (flags st.log) s st (fun n => both_inv n st hI) NS
      (stepCheck h 0 (0, 0) st).2 nd (fun n _ => heldKey_stepCheck h 0 n (0, 0) st)
      (sel (strip st).log) ok.2.2]
  · rw [ite_eq_right ok, ite_eq_right ok]

end Keys

/-! ## Ideally supplied keys: strings instead of pad parts -/

section IdealKeys

variable {d v w c m : Nat}

/-- The packets that get into the log in the ideal world of the supply (`Supply.swapLeafs`). A
step that the ledger forbids gives no packet. Otherwise, if the sender has the piece and it is
unused, the first part of the packet is a string from `ys`; if not, the packet is zero. -/
def shownI (h : BitVec d → BitVec v) :
    List Nat → List (BitVec d) → Sys → State d v w c m → List (Nat × Packet d v)
  | n :: ns, y :: ys, s, st =>
    if !holdsA s n && aliceSends toBob s n then shownI h ns ys s st
    else (n, handPacket h (fun _ => y) (heldKey n st)) ::
      shownI h ns ys s (stepSend h n (padOr (heldKey n st) ^^^ y) st).2
  | _, _, _, _ => []

/-- The log after the ideal supply: the packets `shownI` are appended to the previous log. -/
theorem swapLeafs_log (h : BitVec d → BitVec v) (Ψ : List (Event d v w c m) → Nat) (e : Nat)
    (s : Sys) (air lost : List Nat) (g : Watch) (hist : List (BitVec d)) :
    ∀ (ns : List Nat) (ys : List (BitVec d)) (st : State d v w c m),
      swapLeafs h ns ys (payLeaf Ψ) e s air lost g st hist =
        Ψ ((shownI h ns ys s st).reverse.map sentEv ++ (strip st).log) *
          (veilSize (((d + v) + c) + (w + w)) w m)^e
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | n :: ns, y :: ys, st => by
    have hd : shownI h (n :: ns) (y :: ys) s st =
        if !holdsA s n && aliceSends toBob s n then shownI h ns ys s st
        else (n, handPacket h (fun _ => y) (heldKey n st)) ::
          shownI h ns ys s (stepSend h n (padOr (heldKey n st) ^^^ y) st).2 := rfl
    show (if !holdsA s n && aliceSends toBob s n then
        swapLeafs h ns ys (payLeaf Ψ) e s air lost g st hist
      else swapLeafs h ns ys (payLeaf Ψ) e s air lost g
        (stepSend h n (padOr (heldKey n st) ^^^ y) st).2 hist) = _
    rw [hd]
    by_cases hr : (!holdsA s n && aliceSends toBob s n) = true
    · rw [ite_eq_left hr, ite_eq_left hr]
      exact swapLeafs_log h Ψ e s air lost g hist ns ys st
    · rw [ite_eq_right hr, ite_eq_right hr, swapLeafs_log h Ψ e s air lost g hist ns ys
        (stepSend h n (padOr (heldKey n st) ^^^ y) st).2]
      have lg : (strip (stepSend h n (padOr (heldKey n st) ^^^ y) st).2).log =
          sentEv (n, handPacket h (fun _ => y) (heldKey n st)) :: (strip st).log := by
        show (stepSend h n (padOr (heldKey n st) ^^^ y) st).2.log.map stripEv = _
        rw [swap_log]
        rfl
      rw [lg, List.reverse_cons, List.map_append, List.append_assoc]
      rfl

/-- The string standing in the set `ys` at the place of the number `n` of the list `ns`; zero if
the number is not in the list or the set is shorter than the list. -/
def valOf : List Nat → List (BitVec d) → Nat → BitVec d
  | k :: ns, y :: ys => fun n => if n = k then y else valOf ns ys n
  | _, _ => fun _ => 0

/-- Under a number that is not in the list there is nothing among the packets of the ideal
supply. -/
theorem findSent_shownI_none (h : BitVec d → BitVec v) (s : Sys) (n : Nat) :
    ∀ (ns : List Nat) (ys : List (BitVec d)) (st : State d v w c m), n ∉ ns →
      findSent n (shownI h ns ys s st) = none
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k :: ns, y :: ys, st, hn => by
    have hn' : n ∉ ns := fun mem => hn (List.mem_cons_of_mem k mem)
    have kn : (k == n) = false :=
      beq_eq_false_iff_ne.mpr (fun e => hn (e ▸ List.mem_cons_self))
    show findSent n (if !holdsA s k && aliceSends toBob s k then shownI h ns ys s st
      else (k, handPacket h (fun _ => y) (heldKey k st)) ::
        shownI h ns ys s (stepSend h k (padOr (heldKey k st) ^^^ y) st).2) = none
    split
    · exact findSent_shownI_none h s n ns ys st hn'
    · show (if k == n then some (handPacket h (fun _ => y) (heldKey k st))
        else findSent n (shownI h ns ys s (stepSend h k (padOr (heldKey k st) ^^^ y) st).2)) =
        none
      rw [kn]
      exact findSent_shownI_none h s n ns ys _ hn'

/-- A packet of the ideal supply under a number from the list: it does not exist if the ledger
forbids the step; otherwise its first part is the string standing at the place of this number if
the sender's copy in the state `st0` exists, and zero otherwise. The conditions are as for
`findSent_shown`; there are as many strings as numbers. -/
theorem findSent_shownI (h : BitVec d → BitVec v) (s : Sys) (st0 : State d v w c m) :
    ∀ (ns : List Nat) (ys : List (BitVec d)) (st : State d v w c m),
      ys.length = ns.length → ns.Nodup →
      (∀ k, k ∈ ns → heldKey k st = heldKey k st0) → ∀ n, n ∈ ns →
      findSent n (shownI h ns ys s st) =
        if !holdsA s n && aliceSends toBob s n then none
        else some (handPacket h (fun _ => valOf ns ys n) (heldKey n st0))
  | [], _, _, _, _, _, _, hn => nomatch hn
  | _ :: _, [], _, hl, _, _, _, _ => nomatch hl
  | k :: ns, y :: ys, st, hl, nd, H, n, hn => by
    have nd' : ns.Nodup := (List.nodup_cons.mp nd).2
    have nin : k ∉ ns := (List.nodup_cons.mp nd).1
    have hl' : ys.length = ns.length := Nat.succ.inj hl
    by_cases hr : (!holdsA s k && aliceSends toBob s k) = true
    · have e1 : shownI h (k :: ns) (y :: ys) s st = shownI h ns ys s st := ite_eq_left hr
      rw [e1]
      by_cases e : n = k
      · rw [e, findSent_shownI_none h s k ns ys st nin, ite_eq_left hr]
      · have ev : valOf (k :: ns) (y :: ys) n = valOf ns ys n := ite_eq_right e
        rw [ev]
        exact findSent_shownI h s st0 ns ys st hl' nd'
          (fun k' hk' => H k' (List.mem_cons_of_mem k hk')) n
          ((List.mem_cons.mp hn).resolve_left e)
    · have e1 : shownI h (k :: ns) (y :: ys) s st =
          (k, handPacket h (fun _ => y) (heldKey k st)) ::
            shownI h ns ys s (stepSend h k (padOr (heldKey k st) ^^^ y) st).2 :=
        ite_eq_right hr
      rw [e1]
      by_cases e : n = k
      · have ev : valOf (k :: ns) (y :: ys) k = y := ite_eq_left rfl
        rw [e, ev]
        show (if k == k then some (handPacket h (fun _ => y) (heldKey k st))
          else findSent k
            (shownI h ns ys s (stepSend h k (padOr (heldKey k st) ^^^ y) st).2)) = _
        rw [beq_self_eq_true, ite_eq_right hr, H k List.mem_cons_self]
        rfl
      · have kn : (k == n) = false := beq_eq_false_iff_ne.mpr (fun e' => e e'.symm)
        have ev : valOf (k :: ns) (y :: ys) n = valOf ns ys n := ite_eq_right e
        rw [ev]
        show (if k == n then some (handPacket h (fun _ => y) (heldKey k st))
          else findSent n
            (shownI h ns ys s (stepSend h k (padOr (heldKey k st) ^^^ y) st).2)) = _
        rw [kn]
        exact findSent_shownI h s st0 ns ys _ hl' nd'
          (fun k' hk' => by
            have ne : k' ≠ k := fun e' => nin (e' ▸ hk')
            rw [heldKey_stepSend, ite_eq_right ne]
            exact H k' (List.mem_cons_of_mem k hk'))
          n ((List.mem_cons.mp hn).resolve_left e)

/-- In the ideal world the records of the supply are read as keys exactly when the keys exist by
the state, and the keys read are the strings standing at the places of the chosen numbers. The
conditions are as for `pick_shown`; there are as many strings as candidates. -/
theorem pick_shownI (h : BitVec d → BitVec v) (fl : List (Bool × Bool)) (s : Sys)
    (st0 : State d v w c m)
    (hfl : ∀ n, both n fl = ((heldKey n st0).isSome && (rcvKey n st0).isSome))
    (ns : List Nat) (ys : List (BitVec d)) (st : State d v w c m)
    (hl : ys.length = ns.length) (nd : ns.Nodup)
    (H : ∀ k, k ∈ ns → heldKey k st = heldKey k st0) :
    ∀ (L : List Nat), (∀ n, n ∈ L → n ∈ ns) →
      pickKeys fl (shownI h ns ys s st) L =
        (takeKeys L s st0).map (fun _ => L.map (valOf ns ys))
  | [], _ => rfl
  | n :: L, hL => by
    have ih := pick_shownI h fl s st0 hfl ns ys st hl nd H L
      (fun k hk => hL k (List.mem_cons_of_mem n hk))
    show (if both n fl then
        (findSent n (shownI h ns ys s st)).bind
          (fun p => (pickKeys fl (shownI h ns ys s st) L).map (fun zs => p.1 :: zs))
      else none) =
      (if !holdsA s n && aliceSends toBob s n then none
        else (padBoth n st0).bind (fun y => (takeKeys L s st0).map (fun zs => y :: zs))).map
        (fun _ => valOf ns ys n :: L.map (valOf ns ys))
    rw [ih, findSent_shownI h s st0 ns ys st hl nd H n (hL n List.mem_cons_self), hfl n]
    unfold padBoth
    by_cases hr : (!holdsA s n && aliceSends toBob s n) = true
    · rw [ite_eq_left hr, ite_eq_left hr]
      cases heldKey n st0 <;> cases rcvKey n st0 <;> rfl
    · rw [ite_eq_right hr, ite_eq_right hr]
      cases heldKey n st0 <;> cases rcvKey n st0 <;> cases takeKeys L s st0 <;> rfl

/-- After the mark and the ideal supply, reading the log gives the payoff of the strings standing
at the places of the chosen numbers if the list is valid and the keys exist by the state before
the mark, and the refusal payoff otherwise. -/
theorem mark_ideal (h : BitVec d → BitVec v) (NS : List Nat) (nd : NS.Nodup) (t : Nat)
    (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (hI : Inv st) (ys : List (BitVec d)) (hl : ys.length = NS.length) :
    markLeaf h (swapLeafs h NS ys (payLeaf (readLog NS t sel G R))) e s air lost g st hist =
      (if OkSel NS t (sel (strip st).log) then
        feed ((takeKeys (sel (strip st).log) s st).map
            (fun _ => (sel (strip st).log).map (valOf NS ys)))
          (G (strip st).log) (R (strip st).log)
      else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  show swapLeafs h NS ys (payLeaf (readLog NS t sel G R)) e s air lost g
    (stepCheck h 0 (0, 0) st).2 (note hist (opened h 0 (0, 0) st)) = _
  rw [swapLeafs_log]
  have lg : (strip (stepCheck h 0 (0, 0) st).2).log =
      .inr (.checked 0 (0, 0) (stepCheck h 0 (0, 0) st).1) :: (strip st).log := rfl
  rw [lg]
  unfold readLog
  rw [below_sent, handed_sent]
  show (if OkSel NS t (sel (strip st).log) then
      feed (pickKeys (flags (st.log.map stripEv))
        ((shownI h NS ys s (stepCheck h 0 (0, 0) st).2).reverse ++ []).reverse
        (sel (strip st).log)) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * _ = _
  rw [List.append_nil, List.reverse_reverse, flags_strip]
  by_cases ok : OkSel NS t (sel (strip st).log)
  · rw [pick_shownI h (flags st.log) s st (fun n => both_inv n st hI) NS ys
      (stepCheck h 0 (0, 0) st).2 hl nd (fun n _ => heldKey_stepCheck h 0 n (0, 0) st)
      (sel (strip st).log) ok.2.2]
  · rw [ite_eq_right ok, ite_eq_right ok]

/-- The sum over all sets of strings of the leaf payoffs after the mark and the ideal supply. If
the list is valid and the keys exist by the state, this is the sum over all sets of the payoffs
`G` of the strings at the places of the chosen numbers; otherwise it is the refusal payoff
multiplied by the number of sets. -/
theorem mark_ideal_sum (h : BitVec d → BitVec v) (NS : List Nat) (nd : NS.Nodup) (t : Nat)
    (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (hI : Inv st) :
    cellsSum (fun _ : Nat => words d) NS (fun ys =>
        markLeaf h (swapLeafs h NS ys (payLeaf (readLog NS t sel G R))) e s air lost g st
          hist) =
      (if OkSel NS t (sel (strip st).log) then
        feed (takeKeys (sel (strip st).log) s st)
          (fun _ => cellsSum (fun _ : Nat => words d) NS
            (fun ys => G (strip st).log ((sel (strip st).log).map (valOf NS ys))))
          (cellsSize (fun _ : Nat => words d) NS * R (strip st).log)
      else cellsSize (fun _ : Nat => words d) NS * R (strip st).log) *
        (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  refine (cellsSum_len _ NS (fun ys hl =>
    mark_ideal h NS nd t sel G R e s air lost g st hist hI ys hl)).trans ?_
  by_cases ok : OkSel NS t (sel (strip st).log)
  · rw [ite_eq_left ok]
    have inner : ∀ ys : List (BitVec d),
        (if OkSel NS t (sel (strip st).log) then
          feed ((takeKeys (sel (strip st).log) s st).map
              (fun _ => (sel (strip st).log).map (valOf NS ys)))
            (G (strip st).log) (R (strip st).log)
        else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e =
          feed ((takeKeys (sel (strip st).log) s st).map
              (fun _ => (sel (strip st).log).map (valOf NS ys)))
            (G (strip st).log) (R (strip st).log) *
            (veilSize (((d + v) + c) + (w + w)) w m)^e := fun ys => by rw [ite_eq_left ok]
    rw [cellsSum_congr _ NS inner]
    cases takeKeys (sel (strip st).log) s st with
    | none =>
      show cellsSum (fun _ : Nat => words d) NS (fun _ => R (strip st).log * _) = _
      rw [Confirm.Loss.cellsSum_const]
      exact (Nat.mul_assoc _ _ _).symm
    | some zs =>
      show cellsSum (fun _ : Nat => words d) NS (fun ys =>
        G (strip st).log ((sel (strip st).log).map (valOf NS ys)) * _) = _
      rw [Confirm.Loss.cellsSum_scale]
      rfl
  · rw [ite_eq_right ok]
    have inner : ∀ ys : List (BitVec d),
        (if OkSel NS t (sel (strip st).log) then
          feed ((takeKeys (sel (strip st).log) s st).map
              (fun _ => (sel (strip st).log).map (valOf NS ys)))
            (G (strip st).log) (R (strip st).log)
        else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e =
          R (strip st).log * (veilSize (((d + v) + c) + (w + w)) w m)^e :=
      fun ys => by rw [ite_eq_right ok]
    rw [cellsSum_congr _ NS inner, Confirm.Loss.cellsSum_const]
    exact (Nat.mul_assoc _ _ _).symm

end IdealKeys

/-! ## The chosen strings are uniform -/

section Pick

variable {d : Nat}

/-- The sums over the sets of strings for two lists of the same length coincide: the sum does not
depend on the numbers of the list. -/
theorem cellsSum_same : ∀ (xs ys : List Nat), xs.length = ys.length →
    ∀ F : List (BitVec d) → Nat,
      cellsSum (fun _ : Nat => words d) xs F = cellsSum (fun _ : Nat => words d) ys F
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => nomatch hl
  | _ :: _, [], hl, _ => nomatch hl
  | _ :: xs, _ :: ys, hl, F =>
    mass_congr _ (fun y => cellsSum_same xs ys (Nat.succ.inj hl) (fun zs => F (y :: zs)))

/-- The string at the place of the number `n` can be replaced by an independent uniform string
if the rest does not depend on it. Let `H y ρ` not change when the arrangement `ρ` changes only
at the point `n`. Then the sum over the sets of values of `H` of the string at the place `n` and
the arrangement of the set, multiplied by the number of strings, equals the sum over all strings
`y` and over all sets of values of `H` of `y` and the arrangement of the set. -/
theorem coord_free : ∀ (ns : List Nat) (n : Nat) (H : BitVec d → (Nat → BitVec d) → Nat),
    n ∈ ns → (∀ y ρ ρ', (∀ k, k ≠ n → ρ k = ρ' k) → H y ρ = H y ρ') →
    2^d * cellsSum (fun _ : Nat => words d) ns (fun ys => H (valOf ns ys n) (valOf ns ys)) =
      mass (words d) (fun y =>
        cellsSum (fun _ : Nat => words d) ns (fun ys => H y (valOf ns ys)))
  | [], _, _, hn, _ => nomatch hn
  | k :: ns, n, H, hn, hH => by
    show 2^d * mass (words d) (fun y0 => cellsSum (fun _ : Nat => words d) ns (fun ys =>
        H (if n = k then y0 else valOf ns ys n) (fun j => if j = k then y0 else valOf ns ys j))) =
      mass (words d) (fun y => mass (words d) (fun y0 =>
        cellsSum (fun _ : Nat => words d) ns (fun ys =>
          H y (fun j => if j = k then y0 else valOf ns ys j))))
    by_cases e : n = k
    · -- The string at the place `n` is the first in the set.
      have flat : ∀ (y y0 : BitVec d) (ys : List (BitVec d)),
          H y (fun j => if j = k then y0 else valOf ns ys j) =
            H y (fun j => if j = k then 0 else valOf ns ys j) := fun y y0 ys =>
        hH y _ _ (fun j hj => by
          have hk : j ≠ k := fun e' => hj (e'.trans e.symm)
          show (if j = k then y0 else valOf ns ys j) = (if j = k then 0 else valOf ns ys j)
          rw [ite_eq_right hk, ite_eq_right hk])
      have left : ∀ y0 : BitVec d, cellsSum (fun _ : Nat => words d) ns (fun ys =>
            H (if n = k then y0 else valOf ns ys n)
              (fun j => if j = k then y0 else valOf ns ys j)) =
          cellsSum (fun _ : Nat => words d) ns (fun ys =>
            H y0 (fun j => if j = k then 0 else valOf ns ys j)) := fun y0 =>
        cellsSum_congr _ ns (fun ys => by rw [ite_eq_left e, flat y0 y0 ys])
      have right : ∀ y : BitVec d, mass (words d) (fun y0 =>
            cellsSum (fun _ : Nat => words d) ns (fun ys =>
              H y (fun j => if j = k then y0 else valOf ns ys j))) =
          2^d * cellsSum (fun _ : Nat => words d) ns (fun ys =>
            H y (fun j => if j = k then 0 else valOf ns ys j)) := fun y => by
        rw [mass_congr _ (fun y0 => cellsSum_congr _ ns (fun ys => flat y y0 ys)), mass_const,
          WC.words_length]
      rw [mass_congr _ left, mass_congr _ right, mass_scale_left]
    · -- The string at the place `n` is further in the set.
      have hn' : n ∈ ns := (List.mem_cons.mp hn).resolve_left e
      have left : ∀ y0 : BitVec d, 2^d * cellsSum (fun _ : Nat => words d) ns (fun ys =>
            H (if n = k then y0 else valOf ns ys n)
              (fun j => if j = k then y0 else valOf ns ys j)) =
          mass (words d) (fun y => cellsSum (fun _ : Nat => words d) ns (fun ys =>
            H y (fun j => if j = k then y0 else valOf ns ys j))) := fun y0 => by
        have ih := coord_free ns n (fun y ρ => H y (fun j => if j = k then y0 else ρ j)) hn'
          (fun y ρ ρ' agree => hH y _ _ (fun j hj => by
            show (if j = k then y0 else ρ j) = (if j = k then y0 else ρ' j)
            rw [agree j hj]))
        rw [← ih]
        exact congrArg (2^d * ·) (cellsSum_congr _ ns (fun ys => by rw [ite_eq_right e]))
      rw [← mass_scale_left, mass_congr _ left]
      exact mass_swap _ _ _

/-- The strings at the places of the chosen numbers are uniform and independent. The list `L` has
no repeats, and all its numbers are from the list `ns`. The sum over all sets of strings for `ns`
of a function of the strings at the places of the numbers `L`, multiplied by the number of sets
for `L`, equals the sum over all sets for `L` of the same function, multiplied by the number of
sets for `ns`. The order of the numbers in `L` is arbitrary. -/
theorem pick_uniform (ns : List Nat) : ∀ (L : List Nat) (F : List (BitVec d) → Nat),
    L.Nodup → (∀ n, n ∈ L → n ∈ ns) →
    (2^d)^L.length * cellsSum (fun _ : Nat => words d) ns (fun ys => F (L.map (valOf ns ys))) =
      (2^d)^ns.length * cellsSum (fun _ : Nat => words d) L F
  | [], F, _, _ => by
    show (2^d)^0 * cellsSum (fun _ : Nat => words d) ns (fun _ => F []) = (2^d)^ns.length * F []
    rw [Confirm.Loss.cellsSum_const, texts_size, Nat.pow_zero, Nat.one_mul]
  | n :: L, F, nd, sub => by
    have nin : n ∉ L := (List.nodup_cons.mp nd).1
    have step := coord_free ns n (fun y ρ => F (y :: L.map ρ)) (sub n List.mem_cons_self)
      (fun y ρ ρ' agree => by
        have e : L.map ρ = L.map ρ' :=
          List.map_congr_left (fun k hk => agree k (fun e' => nin (e' ▸ hk)))
        show F (y :: L.map ρ) = F (y :: L.map ρ')
        rw [e])
    have ih := fun y : BitVec d => pick_uniform ns L (fun zs => F (y :: zs))
      (List.nodup_cons.mp nd).2 (fun k hk => sub k (List.mem_cons_of_mem n hk))
    show (2^d)^(L.length + 1) * cellsSum (fun _ : Nat => words d) ns
        (fun ys => F (valOf ns ys n :: L.map (valOf ns ys))) =
      (2^d)^ns.length * mass (words d) (fun y =>
        cellsSum (fun _ : Nat => words d) L (fun zs => F (y :: zs)))
    rw [Nat.pow_succ, Nat.mul_assoc, step, ← mass_scale_left, ← mass_scale_left]
    exact mass_congr _ ih

/-- Arithmetic of carrying a bound over from the sets for the chosen numbers to the sets for all
candidates. -/
theorem pick_tilt (A B W S0 S1 T0 T1 E : Nat) (hA : 0 < A) (e0 : A * S0 = (A * B) * T0)
    (e1 : A * S1 = (A * B) * T1) (h : W * T0 ≤ W * T1 + E) : W * S0 ≤ W * S1 + B * E := by
  have m := Nat.mul_le_mul_left (A * B) h
  have l0 : A * (W * S0) = (A * B) * (W * T0) := by
    rw [Nat.mul_left_comm A W S0, e0, Nat.mul_left_comm W (A * B) T0]
  have l1 : A * (W * S1 + B * E) = (A * B) * (W * T1 + E) := by
    rw [Nat.mul_add, Nat.mul_left_comm A W S1, e1, Nat.mul_left_comm W (A * B) T1,
      Nat.mul_add, Nat.mul_assoc A B E]
  have both : A * (W * S0) ≤ A * (W * S1 + B * E) := by
    rw [l0, l1]
    exact m
  exact Nat.le_of_mul_le_mul_left both hA

end Pick

/-! ## The game of two sessions and its count -/

section Game

variable {K KD : Type} {d v w c m : Nat}

/-- The count of the game of two sessions. The first session is the game with reading in flight on
the stream `codes` with a uniform hash key of the data tag, a uniform hash key of the round and a
stock of `p` shared masks. At a leaf of the strategy the payoff is `L kd`; for two sessions this is
`chainLeaf` or `splitLeaf`. After a stop of the first session the count is handed to the sum of
`N` continuations `C kd i`, to which the rest of the strategy is passed together with the mark and
the supply of all candidates `NS` (`afterMark`, `Supply.afters`). -/
def chainCount (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (NS : List Nat) (L : KD → LeafPay d v w c m) (N : Nat)
    (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) :
    Nat :=
  mass dkeys (fun kd => stageSum keys hash (dhash kd) codes (L kd)
    (afterMark (afters NS codes.length (sumCont (List.range N) (C kd)))) p P)

/-- The game of two sessions is the two-stage game `Stage.realCount`: the strategy puts a mark at
the end, the sender seals the zero blocks with all candidate pieces `NS`, and the second stage
reads the log (`readLog`) and takes from what was supplied what the rule `sel` named.
Conditions: the list of candidates has no repeats; the strategy does not request blocks with
numbers from `codes.length` onward. -/
theorem real_chain (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (NS : List Nat) (nd : NS.Nodup) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (N : Nat) (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (sk : SkipsFrom codes.length P) :
    realCount dkeys dhash keys hash codes NS codes.length (readLog NS t sel G R) N C p
        (thenMark P) =
      chainCount dkeys dhash keys hash codes NS (fun _ => chainLeaf NS t sel G R) N C p P := by
  unfold realCount chainCount stageSum
  refine mass_congr _ (fun kd => ?_)
  refine mass_congr _ (fun k => ?_)
  refine cellsSum_congr _ _ (fun pool => ?_)
  rw [veilG_thenSends hash (dhash kd) k NS (zeros d NS.length) (by simp [zeros]) codes
    (thenMark P) (fun i hi => thenMark_skips i P (sk i hi)), veilG_thenMark]
  exact veilG_inv hash (dhash kd) codes Inv (inv_send (dhash kd)) (inv_check (dhash kd))
    inv_grow _ _ _
    (fun e s air lost g st hist hI =>
      mark_real (dhash kd) NS nd t sel G R e s air lost g st hist hI)
    k P _ _ _ _ _ _ _ _ _ inv_start

/-- The count multiplied by `W`: if in each leaf whose state has the property `I` the
`W`-fold payoff of the first game is at most the `W`-fold payoff of the second plus `E` multiplied
by the number of variants of the remaining sendings, then from a state with the property `I` the
same holds for the counts. The steps of the game preserve the property `I`; the payoffs at the
points of a stop are the same in the two games. -/
theorem veilG_tilt (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (I : State d v w c m → Prop)
    (hS : ∀ n x st, I st → I (stepSend h n x st).2)
    (hK : ∀ n p st, I st → I (stepCheck h n p st).2)
    (hG : ∀ st ack acc ca cb rp, I st → I (vGrow st ack acc ca cb rp))
    (W E : Nat) (La Lb : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist, I st →
      W * La e s air lost g st hist ≤
        W * Lb e s air lost g st hist + E * (veilSize (((d + v) + c) + (w + w)) w m)^e)
    (k : K) {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m) (hI : I st) :
    W * veilG hash h codes La Cf k s mm air lost g st hist P pool fl ≤
      W * veilG hash h codes Lb Cf k s mm air lost g st hist P pool fl +
        E * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  have scale : ∀ L : LeafPay d v w c m,
      W * veilG hash h codes L Cf k s mm air lost g st hist P pool fl =
        veilG hash h codes (sumLeaf (List.replicate W ()) (fun _ => L))
          (sumCont (List.replicate W ()) (fun _ => Cf)) k s mm air lost g st hist P pool fl := by
    intro L
    rw [← veilG_mass (List.replicate W ()) hash h codes (fun _ => L) (fun _ => Cf) k P s mm air
      lost g st hist pool fl, mass_const, List.length_replicate]
  have sub := veilG_sub_inv hash h codes I hS hK hG
    (sumLeaf (List.replicate W ()) (fun _ => La)) (sumLeaf (List.replicate W ()) (fun _ => Lb))
    (fun e _ _ _ _ _ _ => E * (veilSize (((d + v) + c) + (w + w)) w m)^e)
    (sumCont (List.replicate W ()) (fun _ => Cf)) (sumCont (List.replicate W ()) (fun _ => Cf))
    noCont
    (fun e s air lost g st hist hi => by
      show mass (List.replicate W ()) (fun _ => La e s air lost g st hist) ≤
        mass (List.replicate W ()) (fun _ => Lb e s air lost g st hist) + _
      rw [mass_const, mass_const, List.length_replicate]
      exact hL e s air lost g st hist hi)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_add_right _ _) k P s mm air lost g st hist pool
    fl hI
  have bound := veilG_le hash h codes E
    (fun e _ _ _ _ _ _ => E * (veilSize (((d + v) + c) + (w + w)) w m)^e) (noCont (K := K))
    (fun _ _ _ _ _ _ _ => Nat.le_refl _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _) k P s mm air lost g st hist pool fl
  rw [scale La, scale Lb]
  exact Nat.le_trans sub (Nat.add_le_add_left bound _)

/-- The ideal world of the two-stage game with a strategy that puts a mark: the sum over strings
is moved into the payoff of the leaf. -/
theorem ideal_form (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (ns : List Nat) (Φ : List (Event d v w c m) → Nat) (N : Nat)
    (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) :
    idealCount dkeys dhash keys hash codes ns codes.length Φ N C p (thenMark P) =
      mass dkeys (fun kd => mass keys (fun k => cellsSum (mconc w) (start p) (fun pool =>
        veilG hash (dhash kd) codes
          (cellsLeaf (fun _ : Nat => words d) ns (fun ys =>
            markLeaf (dhash kd) (swapLeafs (dhash kd) ns ys (payLeaf Φ))))
          (cellsCont (fun _ : Nat => words d) ns (fun _ =>
            afterMark (afters ns codes.length (sumCont (List.range N) (C kd)))))
          k (init p) [] [] [] Watch.start State.start [] P pool (fun _ => none)))) := by
  unfold idealCount stageSum
  refine (cellsSum_mass _ dkeys ns _).trans ?_
  refine mass_congr _ (fun kd => ?_)
  refine (cellsSum_mass _ keys ns _).trans ?_
  refine mass_congr _ (fun k => ?_)
  refine (cellsSum_swap _ _ (start p) ns _).trans ?_
  refine cellsSum_congr _ _ (fun pool => ?_)
  refine (cellsSum_congr _ ns (fun ys =>
    veilG_thenMark hash (dhash kd) codes _ _ k P _ _ _ _ _ _ _ _ _)).trans ?_
  exact veilG_cells _ hash (dhash kd) codes k ns _
    (fun _ => afterMark (afters ns codes.length (sumCont (List.range N) (C kd)))) P
    _ _ _ _ _ _ _ _ _

/-- The second stage on ideally supplied keys. There are `t + u` candidates, and the rule `sel`
chooses `t` numbers out of them. Let, for each log of the first session, the sum over all sets of
`t` keys of the payoffs `G0`, multiplied by `W`, be at most the same for `G1` plus `E`. Then the
count of the ideal world of the two-stage game with the payoff `readLog NS t sel G0 R`, multiplied
by `W`, is at most the same with the payoff `readLog NS t sel G1 R` plus `(2^d)^u · E` multiplied
by the number of all variants of the first session. The refusal payoff `R` and the continuations
are the same in the two worlds; the list of candidates has no repeats. -/
theorem ideal_tilt (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (NS : List Nat) (nd : NS.Nodup) (t u : Nat) (hNS : NS.length = t + u)
    (sel : List (Event d v w c m) → List Nat) (ns0 : List Nat) (h0 : ns0.length = t)
    (G0 G1 : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) (N : Nat) (C : KD → Nat → Cont K d v w c m) (p : Nat)
    {e r q : Nat} (P : VPlan d v w c m e r q) (W E : Nat)
    (hG : ∀ ℓ, W * cellsSum (fun _ : Nat => words d) ns0 (G0 ℓ) ≤
      W * cellsSum (fun _ : Nat => words d) ns0 (G1 ℓ) + E) :
    W * idealCount dkeys dhash keys hash codes NS codes.length (readLog NS t sel G0 R) N C p
        (thenMark P) ≤
      W * idealCount dkeys dhash keys hash codes NS codes.length (readLog NS t sel G1 R) N C p
          (thenMark P) +
        dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
          ((2^d)^u * E * (veilSize (((d + v) + c) + (w + w)) w m)^e))) := by
  rw [ideal_form, ideal_form]
  refine mass_affine dkeys W W _ _ _ (fun kd => ?_)
  refine mass_affine keys W W _ _ _ (fun k => ?_)
  refine Retry.Await.cells_affine (mconc w) (start p) W W _ _ _ (fun pool => ?_)
  refine veilG_tilt hash (dhash kd) codes Inv (inv_send (dhash kd)) (inv_check (dhash kd))
    inv_grow W ((2^d)^u * E) _ _ _ (fun e s air lost g st hist hI => ?_) k P _ _ _ _ _ _ _ _ _
    inv_start
  show W * cellsSum (fun _ : Nat => words d) NS (fun ys =>
      markLeaf (dhash kd) (swapLeafs (dhash kd) NS ys (payLeaf (readLog NS t sel G0 R)))
        e s air lost g st hist) ≤
    W * cellsSum (fun _ : Nat => words d) NS (fun ys =>
      markLeaf (dhash kd) (swapLeafs (dhash kd) NS ys (payLeaf (readLog NS t sel G1 R)))
        e s air lost g st hist) + _
  rw [mark_ideal_sum (dhash kd) NS nd t sel G0 R e s air lost g st hist hI,
    mark_ideal_sum (dhash kd) NS nd t sel G1 R e s air lost g st hist hI]
  by_cases ok : OkSel NS t (sel (strip st).log)
  · rw [ite_eq_left ok, ite_eq_left ok]
    cases takeKeys (sel (strip st).log) s st with
    | none => exact Nat.le_add_right _ _
    | some zs =>
      show W * (cellsSum (fun _ : Nat => words d) NS (fun ys =>
          G0 (strip st).log ((sel (strip st).log).map (valOf NS ys))) * _) ≤
        W * (cellsSum (fun _ : Nat => words d) NS (fun ys =>
          G1 (strip st).log ((sel (strip st).log).map (valOf NS ys))) * _) +
          (2^d)^u * E * _
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
      refine Nat.mul_le_mul_right _ ?_
      have same := cellsSum_same (d := d) (sel (strip st).log) ns0 (ok.2.1.trans h0.symm)
      have p0 := pick_uniform NS (sel (strip st).log) (G0 (strip st).log) ok.1 ok.2.2
      have p1 := pick_uniform NS (sel (strip st).log) (G1 (strip st).log) ok.1 ok.2.2
      rw [ok.2.1, hNS, Nat.pow_add, same] at p0 p1
      exact pick_tilt ((2^d)^t) ((2^d)^u) W _ _ _ _ E (Nat.pow_pos (Nat.two_pow_pos d)) p0 p1
        (hG (strip st).log)
  · rw [ite_eq_right ok, ite_eq_right ok]
    exact Nat.le_add_right _ _

end Game

/-! ## Divergence of copies -/

section Split

variable {K KD : Type} {d v w c m : Nat}

/-- The payoff of a leaf with a reservation for a divergence of copies. If in the state of the
leaf some piece has both copies and they differ (`Agree.splitV`), the payoff is `A`; otherwise it
is `L`. -/
def splitLeaf (A L : LeafPay d v w c m) : LeafPay d v w c m :=
  fun e s air lost g st hist =>
    if splitV st then A e s air lost g st hist else L e s air lost g st hist

/-- Two games whose leaf payoffs coincide at all leaves without a divergence of copies. The count
of the first is at most the count of the second plus `N` multiplied by the count of the stopped
game `Veil.veilX` with the verdict "the copies diverged" (`Agree.splitH`). Condition: the leaf
payoff of the first game is at most `N` multiplied by the number of variants of the remaining
sendings. -/
theorem split_gap (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (ns : List Nat) (La Lb : KD → LeafPay d v w c m) (N : Nat)
    (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q)
    (same : ∀ kd e s air lost g st hist, splitV st = false →
      La kd e s air lost g st hist = Lb kd e s air lost g st hist)
    (ba : ∀ kd e s air lost g st hist,
      La kd e s air lost g st hist ≤ N * (veilSize (((d + v) + c) + (w + w)) w m)^e) :
    chainCount dkeys dhash keys hash codes ns La N C p P ≤
      chainCount dkeys dhash keys hash codes ns Lb N C p P +
        N * mass dkeys (fun kd => veilSum keys hash (dhash kd) codes splitH p P) := by
  unfold chainCount stageSum veilSum veilGame
  rw [← mass_scale_left, ← mass_add]
  refine mass_mono _ (fun kd => ?_)
  rw [← mass_scale_left, ← mass_add]
  refine mass_mono _ (fun k => ?_)
  rw [← Confirm.Loss.cellsSum_scale_left, ← Confirm.Loss.cellsSum_add]
  refine Confirm.Loss.cellsSum_mono _ _ (fun pool => ?_)
  have s1 := veilG_sub hash (dhash kd) codes (La kd) (Lb kd) (leafX N (onHist splitH))
    (afterMark (afters ns codes.length (sumCont (List.range N) (C kd))))
    (afterMark (afters ns codes.length (sumCont (List.range N) (C kd)))) noCont
    (fun e s air lost g st hist => by
      cases hsp : splitV st with
      | false =>
        rw [same kd e s air lost g st hist hsp]
        exact Nat.le_add_right _ _
      | true =>
        show _ ≤ _ + N * ((if splitV st then 1 else 0) * _)
        rw [hsp]
        show _ ≤ _ + N * (1 * _)
        rw [Nat.one_mul]
        exact Nat.le_trans (ba kd e s air lost g st hist) (Nat.le_add_left _ _))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_add_right _ _) k P (init p) [] [] []
    Watch.start State.start [] pool (fun _ => none)
  have s2 := veilG_sub hash (dhash kd) codes (leafX N (onHist splitH))
    (leafX N (onHist splitH)) noLeaf (noCont (K := K)) (stopX N (onHist splitH)) noCont
    (fun _ _ _ _ _ _ _ => Nat.le_add_right _ _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _) k P (init p) [] [] []
    Watch.start State.start [] pool (fun _ => none)
  rw [veilG_none, Nat.add_zero, veilG_stop] at s2
  exact Nat.le_trans s1 (Nat.add_le_add_left s2 _)

/-- The payoff of a leaf of two sessions is at most `N` multiplied by the number of variants of the
remaining sendings, if the payoffs of the second stage are at most `N`. -/
theorem chainLeaf_le (NS : List Nat) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (N : Nat) (hG : ∀ ℓ ys, G ℓ ys ≤ N) (hR : ∀ ℓ, R ℓ ≤ N) (e : Nat) (s : Sys)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) :
    chainLeaf NS t sel G R e s air lost g st hist ≤
      N * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  refine Nat.mul_le_mul_right _ ?_
  show (if OkSel NS t (sel (strip st).log) then
      feed (takeKeys (sel (strip st).log) s st) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) ≤ N
  split
  · exact feed_le _ _ _ _ (hG _) (hR _)
  · exact hR _

/-- The payoff by the log for the second stage is at most `N` if the payoffs `G` and `R` are at
most `N`. -/
theorem readLog_le (NS : List Nat) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (N : Nat) (hG : ∀ ℓ ys, G ℓ ys ≤ N) (hR : ∀ ℓ, R ℓ ≤ N) (log : List (Event d v w c m)) :
    readLog NS t sel G R log ≤ N := by
  unfold readLog
  split
  · exact feed_le _ _ _ _ (hG _) (hR _)
  · exact hR _

/-- If there is no divergence, the receiver's copy equals the sender's copy: the secret that the
receiver would cut out of its own copies coincides with the sender's secret. -/
theorem copies_equal (n : Nat) (st : State d v w c m) (hs : splitV st = false)
    (a b : BitVec (d + v)) (ha : heldKey n st = some a) (hb : rcvKey n st = some b) : a = b := by
  have all : ∀ (l : List (Cell d v)), l.any splitCell = false →
      ∀ k, splitCell (look (⟨none, none, none⟩ : Cell d v) k l) = false := by
    intro l
    induction l with
    | nil => intro _ k; cases k <;> rfl
    | cons x xs ih =>
      intro hl k
      have hx : (splitCell x || xs.any splitCell) = false := hl
      have h1 : splitCell x = false := by
        cases hc : splitCell x with
        | false => rfl
        | true => rw [hc] at hx; exact hx
      have h2 : xs.any splitCell = false := by
        rw [h1] at hx
        exact hx
      cases k with
      | zero => exact h1
      | succ k => exact ih h2 k
  have cellOk := all st.cells hs n
  have hsnd : (look (⟨none, none, none⟩ : Cell d v) n st.cells).snd = some a := ha
  have hrcv : (look (⟨none, none, none⟩ : Cell d v) n st.cells).rcv = some b := hb
  unfold splitCell at cellOk
  rw [hsnd, hrcv] at cellOk
  have ne : (a != b) = false := cellOk
  exact eq_of_beq (by
    cases hab : a == b with
    | true => rfl
    | false =>
      have : (a != b) = true := by
        show (!(a == b)) = true
        rw [hab]
        rfl
      rw [this] at ne
      exact Bool.noConfusion ne)

end Split

/-! ## Cutting the secret -/

section Cut

variable {d w : Nat}

/-- The cutting of the secret of the next session out of the keys is uniform. The keys are sets of
strings of `d` bits, one for each number of the list `ns`. From a set are cut the hash key of the
data tag (`cutD`, `a` bits), the hash key of the round (`cutK`, `b` bits) and a stock of `p`
shared masks (`cutP`). Condition: the sum of any function of the cut secret over all sets of keys
equals `cnt` multiplied by its sum over all secrets. That is, each secret is obtained from the same
number `cnt` of sets. -/
def Uniform (ns : List Nat) (a b p : Nat) (cutD cutK : List (BitVec d) → List Bool)
    (cutP : List (BitVec d) → List (MCell w)) (cnt : Nat) : Prop :=
  ∀ F : List Bool → List Bool → List (MCell w) → Nat,
    cellsSum (fun _ : Nat => words d) ns (fun ys => F (cutD ys) (cutK ys) (cutP ys)) =
      cnt * mass (Toeplitz.lists a) (fun kd => mass (Toeplitz.lists b) (fun k =>
        cellsSum (mconc w) (start p) (fun pool => F kd k pool)))

/-- The number of sets of keys equals `cnt` multiplied by the number of secrets. -/
theorem uniform_size (ns : List Nat) (a b p : Nat) (cutD cutK : List (BitVec d) → List Bool)
    (cutP : List (BitVec d) → List (MCell w)) (cnt : Nat)
    (U : Uniform ns a b p cutD cutK cutP cnt) :
    (2^d)^ns.length = cnt * ((Toeplitz.lists a).length * ((Toeplitz.lists b).length *
      cellsSize (mconc w) (start p))) := by
  have e := U (fun _ _ _ => 1)
  rw [Confirm.Loss.cellsSum_const, texts_size, Nat.mul_one] at e
  rw [e]
  have inner : ∀ kd : List Bool, mass (Toeplitz.lists b) (fun _ : List Bool =>
      cellsSum (mconc w) (start p) (fun _ => 1)) =
      (Toeplitz.lists b).length * cellsSize (mconc w) (start p) := by
    intro _
    rw [mass_const, Confirm.Loss.cellsSum_const, Nat.mul_one]
  rw [mass_congr _ inner, mass_const]

end Cut

/-! ## Two sessions: the Toeplitz profile -/

section Arith

/-- The count of a game with a continuation is at most the number of all its variants. -/
theorem carryGame_le {K : Type} {d v w c m : Nat}
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (M : Nat) (T : List (Event d v w c m) → Bool)
    (Cf : Cont K d v w c m) (bd : Bounded M Cf) (k : K) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (pool : List (MCell w)) :
    carryGame hash h codes M T Cf k p P pool ≤
      M * (veilSize (((d + v) + c) + (w + w)) w m)^e :=
  veilG_le hash h codes M _ Cf
    (fun _ _ _ _ _ _ _ => Nat.mul_le_mul_left M (verdict_le _ _)) bd k P _ _ _ _ _ _ _ _ _

theorem scale_tilt (cnt W A0 A1 B : Nat) (h : W * A0 ≤ W * A1 + B) :
    W * (cnt * A0) ≤ W * (cnt * A1) + cnt * B := by
  have m := Nat.mul_le_mul_left cnt h
  rw [Nat.mul_add, Nat.mul_left_comm cnt W A0, Nat.mul_left_comm cnt W A1] at m
  exact m

/-- Cancelling the common factor `X`, the number of sets of strings for all candidates, and adding
the bounds of the two sessions. -/
theorem chain_arith (W X A B a b N ST E : Nat) (hX : 0 < X)
    (main : W * (X * A) ≤ W * (X * B) + (2 * (a * (X * (N * ST))) + E * ST))
    (hE : E * ST = b * (X * (N * ST))) :
    W * A ≤ W * B + (2 * a + b) * (N * ST) := by
  rw [hE] at main
  have e1 : X * (W * A) = W * (X * A) := Nat.mul_left_comm _ _ _
  have e2 : X * (W * B + (2 * a + b) * (N * ST)) =
      W * (X * B) + (2 * (a * (X * (N * ST))) + b * (X * (N * ST))) := by
    have t1 : X * (W * B) = W * (X * B) := Nat.mul_left_comm _ _ _
    have t2 : X * (2 * a * (N * ST)) = 2 * (a * (X * (N * ST))) := by ac_rfl
    have t3 : X * (b * (N * ST)) = b * (X * (N * ST)) := Nat.mul_left_comm _ _ _
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, t1, t2, t3]
  have both : X * (W * A) ≤ X * (W * B + (2 * a + b) * (N * ST)) := by
    rw [e1, e2]
    exact main
  exact Nat.le_of_mul_le_mul_left both hX

end Arith

section Profile

variable {s w m m2 : Nat}

/-- The log of a session of the Toeplitz profile with equal tag lengths: a block of `s + 1` bytes,
tags and the confirmation string of `w + 1` bits, `m + 1` channels. -/
abbrev Log (s w m : Nat) : Type := List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m)

/-- The core of the theorem about two sessions: the second stage is given by the payoffs `G0` and
`G1` of the log of the first session and the keys taken, and one thing is known about it, the
bound on uniform keys (`hG`). The numbers of the keys are named by the rule `sel` by the log of
the first session: `t` numbers out of `t + u` candidates `NS`. Then the count of the game of two
sessions in the first world is at most the count in the second plus twice the bound of the first
session and the bound of the second stage (all in the normalization of `Stage.toeplitz_stage` for
the list of all candidates). The receiver's copies are not compared here with the sender's copies:
`toeplitz_chain` does that. -/
theorem chain_core (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (NS : List Nat) (nd : NS.Nodup) (t u : Nat)
    (hNS : NS.length = t + u) (sel : Log s w m → List Nat) (ns0 : List Nat)
    (h0 : ns0.length = t) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes1.length P)
    (G0 G1 : Log s w m → List (BitVec (8 * (s+1))) → Nat) (R : Log s w m → Nat) (N : Nat)
    (g0 : ∀ ℓ ys, G0 ℓ ys ≤ N) (g1 : ∀ ℓ ys, G1 ℓ ys ≤ N) (hR : ∀ ℓ, R ℓ ≤ N)
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) (E : Nat)
    (hG : ∀ ℓ, 2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns0 (G0 ℓ) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns0 (G1 ℓ) + E) :
    2^(w+1) * ((2^(8 * (s+1)))^NS.length *
        chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
          (Toeplitz.hash (w+1)) codes0 NS (fun _ => chainLeaf NS t sel G0 R) N C0 p P) ≤
      2^(w+1) * ((2^(8 * (s+1)))^NS.length *
          chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
            (Toeplitz.hash (w+1)) codes1 NS (fun _ => chainLeaf NS t sel G1 R) N C1 p P) +
        (2 * ((19 * r + 3 * q) * ((2^(8 * (s+1)))^NS.length * (N * stageTotal s w m p e))) +
          (2^(8 * (s+1)))^u * E * stageTotal s w m p e) := by
  have sk0 : SkipsFrom codes0.length P := by
    rw [hlen]
    exact sk
  have nb : ∀ (_ : List Bool) (_ : Nat), Bounded 1
      (noCont (K := List Bool) (d := 8 * (s+1)) (v := w+1) (w := w+1) (c := w+1) (m := m)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have second := ideal_tilt (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 NS nd t u hNS sel ns0 h0 G0 G1 R N
    (fun _ _ => noCont) p P (2^(w+1)) E hG
  have eD : (pubDataKeys s (w+1)).length * ((pubKeys s (w+1) w (w+1)).length *
      (cellsSize (mconc (w+1)) (start p) * ((2^(8 * (s+1)))^u * E *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))) =
      (2^(8 * (s+1)))^u * E * stageTotal s w m p e := by
    unfold stageTotal
    ac_rfl
  rw [eD] at second
  have ts := two_stage codes0 codes1 hlen NS p (thenMark P) (thenMark_incomplete P inc)
    (fun i hi => thenMark_skips i P (sk i hi)) (readLog NS t sel G0 R) (readLog NS t sel G1 R)
    N (readLog_le NS t sel G0 R N g0 hR) (readLog_le NS t sel G1 R N g1 hR)
    C0 (fun _ _ => noCont) (fun _ _ => noCont) C1 b0 nb nb b1
    ((2^(8 * (s+1)))^u * E * stageTotal s w m p e) second
  have r0 := real_chain (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
    (Toeplitz.hash (w+1)) codes0 NS nd t sel G0 R N C0 p P sk0
  rw [hlen] at r0
  have r1 := real_chain (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
    (Toeplitz.hash (w+1)) codes1 NS nd t sel G1 R N C1 p P sk
  rw [r0, r1] at ts
  exact ts

/-- The number of variants of the second session: `M` variants of the new randomness of its
continuations and the randomness of its `e2` sendings. -/
def secondSize (s w m2 M e2 : Nat) : Nat :=
  M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2

/-- The count of the second session for the log `ℓ` of the first session and the keys `ys`
taken. This is the game with a continuation `Carry.carryGame` from the beginning: the ledger, the
lists of attempts and the state of the game with its data are new; the hash key of the data tag,
the hash key of the round and the stock of shared masks are cut out of the keys (`cutD`, `cutK`,
`cutP`); the stream is `codes`. On the log of the first session depend the strategy `P ℓ`, the
check `T ℓ` by the log of the second session and the continuations `C ℓ` after its stop. The
strategy and the check do not depend on the keys. The continuations receive the hash key of the
data tag as an argument, and the hash key of the round, the stock of masks and the state as every
continuation `Carry.Cont` does. Both parties of the second session use the same secret. -/
def second (cutD cutK : List (BitVec (8 * (s+1))) → List Bool)
    (cutP : List (BitVec (8 * (s+1))) → List (MCell (w+1)))
    (codes : List (BitVec (8 * (s+1)))) (M : Nat)
    (T : Log s w m → Log s w m2 → Bool)
    (C : Log s w m → List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) (p : Nat)
    {e r q : Nat} (P : Log s w m → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e r q) :
    Log s w m → List (BitVec (8 * (s+1))) → Nat :=
  fun ℓ ys => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) (cutD ys)) codes M (T ℓ)
    (C ℓ (cutD ys)) (cutK ys) p (P ℓ) (cutP ys)

theorem second_le (cutD cutK : List (BitVec (8 * (s+1))) → List Bool)
    (cutP : List (BitVec (8 * (s+1))) → List (MCell (w+1)))
    (codes : List (BitVec (8 * (s+1)))) (M : Nat) (T : Log s w m → Log s w m2 → Bool)
    (C : Log s w m → List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) (p : Nat)
    {e r q : Nat} (P : Log s w m → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e r q)
    (bd : ∀ ℓ kd, Bounded M (C ℓ kd)) (ℓ : Log s w m) (ys : List (BitVec (8 * (s+1)))) :
    second cutD cutK cutP codes M T C p P ℓ ys ≤ secondSize s w m2 M e :=
  carryGame_le _ _ _ _ _ _ (bd ℓ (cutD ys)) _ _ _ _

/-- The second session on uniform keys. The cutting of the secret is uniform (`Uniform`), so the
sum of the counts of the second session over all sets of keys is `cnt` sums `Carry.carrySum` over
uniform secrets, and `Carry.toeplitz_carry` applies to it. -/
theorem second_tilt (ns : List Nat) (p2 : Nat)
    (cutD cutK : List (BitVec (8 * (s+1))) → List Bool)
    (cutP : List (BitVec (8 * (s+1))) → List (MCell (w+1))) (cnt : Nat)
    (U : Uniform ns ((8 * s + 7) + (w+1)) (pubBits s (w+1) w (w+1) + (w+1)) p2 cutD cutK cutP
      cnt)
    (codes0 codes1 : List (BitVec (8 * (s+1)))) (same : SameShape codes0 codes1) (M : Nat)
    (T : Log s w m → Log s w m2 → Bool)
    (C0 C1 : Log s w m → List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e r q : Nat} (P : Log s w m → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e r q)
    (inc : ∀ ℓ, (P ℓ).Incomplete) (bd0 : ∀ ℓ kd, Bounded M (C0 ℓ kd))
    (bd1 : ∀ ℓ kd, Bounded M (C1 ℓ kd)) (ℓ : Log s w m) :
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns
        (second cutD cutK cutP codes0 M T C0 p2 P ℓ) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns
          (second cutD cutK cutP codes1 M T C1 p2 P ℓ) +
        cnt * ((19 * r + 3 * q) * (M * ((pubDataKeys s (w+1)).length *
          ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p2) *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e))))) := by
  have e0 : cellsSum (fun _ : Nat => words (8 * (s+1))) ns
        (second cutD cutK cutP codes0 M T C0 p2 P ℓ) =
      cnt * mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          codes0 M (T ℓ) (C0 ℓ kd) p2 (P ℓ)) :=
    U (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes0 M (T ℓ)
      (C0 ℓ kd) k p2 (P ℓ) pool)
  have e1 : cellsSum (fun _ : Nat => words (8 * (s+1))) ns
        (second cutD cutK cutP codes1 M T C1 p2 P ℓ) =
      cnt * mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          codes1 M (T ℓ) (C1 ℓ kd) p2 (P ℓ)) :=
    U (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes1 M (T ℓ)
      (C1 ℓ kd) k p2 (P ℓ) pool)
  rw [e0, e1]
  exact scale_tilt cnt _ _ _ _
    (toeplitz_carry codes0 codes1 same p2 (P ℓ) (inc ℓ) (T ℓ) M (C0 ℓ) (C1 ℓ) (bd0 ℓ)
      (bd1 ℓ)).1

/-- Two sessions without the reservation for a divergence of copies: the leaf payoff is `chainLeaf`
with the second session `second`. The count in the first world, multiplied by `2^(w+1)`, is at most
the count in the second world multiplied by `2^(w+1)`, plus `2 · (19r + 3q) + (19r₂ + 3q₂)`
multiplied by the number of all variants. An intermediate step to `toeplitz_chain`. -/
theorem chain_pair (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (NS : List Nat) (nd : NS.Nodup) (t u : Nat)
    (hNS : NS.length = t + u) (sel : Log s w m → List Nat) (ns0 : List Nat)
    (h0 : ns0.length = t) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes1.length P) (p2 : Nat)
    (cutD cutK : List (BitVec (8 * (s+1))) → List Bool)
    (cutP : List (BitVec (8 * (s+1))) → List (MCell (w+1))) (cnt : Nat)
    (U : Uniform ns0 ((8 * s + 7) + (w+1)) (pubBits s (w+1) w (w+1) + (w+1)) p2 cutD cutK cutP
      cnt)
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (same : SameShape codesB0 codesB1) (M : Nat)
    (T : Log s w m → Log s w m2 → Bool)
    (D0 D1 : Log s w m → List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e2 r2 q2 : Nat} (P2 : Log s w m → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (R : Log s w m → Nat)
    (hR : ∀ ℓ, R ℓ ≤ secondSize s w m2 M e2)
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
        (Toeplitz.hash (w+1)) codes0 NS
        (fun _ => chainLeaf NS t sel (second cutD cutK cutP codesB0 M T D0 p2 P2) R)
        (secondSize s w m2 M e2) C0 p P ≤
      2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 NS
          (fun _ => chainLeaf NS t sel (second cutD cutK cutP codesB1 M T D1 p2 P2) R)
          (secondSize s w m2 M e2) C1 p P +
        (2 * (19 * r + 3 * q) + (19 * r2 + 3 * q2)) *
          (secondSize s w m2 M e2 * stageTotal s w m p e) := by
  have core := chain_core codes0 codes1 hlen NS nd t u hNS sel ns0 h0 p P inc sk
    (second cutD cutK cutP codesB0 M T D0 p2 P2) (second cutD cutK cutP codesB1 M T D1 p2 P2)
    R (secondSize s w m2 M e2)
    (second_le cutD cutK cutP codesB0 M T D0 p2 P2 d0)
    (second_le cutD cutK cutP codesB1 M T D1 p2 P2 d1) hR C0 C1 b0 b1 _
    (second_tilt ns0 p2 cutD cutK cutP cnt U codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1)
  have us : (2^(8 * (s+1)))^t = cnt * ((pubDataKeys s (w+1)).length *
      ((pubKeys s (w+1) w (w+1)).length * cellsSize (mconc (w+1)) (start p2))) := by
    have sz := uniform_size ns0 _ _ p2 cutD cutK cutP cnt U
    rw [h0] at sz
    exact sz
  refine chain_arith _ _ _ _ _ (19 * r2 + 3 * q2) _ _ _
    (Nat.pow_pos (Nat.two_pow_pos _)) core ?_
  rw [hNS, Nat.pow_add, us]
  unfold secondSize
  ac_rfl

/-- The sum over the hash keys of the data tag of the bound `Agree.toeplitz_agree`. -/
theorem agree_sum (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) (N : Nat) :
    2^(w+1) * (N * mass (pubDataKeys s (w+1)) (fun kd =>
        veilSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes
          splitH p P)) ≤
      (5 * r + q) * (N * stageTotal s w m p e) := by
  have sum := mass_mono (pubDataKeys s (w+1))
    (fun kd => toeplitz_agree (Toeplitz.hash (w+1) kd) codes p P inc)
  rw [mass_scale_left, mass_const] at sum
  have m1 := Nat.mul_le_mul_left N sum
  have e1 : 2^(w+1) * (N * mass (pubDataKeys s (w+1)) (fun kd =>
      veilSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes
        splitH p P)) =
      N * (2^(w+1) * mass (pubDataKeys s (w+1)) (fun kd =>
        veilSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes
          splitH p P)) := Nat.mul_left_comm _ _ _
  have e2 : N * ((pubDataKeys s (w+1)).length * ((5 * r + q) *
      ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)))) =
      (5 * r + q) * (N * stageTotal s w m p e) := by
    unfold stageTotal
    ac_rfl
  rw [e1]
  rw [e2] at m1
  exact m1

/-- The theorem about two sessions for the Toeplitz profile with equal tag lengths.

The game. The first session is the game with reading in flight `Carry.veilG` on the stream
`codes0` or `codes1` (of the same length): the hash key of the data tag, the hash key of the round
and `p` shared masks are uniform and unknown to the adversary; in each sending the strategy `P`
reads at most `m` of the `m + 1` channels. At a leaf of the strategy the first session is over, and
keys are taken from its state. Which, and in which order, is named by the rule `sel`: from the log
of the first session without the observations of rounds it gives a list of piece numbers. The list
is valid (`OkSel`) if it has exactly `t` numbers, no repeats, and all numbers are from the list of
candidates `NS`. The rule is any function of the log; a constant list is numbers named before the
game.

* If some piece in the state, any piece and not only one named by the rule, has both copies and
  they differ, the payoff of the leaf is `A0` in the first world, at most the number of variants
  (`a0`), and any `A1` in the second. The theorem promises nothing about such variants; their
  share enters the bound.
* Otherwise, if the list is valid, for each of its numbers the ledger does not forbid the step
  under this piece and both copies of the piece are in place (`takeKeys`), the second session
  (`second`) starts: a new game `Carry.carryGame` from the beginning, whose secret is cut out of
  the pad parts of these pieces in the order of the list, on the stream `codesB0` or `codesB1`
  (of the same shape, named before the game). Its strategy and check are functions of the log of
  the first session without the observations of rounds; they do not receive the keys; the
  continuations after its stop receive the keys, as in `Carry.carryGame`. The secret is taken
  from the sender's copies and both parties use it; that the receiver's copies equal it is the
  separate lemma `copies_equal`, which is not part of this statement.
* Otherwise there is no second session: the payoff is `R` of the log of the first session, the
  same in both worlds.

After a stop of the first session (an early answer matched, the receiver accepted a packet of the
adversary) the count is handed to the sum of `secondSize` continuations, its own in each world,
each bounded by one; the rest of the strategy is passed to them together with the mark and the
supply of all candidates.

Statement. The count of the first world, multiplied by `2^(w+1)`, is at most the count of the
second world multiplied by `2^(w+1)`, plus `2 · (19r + 3q) + 2 · (5r + q) + (19r₂ + 3q₂)`
multiplied by the number of all variants of the game `secondSize · stageTotal`. That is, the share
of "yes" in the first world is at most the share in the second plus
`(48r + 8q + 19r₂ + 3q₂) / 2^(w+1)`; here `r`, `q` are the bounds of the strategy of the first
session and `r₂`, `q₂` those of the second. The bound does not depend on the number of candidates.
The inequality is one-sided. The converse is the same theorem with the worlds swapped; it needs
`A1` to be bounded instead of `A0`.

The other conditions. The streams of the first session have the same length, those of the second
the same shape. The list of candidates `NS` has no repeats and has `t + u` numbers. The cutting of
the secret out of `t` keys is uniform (`Uniform` for a list `ns0` of length `t`; for cutting the
first bits this is `cut_uniform`). The strategy of the first session does not request blocks with
numbers from `codes1.length` onward. The strategy of the second session `P2 ℓ` reads, for every log
`ℓ`, at most `m2` of the `m2 + 1` channels in each sending. The continuations of the second
session are bounded by the number `M`. The refusal payoff `R` is at most `secondSize`. This is a
bound for the model, not for the code of the bench. -/
theorem toeplitz_chain (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (NS : List Nat) (nd : NS.Nodup) (t u : Nat)
    (hNS : NS.length = t + u) (sel : Log s w m → List Nat) (ns0 : List Nat)
    (h0 : ns0.length = t) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes1.length P) (p2 : Nat)
    (cutD cutK : List (BitVec (8 * (s+1))) → List Bool)
    (cutP : List (BitVec (8 * (s+1))) → List (MCell (w+1))) (cnt : Nat)
    (U : Uniform ns0 ((8 * s + 7) + (w+1)) (pubBits s (w+1) w (w+1) + (w+1)) p2 cutD cutK cutP
      cnt)
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (same : SameShape codesB0 codesB1) (M : Nat)
    (T : Log s w m → Log s w m2 → Bool)
    (D0 D1 : Log s w m → List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e2 r2 q2 : Nat} (P2 : Log s w m → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (R : Log s w m → Nat)
    (hR : ∀ ℓ, R ℓ ≤ secondSize s w m2 M e2)
    (A0 A1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
        (Toeplitz.hash (w+1)) codes0 NS
        (fun kd => splitLeaf (A0 kd)
          (chainLeaf NS t sel (second cutD cutK cutP codesB0 M T D0 p2 P2) R))
        (secondSize s w m2 M e2) C0 p P ≤
      2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 NS
          (fun kd => splitLeaf (A1 kd)
            (chainLeaf NS t sel (second cutD cutK cutP codesB1 M T D1 p2 P2) R))
          (secondSize s w m2 M e2) C1 p P +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2)) *
          (secondSize s w m2 M e2 * stageTotal s w m p e) := by
  have g0 := split_gap (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
    (Toeplitz.hash (w+1)) codes0 NS
    (fun kd => splitLeaf (A0 kd)
      (chainLeaf NS t sel (second cutD cutK cutP codesB0 M T D0 p2 P2) R))
    (fun _ => chainLeaf NS t sel (second cutD cutK cutP codesB0 M T D0 p2 P2) R)
    (secondSize s w m2 M e2) C0 p P
    (fun kd e s air lost g st hist hs => by
      show (if splitV st then _ else _) = _
      rw [hs]
      rfl)
    (fun kd e s air lost g st hist => by
      show (if splitV st then _ else _) ≤ _
      split
      · exact a0 kd e s air lost g st hist
      · exact chainLeaf_le NS t sel _ R _ (second_le cutD cutK cutP codesB0 M T D0 p2 P2 d0) hR
          e s air lost g st hist)
  have g1 := split_gap (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
    (Toeplitz.hash (w+1)) codes1 NS
    (fun _ => chainLeaf NS t sel (second cutD cutK cutP codesB1 M T D1 p2 P2) R)
    (fun kd => splitLeaf (A1 kd)
      (chainLeaf NS t sel (second cutD cutK cutP codesB1 M T D1 p2 P2) R))
    (secondSize s w m2 M e2) C1 p P
    (fun kd e s air lost g st hist hs => by
      show _ = (if splitV st then _ else _)
      rw [hs]
      rfl)
    (fun kd e s air lost g st hist =>
      chainLeaf_le NS t sel _ R _ (second_le cutD cutK cutP codesB1 M T D1 p2 P2 d1) hR
        e s air lost g st hist)
  have core := chain_pair codes0 codes1 hlen NS nd t u hNS sel ns0 h0 p P inc sk p2 cutD cutK
    cutP cnt U codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 R hR C0 C1 b0 b1
  have ag0 := agree_sum codes0 p P inc (secondSize s w m2 M e2)
  have ag1 := agree_sum codes1 p P inc (secondSize s w m2 M e2)
  have m0 := Nat.mul_le_mul_left (2^(w+1)) g0
  have m1 := Nat.mul_le_mul_left (2^(w+1)) g1
  rw [Nat.mul_add (2^(w+1))] at m0 m1
  have ec : 2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2) =
      (2 * (19 * r + 3 * q) + (19 * r2 + 3 * q2)) + ((5 * r + q) + (5 * r + q)) := by omega
  rw [ec, Nat.add_mul, Nat.add_mul (5 * r + q) (5 * r + q)]
  omega

end Profile

/-! ## Cutting the first bits is uniform -/

section CutBits

open KeyGrowth (joinKey mass_split outOf_joinKey padOf_joinKey)

theorem words_zero (G : BitVec 0 → Nat) : mass (words 0) G = G 0 := by
  have e : words 0 = [0#0] := by decide
  rw [e]
  rfl

theorem words_one (G : BitVec 1 → Nat) : mass (words 1) G = G 0 + G 1 := by
  have e : words 1 = [0#1, 1#1] := by decide
  rw [e]
  rfl

/-- The bits of a string as a list, least significant first. -/
def rbits : {n : Nat} → BitVec n → List Bool
  | 0, _ => []
  | n+1, x => (padOf (g := n) (w := 1) x == 1) :: rbits (outOf (g := n) (w := 1) x)

/-- The sum over all strings of `n` bits of a function of the list of their bits is the sum over
all lists of `n` bits: strings and lists correspond to each other one to one. -/
theorem words_rbits : ∀ (n : Nat) (F : List Bool → Nat),
    mass (words n) (fun x => F (rbits x)) = mass (Toeplitz.lists n) F
  | 0, F => by
    rw [words_zero]
    show F [] = F [] + 0
    rfl
  | n+1, F => by
    rw [mass_split (g := n) (w := 1), Toeplitz.lists_split,
      ← words_rbits n (fun l => F (false :: l) + F (true :: l))]
    refine mass_congr _ (fun o => ?_)
    rw [words_one]
    show F ((padOf (joinKey o (0#1)) == 1) :: rbits (outOf (joinKey o (0#1)))) +
      F ((padOf (joinKey o (1#1)) == 1) :: rbits (outOf (joinKey o (1#1)))) = _
    rw [padOf_joinKey, padOf_joinKey, outOf_joinKey, outOf_joinKey]
    rfl

/-- A list of `a + b` bits is an independent list of `a` bits and list of `b` bits. -/
theorem lists_append : ∀ (a b : Nat) (F : List Bool → Nat),
    mass (Toeplitz.lists (a + b)) F =
      mass (Toeplitz.lists a) (fun x => mass (Toeplitz.lists b) (fun y => F (x ++ y)))
  | 0, b, F => by
    rw [Nat.zero_add]
    show _ = mass (Toeplitz.lists b) (fun y => F ([] ++ y)) + 0
    rfl
  | a+1, b, F => by
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e, Toeplitz.lists_split, lists_append a b, Toeplitz.lists_split]
    refine mass_congr _ (fun x => ?_)
    exact mass_add _ _ _

/-- The first `a` bits and the remainder of a list of `a + k` bits are independent and uniform. -/
theorem lists_take : ∀ (a k : Nat) (G : List Bool → List Bool → Nat),
    mass (Toeplitz.lists (a + k)) (fun l => G (l.take a) (l.drop a)) =
      mass (Toeplitz.lists a) (fun x => mass (Toeplitz.lists k) (fun y => G x y))
  | 0, k, G => by
    rw [Nat.zero_add]
    show mass (Toeplitz.lists k) (fun l => G [] l) =
      mass (Toeplitz.lists k) (fun y => G [] y) + 0
    rfl
  | a+1, k, G => by
    have e : a + 1 + k = (a + k) + 1 := by omega
    rw [e, Toeplitz.lists_split]
    show mass (Toeplitz.lists (a + k)) (fun l =>
      G (false :: l.take a) (l.drop a) + G (true :: l.take a) (l.drop a)) = _
    rw [lists_take a k (fun x y => G (false :: x) y + G (true :: x) y), Toeplitz.lists_split]
    refine mass_congr _ (fun x => ?_)
    exact mass_add _ _ _

/-- The bits of a set of strings in a row: the bits of the first string, then of the second, and
so on. -/
def bitsOf {d : Nat} : List (BitVec d) → List Bool
  | [] => []
  | y :: ys => rbits y ++ bitsOf ys

/-- The sum over all sets of strings of a function of their bits is the sum over all lists of bits
of the same total length. -/
theorem keys_bits {d : Nat} : ∀ (ns : List Nat) (F : List Bool → Nat),
    cellsSum (fun _ : Nat => words d) ns (fun ys => F (bitsOf ys)) =
      mass (Toeplitz.lists (ns.length * d)) F
  | [], F => by
    show F [] = mass (Toeplitz.lists (0 * d)) F
    rw [Nat.zero_mul]
    rfl
  | _ :: ns, F => by
    have e : (ns.length + 1) * d = d + ns.length * d := by rw [Nat.succ_mul, Nat.add_comm]
    show mass (words d) (fun y => cellsSum (fun _ : Nat => words d) ns
      (fun ys => F (rbits y ++ bitsOf ys))) = mass (Toeplitz.lists ((ns.length + 1) * d)) F
    rw [e, lists_append,
      ← words_rbits d (fun x => mass (Toeplitz.lists (ns.length * d)) (fun l => F (x ++ l)))]
    refine mass_congr _ (fun y => ?_)
    exact keys_bits ns (fun l => F (rbits y ++ l))

/-- The first `n` bits of a list as a string (least significant bit first) and the remainder of
the list. If there are not enough bits, the missing ones are taken to be zeros. -/
def maskOf : (n : Nat) → List Bool → BitVec n × List Bool
  | 0, l => (0, l)
  | _+1, [] => (0, [])
  | n+1, b :: l => (joinKey (maskOf n l).1 (BitVec.ofBool b), (maskOf n l).2)

/-- The string of the first `n` bits and the remainder of a list of `n + k` bits are independent
and uniform. -/
theorem lists_mask : ∀ (n k : Nat) (G : BitVec n → List Bool → Nat),
    mass (Toeplitz.lists (n + k)) (fun l => G (maskOf n l).1 (maskOf n l).2) =
      mass (words n) (fun x => mass (Toeplitz.lists k) (fun y => G x y))
  | 0, k, G => by
    rw [Nat.zero_add, words_zero]
    rfl
  | n+1, k, G => by
    have e : n + 1 + k = (n + k) + 1 := by omega
    rw [e, Toeplitz.lists_split]
    show mass (Toeplitz.lists (n + k)) (fun l =>
      G (joinKey (maskOf n l).1 (BitVec.ofBool false)) (maskOf n l).2 +
        G (joinKey (maskOf n l).1 (BitVec.ofBool true)) (maskOf n l).2) = _
    rw [lists_mask n k (fun x y =>
      G (joinKey x (BitVec.ofBool false)) y + G (joinKey x (BitVec.ofBool true)) y),
      mass_split (g := n) (w := 1)]
    refine mass_congr _ (fun x => ?_)
    rw [words_one]
    exact mass_add _ _ _

/-- A stock of `p` shared masks of `w` bits, cut in a row out of a list of bits: each mask is the
same for both parties. -/
def poolOf (w : Nat) : Nat → List Bool → List (MCell w)
  | 0, _ => []
  | p+1, l => (some (maskOf w l).1, some (maskOf w l).1) :: poolOf w p (maskOf w l).2

/-- A stock cut out of a uniform list of bits is uniform: each stock of `p` shared masks is
obtained from `2^rest` lists. -/
theorem lists_pool (w rest : Nat) : ∀ (p : Nat) (G : List (MCell w) → Nat),
    mass (Toeplitz.lists (p * w + rest)) (fun l => G (poolOf w p l)) =
      2^rest * cellsSum (mconc w) (start p) G
  | 0, G => by
    rw [Nat.zero_mul, Nat.zero_add]
    show mass (Toeplitz.lists rest) (fun _ => G []) = 2^rest * G []
    rw [mass_const, Toeplitz.lists_length]
  | p+1, G => by
    have e : (p + 1) * w + rest = w + (p * w + rest) := by
      rw [Nat.succ_mul]
      omega
    rw [e]
    show mass (Toeplitz.lists (w + (p * w + rest))) (fun l =>
      (fun (x : BitVec w) (y : List Bool) => G ((some x, some x) :: poolOf w p y))
        (maskOf w l).1 (maskOf w l).2) = _
    rw [lists_mask w (p * w + rest) (fun x y => G ((some x, some x) :: poolOf w p y))]
    show _ = 2^rest * mass ((words w).map (fun x => (some x, some x)))
      (fun cell => cellsSum (mconc w) (start p) (fun cells => G (cell :: cells)))
    rw [mass_map, ← mass_scale_left]
    refine mass_congr _ (fun x => ?_)
    exact lists_pool w rest p (fun pool => G ((some x, some x) :: pool))

variable {d w : Nat}

/-- The hash key of the data tag of the next session: the first `a` bits of the keys. -/
def cutD (a : Nat) (ys : List (BitVec d)) : List Bool := (bitsOf ys).take a

/-- The hash key of the round of the next session: the next `b` bits of the keys. -/
def cutK (a b : Nat) (ys : List (BitVec d)) : List Bool := ((bitsOf ys).drop a).take b

/-- The stock of shared masks of the next session: the next `p` segments of `w` bits. -/
def cutP (a b p : Nat) (ys : List (BitVec d)) : List (MCell w) :=
  poolOf w p (((bitsOf ys).drop a).drop b)

/-- Cutting the first bits is uniform. The bits of the keys go in a row (in each string the least
significant bit first); the first `a` bits are the hash key of the data tag, the next `b` the hash
key of the round, the next `p` segments of `w` bits are the shared masks, and the remaining `rest`
bits are not used. If the lengths fit (`fit`), each secret is obtained from exactly `2^rest` sets
of keys. -/
theorem cut_uniform (ns : List Nat) (a b p rest : Nat)
    (fit : ns.length * d = a + (b + (p * w + rest))) :
    Uniform ns a b p (cutD (d := d) a) (cutK a b) (cutP (w := w) a b p) (2^rest) := by
  intro F
  show cellsSum (fun _ : Nat => words d) ns (fun ys =>
    (fun l => F (l.take a) ((l.drop a).take b) (poolOf w p ((l.drop a).drop b)))
      (bitsOf ys)) = _
  rw [keys_bits ns (fun l => F (l.take a) ((l.drop a).take b) (poolOf w p ((l.drop a).drop b))),
    fit, lists_take a (b + (p * w + rest)) (fun x y => F x (y.take b) (poolOf w p (y.drop b))),
    ← mass_scale_left]
  refine mass_congr _ (fun x => ?_)
  rw [lists_take b (p * w + rest) (fun k z => F x k (poolOf w p z)), ← mass_scale_left]
  refine mass_congr _ (fun k => ?_)
  exact lists_pool w rest p (fun pool => F x k pool)

end CutBits

/-! ## Two sessions with the cutting of the first bits -/

section Final

variable {s w m m2 : Nat}

/-- The length of the hash key of the data tag of the profile, in bits. -/
abbrev tagKeyBits (s w : Nat) : Nat := (8 * s + 7) + (w+1)

/-- The length of the hash key of the round of the profile, in bits. -/
abbrev roundKeyBits (s w : Nat) : Nat := pubBits s (w+1) w (w+1) + (w+1)

/-- The theorem about two sessions with the cutting of the first bits: `toeplitz_chain` in which
the secret of the second session is the first bits of the pad parts of the taken pieces in the
order named by the rule `sel` (`cutD`, `cutK`, `cutP`), and the condition of uniformity of the
cutting is replaced by the condition on lengths `fit`: the `t` taken pieces hold exactly as many
bits as are needed for the hash key of the data tag, the hash key of the round, `p2` masks and
`rest` unused bits. The game, the statement and the other conditions are as in `toeplitz_chain`:
the share of "yes" in the first world is at most the share in the second plus
`(48r + 8q + 19r₂ + 3q₂) / 2^(w+1)`. -/
theorem toeplitz_two (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (NS : List Nat) (nd : NS.Nodup) (t u : Nat)
    (hNS : NS.length = t + u) (sel : Log s w m → List Nat) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes1.length P) (p2 rest : Nat)
    (fit : t * (8 * (s+1)) = tagKeyBits s w + (roundKeyBits s w + (p2 * (w+1) + rest)))
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (same : SameShape codesB0 codesB1) (M : Nat)
    (T : Log s w m → Log s w m2 → Bool)
    (D0 D1 : Log s w m → List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e2 r2 q2 : Nat} (P2 : Log s w m → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (R : Log s w m → Nat)
    (hR : ∀ ℓ, R ℓ ≤ secondSize s w m2 M e2)
    (A0 A1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
        (Toeplitz.hash (w+1)) codes0 NS
        (fun kd => splitLeaf (A0 kd)
          (chainLeaf NS t sel (second (cutD (tagKeyBits s w))
            (cutK (tagKeyBits s w) (roundKeyBits s w))
            (cutP (tagKeyBits s w) (roundKeyBits s w) p2) codesB0 M T D0 p2 P2) R))
        (secondSize s w m2 M e2) C0 p P ≤
      2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 NS
          (fun kd => splitLeaf (A1 kd)
            (chainLeaf NS t sel (second (cutD (tagKeyBits s w))
              (cutK (tagKeyBits s w) (roundKeyBits s w))
              (cutP (tagKeyBits s w) (roundKeyBits s w) p2) codesB1 M T D1 p2 P2) R))
          (secondSize s w m2 M e2) C1 p P +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2)) *
          (secondSize s w m2 M e2 * stageTotal s w m p e) :=
  toeplitz_chain codes0 codes1 hlen NS nd t u hNS sel (List.range t) List.length_range p P inc
    sk p2 _ _ _ (2^rest)
    (cut_uniform (List.range t) (tagKeyBits s w) (roundKeyBits s w) p2 rest
      (by rw [List.length_range]; exact fit))
    codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 R hR A0 A1 a0 C0 C1 b0 b1

/-- The form for the profile `IC-PILOT-3`: a block of 1024 bytes, tags and confirmation string of
64 bits. A special case of `toeplitz_two` with `s = 1023`, `w = 63`; the game is as in
`toeplitz_chain`. The share of the event "the distinguisher said yes" in the first world is at most
the share in the second plus `(48r + 8q + 19r₂ + 3q₂) / 2^64`: the count of the first world,
multiplied by `2^64`, is at most the count of the second multiplied by `2^64`, plus this
coefficient multiplied by the number of all variants. The numbers `r`, `q` and `r₂`, `q₂` are the
bounds of the strategies of the first and second sessions in the model.

Conditions. The streams of the first session have the same length, those of the second the same
shape. The strategy of the first session reads at most `m` of the `m + 1` channels in each sending
and does not request blocks with numbers from `codes1.length` onward; the strategy of the second,
for every log of the first, reads at most `m2` of the `m2 + 1` channels. The numbers of the keys
are named by the rule `sel` by the log of the first session: `t` numbers without repeats from the
list of candidates `NS` (without repeats, `t + u` numbers). The lengths fit (`fit`); this is
satisfiable with `t = 3`: three pieces give the hash keys, eight masks and 7298 unused bits
(`pilot3_fit`). The continuations are bounded; the payoff `A0` at a divergence of copies is
bounded, `A1` is arbitrary; the refusal payoff `R` is at most `secondSize`. The inequality is
one-sided; the converse is the same theorem with the worlds swapped and `A1` bounded. -/
theorem pilot3_two {m m2 : Nat} (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (NS : List Nat) (nd : NS.Nodup) (t u : Nat)
    (hNS : NS.length = t + u) (sel : Log 1023 63 m → List Nat) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes1.length P) (p2 rest : Nat)
    (fit : t * (8 * (1023+1)) =
      tagKeyBits 1023 63 + (roundKeyBits 1023 63 + (p2 * (63+1) + rest)))
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log 1023 63 m → Log 1023 63 m2 → Bool)
    (D0 D1 : Log 1023 63 m → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (R : Log 1023 63 m → Nat)
    (hR : ∀ ℓ, R ℓ ≤ secondSize 1023 63 m2 M e2)
    (A0 A1 : List Bool → LeafPay (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
        (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes0 NS
        (fun kd => splitLeaf (A0 kd)
          (chainLeaf NS t sel (second (cutD (tagKeyBits 1023 63))
            (cutK (tagKeyBits 1023 63) (roundKeyBits 1023 63))
            (cutP (tagKeyBits 1023 63) (roundKeyBits 1023 63) p2) codesB0 M T D0 p2 P2) R))
        (secondSize 1023 63 m2 M e2) C0 p P ≤
      2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
          (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes1 NS
          (fun kd => splitLeaf (A1 kd)
            (chainLeaf NS t sel (second (cutD (tagKeyBits 1023 63))
              (cutK (tagKeyBits 1023 63) (roundKeyBits 1023 63))
              (cutP (tagKeyBits 1023 63) (roundKeyBits 1023 63) p2) codesB1 M T D1 p2 P2) R))
          (secondSize 1023 63 m2 M e2) C1 p P +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2)) *
          (secondSize 1023 63 m2 M e2 * stageTotal 1023 63 m p e) :=
  toeplitz_two (s := 1023) (w := 63) codes0 codes1 hlen NS nd t u hNS sel p P inc sk p2 rest
    fit codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 R hR A0 A1 a0 C0 C1 b0 b1

/-- The condition on lengths for `IC-PILOT-3` is satisfiable: three pieces of 8192 bits hold the
hash key of the data tag (8255 bits), the hash key of the round (8511 bits), eight masks of 64
bits, and 7298 bits remain. -/
theorem pilot3_fit :
    3 * (8 * (1023+1)) = tagKeyBits 1023 63 + (roundKeyBits 1023 63 + (8 * (63+1) + 7298)) := by
  decide

end Final

/-! ## Checking the definitions on small parameters -/

section Small

/-- The second stage of the example: how many of the taken keys equal one. -/
def onesOf : List (BitVec 1) → Nat
  | [] => 0
  | y :: ys => y.toNat + onesOf ys

/-- The count of the game of two sessions at the small parameters of `Supply.many_counts`:
candidates `NS`, the rule `sel` names two numbers, the second stage counts the ones among the
keys, and at a refusal the payoff is zero. -/
def chain0 {e r q : Nat} (NS : List Nat) (sel : List (Event 1 0 0 1 0) → List Nat)
    (P : VPlan 1 0 0 1 0 e r q) : Nat :=
  chainCount [()] (fun (_ : Unit) (_ : BitVec 1) => (0 : BitVec 0)) [()]
    (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (0 + 0))) => (0 : BitVec 0)) [] NS
    (fun _ => chainLeaf NS 2 sel (fun _ ys => onesOf ys) (fun _ => 0)) 2 (fun _ _ => mute) 1 P

/-- A rule of the example that depends on the log: if the log has exactly two records, name the
pieces 1 and 0 in this order, otherwise name nothing. -/
def byLog (ℓ : List (Event 1 0 0 1 0)) : List Nat := if ℓ.length = 2 then [1, 0] else []

end Small

section SmallCounts

/-- The definitions are non-empty. The small parameters are as in `Supply.many_counts`: the block
and the confirmation string of one bit each, tags of zero length, constant hashes, 16 variants;
the strategy is two honest attempts, the second stage counts the ones among the two keys taken.

* The rule names the pieces 0 and 1: the sum over the variants is 16, as for the two-stage game
  `Stage.stage_counts`, where the same keys are shown in the log; this agrees with the keys
  being taken in all variants.
* The rule names the same pieces in the other order: the same sum, 16.
* There are three candidates, the rule depends on the log (`byLog`): the log has two records of
  attempts, the pieces 1 and 0 are named; the sum is 16.
* The rule names one piece twice: the list is not valid, the sum is 0.
* After the strategy a packet under the piece 0 was brought to the receiver (`thenMark`): the sum
  is 0; this agrees with the receiver's copy being used up and the keys not being taken in any
  variant.

Only the numbers are proved; the explanations of them are a reading, not part of the statement.
The theorems of the module are not applied to the example: they are stated for the Toeplitz
profile with blocks of a whole number of bytes. -/
theorem chain_counts :
    chain0 [0, 1] (fun _ => [0, 1]) twoRounds = 16 ∧
      chain0 [0, 1] (fun _ => [1, 0]) twoRounds = 16 ∧
      chain0 [0, 1, 2] byLog twoRounds = 16 ∧
      chain0 [0, 1] (fun _ => [0, 0]) twoRounds = 0 ∧
      chain0 [0, 1] (fun _ => [0, 1]) (thenMark twoRounds) = 0 := by
  decide +kernel

/-- The count of the game of two sessions with the second session `second` on the smallest
Toeplitz profile: the block is one byte, the tags and the confirmation string are one bit each,
one channel. The strategies of both sessions are a leaf, so there are no attempts and no pieces in
the state; each hash of the first session has one key; there is one candidate, the piece 0. The
check of the second session always says "yes", `M = 3`; the refusal payoff is 2; the payoff at a
divergence of copies is zero. -/
def chain1 (t : Nat) (L : List Nat) : Nat :=
  chainCount [([] : List Bool)] (Toeplitz.hash (0+1)) [([] : List Bool)] (Toeplitz.hash (0+1))
    ([] : List (BitVec (8 * (0+1)))) [0]
    (fun _ => splitLeaf (fun _ _ _ _ _ _ _ => 0)
      (chainLeaf [0] t (fun _ => L)
        (second (s := 0) (w := 0) (m := 0) (m2 := 0) (cutD 0) (cutK 0 0) (cutP 0 0 0) [] 3
          (fun _ _ => true) (fun _ _ => noCont) 0
          (fun _ => (.done : VPlan (8 * (0+1)) (0+1) (0+1) (0+1) 0 0 0 0)))
        (fun _ => 2)))
    (secondSize 0 0 0 3 0) (fun _ _ => noCont) 0
    (.done : VPlan (8 * (0+1)) (0+1) (0+1) (0+1) 0 0 0 0)

/-- The definitions `second`, `secondSize` and `splitLeaf` are computable. If the rule names no
number (`t = 0`), the keys are "taken" (there are none), the second session starts and its leaf
gives all `M = 3` variants. If the rule names the piece 0, which is not in the state, there is no
second session, and the payoff is the refusal, equal to 2. There is no divergence of copies in the
example: its branch is not shown. The theorems of the module are not applied to the example: the
lengths do not fit (`fit`). -/
theorem second_counts : chain1 0 [] = 3 ∧ chain1 1 [0] = 2 := by
  decide

/-- Cutting at small parameters: two keys of two bits, one bit for each of the two hash keys, one
mask of one bit, one bit unused. The bits go in a row, in each string the least significant first.
-/
theorem cut_example :
    cutD 1 [0b01#2, 0b10#2] = [true] ∧ cutK 1 1 [0b01#2, 0b10#2] = [false] ∧
      cutP (w := 1) 1 1 1 [0b01#2, 0b10#2] = [(some 0, some 0)] ∧
      Uniform [0, 1] 1 1 1 (cutD (d := 2) 1) (cutK 1 1) (cutP (w := 1) 1 1 1) 2 :=
  ⟨by decide, by decide, by decide, cut_uniform [0, 1] 1 1 1 1 rfl⟩

end SmallCounts

end Chain
end Retry
