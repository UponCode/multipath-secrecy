import Handout

set_option autoImplicit false

/-!
# A late answer to the sender

Question. In the game with reading of an attempt in flight (`Veil.VPlan`, `Carry.veilG`,
`Adaptive.veilT`) the string that the adversary brings to Alice in answer to an attempt is set
by the rule `echo` of the delivery step: no later than Bob's answer. A string chosen later, by
what the adversary saw after Bob's answer, was not expressed by the game: the step `early i z`
after the delivery of the attempt `i` did nothing. The network does not guarantee such an order.
Here a game with a late answer is defined, and estimates are derived for it. Everything said
here concerns the model; for the code of the bench there is no proof.

## The game

`veilL` is the game with a late answer. The strategies are the same (`Veil.VPlan`), the course
is that of `veilG` and `veilT`; there is one difference. If Bob has refused the attempt `i`,
Alice is still waiting for it, and at delivery the adversary brought her nothing (the rule `echo`
gave "nothing" on the refusal), then the step `early i z` after the delivery is a comparison of
the string `z` with Alice's confirmation string. The strategy chooses the string at the moment
of the step: it has seen everything that happened after Bob's answer.

* A match: the count equals the payoff `Mf`. What happens after Alice has accepted a string that
  Bob did not send is not played out by the game: it is any bounded payoff, including "the whole
  bad outcome".
* No match: the comparison is spent; there is no second comparison for this attempt.
* A restart of Alice clears all waits.
* The step costs one unit of the index `q`, like an early answer: it is the same step `early`.

## What is proved

* `late_exact`, `late_exactT`. The earlier game (`veilG` on a stream, `veilT` for the device) is
  the game with a late answer in which, after a matched late answer, the count equals the count
  of the earlier game with the rest of the strategy. The two games differ only in what is counted
  after the match.
* `late_gap`. Games with a late answer that have different payoffs after the match differ by at
  most `lateHit`, the count of matched late answers.
* `late_main`, `late_hit_init`. The count of matched late answers, multiplied by `2^c`, is at
  most `(p + 3r) · B` per variant of the sendings, for every hash key and every stock of masks.
  As a fraction of the number of variants of the sendings `veilSize^e` this is `(p + 3r) / 2^c`:
  `p` is the number of shared masks at the start, `r` is the bound on the number of deliveries of
  attempts and of the adversary's own sendings, `c` is the length of the confirmation string.
  Each attempt sent gives at most one comparison, and there are at most `p` sendings plus three
  per delivery (`pot_start`, `pot_land`; the count is coarse: a delivery has two new mask
  places). The condition is that of the secrecy theorems: in every sending at most `m` channels
  out of `m + 1` are read.
* How this is obtained. One wait is split off from the count (`pend_split`), and so is an
  attempt in flight (`air_split`); on every path the first late answer to an attempt matches at
  most one value of the string (`hit_sum`, `virt_sum`); the confirmation string does not depend
  on what was read in flight (`start_avg`: `key_avg`, `tags_avg`, `mass_conf`).
* `tilt_near`, `bound_near` and their applications `stream_late_tilt`, `device_late_tilt`,
  `stream_late_bound`, `device_late_bound`. An estimate of the form `Rollover.SecTilt` or
  `ChainBad.SecBound` for the earlier game from the start (`p` shared masks, no attempts in
  flight) carries over to the game with a late answer with the same strategy and the same
  payoffs: a comparison of two worlds with an addition `2 · (p + 3r)`, an upper bound with an
  addition `p + 3r`. Conditions: the strategy reads at most `m` channels in every sending; all
  payoffs, including the payoff after the match, are at most `N` per variant of the remaining
  sendings. In these statements `c = w + 1`, so the units are those of the earlier estimate:
  `1 / 2^(w+1)`.
* Sessions of a chain: the last session is `late_carry_sec` (`19r + 3q + 2 · (p + 3r)`) and
  `late_last_bad` (`11r + 2q + (p + 3r)`); a session with a rollover in which the device
  composes the blocks is `late_made` and `late_made_bad` (the estimates `Compose.compose_roll`
  and `Compose.compose_bad` with additions `2 · (p + 3r)` and `p + 3r`). The next stage in the
  step is any pair of games with an estimate of the form `SecTilt` (for a bad outcome, a game
  with an estimate `SecBound`), among them games with a late answer. Therefore the steps are
  applied one after another to a chain of any length; there is no inductive type of such chains.
* `reject_quiet`. A non-matching answer on the ledger: for the real Alice the wait is cleared,
  in the game the ledger does not change; Bob's ledger, the list of attempts, the spare masks and
  Alice's issued keys are the same in both. The lemma claims nothing more.
* `late_counts` is a small-parameter example at the boundary of the condition on the channels
  read.

Strategies with a record of what was read (`Recall.record`) are the same `VPlan`, and the record
preserves the condition on the channels read (`Recall.record_incomplete`): the estimates of this
module also hold for an adversary that remembers what it read in flight.

## What the definition of the game does not give the adversary

* The late answer is expressed for an attempt that Bob refused. After an attempt that Bob
  accepted, the string for Alice is still set by the rule `echo` at delivery; later the adversary
  only decides whether to bring the assigned string and when (the step `confirm`). A late choice
  of another string after acceptance is not expressed by a step of the game.
* If at delivery the adversary brought Alice something in answer to Bob's refusal, that is the
  comparison at delivery, as in the earlier game, and there is no late comparison for this
  attempt: one comparison per attempt.
* After a non-matching late answer the real Alice clears the wait, while in the game the ledger
  does not change (`reject_quiet` names what coincides in that case). Payoffs and the
  block-picking rule `txt` that read the wait marks in Alice's ledger see this difference. The
  rules `streamText` and `Compose.madeText` by their definitions do not read these marks: the
  first does not read the ledger at all, the second reads from the ledger only the issued keys
  and the list of attempts.

## What is not here

* A late choice of the string after Bob has accepted an attempt in a modified form. That needs a
  forgery of the round tag accepted by Bob; this module has no estimate of such an event.
* Lemmas saying that for an attempt delivered without edits Bob's string equals Alice's string
  and any other string does not match: this is a reading of the definitions
  (`Veil.veil_clear`).
* A game after a matched late answer: it is replaced by a bounded payoff.
* An inductive type of chains with a late answer and theorems for profiles: there are steps; for
  a session with a rollover on a stream (`Rollover.roll_next`) and for the comparison of issued
  keys with random strings (`Handout.lean`) separate corollaries are not written out; to them
  `stream_late_tilt` and `tilt_near` apply.
* The estimate `r / 2^c`: what is obtained is `(p + 3r) / 2^c`.
* Claims about the program of the bench.
-/
namespace Retry
namespace Late

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr cellsSum_mass cellsSum_len)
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

/-! ## The game with a late answer -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- The confirmation strings that Alice is still waiting for after Bob has refused an attempt:
by the mask number of the attempt, Alice's string. -/
abbrev Pending (c : Nat) : Type := List (Nat × BitVec c)

/-- The string that Alice waits for in the attempt under the mask `i`; `none` means she does not
wait. -/
def paFind (i : Nat) : Pending c → Option (BitVec c)
  | [] => none
  | (j, x) :: l => if j = i then some x else paFind i l

/-- The list without an attempt under the mask `i`. -/
def paDrop (i : Nat) : Pending c → Pending c
  | [] => []
  | (j, x) :: l => if j = i then paDrop i l else (j, x) :: paDrop i l

/-- The list after the delivery of the attempt under the mask `i`. An entry appears when Bob
has refused the attempt (`acc = false`), Alice was still waiting for it (`lostHere = false`), and
at delivery the adversary brought her nothing (`quiet`): then it can choose the string for Alice
later. -/
def paLand (i : Nat) (acc lostHere quiet muted : Bool) (x : BitVec c) (pa : Pending c) :
    Pending c :=
  if !acc && !lostHere && quiet && !muted then (i, x) :: pa else pa

/-- The game with a late answer. The steps and strategies are those of `Carry.veilG`; there is
one difference. The step `early i z` after the delivery of the attempt `i` does nothing in
`veilG`. Here, if Bob has refused the attempt, Alice is still waiting for it, and at delivery
the adversary brought her nothing, it is a comparison of the string `z` with Alice's
confirmation string. A match: the count equals `Mf`; what happens after Alice has accepted a
string that Bob did not send is set by the payoff. No match: the comparison is spent and the
game goes on; there is no second comparison for this attempt. A restart of Alice clears all such
waits. The string is chosen at the moment of the step: by that time the strategy has seen
everything that happened after Bob's answer.

The last two arguments. `pa` is the list of waits: the confirmation strings of refused attempts
for which a late comparison is still possible (`paLand`). `mu` is an auxiliary list of numbers of
attempts in flight for which no wait is created; it is needed in the proof of the estimate
(`air_split`, `late_main`). In the game from the start (`lateGame`) both lists are empty, and
`mu` stays empty: the steps only shorten it. The block-picking rule `txt` is as in
`Adaptive.veilT`; for the game on a stream it is `streamText`. -/
def veilL {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Pending c → List Nat → Nat
  | e, _, _, s, _, air, lost, g, st, hist, .done, _, _, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl, pa, mu =>
    feed (txt j s st)
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          veilL hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu
        else
          veilL hash h txt Lf Cf Mf k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl pa mu)
      (veilL hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl, pa, mu =>
    veilL hash h txt Lf Cf Mf k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl pa mu
  | _, _, _, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl, pa, mu =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            veilL hash h txt Lf Cf Mf k s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) pa
              (without i mu))
        0
    else veilL hash h txt Lf Cf Mf k s mm air lost g st hist refused pool fl pa mu
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl,
      pa, mu =>
    if inAir s air i then
      feed (fl i) (fun f =>
        veilL hash h txt Lf Cf Mf k
          (step s (.attempt i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)))
          ((i, if (vEcho (lost.contains i) echo
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                  (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))).isSome
              then some (vAck (lost.contains i) echo
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (outOf (combine f.packets))
                (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
              else none) :: mm)
          (without i air) (without i lost)
          (g.tried s i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits))
          (vGrow st
            (vAck (lost.contains i) echo
              (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (chunkOf (outOf (combine f.packets)))
            (chunkOf (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))))
          hist
          (next (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))))
          (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) i pool)
            (vAck (lost.contains i) echo
              (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (combine f.packets)
            (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))
          (Defer.upd fl i none)
          (paLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (lost.contains i) (echo false none).isNone (mu.contains i)
            (confOf (d := d) (v := v) (outOf (combine f.packets))) pa)
          (without i mu)) 0
    else veilL hash h txt Lf Cf Mf k s mm air lost g st hist absent pool fl pa mu
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl, pa, mu =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist next pool fl
          else veilL hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu)
        (veilL hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu)
    else
      feed (paFind i pa)
        (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist next pool fl
          else veilL hash h txt Lf Cf Mf k s mm air lost g st hist next pool fl (paDrop i pa) mu)
        (veilL hash h txt Lf Cf Mf k s mm air lost g st hist next pool fl pa mu)
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl, pa, mu =>
    feed (memoFind i mm)
      (fun ok => veilL hash h txt Lf Cf Mf k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl pa mu)
      (veilL hash h txt Lf Cf Mf k s mm air lost g st hist (next false) pool fl pa mu)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl, _, mu =>
    veilL hash h txt Lf Cf Mf k (step s .restartA) mm air air g st hist next pool fl [] mu
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl, pa, mu =>
    veilL hash h txt Lf Cf Mf k (step s .restartB) mm air lost g st hist next pool fl pa mu
  | e, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl, pa, mu =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest =>
        veilL hash h txt Lf Cf Mf k (step s (.stray i)) mm air lost g st hist next rest fl pa mu)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The block-picking rule of the game on a stream: the block number `j` from the list
`codes`. -/
def streamText (codes : List (BitVec d)) :
    Nat → Sys → State d v w c m → Option (BitVec d) :=
  fun j _ _ => codes[j]?

/-- The payoff after a matched late answer for which the game with a late answer is the game
`Carry.veilG`: afterwards the game `veilG` goes on with the rest of the strategy, as if no string
had been brought to Alice. -/
def contG (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) : Cont K d v w c m :=
  fun _ _ _ _ k s mm air lost g st hist next pool fl =>
    veilG hash h codes Lf Cf k s mm air lost g st hist next pool fl

/-- The payoff that counts a matched late answer in full: `B` per variant of the remaining
sendings. -/
def lateAll (B : Nat) : Cont K d v w c m :=
  fun e _ _ _ _ _ _ _ _ _ _ _ _ _ _ => B * (veilSize (((d + v) + c) + (w + w)) w m)^e

/-- The zero leaf payoff. -/
def zeroLeaf : LeafPay d v w c m := fun _ _ _ _ _ _ _ => 0

theorem feed_same {α : Type} (o : Option α) (f g : α → Nat) (a b : Nat)
    (hf : ∀ x, f x = g x) (ha : a = b) : feed o f a = feed o g b := by
  cases o with
  | none => exact ha
  | some x => exact hf x

theorem feed_all {α : Type} (o : Option α) (f : α → Nat) (a b : Nat)
    (hf : ∀ x, f x = b) (ha : a = b) : feed o f a = b := by
  cases o with
  | none => exact ha
  | some x => exact hf x

theorem solo_same {g w : Nat} (a b : Nat) (f f1 : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : a = b)
    (hc : ∀ rs, f rs = f1 rs) :
    trySolo a f hf key tg ob rest = trySolo b f1 hf key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some bb =>
    show (if tag hf bb key = tg then a else f rest) = (if tag hf bb key = tg then b else f1 rest)
    rw [ha, hc rest]

/-- The game `Carry.veilG` is a game with a late answer in which, after a matched late answer,
the count equals the count of the game `veilG` with the rest of the strategy. This holds for any
state, stock, attempts in flight and list of waits. -/
theorem late_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat),
      veilL hash h (streamText codes) Lf Cf (contG hash h codes Lf Cf) k s mm air lost g st
          hist P pool fl pa mu =
        veilG hash h codes Lf Cf k s mm air lost g st hist P pool fl
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, veilG]
    refine feed_same _ _ _ _ _ (fun x => ?_)
      (late_exact hash h codes Lf Cf k (next (0, 0)) s mm air lost g st hist pool fl pa mu)
    split
    · exact late_exact hash h codes Lf Cf k (next (0, 0)) s mm air lost g st hist pool fl pa mu
    · exact late_exact hash h codes Lf Cf k _ s mm air lost g _ hist pool fl pa mu
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, veilG]
    exact late_exact hash h codes Lf Cf k _ s mm air lost g _ _ pool fl pa mu
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, veilG]
    split
    · refine feed_same _ _ _ _ _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact late_exact hash h codes Lf Cf k _ s mm (i :: air) lost g st hist _ _ pa _
    · exact late_exact hash h codes Lf Cf k refused s mm air lost g st hist pool fl pa mu
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu => by
    simp only [veilL, veilG]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_) rfl
      exact late_exact hash h codes Lf Cf k _ _ _ _ _ _ _ hist _ _ _ _
    · exact late_exact hash h codes Lf Cf k absent s mm air lost g st hist pool fl pa mu
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, veilG]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_)
        (late_exact hash h codes Lf Cf k next s mm air (i :: lost) g st hist pool fl pa mu)
      split
      · rfl
      · exact late_exact hash h codes Lf Cf k next s mm air (i :: lost) g st hist pool fl pa mu
    · refine feed_all _ _ _ _ (fun x => ?_)
        (late_exact hash h codes Lf Cf k next s mm air lost g st hist pool fl pa mu)
      split
      · rfl
      · exact late_exact hash h codes Lf Cf k next s mm air lost g st hist pool fl _ mu
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, veilG]
    exact feed_same _ _ _ _ _
      (fun ok => late_exact hash h codes Lf Cf k _ _ mm air lost _ st hist pool fl pa mu)
      (late_exact hash h codes Lf Cf k (next false) s mm air lost g st hist pool fl pa mu)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, veilG]
    exact late_exact hash h codes Lf Cf k next _ mm air air g st hist pool fl [] mu
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, veilG]
    exact late_exact hash h codes Lf Cf k next _ mm air lost g st hist pool fl pa mu
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, veilG]
    exact solo_same _ _ _ _ _ _ _ _ _ rfl
      (fun rest => late_exact hash h codes Lf Cf k next _ mm air lost g st hist rest fl pa mu)

/-- If every payoff of the first game is at most the sum of the payoffs of the second and the
third, then the count of the first game with a late answer is also at most the sum of the counts
of the second and the third. -/
theorem veilL_sub (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (La Lb Lc : LeafPay d v w c m) (Ca Cb Cc Ma Mb Mc : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist,
      La e s air lost g st hist ≤ Lb e s air lost g st hist + Lc e s air lost g st hist)
    (hC : ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g st hist
        (next : VPlan d v w c m e r q) pool fl,
      Ca e stop k s mm air lost g st hist next pool fl ≤
        Cb e stop k s mm air lost g st hist next pool fl +
          Cc e stop k s mm air lost g st hist next pool fl)
    (hM : ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g st hist
        (next : VPlan d v w c m e r q) pool fl,
      Ma e stop k s mm air lost g st hist next pool fl ≤
        Mb e stop k s mm air lost g st hist next pool fl +
          Mc e stop k s mm air lost g st hist next pool fl)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat),
      veilL hash h txt La Ca Ma k s mm air lost g st hist P pool fl pa mu ≤
        veilL hash h txt Lb Cb Mb k s mm air lost g st hist P pool fl pa mu +
          veilL hash h txt Lc Cc Mc k s mm air lost g st hist P pool fl pa mu
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _, _, _ => hL _ s air lost g st hist
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    refine feed_le_add _ _ _ _ _ _ _ (fun x => ?_)
      (veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k (next (0, 0)) s mm air
        lost g st hist pool fl pa mu)
    split
    · exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k (next (0, 0)) s mm
        air lost g st hist pool fl pa mu
    · exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k _ s mm air lost g _
        hist pool fl pa mu
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k _ s mm air lost g _ _
      pool fl pa mu
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k _ s mm (i :: air)
        lost g st hist _ _ pa _
    · exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k refused s mm air
        lost g st hist pool fl pa mu
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu => by
    simp only [veilL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k _ _ _ _ _ _ _ hist
        _ _ _ _
    · exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k absent s mm air
        lost g st hist pool fl pa mu
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k next s mm air
          (i :: lost) g st hist pool fl pa mu)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k next s mm air
          (i :: lost) g st hist pool fl pa mu
    · refine feed_le_add _ _ _ _ _ _ _ (fun x => ?_)
        (veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k next s mm air
          lost g st hist pool fl pa mu)
      split
      · exact hM _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k next s mm air
          lost g st hist pool fl _ mu
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k _ _ mm air
        lost _ st hist pool fl pa mu)
      (veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k (next false) s mm air
        lost g st hist pool fl pa mu)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k next _ mm air air g
      st hist pool fl [] mu
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k next _ mm air lost g
      st hist pool fl pa mu
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest => veilL_sub hash h txt La Lb Lc Ca Cb Cc Ma Mb Mc hL hC hM k next _ mm
        air lost g st hist rest fl pa mu)

end Game

/-! ## The count of matched late answers: auxiliary games -/

section Hits

variable {K : Type} {d v w c m : Nat}

/-- The count of a matched late answer to one attempt. The course of the game is that of
`Carry.veilG`; all payoffs are zero except one: the first step `early i z` after the delivery of
the attempt `i` gives `B` per variant of the remaining sendings if `z = x`, and zero otherwise;
the count ends there. A restart of Alice clears the wait: the count is zero. Here `x` is the
string that Alice waits for in the attempt `i`. -/
def hitL {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat) (x : BitVec c)
    (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Nat
  | _, _, _, _, _, _, _, _, _, _, .done, _, _ => 0
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl =>
    feed (txt j s st)
      (fun y =>
        if !holdsA s n && aliceSends toBob s n then
          hitL hash h txt B i x k s mm air lost g st hist (next (0, 0)) pool fl
        else
          hitL hash h txt B i x k s mm air lost g (stepSend h n y st).2 hist
            (next (stepSend h n y st).1) pool fl)
      (hitL hash h txt B i x k s mm air lost g st hist (next (0, 0)) pool fl)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl =>
    hitL hash h txt B i x k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .start j taps next refused, pool, fl =>
    if mayStart s air j then
      feed (look (none, none) j pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            hitL hash h txt B i x k s mm (j :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
              (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)))
        0
    else hitL hash h txt B i x k s mm air lost g st hist refused pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .land j edits tagEdits echo next absent, pool, fl =>
    if inAir s air j then
      feed (fl j) (fun f =>
        hitL hash h txt B i x k
          (step s (.attempt j (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)))
          ((j, if (vEcho (lost.contains j) echo
                (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
                (vReply (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
                  (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))).isSome
              then some (vAck (lost.contains j) echo
                (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
                (outOf (combine f.packets))
                (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
              else none) :: mm)
          (without j air) (without j lost)
          (g.tried s j (vAcc hash k (look (none, none) j pool).2 f edits tagEdits))
          (vGrow st
            (vAck (lost.contains j) echo
              (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
            (chunkOf (outOf (combine f.packets)))
            (chunkOf (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
            (vReply (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits))))
          hist
          (next (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
            (vReply (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits))))
          (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) j pool)
            (vAck (lost.contains j) echo
              (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
            (combine f.packets)
            (vTheir hash k (look (none, none) j pool).2 f edits tagEdits))
          (Defer.upd fl j none)) 0
    else hitL hash h txt B i x k s mm air lost g st hist absent pool fl
  | e, _, _, s, mm, air, lost, g, st, hist, .early j z next, pool, fl =>
    if awaits air lost j then
      feed (fl j)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then 0
          else hitL hash h txt B i x k s mm air (j :: lost) g st hist next pool fl)
        (hitL hash h txt B i x k s mm air (j :: lost) g st hist next pool fl)
    else if j = i then
      (if z = x then B * (veilSize (((d + v) + c) + (w + w)) w m)^e else 0)
    else hitL hash h txt B i x k s mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm j next, pool, fl =>
    feed (memoFind j mm)
      (fun ok => hitL hash h txt B i x k (step s (.confirm j ok)) mm air lost
        (g.answered toBob s j ok st.cells) st hist (next (gives s j ok)) pool fl)
      (hitL hash h txt B i x k s mm air lost g st hist (next false) pool fl)
  | _, _, _, _, _, _, _, _, _, _, .restartA _, _, _ => 0
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl =>
    hitL hash h txt B i x k (step s .restartB) mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .solo j key tg next, pool, fl =>
    trySolo 0
      (fun rest =>
        hitL hash h txt B i x k (step s (.stray j)) mm air lost g st hist next rest fl)
      (hash k) key tg (look (none, none) j pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) j pool)

/-- The count of a matched late answer to the attempt `i` that is still in flight, under the
assumption that Bob will refuse it. The course of the game is that of `Carry.veilG`, the payoffs
are zero; the treatment of the attempt `i` differs. An early answer to it is compared with the
string `x` (for the real attempt this is its confirmation string). At its delivery, if Alice is
still waiting and the adversary brings her nothing, the count is `hitL` of the state that Bob's
refusal gives, whatever his real answer is. The function does not read the content of the attempt
`i` in flight: only that it exists. -/
def virtL {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat) (x : BitVec c)
    (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Nat
  | _, _, _, _, _, _, _, _, _, _, .done, _, _ => 0
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl =>
    feed (txt j s st)
      (fun y =>
        if !holdsA s n && aliceSends toBob s n then
          virtL hash h txt B i x k s mm air lost g st hist (next (0, 0)) pool fl
        else
          virtL hash h txt B i x k s mm air lost g (stepSend h n y st).2 hist
            (next (stepSend h n y st).1) pool fl)
      (virtL hash h txt B i x k s mm air lost g st hist (next (0, 0)) pool fl)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl =>
    virtL hash h txt B i x k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .start j taps next refused, pool, fl =>
    if mayStart s air j then
      feed (look (none, none) j pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            virtL hash h txt B i x k s mm (j :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
              (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)))
        0
    else virtL hash h txt B i x k s mm air lost g st hist refused pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .land j edits tagEdits echo next absent, pool, fl =>
    if inAir s air j then
      feed (fl j) (fun f =>
        if j = i then
          (if !lost.contains j && (echo false none).isNone then
            hitL hash h txt B i x k (step s (.attempt j false)) ((j, none) :: mm)
              (without j air) (without j lost) (g.tried s j false)
              (vGrow st false false 0 0 none) hist (next false none)
              (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) j pool) false false
                (0 : BitVec (((d + v) + c) + (w + w))) 0)
              (Defer.upd fl j none)
          else 0)
        else
        virtL hash h txt B i x k
          (step s (.attempt j (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)))
          ((j, if (vEcho (lost.contains j) echo
                (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
                (vReply (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
                  (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))).isSome
              then some (vAck (lost.contains j) echo
                (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
                (outOf (combine f.packets))
                (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
              else none) :: mm)
          (without j air) (without j lost)
          (g.tried s j (vAcc hash k (look (none, none) j pool).2 f edits tagEdits))
          (vGrow st
            (vAck (lost.contains j) echo
              (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
            (chunkOf (outOf (combine f.packets)))
            (chunkOf (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
            (vReply (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits))))
          hist
          (next (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
            (vReply (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits))))
          (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) j pool)
            (vAck (lost.contains j) echo
              (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
            (combine f.packets)
            (vTheir hash k (look (none, none) j pool).2 f edits tagEdits))
          (Defer.upd fl j none)) 0
    else virtL hash h txt B i x k s mm air lost g st hist absent pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .early j z next, pool, fl =>
    if awaits air lost j then
      feed (fl j)
        (fun f => if (if j = i then decide (x = z)
              else confTest (d := d) (v := v) z (outOf (combine f.packets))) then 0
          else virtL hash h txt B i x k s mm air (j :: lost) g st hist next pool fl)
        (virtL hash h txt B i x k s mm air (j :: lost) g st hist next pool fl)
    else virtL hash h txt B i x k s mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm j next, pool, fl =>
    feed (memoFind j mm)
      (fun ok => virtL hash h txt B i x k (step s (.confirm j ok)) mm air lost
        (g.answered toBob s j ok st.cells) st hist (next (gives s j ok)) pool fl)
      (virtL hash h txt B i x k s mm air lost g st hist (next false) pool fl)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl =>
    virtL hash h txt B i x k (step s .restartA) mm air air g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl =>
    virtL hash h txt B i x k (step s .restartB) mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .solo j key tg next, pool, fl =>
    trySolo 0
      (fun rest =>
        virtL hash h txt B i x k (step s (.stray j)) mm air lost g st hist next rest fl)
      (hash k) key tg (look (none, none) j pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) j pool)

/-! ### Lists -/

theorem paFind_append (i : Nat) : ∀ (pre post : Pending c),
    paFind i (pre ++ post) = (match paFind i pre with
      | some y => some y
      | none => paFind i post)
  | [], _ => rfl
  | (j, y) :: pre, post => by
    show (if j = i then some y else paFind i (pre ++ post)) =
      (match (if j = i then some y else paFind i pre) with
        | some y => some y
        | none => paFind i post)
    by_cases e : j = i
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e]
      exact paFind_append i pre post

theorem paDrop_append (i : Nat) : ∀ (pre post : Pending c),
    paDrop i (pre ++ post) = paDrop i pre ++ paDrop i post
  | [], _ => rfl
  | (j, y) :: pre, post => by
    show (if j = i then paDrop i (pre ++ post) else (j, y) :: paDrop i (pre ++ post)) =
      (if j = i then paDrop i pre else (j, y) :: paDrop i pre) ++ paDrop i post
    by_cases e : j = i
    · rw [ite_eq_left e, ite_eq_left e]
      exact paDrop_append i pre post
    · rw [ite_eq_right e, ite_eq_right e, paDrop_append i pre post]
      rfl

/-- A list that has no attempt `i` does not change when it is removed. -/
theorem paDrop_none (i : Nat) : ∀ (pa : Pending c), paFind i pa = none → paDrop i pa = pa
  | [], _ => rfl
  | (j, y) :: pa, hn => by
    have hn' : (if j = i then some y else paFind i pa) = none := hn
    show (if j = i then paDrop i pa else (j, y) :: paDrop i pa) = (j, y) :: pa
    by_cases e : j = i
    · rw [ite_eq_left e] at hn'
      exact absurd hn' (fun hh => nomatch hh)
    · rw [ite_eq_right e] at hn'
      rw [ite_eq_right e, paDrop_none i pa hn']

/-- Removing another attempt does not change whether Alice waits for the attempt `i`. -/
theorem paFind_drop (i j : Nat) (hne : j ≠ i) : ∀ (pa : Pending c),
    paFind i (paDrop j pa) = paFind i pa
  | [] => rfl
  | (l, y) :: pa => by
    show paFind i (if l = j then paDrop j pa else (l, y) :: paDrop j pa) =
      (if l = i then some y else paFind i pa)
    by_cases e : l = j
    · rw [ite_eq_left e]
      have ne : ¬ l = i := fun hh => hne (e.symm.trans hh)
      rw [ite_eq_right ne]
      exact paFind_drop i j hne pa
    · rw [ite_eq_right e]
      show (if l = i then some y else paFind i (paDrop j pa)) = _
      rw [paFind_drop i j hne pa]

theorem paDrop_mid (i j : Nat) (x : BitVec c) (hne : j ≠ i) (pre post : Pending c) :
    paDrop j (pre ++ (i, x) :: post) = paDrop j pre ++ (i, x) :: paDrop j post := by
  rw [paDrop_append]
  show paDrop j pre ++ (if i = j then paDrop j post else (i, x) :: paDrop j post) = _
  rw [ite_eq_right (fun hh : i = j => hne hh.symm)]

theorem paFind_mid (i j : Nat) (x : BitVec c) (hne : j ≠ i) (pre post : Pending c) :
    paFind j (pre ++ (i, x) :: post) = paFind j (pre ++ post) := by
  rw [paFind_append, paFind_append]
  show (match paFind j pre with
    | some y => some y
    | none => (if i = j then some x else paFind j post)) = _
  rw [ite_eq_right (fun hh : i = j => hne hh.symm)]

end Hits

/-! ## One wait: the count with it is at most the count without it plus the count of its
match -/

section Split

variable {K : Type} {d v w c m : Nat}

/-- Two lists of waits differ by one entry `(i, x)`; deeper than it there are no entries for the
attempt `i`. -/
def Mid (i : Nat) (x : BitVec c) (pa1 pa2 : Pending c) : Prop :=
  ∃ pre post : Pending c, paFind i post = none ∧ pa1 = pre ++ (i, x) :: post ∧
    pa2 = pre ++ post

theorem mid_land (i : Nat) (x : BitVec c) (pa1 pa2 : Pending c) (hM : Mid i x pa1 pa2)
    (j : Nat) (a l q mt : Bool) (y : BitVec c) :
    Mid i x (paLand j a l q mt y pa1) (paLand j a l q mt y pa2) := by
  obtain ⟨pre, post, hp, e1, e2⟩ := hM
  unfold paLand
  split
  · exact ⟨(j, y) :: pre, post, hp, by rw [e1]; rfl, by rw [e2]; rfl⟩
  · exact ⟨pre, post, hp, e1, e2⟩

theorem mid_find (i : Nat) (x : BitVec c) (pa1 pa2 : Pending c) (hM : Mid i x pa1 pa2)
    (j : Nat) (hj : j ≠ i) : paFind j pa1 = paFind j pa2 := by
  obtain ⟨pre, post, _, e1, e2⟩ := hM
  rw [e1, e2]
  exact paFind_mid i j x hj pre post

theorem mid_drop (i : Nat) (x : BitVec c) (pa1 pa2 : Pending c) (hM : Mid i x pa1 pa2)
    (j : Nat) (hj : j ≠ i) : Mid i x (paDrop j pa1) (paDrop j pa2) := by
  obtain ⟨pre, post, hp, e1, e2⟩ := hM
  refine ⟨paDrop j pre, paDrop j post, ?_, ?_, ?_⟩
  · rw [paFind_drop i j hj post]
    exact hp
  · rw [e1]
    exact paDrop_mid i j x hj pre post
  · rw [e2]
    exact paDrop_append j pre post

theorem paDrop_head (i : Nat) (x : BitVec c) (post : Pending c) :
    paDrop i ((i, x) :: post) = paDrop i post := by
  show (if i = i then paDrop i post else (i, x) :: paDrop i post) = paDrop i post
  rw [ite_eq_left rfl]

theorem paFind_head (i : Nat) (x : BitVec c) (post : Pending c) :
    paFind i ((i, x) :: post) = some x := by
  show (if i = i then some x else paFind i post) = some x
  rw [ite_eq_left rfl]

/-- What the answer step sees for the attempt `i` itself: either it finds the entry `(i, x)`,
the second list has no entry, and after the removal the lists coincide; or both lists contain
the same newer entry, and after the removal the lists coincide. -/
theorem mid_self (i : Nat) (x : BitVec c) (pa1 pa2 : Pending c) (hM : Mid i x pa1 pa2) :
    (paFind i pa1 = some x ∧ paFind i pa2 = none ∧ paDrop i pa1 = pa2) ∨
      (∃ y, paFind i pa1 = some y ∧ paFind i pa2 = some y ∧ paDrop i pa1 = paDrop i pa2) := by
  obtain ⟨pre, post, hp, e1, e2⟩ := hM
  have dr : paDrop i pa1 = paDrop i pa2 := by
    rw [e1, e2, paDrop_append, paDrop_append, paDrop_head]
  cases hpre : paFind i pre with
  | none =>
    refine Or.inl ⟨?_, ?_, ?_⟩
    · rw [e1, paFind_append, hpre]
      exact paFind_head i x post
    · rw [e2, paFind_append, hpre]
      exact hp
    · rw [dr, e2, paDrop_append, paDrop_none i pre hpre, paDrop_none i post hp]
  | some y =>
    refine Or.inr ⟨y, ?_, ?_, dr⟩
    · rw [e1, paFind_append, hpre]
    · rw [e2, paFind_append, hpre]

theorem feed_le_side {α : Type} (o : Option α) (f g : α → Nat) (a b n : Nat)
    (hf : ∀ y, f y ≤ g y + n) (ha : a ≤ b + n) : feed o f a ≤ feed o g b + n := by
  cases o with
  | none => exact ha
  | some y => exact hf y

/-- The count of matched late answers: a game with a late answer in which all payoffs are zero
and a matched late answer is counted in full, `B` per variant of the remaining sendings. -/
def lateHit {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (k : K) {e r q : Nat}
    (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (P : VPlan d v w c m e r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat) : Nat :=
  veilL hash h txt zeroLeaf noCont (lateAll B) k s mm air lost g st hist P pool fl pa mu

/-- The count of matched late answers with an extra wait `(i, x)` is at most the count without
it plus the count of the match for this wait. -/
theorem pend_split (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat) (x : BitVec c)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa1 pa2 : Pending c) (mu : List Nat),
      Mid i x pa1 pa2 →
      lateHit hash h txt B k s mm air lost g st hist P pool fl pa1 mu ≤
        lateHit hash h txt B k s mm air lost g st hist P pool fl pa2 mu +
          hitL hash h txt B i x k s mm air lost g st hist P pool fl
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa1, pa2, mu, hM => by
    simp only [lateHit, veilL, hitL]
    refine feed_le_add _ _ _ _ _ _ _ (fun y => ?_)
      (pend_split hash h txt B i x k (next (0, 0)) s mm air lost g st hist pool fl pa1 pa2
        mu hM)
    split
    · exact pend_split hash h txt B i x k (next (0, 0)) s mm air lost g st hist pool fl pa1
        pa2 mu hM
    · exact pend_split hash h txt B i x k _ s mm air lost g _ hist pool fl pa1 pa2 mu hM
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa1, pa2, mu, hM => by
    simp only [lateHit, veilL, hitL]
    exact pend_split hash h txt B i x k _ s mm air lost g _ _ pool fl pa1 pa2 mu hM
  | _, _, _, .start j taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa1, pa2, mu,
      hM => by
    simp only [lateHit, veilL, hitL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact pend_split hash h txt B i x k _ s mm (j :: air) lost g st hist _ _ pa1 pa2 _ hM
    · exact pend_split hash h txt B i x k refused s mm air lost g st hist pool fl pa1 pa2 mu
        hM
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool, fl,
      pa1, pa2, mu, hM => by
    simp only [lateHit, veilL, hitL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact pend_split hash h txt B i x k _ _ _ _ _ _ _ hist _ _ _ _ _
        (mid_land i x pa1 pa2 hM j _ _ _ _ _)
    · exact pend_split hash h txt B i x k absent s mm air lost g st hist pool fl pa1 pa2 mu
        hM
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl, pa1, pa2, mu, hM => by
    simp only [lateHit, veilL, hitL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (pend_split hash h txt B i x k next s mm air (j :: lost) g st hist pool fl pa1 pa2
          mu hM)
      split
      · exact Nat.zero_le _
      · exact pend_split hash h txt B i x k next s mm air (j :: lost) g st hist pool fl pa1
          pa2 mu hM
    · by_cases hj : j = i
      · rw [ite_eq_left hj]
        rw [hj]
        rcases mid_self i x pa1 pa2 hM with ⟨f1, f2, dr⟩ | ⟨y, f1, f2, dr⟩
        · rw [f1, f2]
          show (if z = x then _ else _) ≤ _ + (if z = x then _ else _)
          split
          · exact Nat.le_add_left _ _
          · rw [dr]
            exact Nat.le_add_right _ _
        · rw [f1, f2]
          show (if z = y then _ else _) ≤ (if z = y then _ else _) + _
          split
          · exact Nat.le_add_right _ _
          · rw [dr]
            exact Nat.le_add_right _ _
      · rw [ite_eq_right hj, mid_find i x pa1 pa2 hM j hj]
        refine feed_le_side _ _ _ _ _ _ (fun y => ?_)
          (pend_split hash h txt B i x k next s mm air lost g st hist pool fl pa1 pa2 mu hM)
        split
        · exact Nat.le_add_right _ _
        · exact pend_split hash h txt B i x k next s mm air lost g st hist pool fl _ _ mu
            (mid_drop i x pa1 pa2 hM j hj)
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl, pa1, pa2, mu, hM => by
    simp only [lateHit, veilL, hitL]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => pend_split hash h txt B i x k _ _ mm air lost _ st hist pool fl pa1 pa2 mu
        hM)
      (pend_split hash h txt B i x k (next false) s mm air lost g st hist pool fl pa1 pa2 mu
        hM)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa1, pa2, mu, hM => by
    simp only [lateHit, veilL, hitL]
    exact Nat.le_add_right _ _
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa1, pa2, mu, hM => by
    simp only [lateHit, veilL, hitL]
    exact pend_split hash h txt B i x k next _ mm air lost g st hist pool fl pa1 pa2 mu hM
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa1, pa2, mu, hM => by
    simp only [lateHit, veilL, hitL]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)
      (fun rest => pend_split hash h txt B i x k next _ mm air lost g st hist rest fl pa1
        pa2 mu hM)

end Split

/-! ## An attempt in flight: the count with and without its future wait -/

section Air

variable {K : Type} {d v w c m : Nat}

theorem without_head (i : Nat) (l : List Nat) : without i (i :: l) = without i l := by
  simp [without]

theorem without_cons_ne (i j : Nat) (l : List Nat) (hne : i ≠ j) :
    without j (i :: l) = i :: without j l := by
  simp [without, hne]

theorem contains_head (i : Nat) (l : List Nat) : (i :: l).contains i = true := by
  simp

theorem contains_cons_ne (i j : Nat) (l : List Nat) (hne : j ≠ i) :
    (i :: l).contains j = l.contains j := by
  simp [hne]

theorem without_keeps_out (i j : Nat) (l : List Nat) (hc : l.contains i = false) :
    (without j l).contains i = false := by
  cases hw : (without j l).contains i with
  | false => rfl
  | true =>
    have mem : i ∈ without j l := List.contains_iff_mem.mp hw
    have mem' : i ∈ l := (List.mem_filter.mp mem).1
    rw [List.contains_iff_mem.mpr mem'] at hc
    exact absurd hc (fun hh => nomatch hh)

theorem paLand_muted (j : Nat) (a l q : Bool) (y : BitVec c) (pa : Pending c) :
    paLand j a l q true y pa = pa := by
  cases a <;> cases l <;> cases q <;> rfl

/-- Delivery without a prohibition: either Bob refused, Alice waited, the adversary brought
nothing, and the wait appeared; or the list is as before. -/
theorem paLand_split (j : Nat) (a l q : Bool) (y : BitVec c) (pa : Pending c) :
    (a = false ∧ l = false ∧ q = true ∧ paLand j a l q false y pa = (j, y) :: pa) ∨
      paLand j a l q false y pa = pa := by
  cases a <;> cases l <;> cases q
  · exact Or.inr rfl
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem paFind_land (i j : Nat) (hne : j ≠ i) (a l q mt : Bool) (y : BitVec c)
    (pa : Pending c) (hp : paFind i pa = none) : paFind i (paLand j a l q mt y pa) = none := by
  unfold paLand
  split
  · show (if j = i then some y else paFind i pa) = none
    rw [ite_eq_right hne]
    exact hp
  · exact hp

theorem paFind_drop_none (i j : Nat) : ∀ (pa : Pending c), paFind i pa = none →
    paFind i (paDrop j pa) = none
  | [], _ => rfl
  | (l, y) :: pa, hp => by
    have hp' : (if l = i then some y else paFind i pa) = none := hp
    by_cases e : l = i
    · rw [ite_eq_left e] at hp'
      exact absurd hp' (fun hh => nomatch hh)
    · rw [ite_eq_right e] at hp'
      show paFind i (if l = j then paDrop j pa else (l, y) :: paDrop j pa) = none
      by_cases e2 : l = j
      · rw [ite_eq_left e2]
        exact paFind_drop_none i j pa hp'
      · rw [ite_eq_right e2]
        show (if l = i then some y else paFind i (paDrop j pa)) = none
        rw [ite_eq_right e]
        exact paFind_drop_none i j pa hp'

theorem vReply_false (b : BitVec ((d + v) + c)) : vReply false b = none := rfl

theorem vEcho_quiet (echo : Bool → Option (BitVec c) → Option (BitVec c))
    (hq : (echo false none).isNone = true) : vEcho false echo false none = none := by
  show echo false none = none
  cases he : echo false none with
  | none => rfl
  | some y =>
    rw [he] at hq
    exact absurd hq (fun hh => nomatch hh)

theorem vAck_quiet (echo : Bool → Option (BitVec c) → Option (BitVec c))
    (hq : (echo false none).isNone = true) (a b : BitVec ((d + v) + c)) :
    vAck false echo false a b = false := by
  show decide (vEcho false echo false (vReply false b) = some (confOf a)) = false
  rw [vReply_false, vEcho_quiet echo hq]
  rfl

/-- The attempt `i` is in flight, a wait for it is not prohibited. The count of matched late
answers is at most the count of the game in which the wait for this attempt is prohibited, plus
the count `virtL`: what its wait would give if Bob refuses it. Conditions: the confirmation
string of the attempt in flight is `x`; there is no wait for `i` in the list. In the table of
attempts of the function `virtL` an arbitrary attempt `f0` stands at the place `i`: `virtL` does
not read its content. -/
theorem air_split (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat) (x : BitVec c)
    (f0 : VFlight (((d + v) + c) + (w + w)) w m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat),
      mu.contains i = false → paFind i pa = none →
      (∃ f, fl i = some f ∧ confOf (d := d) (v := v) (outOf (combine f.packets)) = x) →
      lateHit hash h txt B k s mm air lost g st hist P pool fl pa mu ≤
        lateHit hash h txt B k s mm air lost g st hist P pool fl pa (i :: mu) +
          virtL hash h txt B i x k s mm air lost g st hist P pool (Defer.upd fl i (some f0))
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, hmu, hpa, hfl => by
    simp only [lateHit, veilL, virtL]
    refine feed_le_add _ _ _ _ _ _ _ (fun y => ?_)
      (air_split hash h txt B i x f0 k (next (0, 0)) s mm air lost g st hist pool fl pa mu
        hmu hpa hfl)
    split
    · exact air_split hash h txt B i x f0 k (next (0, 0)) s mm air lost g st hist pool fl pa
        mu hmu hpa hfl
    · exact air_split hash h txt B i x f0 k _ s mm air lost g _ hist pool fl pa mu hmu hpa
        hfl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, hmu, hpa,
      hfl => by
    simp only [lateHit, veilL, virtL]
    exact air_split hash h txt B i x f0 k _ s mm air lost g _ _ pool fl pa mu hmu hpa hfl
  | _, _, _, .start j taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, hmu,
      hpa, hfl => by
    simp only [lateHit, veilL, virtL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      by_cases hj : j = i
      · rw [hj, without_head]
        exact Nat.le_add_right _ _
      · rw [without_cons_ne i j mu (fun hh => hj hh.symm),
          Defer.upd_comm fl i j (some f0) _ (fun hh => hj hh.symm)]
        refine air_split hash h txt B i x f0 k _ s mm (j :: air) lost g st hist _ _ pa _
          (without_keeps_out i j mu hmu) hpa ?_
        rw [Defer.upd_other fl j i _ (fun hh => hj hh.symm)]
        exact hfl
    · exact air_split hash h txt B i x f0 k refused s mm air lost g st hist pool fl pa mu
        hmu hpa hfl
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool, fl,
      pa, mu, hmu, hpa, hfl => by
    simp only [lateHit, veilL, virtL]
    split
    · by_cases hj : j = i
      · obtain ⟨f, hf, hx⟩ := hfl
        rw [hj, Defer.upd_same, hf]
        simp only [feed]
        rw [ite_eq_left True.intro, contains_head, hmu, paLand_muted, without_head]
        rcases paLand_split i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
          (lost.contains i) (echo false none).isNone
          (confOf (d := d) (v := v) (outOf (combine f.packets))) pa with ⟨hA, hL, hQ, hP⟩ | hP
        · rw [hP]
          refine Nat.le_trans (pend_split hash h txt B i
            (confOf (d := d) (v := v) (outOf (combine f.packets))) k _ _ _ _ _ _ _ hist _ _ _
            pa _ ⟨[], pa, hpa, rfl, rfl⟩) ?_
          refine Nat.add_le_add (Nat.le_refl _) (Nat.le_of_eq ?_)
          rw [ite_eq_left (show (!lost.contains i && (echo false none).isNone) = true by
            rw [hL, hQ]; rfl)]
          rw [hA, hx, hL, vReply_false, vEcho_quiet echo hQ, Defer.upd_idem]
          simp only [vAck_quiet echo hQ]
          rfl
        · rw [hP]
          exact Nat.le_add_right _ _
      · rw [Defer.upd_other fl i j _ hj]
        refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
        rw [ite_eq_right hj, contains_cons_ne i j mu hj,
          without_cons_ne i j mu (fun hh => hj hh.symm),
          Defer.upd_comm fl i j (some f0) none (fun hh => hj hh.symm)]
        refine air_split hash h txt B i x f0 k _ _ _ _ _ _ _ hist _ _ _ _
          (without_keeps_out i j mu hmu) (paFind_land i j hj _ _ _ _ _ pa hpa) ?_
        rw [Defer.upd_other fl j i none (fun hh => hj hh.symm)]
        exact hfl
    · exact air_split hash h txt B i x f0 k absent s mm air lost g st hist pool fl pa mu hmu
        hpa hfl
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, hmu, hpa,
      hfl => by
    simp only [lateHit, veilL, virtL]
    split
    · by_cases hj : j = i
      · obtain ⟨f, hf, hx⟩ := hfl
        rw [hj, Defer.upd_same, hf]
        simp only [feed]
        rw [ite_eq_left True.intro]
        have same : confTest (d := d) (v := v) z (outOf (combine f.packets)) = decide (x = z) := by
          show decide (confOf (outOf (combine f.packets)) = z) = decide (x = z)
          rw [hx]
        rw [same]
        split
        · exact Nat.zero_le _
        · exact air_split hash h txt B i x f0 k next s mm air (i :: lost) g st hist pool fl
            pa mu hmu hpa ⟨f, hf, hx⟩
      · rw [Defer.upd_other fl i j _ hj]
        refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
          (air_split hash h txt B i x f0 k next s mm air (j :: lost) g st hist pool fl pa mu
            hmu hpa hfl)
        rw [ite_eq_right hj]
        split
        · exact Nat.zero_le _
        · exact air_split hash h txt B i x f0 k next s mm air (j :: lost) g st hist pool fl
            pa mu hmu hpa hfl
    · refine feed_le_side _ _ _ _ _ _ (fun y => ?_)
        (air_split hash h txt B i x f0 k next s mm air lost g st hist pool fl pa mu hmu hpa
          hfl)
      split
      · exact Nat.le_add_right _ _
      · exact air_split hash h txt B i x f0 k next s mm air lost g st hist pool fl _ mu hmu
          (paFind_drop_none i j pa hpa) hfl
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, hmu, hpa,
      hfl => by
    simp only [lateHit, veilL, virtL]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => air_split hash h txt B i x f0 k _ _ mm air lost _ st hist pool fl pa mu hmu
        hpa hfl)
      (air_split hash h txt B i x f0 k (next false) s mm air lost g st hist pool fl pa mu
        hmu hpa hfl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, hmu, hpa,
      hfl => by
    simp only [lateHit, veilL, virtL]
    exact air_split hash h txt B i x f0 k next _ mm air air g st hist pool fl [] mu hmu rfl
      hfl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, hmu, hpa,
      hfl => by
    simp only [lateHit, veilL, virtL]
    exact air_split hash h txt B i x f0 k next _ mm air lost g st hist pool fl pa mu hmu hpa
      hfl
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, hmu, hpa,
      hfl => by
    simp only [lateHit, veilL, virtL]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)
      (fun rest => air_split hash h txt B i x f0 k next _ mm air lost g st hist rest fl pa
        mu hmu hpa hfl)

end Air

/-! ## Sum over all values of the confirmation string -/

section Sums

variable {K : Type} {d v w c m : Nat}

theorem mass_feed {X α : Type} (xs : List X) (o : Option α) (F : X → α → Nat) (A : X → Nat) :
    mass xs (fun x => feed o (F x) (A x)) =
      feed o (fun y => mass xs (fun x => F x y)) (mass xs A) := by
  cases o with
  | none => rfl
  | some y => rfl

theorem mass_ite {X : Type} (xs : List X) (p : Prop) [Decidable p] (f g : X → Nat) :
    mass xs (fun x => if p then f x else g x) = if p then mass xs f else mass xs g := by
  split
  · rfl
  · rfl

theorem mass_solo {X : Type} {g w : Nat} (xs : List X) (a : X → Nat)
    (F : X → List (MCell w) → Nat) (hf : BitVec (g + (w + w)) → BitVec w)
    (key : BitVec (g + (w + w))) (tg : BitVec w) (ob : Option (BitVec w))
    (rest : List (MCell w)) :
    mass xs (fun x => trySolo (a x) (F x) hf key tg ob rest) =
      trySolo (mass xs a) (fun rs => mass xs (fun x => F x rs)) hf key tg ob rest := by
  cases ob with
  | none => rfl
  | some bb =>
    show mass xs (fun x => if tag hf bb key = tg then a x else F x rest) =
      (if tag hf bb key = tg then mass xs a else mass xs (fun x => F x rest))
    exact mass_ite xs _ _ _

theorem mass_zero {X : Type} (xs : List X) : mass xs (fun _ => 0) = 0 := by
  rw [mass_const, Nat.mul_zero]

/-- The string `z` equals exactly one value `x`. -/
theorem mass_one_hit (z : BitVec c) (W : Nat) :
    mass (words c) (fun x => if z = x then W else 0) = W := by
  have flip : ∀ x : BitVec c, (if z = x then W else 0) = (if x = z then W else 0) := by
    intro x
    by_cases e : x = z
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e e'.symm)]
  rw [mass_congr _ flip]
  exact mass_pick z (fun _ => W)

/-- The sum of the counts `hitL` over all values of the string `x` is at most the number of all
variants multiplied by `B`: on every path the first late answer to the attempt `i` matches at
most one value. -/
theorem hit_sum (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      mass (words c) (fun x => hitL hash h txt B i x k s mm air lost g st hist P pool fl) ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e
  | _, _, _, .done, _, _, _, _, _, _, _, _, _ => by
    simp only [hitL]
    rw [mass_zero]
    exact Nat.zero_le _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [hitL]
    rw [mass_feed]
    refine feed_le _ _ _ _ (fun y => ?_)
      (hit_sum hash h txt B i k (next (0, 0)) s mm air lost g st hist pool fl)
    rw [mass_ite]
    split
    · exact hit_sum hash h txt B i k (next (0, 0)) s mm air lost g st hist pool fl
    · exact hit_sum hash h txt B i k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [hitL]
    exact hit_sum hash h txt B i k _ s mm air lost g _ _ pool fl
  | _, _, _, .start (e := e) j taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [hitL]
    rw [mass_ite]
    split
    · rw [mass_feed]
      refine feed_le _ _ _ _ (fun a => ?_) (by rw [mass_zero]; exact Nat.zero_le _)
      refine Nat.le_trans (Nat.le_of_eq (mass_swap _ _ _)) ?_
      refine Nat.le_trans (mass_mono _ (fun P =>
        Nat.le_trans (Nat.le_of_eq (mass_swap _ _ _)) (mass_mono _ (fun sm =>
          hit_sum hash h txt B i k _ s mm (j :: air) lost g st hist _ _)))) ?_
      rw [mass_const, mass_const, WC.tapes_length, WC.tapes_length, WC.words_length,
        WC.words_length]
      show (2^(((d + v) + c) + (w + w)))^(m+1) * ((2^w)^m *
          (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)) ≤
        B * ((veilSize (((d + v) + c) + (w + w)) w m)^e *
          ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^m))
      exact Nat.le_of_eq (by ac_rfl)
    · exact hit_sum hash h txt B i k refused s mm air lost g st hist pool fl
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [hitL]
    rw [mass_ite]
    split
    · rw [mass_feed]
      refine feed_le _ _ _ _ (fun f => ?_) (by rw [mass_zero]; exact Nat.zero_le _)
      exact hit_sum hash h txt B i k _ _ _ _ _ _ _ hist _ _
    · exact hit_sum hash h txt B i k absent s mm air lost g st hist pool fl
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [hitL]
    rw [mass_ite]
    split
    · rw [mass_feed]
      refine feed_le _ _ _ _ (fun f => ?_)
        (hit_sum hash h txt B i k next s mm air (j :: lost) g st hist pool fl)
      rw [mass_ite]
      split
      · rw [mass_zero]
        exact Nat.zero_le _
      · exact hit_sum hash h txt B i k next s mm air (j :: lost) g st hist pool fl
    · rw [mass_ite]
      split
      · rw [mass_one_hit]
        exact Nat.le_refl _
      · exact hit_sum hash h txt B i k next s mm air lost g st hist pool fl
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [hitL]
    rw [mass_feed]
    exact feed_le _ _ _ _
      (fun ok => hit_sum hash h txt B i k _ _ mm air lost _ st hist pool fl)
      (hit_sum hash h txt B i k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, _, _, _, _, _, _, _, _, _ => by
    simp only [hitL]
    rw [mass_zero]
    exact Nat.zero_le _
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [hitL]
    exact hit_sum hash h txt B i k next _ mm air lost g st hist pool fl
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [hitL]
    rw [mass_solo]
    exact trySolo_le _ _ _ _ _ _ _ _ (by rw [mass_zero]; exact Nat.zero_le _)
      (fun rest => hit_sum hash h txt B i k next _ mm air lost g st hist rest fl)

/-- The same for an attempt that is still in flight: the sum of the counts `virtL` over all
values of the string `x` is at most the number of all variants multiplied by `B`. -/
theorem virt_sum (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      mass (words c) (fun x => virtL hash h txt B i x k s mm air lost g st hist P pool fl) ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e
  | _, _, _, .done, _, _, _, _, _, _, _, _, _ => by
    simp only [virtL]
    rw [mass_zero]
    exact Nat.zero_le _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtL]
    rw [mass_feed]
    refine feed_le _ _ _ _ (fun y => ?_)
      (virt_sum hash h txt B i k (next (0, 0)) s mm air lost g st hist pool fl)
    rw [mass_ite]
    split
    · exact virt_sum hash h txt B i k (next (0, 0)) s mm air lost g st hist pool fl
    · exact virt_sum hash h txt B i k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtL]
    exact virt_sum hash h txt B i k _ s mm air lost g _ _ pool fl
  | _, _, _, .start (e := e) j taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtL]
    rw [mass_ite]
    split
    · rw [mass_feed]
      refine feed_le _ _ _ _ (fun a => ?_) (by rw [mass_zero]; exact Nat.zero_le _)
      refine Nat.le_trans (Nat.le_of_eq (mass_swap _ _ _)) ?_
      refine Nat.le_trans (mass_mono _ (fun P =>
        Nat.le_trans (Nat.le_of_eq (mass_swap _ _ _)) (mass_mono _ (fun sm =>
          virt_sum hash h txt B i k _ s mm (j :: air) lost g st hist _ _)))) ?_
      rw [mass_const, mass_const, WC.tapes_length, WC.tapes_length, WC.words_length,
        WC.words_length]
      show (2^(((d + v) + c) + (w + w)))^(m+1) * ((2^w)^m *
          (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)) ≤
        B * ((veilSize (((d + v) + c) + (w + w)) w m)^e *
          ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^m))
      exact Nat.le_of_eq (by ac_rfl)
    · exact virt_sum hash h txt B i k refused s mm air lost g st hist pool fl
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [virtL]
    rw [mass_ite]
    split
    · rw [mass_feed]
      refine feed_le _ _ _ _ (fun f => ?_) (by rw [mass_zero]; exact Nat.zero_le _)
      rw [mass_ite]
      split
      · rw [mass_ite]
        split
        · exact hit_sum hash h txt B i k _ _ _ _ _ _ _ hist _ _
        · rw [mass_zero]
          exact Nat.zero_le _
      · exact virt_sum hash h txt B i k _ _ _ _ _ _ _ hist _ _
    · exact virt_sum hash h txt B i k absent s mm air lost g st hist pool fl
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtL]
    rw [mass_ite]
    split
    · rw [mass_feed]
      refine feed_le _ _ _ _ (fun f => ?_)
        (virt_sum hash h txt B i k next s mm air (j :: lost) g st hist pool fl)
      refine Nat.le_trans (mass_mono _ (fun x => ?_))
        (virt_sum hash h txt B i k next s mm air (j :: lost) g st hist pool fl)
      split
      · split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      · split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
    · exact virt_sum hash h txt B i k next s mm air lost g st hist pool fl
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtL]
    rw [mass_feed]
    exact feed_le _ _ _ _
      (fun ok => virt_sum hash h txt B i k _ _ mm air lost _ st hist pool fl)
      (virt_sum hash h txt B i k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtL]
    exact virt_sum hash h txt B i k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtL]
    exact virt_sum hash h txt B i k next _ mm air lost g st hist pool fl
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtL]
    rw [mass_solo]
    exact trySolo_le _ _ _ _ _ _ _ _ (by rw [mass_zero]; exact Nat.zero_le _)
      (fun rest => virt_sum hash h txt B i k next _ mm air lost g st hist rest fl)

end Sums

/-! ## The confirmation string does not depend on what was read in flight: the count of the
sending step -/

section Average

variable {L : Nat}

/-- The shift of the first unread packet is a permutation of the lists of packets. -/
theorem mass_bump : ∀ {n : Nat} (taps : Tape Bool n) (δ : BitVec L)
    (H : Tape (BitVec L) n → Nat),
    mass (tapes (words L) n) (fun P => H (bump taps δ P)) = mass (tapes (words L) n) H
  | 0, .nil, _, H => by
    rw [mass_tapes_zero, mass_tapes_zero]
    rfl
  | n+1, .cons true taps, δ, H => by
    rw [mass_tapes, mass_tapes (words L) n H]
    apply mass_congr
    intro x
    exact mass_bump taps δ (fun T => H (.cons x T))
  | n+1, .cons false taps, δ, H => by
    rw [mass_tapes, mass_tapes (words L) n H]
    have e : ∀ x : BitVec L, mass (tapes (words L) n)
        (fun xs => H (bump (.cons false taps) δ (.cons x xs))) =
        (fun y => mass (tapes (words L) n) (fun xs => H (.cons y xs))) (δ ^^^ x) := by
      intro x
      show mass (tapes (words L) n) (fun xs => H (.cons (x ^^^ δ) xs)) =
        mass (tapes (words L) n) (fun xs => H (.cons (δ ^^^ x) xs))
      rw [BitVec.xor_comm x δ]
    rw [mass_congr _ e]
    exact xor_mass δ (fun y => mass (tapes (words L) n) (fun xs => H (.cons y xs)))

/-- The sum over lists of packets of a quantity depending on what was read and on the round
key: the key can be replaced by any other. At least one channel must be unread. -/
theorem key_avg {n : Nat} (taps : Tape Bool n) (lt : tapped taps < n)
    (G : Tape (Option (BitVec L)) n → BitVec L → Nat) :
    2^L * mass (tapes (words L) n) (fun P => G (observe taps P) (combine P)) =
      mass (tapes (words L) n) (fun P => mass (words L) (fun δ => G (observe taps P) δ)) := by
  have sh : ∀ δ : BitVec L,
      mass (tapes (words L) n) (fun P => G (observe taps P) (combine P ^^^ δ)) =
        mass (tapes (words L) n) (fun P => G (observe taps P) (combine P)) := by
    intro δ
    refine Eq.trans (mass_congr _ (fun P => ?_))
      (mass_bump taps δ (fun P => G (observe taps P) (combine P)))
    show G (observe taps P) (combine P ^^^ δ) =
      G (observe taps (bump taps δ P)) (combine (bump taps δ P))
    rw [observe_bump, combine_bump taps δ P lt]
  have c1 : 2^L * mass (tapes (words L) n) (fun P => G (observe taps P) (combine P)) =
      mass (words L) (fun δ =>
        mass (tapes (words L) n) (fun P => G (observe taps P) (combine P ^^^ δ))) := by
    rw [mass_congr _ sh, mass_const, WC.words_length]
  rw [c1, mass_swap]
  apply mass_congr
  intro P
  exact xor_mass (combine P) (fun δ => G (observe taps P) δ)

/-- The sum over the masks of the tag split, of a quantity depending on the shares read, does
not depend on the tag. -/
theorem tags_avg {w m : Nat} (taps : Tape Bool (m+1)) (lt : tapped taps < m + 1) (t : BitVec w)
    (Ψ : Tape (Option (BitVec w)) (m+1) → Nat) :
    2^w * mass (tapes (words w) m) (fun sm => Ψ (observe taps (split t sm))) =
      mass (tapes (words w) (m+1)) (fun τ => Ψ (observe taps τ)) :=
  (mass_tags taps t (fun T => Ψ (observe taps T)) lt).symm.trans
    (mass_congr _ (fun τ => congrArg Ψ (observe_bump taps _ τ)))

theorem mass_outOf {g w : Nat} (G : BitVec g → Nat) :
    mass (words (g + w)) (fun key => G (outOf key)) = 2^w * mass (words g) G := by
  have e : ∀ o : BitVec g, mass (words w) (fun p => G (outOf (KeyGrowth.joinKey o p))) =
      2^w * G o := by
    intro o
    rw [mass_congr _ (fun p => congrArg G (KeyGrowth.outOf_joinKey o p)), mass_const,
      WC.words_length]
  rw [KeyGrowth.mass_split, mass_congr _ e, mass_scale_left]

theorem mass_padOf {g w : Nat} (G : BitVec w → Nat) :
    mass (words (g + w)) (fun key => G (padOf key)) = 2^g * mass (words w) G := by
  have e : ∀ o : BitVec g, mass (words w) (fun p => G (padOf (KeyGrowth.joinKey o p))) =
      mass (words w) G := by
    intro o
    exact mass_congr _ (fun p => congrArg G (KeyGrowth.padOf_joinKey o p))
  rw [KeyGrowth.mass_split, mass_congr _ e, mass_const, WC.words_length]

theorem avg_arith (A D C E Lp S X Bnd m : Nat) (hA : 0 < A) (hD : 0 < D) (hE : 0 < E)
    (hL : Lp = D * C * E)
    (hh : A * (Lp * S) ≤ X * A^(m+1) * (E * (D * Bnd))) : C * S ≤ X * A^m * Bnd := by
  subst hL
  have h' : (A * D * E) * (C * S) ≤ (A * D * E) * (X * A^m * Bnd) := by
    have l : (A * D * E) * (C * S) = A * (D * C * E * S) := by ac_rfl
    have r : X * A^(m+1) * (E * (D * Bnd)) = (A * D * E) * (X * A^m * Bnd) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [l, ← r]
    exact hh
  exact Nat.le_of_mul_le_mul_left h' (Nat.mul_pos (Nat.mul_pos hA hD) hE)

end Average

section StartAvg

variable {d v w c m : Nat}

/-- The sum over all round keys of the confirmation string. -/
theorem mass_conf (G : BitVec c → Nat) :
    mass (words (((d + v) + c) + (w + w)))
        (fun key => G (confOf (d := d) (v := v) (outOf key))) =
      2^(w + w) * (2^(d + v) * mass (words c) G) := by
  rw [mass_outOf (fun out => G (confOf (d := d) (v := v) out))]
  show 2^(w + w) * mass (words ((d + v) + c)) (fun out => G (padOf out)) = _
  rw [mass_padOf]

/-- The count of the sending step for a quantity that depends on the randomness of the attempt
only through what was read in flight and through the confirmation string. If for every reading
the sum of the quantity over all values of the string is at most `Bnd`, then the sum over all the
randomness of the attempt, multiplied by `2^c`, is at most the number of variants of the attempt
multiplied by `Bnd`: the confirmation string does not depend on what was read. At least one
channel must be unread. -/
theorem start_avg (taps : Tape Bool (m+1)) (open_ : tapped taps ≤ m)
    (tg : BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (Φ : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1) →
      Tape (Option (BitVec w)) (m+1) → BitVec c → Nat) (Bnd : Nat)
    (hΦ : ∀ o1 o2, mass (words c) (fun x => Φ o1 o2 x) ≤ Bnd) :
    2^c * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          Φ (observe taps P) (observe taps (split (tg (combine P)) sm))
            (confOf (d := d) (v := v) (outOf (combine P))))) ≤
      veilSize (((d + v) + c) + (w + w)) w m * Bnd := by
  have lt : tapped taps < m + 1 := Nat.lt_succ_of_le open_
  -- tag shares
  have sA : 2^w * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          Φ (observe taps P) (observe taps (split (tg (combine P)) sm))
            (confOf (d := d) (v := v) (outOf (combine P))))) =
      mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        (fun o1 κ => mass (tapes (words w) (m+1)) (fun τ =>
          Φ o1 (observe taps τ) (confOf (d := d) (v := v) (outOf κ))))
          (observe taps P) (combine P)) := by
    rw [← mass_scale_left]
    apply mass_congr
    intro P
    exact tags_avg taps lt (tg (combine P))
      (fun o2 => Φ (observe taps P) o2 (confOf (d := d) (v := v) (outOf (combine P))))
  -- round key
  have sB := key_avg taps lt (fun o1 κ => mass (tapes (words w) (m+1)) (fun τ =>
    Φ o1 (observe taps τ) (confOf (d := d) (v := v) (outOf κ))))
  -- confirmation string
  have sC : ∀ P : Tape (BitVec (((d + v) + c) + (w + w))) (m+1),
      mass (words (((d + v) + c) + (w + w))) (fun δ =>
        mass (tapes (words w) (m+1)) (fun τ =>
          Φ (observe taps P) (observe taps τ) (confOf (d := d) (v := v) (outOf δ)))) ≤
        (2^w)^(m+1) * (2^(w + w) * (2^(d + v) * Bnd)) := by
    intro P
    rw [mass_swap]
    refine Nat.le_trans (mass_mono (g := fun _ => 2^(w + w) * (2^(d + v) * Bnd)) _
      (fun τ => ?_)) (Nat.le_of_eq ?_)
    · show mass (words (((d + v) + c) + (w + w))) (fun δ =>
          (fun x => Φ (observe taps P) (observe taps τ) x)
            (confOf (d := d) (v := v) (outOf δ))) ≤ 2^(w + w) * (2^(d + v) * Bnd)
      rw [mass_conf (fun x => Φ (observe taps P) (observe taps τ) x)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hΦ _ _))
    · rw [mass_const, WC.tapes_length, WC.words_length]
  have total : 2^w * (2^(((d + v) + c) + (w + w)) *
      mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          Φ (observe taps P) (observe taps (split (tg (combine P)) sm))
            (confOf (d := d) (v := v) (outOf (combine P)))))) ≤
      (2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1) * (2^(w + w) * (2^(d + v) * Bnd)) := by
    have swap : 2^w * (2^(((d + v) + c) + (w + w)) *
        mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
          mass (tapes (words w) m) (fun sm =>
            Φ (observe taps P) (observe taps (split (tg (combine P)) sm))
              (confOf (d := d) (v := v) (outOf (combine P)))))) =
        2^(((d + v) + c) + (w + w)) * (2^w *
          mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            mass (tapes (words w) m) (fun sm =>
              Φ (observe taps P) (observe taps (split (tg (combine P)) sm))
                (confOf (d := d) (v := v) (outOf (combine P)))))) := by ac_rfl
    rw [swap, sA, sB]
    refine Nat.le_trans (mass_mono _ sC) (Nat.le_of_eq ?_)
    rw [mass_const, WC.tapes_length, WC.words_length]
    ac_rfl
  have hL : 2^(((d + v) + c) + (w + w)) = 2^(d + v) * 2^c * 2^(w + w) := by
    rw [Nat.pow_add, Nat.pow_add]
  exact avg_arith (2^w) (2^(d + v)) (2^c) (2^(w + w)) (2^(((d + v) + c) + (w + w))) _
    ((2^(((d + v) + c) + (w + w)))^(m+1)) Bnd m (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    (Nat.two_pow_pos _) hL total

end StartAvg

/-! ## The estimate of the count of matched late answers -/

section Potential

/-- The number of mask places with numbers below `n` under which there is no attempt in
flight. -/
def free : Nat → List Nat → Nat
  | 0, _ => 0
  | n+1, air => free n air + (if air.contains n then 0 else 1)

/-- The number of Alice's mask places under which there is no attempt in flight, in any state:
spare, spent, waiting, empty. This is an upper bound on the stock of sendings: each sending that
takes place occupies one such place (`pot_start`). -/
def pot (s : Sys) (air : List Nat) : Nat := free s.alice.masks.length air

theorem free_nil : ∀ n : Nat, free n [] = n
  | 0 => rfl
  | n+1 => by
    show free n [] + 1 = n + 1
    rw [free_nil n]

theorem free_cons_le (j : Nat) : ∀ (n : Nat) (air : List Nat), free n (j :: air) ≤ free n air
  | 0, _ => Nat.le_refl 0
  | n+1, air => by
    show free n (j :: air) + (if (j :: air).contains n then 0 else 1) ≤
      free n air + (if air.contains n then 0 else 1)
    refine Nat.add_le_add (free_cons_le j n air) ?_
    cases hc : air.contains n with
    | true =>
      have h1 : (j :: air).contains n = true := by rw [List.contains_cons, hc, Bool.or_true]
      rw [h1]
      exact Nat.le_refl _
    | false =>
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _

theorem free_start : ∀ (n j : Nat) (air : List Nat), j < n → air.contains j = false →
    free n (j :: air) + 1 ≤ free n air
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n+1, j, air, hj, ha => by
    show free n (j :: air) + (if (j :: air).contains n then 0 else 1) + 1 ≤
      free n air + (if air.contains n then 0 else 1)
    by_cases e : j = n
    · rw [e] at ha
      rw [e, contains_head, ha]
      show free n (n :: air) + 0 + 1 ≤ free n air + 1
      have := free_cons_le n n air
      omega
    · have hlt : j < n := by omega
      rw [contains_cons_ne j n air (fun hh => e hh.symm)]
      have := free_start n j air hlt ha
      omega

theorem without_same (j n : Nat) (air : List Nat) (hne : n ≠ j) :
    (without j air).contains n = air.contains n := by
  cases hc : air.contains n with
  | true =>
    have mem : n ∈ air := List.contains_iff_mem.mp hc
    have mem' : n ∈ without j air := List.mem_filter.mpr ⟨mem, by simp [hne]⟩
    exact List.contains_iff_mem.mpr mem'
  | false => exact without_keeps_out n j air hc

theorem without_self (j : Nat) (l : List Nat) : (without j l).contains j = false := by
  cases hw : (without j l).contains j with
  | false => rfl
  | true =>
    have mem : j ∈ without j l := List.contains_iff_mem.mp hw
    have bad : (j != j) = true := (List.mem_filter.mp mem).2
    simp at bad

theorem free_without : ∀ (n j : Nat) (air : List Nat),
    free n (without j air) ≤ free n air + (if j < n then 1 else 0)
  | 0, _, _ => Nat.le_refl 0
  | n+1, j, air => by
    show free n (without j air) + (if (without j air).contains n then 0 else 1) ≤
      free n air + (if air.contains n then 0 else 1) + (if j < n + 1 then 1 else 0)
    have ih := free_without n j air
    by_cases e : n = j
    · rw [e] at ih ⊢
      rw [without_self]
      have z : (if j < j then 1 else 0) = 0 := ite_eq_right (Nat.lt_irrefl j)
      have o : (if j < j + 1 then 1 else 0) = 1 := ite_eq_left (Nat.lt_succ_self j)
      rw [z] at ih
      rw [o]
      show free j (without j air) + 1 ≤ free j air + (if air.contains j then 0 else 1) + 1
      omega
    · rw [without_same j n air e]
      have t : (if j < n then 1 else 0) ≤ (if j < n + 1 then 1 else 0) := by
        split
        · rename_i hlt
          rw [ite_eq_left (Nat.lt_succ_of_lt hlt)]
          exact Nat.le_refl _
        · exact Nat.zero_le _
      omega

theorem free_two (n : Nat) (air : List Nat) : free (n + 2) air ≤ free n air + 2 := by
  show free n air + (if air.contains n then 0 else 1) + (if air.contains (n+1) then 0 else 1) ≤
    free n air + 2
  have a : (if air.contains n then 0 else 1) ≤ 1 := by
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have b : (if air.contains (n+1) then 0 else 1) ≤ 1 := by
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  omega

theorem free_out (n j : Nat) (air : List Nat) : free n (without j air) ≤ free n air + 1 := by
  have h := free_without n j air
  have t : (if j < n then 1 else 0) ≤ 1 := by
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  omega

/-- A sending that takes place occupies one free place. -/
theorem pot_start (s : Sys) (air : List Nat) (j : Nat) (hs : mayStart s air j = true) :
    pot s (j :: air) + 1 ≤ pot s air ∧ air.contains j = false := by
  have parts : decide (look Slot.off j s.alice.masks = .spare) = true ∧
      (!air.contains j) = true := by
    have hs' : (decide (look Slot.off j s.alice.masks = .spare) && !air.contains j) = true := hs
    exact Bool.and_eq_true_iff.mp hs'
  have ha : air.contains j = false := by
    cases hc : air.contains j with
    | false => rfl
    | true =>
      rw [hc] at parts
      exact absurd parts.2 (fun hh => nomatch hh)
  have lt : j < s.alice.masks.length := by
    refine look_lt Slot.off j s.alice.masks ?_
    rw [of_decide_eq_true parts.1]
    exact fun hh => nomatch hh
  exact ⟨free_start _ j air lt ha, ha⟩

/-- The delivery of an attempt frees at most three places: its own and two new ones. -/
theorem pot_land (s : Sys) (air : List Nat) (j : Nat) (acc : Bool) :
    pot (step s (.attempt j acc)) (without j air) ≤ pot s air + 3 := by
  rw [step_attempt]
  split
  · show free ((upd burn j s.alice.masks ++ [Slot.wait, Slot.wait]).length) (without j air) ≤
      free s.alice.masks.length air + 3
    rw [List.length_append, upd_length]
    show free (s.alice.masks.length + 2) (without j air) ≤ free s.alice.masks.length air + 3
    have a := free_two s.alice.masks.length (without j air)
    have b := free_out s.alice.masks.length j air
    omega
  · show free s.alice.masks.length (without j air) ≤ free s.alice.masks.length air + 3
    have b := free_out s.alice.masks.length j air
    omega

theorem pot_confirm (s : Sys) (air : List Nat) (i : Nat) (ok : Bool) :
    pot (step s (.confirm i ok)) air = pot s air := by
  rw [step_confirm]
  cases findP i s.alice.pend with
  | none => rfl
  | some e =>
    show free ((upd (if ok then grant else lapse) (e.born + 1)
      (upd (if ok then grant else lapse) e.born s.alice.masks)).length) air = _
    rw [upd_length, upd_length]
    rfl

theorem pot_restartA (s : Sys) (air : List Nat) : pot (step s .restartA) air = pot s air := by
  show free ((s.alice.masks.map lapse).length) air = free s.alice.masks.length air
  rw [List.length_map]

theorem pot_init (p : Nat) : pot (init p) [] = p := by
  show free ((List.replicate p Slot.spare).length) [] = p
  rw [List.length_replicate, free_nil]

end Potential

section Main

variable {K : Type} {d v w c m : Nat}

/-- An attempt in flight with zero content: a place in the table of attempts for the function
`virtL`. -/
def tape0 (L : Nat) : (n : Nat) → Tape (BitVec L) n
  | 0 => .nil
  | n+1 => .cons 0 (tape0 L n)

def flight0 (L w m : Nat) : VFlight L w m := ⟨0, noTaps (m+1), tape0 L (m+1), tape0 w (m+1)⟩

theorem mul_feed_le {α : Type} (M n : Nat) (o : Option α) (f : α → Nat) (a : Nat)
    (hf : ∀ y, M * f y ≤ n) (ha : M * a ≤ n) : M * feed o f a ≤ n := by
  cases o with
  | none => exact ha
  | some y => exact hf y

theorem mul_solo_le {g w : Nat} (M n a : Nat) (f : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : M * a ≤ n)
    (hc : ∀ rs, M * f rs ≤ n) : M * trySolo a f hf key tg ob rest ≤ n := by
  cases ob with
  | none => exact hc rest
  | some bb =>
    show M * (if tag hf bb key = tg then a else f rest) ≤ n
    split
    · exact ha
    · exact hc rest

theorem mass2_le {X Y : Type} (xs : List X) (ys : List Y) (F : X → Y → Nat) (M n : Nat)
    (hF : ∀ x y, M * F x y ≤ n) :
    M * mass xs (fun x => mass ys (fun y => F x y)) ≤ xs.length * (ys.length * n) := by
  rw [← mass_scale_left, ← mass_const xs]
  refine mass_mono _ (fun x => ?_)
  rw [← mass_scale_left, ← mass_const ys]
  exact mass_mono _ (fun y => hF x y)

theorem start_arith (Vp Vq P' Pt r B e : Nat) (hp : P' + 1 ≤ Pt) :
    Vp * (Vq * ((P' + 3 * r) * (B * (Vp * Vq)^e))) + Vp * Vq * (B * (Vp * Vq)^e) ≤
      (Pt + 3 * r) * (B * (Vp * Vq)^(e+1)) := by
  have t : (Pt + 3 * r) * (B * (Vp * Vq)^(e+1)) =
      Vp * Vq * ((Pt + 3 * r) * (B * (Vp * Vq)^e)) := by
    rw [Nat.pow_succ]
    ac_rfl
  rw [t]
  generalize B * (Vp * Vq)^e = W
  generalize hN : P' + 3 * r = N
  have l : Vp * (Vq * (N * W)) + Vp * Vq * W = Vp * Vq * ((N + 1) * W) := by
    rw [Nat.succ_mul, Nat.mul_add]
    ac_rfl
  rw [l]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem inAir_air (s : Sys) (air : List Nat) (j : Nat) (hh : inAir s air j = true) :
    air.contains j = true := by
  have h2 : (air.contains j && decide (look Slot.off j s.alice.masks = .spare)) = true := hh
  exact (Bool.and_eq_true_iff.mp h2).1

theorem without_keeps_in (i j : Nat) (l : List Nat) (hc : l.contains i = true) (hne : i ≠ j) :
    (without j l).contains i = true := by
  rw [without_same j i l hne]
  exact hc

theorem clean_start (air mu : List Nat) (j : Nat)
    (hc : ∀ i, air.contains i = true → mu.contains i = true) :
    ∀ i, (j :: air).contains i = true → (j :: without j mu).contains i = true := by
  intro i hi
  by_cases e : i = j
  · rw [e]
    exact contains_head j _
  · rw [contains_cons_ne j i air e] at hi
    rw [contains_cons_ne j i _ e]
    exact without_keeps_in i j mu (hc i hi) e

theorem clean_land (air mu : List Nat) (j : Nat)
    (hc : ∀ i, air.contains i = true → mu.contains i = true) :
    ∀ i, (without j air).contains i = true → (without j mu).contains i = true := by
  intro i hi
  by_cases e : i = j
  · rw [e, without_self] at hi
    exact absurd hi (fun hh => nomatch hh)
  · rw [without_same j i air e] at hi
    exact without_keeps_in i j mu (hc i hi) e

/-- The estimate of the count of matched late answers. From a state without waits in which the
wait is prohibited for every attempt in flight, the count, multiplied by `2^c`, is at most
`(pot + 3r) · B` per variant of the sendings: `pot` is the number of Alice's mask places without
an attempt in flight, `r` is the bound on the number of deliveries of attempts and of the
adversary's own sendings. This holds for every hash key and every stock of masks. The condition
on the strategy is that of the secrecy theorems: in every sending at most `m` channels out of
`m + 1` are read. -/
theorem late_main (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), P.Incomplete →
      ∀ (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
        (hist : List (BitVec d)) (pool : List (MCell w))
        (fl : VFlights (((d + v) + c) + (w + w)) w m) (mu : List Nat),
      (∀ i, air.contains i = true → mu.contains i = true) →
      2^c * lateHit hash h txt B k s mm air lost g st hist P pool fl [] mu ≤
        (pot s air + 3 * r) * (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _ => by
    show 2^c * 0 ≤ _
    rw [Nat.mul_zero]
    exact Nat.zero_le _
  | _, _, _, .send n j next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [lateHit, veilL]
    refine mul_feed_le _ _ _ _ _ (fun y => ?_)
      (late_main hash h txt B k (next (0, 0)) (inc _) s mm air lost g st hist pool fl mu hc)
    split
    · exact late_main hash h txt B k (next (0, 0)) (inc _) s mm air lost g st hist pool fl
        mu hc
    · exact late_main hash h txt B k _ (inc _) s mm air lost g _ hist pool fl mu hc
  | _, _, _, .deliver n p next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [lateHit, veilL]
    exact late_main hash h txt B k _ (inc _) s mm air lost g _ _ pool fl mu hc
  | _, _, _, .start (e := e) (r := r) j taps next refused, inc, s, mm, air, lost, g, st, hist,
      pool, fl, mu, hc => by
    simp only [lateHit, veilL]
    split
    · rename_i hstart
      have hp := pot_start s air j hstart
      refine mul_feed_le _ _ _ _ _ (fun a => ?_) (by rw [Nat.mul_zero]; exact Nat.zero_le _)
      have step1 : mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            mass (tapes (words w) m) (fun sm =>
              veilL hash h txt zeroLeaf noCont (lateAll B) k s mm (j :: air) lost g st hist
                (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
                (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
                (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) []
                (without j mu))) ≤
          mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            mass (tapes (words w) m) (fun sm =>
              lateHit hash h txt B k s mm (j :: air) lost g st hist
                (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
                (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
                (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) []
                (j :: without j mu))) +
          mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            mass (tapes (words w) m) (fun sm =>
              (fun o1 o2 x => virtL hash h txt B j x k s mm (j :: air) lost g st hist
                (next o1 o2) (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
                (Defer.upd fl j (some (flight0 _ w m))))
                (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm))
                (confOf (d := d) (v := v) (outOf (combine P))))) := by
        refine mass_le_add _ _ _ _ (fun P => mass_le_add _ _ _ _ (fun sm => ?_))
        have as := air_split hash h txt B j (confOf (d := d) (v := v) (outOf (combine P)))
          (flight0 _ w m) k
          (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
          s mm (j :: air) lost g st hist (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
          (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) []
          (without j mu) (without_self j mu) rfl ⟨_, Defer.upd_same _ _ _, rfl⟩
        rw [Defer.upd_idem] at as
        exact as
      have b1 := mass2_le (tapes (words (((d + v) + c) + (w + w))) (m+1)) (tapes (words w) m)
        (fun P sm => lateHit hash h txt B k s mm (j :: air) lost g st hist
          (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
          (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
          (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) []
          (j :: without j mu)) (2^c)
        ((pot s (j :: air) + 3 * r) * (B * (veilSize (((d + v) + c) + (w + w)) w m)^e))
        (fun P sm => late_main hash h txt B k _ (inc.2.1 _ _) s mm (j :: air) lost g st hist
          _ _ _ (clean_start air mu j hc))
      have b2 := start_avg taps inc.1 (fun κ => tag (hash k) a κ)
        (fun o1 o2 x => virtL hash h txt B j x k s mm (j :: air) lost g st hist
          (next o1 o2) (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
          (Defer.upd fl j (some (flight0 _ w m))))
        (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
        (fun o1 o2 => virt_sum hash h txt B j k (next o1 o2) s mm (j :: air) lost g st hist
          _ _)
      rw [WC.tapes_length, WC.tapes_length, WC.words_length, WC.words_length] at b1
      refine Nat.le_trans (Nat.mul_le_mul_left _ step1) ?_
      rw [Nat.mul_add]
      refine Nat.le_trans (Nat.add_le_add b1 b2) ?_
      exact start_arith _ _ _ _ r B e hp.1
    · exact late_main hash h txt B k refused inc.2.2 s mm air lost g st hist pool fl mu hc
  | _, _, _, .land (r := r) j edits tagEdits echo next absent, inc, s, mm, air, lost, g, st,
      hist, pool, fl, mu, hc => by
    simp only [lateHit, veilL]
    split
    · rename_i hin
      refine mul_feed_le _ _ _ _ _ (fun f => ?_) (by rw [Nat.mul_zero]; exact Nat.zero_le _)
      rw [hc j (inAir_air s air j hin), paLand_muted]
      refine Nat.le_trans (late_main hash h txt B k _ (inc.1 _ _) _ _ _ _ _ _ hist _ _ _
        (clean_land air mu j hc)) ?_
      refine Nat.mul_le_mul_right _ ?_
      have pl := pot_land s air j (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
      omega
    · exact late_main hash h txt B k absent inc.2 s mm air lost g st hist pool fl mu hc
  | _, _, _, .early j z next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [lateHit, veilL]
    split
    · refine mul_feed_le _ _ _ _ _ (fun f => ?_)
        (late_main hash h txt B k next inc s mm air (j :: lost) g st hist pool fl mu hc)
      split
      · show 2^c * 0 ≤ _
        rw [Nat.mul_zero]
        exact Nat.zero_le _
      · exact late_main hash h txt B k next inc s mm air (j :: lost) g st hist pool fl mu hc
    · exact late_main hash h txt B k next inc s mm air lost g st hist pool fl mu hc
  | _, _, _, .confirm j next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [lateHit, veilL]
    refine mul_feed_le _ _ _ _ _ (fun ok => ?_)
      (late_main hash h txt B k (next false) (inc _) s mm air lost g st hist pool fl mu hc)
    refine Nat.le_trans (late_main hash h txt B k _ (inc _) _ mm air lost _ st hist pool fl
      mu hc) ?_
    rw [pot_confirm]
    exact Nat.le_refl _
  | _, _, _, .restartA next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [lateHit, veilL]
    refine Nat.le_trans (late_main hash h txt B k next inc _ mm air air g st hist pool fl mu
      hc) ?_
    rw [pot_restartA]
    exact Nat.le_refl _
  | _, _, _, .restartB next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [lateHit, veilL]
    exact late_main hash h txt B k next inc _ mm air lost g st hist pool fl mu hc
  | _, _, _, .solo (r := r) j key tg next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu,
      hc => by
    simp only [lateHit, veilL]
    refine mul_solo_le _ _ _ _ _ _ _ _ _
      (by show 2^c * 0 ≤ _; rw [Nat.mul_zero]; exact Nat.zero_le _) (fun rest => ?_)
    refine Nat.le_trans (late_main hash h txt B k next inc _ mm air lost g st hist rest fl mu
      hc) ?_
    refine Nat.mul_le_mul_right _ ?_
    show pot s air + 3 * r ≤ pot s air + 3 * (r + 1)
    omega

end Main

/-! ## The device game and upper bounds -/

section Device

variable {K : Type} {d v w c m : Nat}

/-- The payoff after a matched late answer for which the game with a late answer is the device
game `Adaptive.veilT`. -/
def contT (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) : Cont K d v w c m :=
  fun _ _ _ _ k s mm air lost g st hist next pool fl =>
    Adaptive.veilT hash h txt Lf Cf k s mm air lost g st hist next pool fl

/-- The device game `Adaptive.veilT` is a game with a late answer and the same block-picking
rule in which, after a matched late answer, the count equals the count of the game `veilT` with
the rest of the strategy. -/
theorem late_exactT (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat),
      veilL hash h txt Lf Cf (contT hash h txt Lf Cf) k s mm air lost g st hist P pool fl pa
          mu =
        Adaptive.veilT hash h txt Lf Cf k s mm air lost g st hist P pool fl
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, Adaptive.veilT]
    refine feed_same _ _ _ _ _ (fun x => ?_)
      (late_exactT hash h txt Lf Cf k (next (0, 0)) s mm air lost g st hist pool fl pa mu)
    split
    · exact late_exactT hash h txt Lf Cf k (next (0, 0)) s mm air lost g st hist pool fl pa mu
    · exact late_exactT hash h txt Lf Cf k _ s mm air lost g _ hist pool fl pa mu
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, Adaptive.veilT]
    exact late_exactT hash h txt Lf Cf k _ s mm air lost g _ _ pool fl pa mu
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, Adaptive.veilT]
    split
    · refine feed_same _ _ _ _ _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact late_exactT hash h txt Lf Cf k _ s mm (i :: air) lost g st hist _ _ pa _
    · exact late_exactT hash h txt Lf Cf k refused s mm air lost g st hist pool fl pa mu
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu => by
    simp only [veilL, Adaptive.veilT]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_) rfl
      exact late_exactT hash h txt Lf Cf k _ _ _ _ _ _ _ hist _ _ _ _
    · exact late_exactT hash h txt Lf Cf k absent s mm air lost g st hist pool fl pa mu
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, Adaptive.veilT]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_)
        (late_exactT hash h txt Lf Cf k next s mm air (i :: lost) g st hist pool fl pa mu)
      split
      · rfl
      · exact late_exactT hash h txt Lf Cf k next s mm air (i :: lost) g st hist pool fl pa mu
    · refine feed_all _ _ _ _ (fun x => ?_)
        (late_exactT hash h txt Lf Cf k next s mm air lost g st hist pool fl pa mu)
      split
      · rfl
      · exact late_exactT hash h txt Lf Cf k next s mm air lost g st hist pool fl _ mu
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, Adaptive.veilT]
    exact feed_same _ _ _ _ _
      (fun ok => late_exactT hash h txt Lf Cf k _ _ mm air lost _ st hist pool fl pa mu)
      (late_exactT hash h txt Lf Cf k (next false) s mm air lost g st hist pool fl pa mu)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, Adaptive.veilT]
    exact late_exactT hash h txt Lf Cf k next _ mm air air g st hist pool fl [] mu
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, Adaptive.veilT]
    exact late_exactT hash h txt Lf Cf k next _ mm air lost g st hist pool fl pa mu
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL, Adaptive.veilT]
    exact solo_same _ _ _ _ _ _ _ _ _ rfl
      (fun rest => late_exactT hash h txt Lf Cf k next _ mm air lost g st hist rest fl pa mu)

/-- The count of a game with a late answer is at most the number of all variants multiplied by
`B`, if each of the three payoffs is at most `B` per variant of the remaining sendings. -/
theorem veilL_le (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist,
      Lf e s air lost g st hist ≤ B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
    (hC : Bounded B Cf) (hM : Bounded B Mf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat),
      veilL hash h txt Lf Cf Mf k s mm air lost g st hist P pool fl pa mu ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _, _, _ => hL _ s air lost g st hist
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    refine feed_le _ _ _ _ (fun x => ?_)
      (veilL_le hash h txt B Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st hist pool fl
        pa mu)
    split
    · exact veilL_le hash h txt B Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st hist
        pool fl pa mu
    · exact veilL_le hash h txt B Lf Cf Mf hL hC hM k _ s mm air lost g _ hist pool fl pa mu
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact veilL_le hash h txt B Lf Cf Mf hL hC hM k _ s mm air lost g _ _ pool fl pa mu
  | _, _, _, .start (e := e) i taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa,
      mu => by
    simp only [veilL]
    split
    · refine feed_le _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine Nat.le_trans (mass_mono _ (fun P => mass_mono _ (fun sm =>
        veilL_le hash h txt B Lf Cf Mf hL hC hM k _ s mm (i :: air) lost g st hist _ _ pa
          _))) ?_
      rw [mass_const, mass_const, WC.tapes_length, WC.tapes_length, WC.words_length,
        WC.words_length]
      show (2^(((d + v) + c) + (w + w)))^(m+1) * ((2^w)^m *
          (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)) ≤
        B * ((veilSize (((d + v) + c) + (w + w)) w m)^e *
          ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^m))
      exact Nat.le_of_eq (by ac_rfl)
    · exact veilL_le hash h txt B Lf Cf Mf hL hC hM k refused s mm air lost g st hist pool fl
        pa mu
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu => by
    simp only [veilL]
    split
    · refine feed_le _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact veilL_le hash h txt B Lf Cf Mf hL hC hM k _ _ _ _ _ _ _ hist _ _ _ _
    · exact veilL_le hash h txt B Lf Cf Mf hL hC hM k absent s mm air lost g st hist pool fl
        pa mu
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    split
    · refine feed_le _ _ _ _ (fun f => ?_)
        (veilL_le hash h txt B Lf Cf Mf hL hC hM k next s mm air (i :: lost) g st hist pool fl
          pa mu)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilL_le hash h txt B Lf Cf Mf hL hC hM k next s mm air (i :: lost) g st hist
          pool fl pa mu
    · refine feed_le _ _ _ _ (fun x => ?_)
        (veilL_le hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist pool fl pa mu)
      split
      · exact hM _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilL_le hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist pool fl
          _ mu
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact feed_le _ _ _ _
      (fun ok => veilL_le hash h txt B Lf Cf Mf hL hC hM k _ _ mm air lost _ st hist pool fl
        pa mu)
      (veilL_le hash h txt B Lf Cf Mf hL hC hM k (next false) s mm air lost g st hist pool fl
        pa mu)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact veilL_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air air g st hist pool fl [] mu
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact veilL_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist pool fl pa mu
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu => by
    simp only [veilL]
    exact trySolo_le _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest => veilL_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist rest
        fl pa mu)

theorem lateAll_bounded (B : Nat) :
    Bounded B (lateAll (K := K) (d := d) (v := v) (w := w) (c := c) (m := m) B) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _

theorem noCont_le (B : Nat) :
    Bounded B (noCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _

/-- Two games with a late answer that differ only in the payoff after a matched late answer
differ by at most the count of matched late answers. Condition: the payoff of the first is at
most `B` per variant of the remaining sendings. -/
theorem late_gap (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat)
    (Lf : LeafPay d v w c m) (Cf M1 M2 : Cont K d v w c m) (h1 : Bounded B M1) (k : K)
    {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat) :
    veilL hash h txt Lf Cf M1 k s mm air lost g st hist P pool fl pa mu ≤
      veilL hash h txt Lf Cf M2 k s mm air lost g st hist P pool fl pa mu +
        lateHit hash h txt B k s mm air lost g st hist P pool fl pa mu :=
  veilL_sub hash h txt Lf Lf zeroLeaf Cf Cf noCont M1 M2 (lateAll B)
    (fun _ _ _ _ _ _ _ => Nat.le_add_right _ _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_add_right _ _)
    (fun e r q stop k s mm air lost g st hist next pool fl =>
      Nat.le_trans (h1 e r q stop k s mm air lost g st hist next pool fl) (Nat.le_add_left _ _))
    k P s mm air lost g st hist pool fl pa mu

/-- The count of matched late answers in the game from the start: by the ledger, `p` shared
masks, no attempts in flight and no waits. Multiplied by `2^c`, it is at most `(p + 3r) · B` per
variant of the sendings, for every hash key and every stock of masks of the game. As a fraction
of the number of variants of the sendings `veilSize^e`: at most `(p + 3r) / 2^c`. Condition: the
strategy reads at most `m` channels in every sending. -/
theorem late_hit_init (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat)
    (k : K) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) (inc : P.Incomplete)
    (pool : List (MCell w)) :
    2^c * lateHit hash h txt B k (init p) [] [] [] Watch.start State.start [] P pool
        (fun _ => none) [] [] ≤
      (p + 3 * r) * (B * (veilSize (((d + v) + c) + (w + w)) w m)^e) := by
  have hm := late_main hash h txt B k P inc (init p) [] [] [] Watch.start State.start [] pool
    (fun _ => none) [] (fun i hi => absurd hi (fun hh => nomatch hh))
  rw [pot_init] at hm
  exact hm

end Device

/-! ## Carrying the estimates over to the game with a late answer -/

section Near

variable {s w : Nat}

theorem secSum_mono (p : Nat) (Γ Γ' : FromSecret w)
    (hh : ∀ kd k pool, Γ kd k pool ≤ Γ' kd k pool) : secSum s w p Γ ≤ secSum s w p Γ' :=
  mass_mono _ (fun kd => mass_mono _ (fun k =>
    Confirm.Loss.cellsSum_mono _ _ (fun pool => hh kd k pool)))

theorem secSum_add (p : Nat) (Γ Γ' : FromSecret w) :
    secSum s w p (fun kd k pool => Γ kd k pool + Γ' kd k pool) =
      secSum s w p Γ + secSum s w p Γ' := by
  unfold secSum
  rw [← mass_add]
  apply mass_congr
  intro kd
  rw [← mass_add]
  apply mass_congr
  intro k
  exact Confirm.Loss.cellsSum_add _ _ _ _

theorem secSum_scale (p : Nat) (Γ : FromSecret w) (M : Nat) :
    secSum s w p (fun kd k pool => M * Γ kd k pool) = M * secSum s w p Γ := by
  unfold secSum
  rw [← mass_scale_left]
  apply mass_congr
  intro kd
  rw [← mass_scale_left]
  apply mass_congr
  intro k
  exact Confirm.Loss.cellsSum_scale_left _ _ _ _

theorem near_arith (T a g0 g1 l1 h0 h1 β δ X : Nat) (a1 : a ≤ g0 + h0) (a2 : g1 ≤ l1 + h1)
    (a3 : T * h0 ≤ δ * X) (a4 : T * h1 ≤ δ * X) (t : T * g0 ≤ T * g1 + β * X) :
    T * a ≤ T * l1 + (β + 2 * δ) * X := by
  have e1 : T * a ≤ T * g0 + T * h0 := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left T a1
  have e2 : T * g1 ≤ T * l1 + T * h1 := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left T a2
  have e3 : (β + 2 * δ) * X = β * X + (δ * X + δ * X) := by
    rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
  rw [e3]
  omega

/-- Carrying over a comparison of two worlds. Suppose that for a pair of games `G0`, `G1` the
estimate `β` holds, that the games `L0`, `L1` differ from them by at most `H0`, `H1`:
`L0 ≤ G0 + H0`, `G1 ≤ L1 + H1`, that for every secret `2^(w+1) · H ≤ δ · N`, and that the count
of each of the games `L0`, `L1` is at most `N` for every secret. Then for the pair `L0`, `L1` the
estimate `β + 2δ` holds. -/
theorem tilt_near (p : Nat) (G0 G1 L0 L1 H0 H1 : FromSecret w) (N β δ : Nat)
    (ht : SecTilt s w p G0 G1 N β)
    (u0 : ∀ kd k pool, L0 kd k pool ≤ G0 kd k pool + H0 kd k pool)
    (d1 : ∀ kd k pool, G1 kd k pool ≤ L1 kd k pool + H1 kd k pool)
    (h0 : ∀ kd k pool, 2^(w+1) * H0 kd k pool ≤ δ * N)
    (h1 : ∀ kd k pool, 2^(w+1) * H1 kd k pool ≤ δ * N)
    (l0 : ∀ kd k pool, L0 kd k pool ≤ N) (l1 : ∀ kd k pool, L1 kd k pool ≤ N) :
    SecTilt s w p L0 L1 N (β + 2 * δ) := by
  have s0 : secSum s w p L0 ≤ secSum s w p G0 + secSum s w p H0 := by
    rw [← secSum_add]
    exact secSum_mono p _ _ u0
  have s1 : secSum s w p G1 ≤ secSum s w p L1 + secSum s w p H1 := by
    rw [← secSum_add]
    exact secSum_mono p _ _ d1
  have hb : ∀ H : FromSecret w, (∀ kd k pool, 2^(w+1) * H kd k pool ≤ δ * N) →
      2^(w+1) * secSum s w p H ≤ δ * (N * secCount s w p) := by
    intro H hH
    rw [← secSum_scale, ← Nat.mul_assoc]
    exact Spare.secSum_le p _ _ hH
  exact ⟨l0, l1, near_arith _ _ _ _ _ _ _ β δ _ s0 s1 (hb H0 h0) (hb H1 h1) ht.tilt⟩

/-- Carrying over an upper bound: if for a game `G` the estimate `β` holds, and for every secret
`L ≤ G + H`, `2^(w+1) · H ≤ δ · N` and the count of `L` is at most `N`, then for `L` the estimate
`β + δ` holds. -/
theorem bound_near (p : Nat) (G L H : FromSecret w) (N β δ : Nat)
    (hb : SecBound s w p G N β)
    (u : ∀ kd k pool, L kd k pool ≤ G kd k pool + H kd k pool)
    (hh : ∀ kd k pool, 2^(w+1) * H kd k pool ≤ δ * N)
    (l : ∀ kd k pool, L kd k pool ≤ N) : SecBound s w p L N (β + δ) := by
  have s0 : secSum s w p L ≤ secSum s w p G + secSum s w p H := by
    rw [← secSum_add]
    exact secSum_mono p _ _ u
  have hH : 2^(w+1) * secSum s w p H ≤ δ * (N * secCount s w p) := by
    rw [← secSum_scale, ← Nat.mul_assoc]
    exact Spare.secSum_le p _ _ hh
  refine ⟨l, ?_⟩
  have e1 : 2^(w+1) * secSum s w p L ≤
      2^(w+1) * secSum s w p G + 2^(w+1) * secSum s w p H := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ s0
  have e3 : (β + δ) * (N * secCount s w p) =
      β * (N * secCount s w p) + δ * (N * secCount s w p) := Nat.add_mul _ _ _
  rw [e3]
  have b := hb.bound
  omega

end Near

/-! ## Games with a late answer from the start and estimates for them -/

section FromStart

variable {K : Type} {d v w c m : Nat}

/-- The count of the device game `Adaptive.veilT` is at most the number of all variants
multiplied by `B`, if each payoff is at most `B` per variant of the remaining sendings. -/
theorem veilT_le (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist,
      Lf e s air lost g st hist ≤ B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
    (hC : Bounded B Cf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      Adaptive.veilT hash h txt Lf Cf k s mm air lost g st hist P pool fl ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  intro e r q P s mm air lost g st hist pool fl
  rw [← late_exactT hash h txt Lf Cf k P s mm air lost g st hist pool fl [] []]
  have aux : ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo)
      (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
      (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m),
      Adaptive.veilT hash h txt Lf Cf k s mm air lost g st hist P pool fl ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
    intro e r q P
    induction P with
    | done => intro s mm air lost g st hist pool fl; exact hL _ s air lost g st hist
    | send n j next ih =>
      intro s mm air lost g st hist pool fl
      simp only [Adaptive.veilT]
      refine feed_le _ _ _ _ (fun x => ?_) (ih _ s mm air lost g st hist pool fl)
      split
      · exact ih _ s mm air lost g st hist pool fl
      · exact ih _ s mm air lost g _ hist pool fl
    | deliver n p next ih =>
      intro s mm air lost g st hist pool fl
      simp only [Adaptive.veilT]
      exact ih _ s mm air lost g _ _ pool fl
    | @start e r q i taps next refused ih ihr =>
      intro s mm air lost g st hist pool fl
      simp only [Adaptive.veilT]
      split
      · refine feed_le _ _ _ _ (fun a => ?_) (Nat.zero_le _)
        refine Nat.le_trans (mass_mono _ (fun P => mass_mono _ (fun sm =>
          ih _ _ s mm (i :: air) lost g st hist _ _))) ?_
        rw [mass_const, mass_const, WC.tapes_length, WC.tapes_length, WC.words_length,
          WC.words_length]
        show (2^(((d + v) + c) + (w + w)))^(m+1) * ((2^w)^m *
            (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)) ≤
          B * ((veilSize (((d + v) + c) + (w + w)) w m)^e *
            ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^m))
        exact Nat.le_of_eq (by ac_rfl)
      · exact ihr s mm air lost g st hist pool fl
    | land i edits tagEdits echo next absent ih iha =>
      intro s mm air lost g st hist pool fl
      simp only [Adaptive.veilT]
      split
      · refine feed_le _ _ _ _ (fun f => ?_) (Nat.zero_le _)
        exact ih _ _ _ _ _ _ _ _ hist _ _
      · exact iha s mm air lost g st hist pool fl
    | early i z next ih =>
      intro s mm air lost g st hist pool fl
      simp only [Adaptive.veilT]
      split
      · refine feed_le _ _ _ _ (fun f => ?_) (ih s mm air (i :: lost) g st hist pool fl)
        split
        · exact hC _ _ _ (.early i z) k s mm air lost g st hist next pool fl
        · exact ih s mm air (i :: lost) g st hist pool fl
      · exact ih s mm air lost g st hist pool fl
    | confirm i next ih =>
      intro s mm air lost g st hist pool fl
      simp only [Adaptive.veilT]
      exact feed_le _ _ _ _ (fun ok => ih _ _ mm air lost _ st hist pool fl)
        (ih false s mm air lost g st hist pool fl)
    | restartA next ih =>
      intro s mm air lost g st hist pool fl
      simp only [Adaptive.veilT]
      exact ih _ mm air air g st hist pool fl
    | restartB next ih =>
      intro s mm air lost g st hist pool fl
      simp only [Adaptive.veilT]
      exact ih _ mm air lost g st hist pool fl
    | solo i key tg next ih =>
      intro s mm air lost g st hist pool fl
      simp only [Adaptive.veilT]
      exact trySolo_le _ _ _ _ _ _ _ _
        (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl)
        (fun rest => ih _ mm air lost g st hist rest fl)
  rw [late_exactT]
  exact aux P s mm air lost g st hist pool fl

/-- The game with a late answer from the start: `p` shared masks, no attempts in flight and no
waits. -/
def lateGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (pool : List (MCell w)) : Nat :=
  veilL hash h txt Lf Cf Mf k (init p) [] [] [] Watch.start State.start [] P pool
    (fun _ => none) [] []

end FromStart

section Top

variable {s w m : Nat}

/-- A comparison of two worlds in the game on a stream with a late answer. Suppose that for a
pair of games `Carry.veilG` from the start (streams `codes0`, `codes1`, payoffs `L`, `C`, each
its own in each world) the estimate `β` holds. Then for the pair of games with a late answer with
the same streams and payoffs and with any payoffs `D0`, `D1` after a matched late answer the
estimate `β + 2 · (p + 3r)` holds. Conditions: the strategy reads at most `m` channels in every
sending; all payoffs are at most `N` per variant of the remaining sendings. -/
theorem stream_late_tilt
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (codes0 codes1 : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (L0 L1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (hL0 : ∀ kd e' sy air lost g st hist, L0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hL1 : ∀ kd e' sy air lost g st hist, L1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hC0 : ∀ kd, Bounded N (C0 kd)) (hC1 : ∀ kd, Bounded N (C1 kd))
    (hD0 : ∀ kd, Bounded N (D0 kd)) (hD1 : ∀ kd, Bounded N (D1 kd))
    (ht : SecTilt s w p
      (fun kd k pool => veilG hash (dh kd) codes0 (L0 kd) (C0 kd) k (init p) [] [] []
        Watch.start State.start [] P pool (fun _ => none))
      (fun kd k pool => veilG hash (dh kd) codes1 (L1 kd) (C1 kd) k (init p) [] [] []
        Watch.start State.start [] P pool (fun _ => none))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecTilt s w p
      (fun kd k pool => lateGame hash (dh kd) (streamText codes0) (L0 kd) (C0 kd) (D0 kd) k p P
        pool)
      (fun kd k pool => lateGame hash (dh kd) (streamText codes1) (L1 kd) (C1 kd) (D1 kd) k p P
        pool)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + 2 * (p + 3 * r)) :=
  tilt_near p _ _ _ _
    (fun kd k pool => lateHit hash (dh kd) (streamText codes0) N k (init p) [] [] []
      Watch.start State.start [] P pool (fun _ => none) [] [])
    (fun kd k pool => lateHit hash (dh kd) (streamText codes1) N k (init p) [] [] []
      Watch.start State.start [] P pool (fun _ => none) [] [])
    _ β (p + 3 * r) ht
    (fun kd k pool => by
      have g := late_gap hash (dh kd) (streamText codes0) N (L0 kd) (C0 kd) (D0 kd)
        (contG hash (dh kd) codes0 (L0 kd) (C0 kd)) (hD0 kd) k P (init p) [] [] []
        Watch.start State.start [] pool (fun _ => none) [] []
      rw [late_exact] at g
      exact g)
    (fun kd k pool => by
      have g := late_gap hash (dh kd) (streamText codes1) N (L1 kd) (C1 kd)
        (contG hash (dh kd) codes1 (L1 kd) (C1 kd)) (D1 kd)
        (fun e r q stop k s mm air lost g st hist next pool fl =>
          veilG_le hash (dh kd) codes1 N (L1 kd) (C1 kd) (hL1 kd) (hC1 kd) k next s mm air
            lost g st hist pool fl) k P (init p) [] [] []
        Watch.start State.start [] pool (fun _ => none) [] []
      rw [late_exact] at g
      exact g)
    (fun kd k pool => late_hit_init hash (dh kd) (streamText codes0) N k p P inc pool)
    (fun kd k pool => late_hit_init hash (dh kd) (streamText codes1) N k p P inc pool)
    (fun kd k pool => veilL_le hash (dh kd) _ N (L0 kd) (C0 kd) (D0 kd) (hL0 kd) (hC0 kd)
      (hD0 kd) k P _ _ _ _ _ _ _ _ _ _ _)
    (fun kd k pool => veilL_le hash (dh kd) _ N (L1 kd) (C1 kd) (D1 kd) (hL1 kd) (hC1 kd)
      (hD1 kd) k P _ _ _ _ _ _ _ _ _ _ _)

/-- The same for the device game `Adaptive.veilT` with any block-picking rule. -/
theorem device_late_tilt
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt0 txt1 : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m →
      Option (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (L0 L1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (hL0 : ∀ kd e' sy air lost g st hist, L0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hL1 : ∀ kd e' sy air lost g st hist, L1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hC0 : ∀ kd, Bounded N (C0 kd)) (hC1 : ∀ kd, Bounded N (C1 kd))
    (hD0 : ∀ kd, Bounded N (D0 kd)) (hD1 : ∀ kd, Bounded N (D1 kd))
    (ht : SecTilt s w p
      (fun kd k pool => Adaptive.veilT hash (dh kd) txt0 (L0 kd) (C0 kd) k (init p) [] [] []
        Watch.start State.start [] P pool (fun _ => none))
      (fun kd k pool => Adaptive.veilT hash (dh kd) txt1 (L1 kd) (C1 kd) k (init p) [] [] []
        Watch.start State.start [] P pool (fun _ => none))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecTilt s w p
      (fun kd k pool => lateGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => lateGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + 2 * (p + 3 * r)) :=
  tilt_near p _ _ _ _
    (fun kd k pool => lateHit hash (dh kd) txt0 N k (init p) [] [] []
      Watch.start State.start [] P pool (fun _ => none) [] [])
    (fun kd k pool => lateHit hash (dh kd) txt1 N k (init p) [] [] []
      Watch.start State.start [] P pool (fun _ => none) [] [])
    _ β (p + 3 * r) ht
    (fun kd k pool => by
      have g := late_gap hash (dh kd) txt0 N (L0 kd) (C0 kd) (D0 kd)
        (contT hash (dh kd) txt0 (L0 kd) (C0 kd)) (hD0 kd) k P (init p) [] [] []
        Watch.start State.start [] pool (fun _ => none) [] []
      rw [late_exactT] at g
      exact g)
    (fun kd k pool => by
      have g := late_gap hash (dh kd) txt1 N (L1 kd) (C1 kd)
        (contT hash (dh kd) txt1 (L1 kd) (C1 kd)) (D1 kd)
        (fun e r q stop k s mm air lost g st hist next pool fl =>
          veilT_le hash (dh kd) txt1 N (L1 kd) (C1 kd) (hL1 kd) (hC1 kd) k next s mm air
            lost g st hist pool fl) k P (init p) [] [] []
        Watch.start State.start [] pool (fun _ => none) [] []
      rw [late_exactT] at g
      exact g)
    (fun kd k pool => late_hit_init hash (dh kd) txt0 N k p P inc pool)
    (fun kd k pool => late_hit_init hash (dh kd) txt1 N k p P inc pool)
    (fun kd k pool => veilL_le hash (dh kd) _ N (L0 kd) (C0 kd) (D0 kd) (hL0 kd) (hC0 kd)
      (hD0 kd) k P _ _ _ _ _ _ _ _ _ _ _)
    (fun kd k pool => veilL_le hash (dh kd) _ N (L1 kd) (C1 kd) (D1 kd) (hL1 kd) (hC1 kd)
      (hD1 kd) k P _ _ _ _ _ _ _ _ _ _ _)

/-- An upper bound in the game on a stream with a late answer: if for the game `Carry.veilG`
from the start the estimate `β` holds, then for the game with a late answer with the same stream,
strategy and payoffs, and with any payoff `D` after a matched late answer, the estimate
`β + (p + 3r)` holds. Conditions: the strategy reads at most `m` channels in every sending; all
payoffs, including `D`, are at most `N` per variant of the remaining sendings. -/
theorem stream_late_bound
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (hL : ∀ kd e' sy air lost g st hist, L kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hC : ∀ kd, Bounded N (C kd)) (hD : ∀ kd, Bounded N (D kd))
    (hb : SecBound s w p
      (fun kd k pool => veilG hash (dh kd) codes (L kd) (C kd) k (init p) [] [] []
        Watch.start State.start [] P pool (fun _ => none))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecBound s w p
      (fun kd k pool => lateGame hash (dh kd) (streamText codes) (L kd) (C kd) (D kd) k p P pool)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + (p + 3 * r)) :=
  bound_near p _ _
    (fun kd k pool => lateHit hash (dh kd) (streamText codes) N k (init p) [] [] []
      Watch.start State.start [] P pool (fun _ => none) [] [])
    _ β (p + 3 * r) hb
    (fun kd k pool => by
      have g := late_gap hash (dh kd) (streamText codes) N (L kd) (C kd) (D kd)
        (contG hash (dh kd) codes (L kd) (C kd)) (hD kd) k P (init p) [] [] []
        Watch.start State.start [] pool (fun _ => none) [] []
      rw [late_exact] at g
      exact g)
    (fun kd k pool => late_hit_init hash (dh kd) (streamText codes) N k p P inc pool)
    (fun kd k pool => veilL_le hash (dh kd) _ N (L kd) (C kd) (D kd) (hL kd) (hC kd) (hD kd)
      k P _ _ _ _ _ _ _ _ _ _ _)

/-- The same for the device game `Adaptive.veilT` with any block-picking rule, under the same
conditions. -/
theorem device_late_bound
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m → Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (hL : ∀ kd e' sy air lost g st hist, L kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hC : ∀ kd, Bounded N (C kd)) (hD : ∀ kd, Bounded N (D kd))
    (hb : SecBound s w p
      (fun kd k pool => Adaptive.veilT hash (dh kd) txt (L kd) (C kd) k (init p) [] [] []
        Watch.start State.start [] P pool (fun _ => none))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecBound s w p
      (fun kd k pool => lateGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + (p + 3 * r)) :=
  bound_near p _ _
    (fun kd k pool => lateHit hash (dh kd) txt N k (init p) [] [] []
      Watch.start State.start [] P pool (fun _ => none) [] [])
    _ β (p + 3 * r) hb
    (fun kd k pool => by
      have g := late_gap hash (dh kd) txt N (L kd) (C kd) (D kd)
        (contT hash (dh kd) txt (L kd) (C kd)) (hD kd) k P (init p) [] [] []
        Watch.start State.start [] pool (fun _ => none) [] []
      rw [late_exactT] at g
      exact g)
    (fun kd k pool => late_hit_init hash (dh kd) txt N k p P inc pool)
    (fun kd k pool => veilL_le hash (dh kd) _ N (L kd) (C kd) (D kd) (hL kd) (hC kd) (hD kd)
      k P _ _ _ _ _ _ _ _ _ _ _)

end Top

/-! ## Sessions of a chain with a late answer -/

section Steps

variable {s w m : Nat}

theorem chainCont_bounded {K : Type} {d v w c m : Nat} (N : Nat) (NS : List Nat) (len : Nat)
    (C : Nat → Cont K d v w c m) (hC : ∀ i, Bounded 1 (C i)) :
    Bounded N (afterMark (afters NS len (sumCont (List.range N) C))) :=
  fun e r q stop k s mm air lost g st hist next pool fl =>
    afters_bounded N _ (fun e r q stop k s mm air lost g st hist next pool fl => by
      show mass (List.range N)
        (fun i => C i e stop k s mm air lost g st hist next pool fl) ≤ _
      have each := mass_mono (List.range N)
        (fun i => hC i e r q stop k s mm air lost g st hist next pool fl)
      rw [mass_const, List.length_range, Nat.one_mul] at each
      exact each) NS len e r q stop k s mm air lost g st hist (thenMark next) pool fl

/-- The last session with a late answer: a comparison of two worlds. The game is
`Carry.carryGame` with a late answer; after a matched late answer the payoffs `D0`, `D1` are any
bounded ones. The estimate is `19r + 3q + 2 · (p + 3r)`: to the estimate `Rollover.carry_sec`
is added the fraction of matched late answers in each world. The conditions are those of
`carry_sec`. -/
theorem late_carry_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd)) :
    SecTilt s w p
      (fun kd k pool => lateGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => lateGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p P pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q + 2 * (p + 3 * r)) :=
  stream_late_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd) codes0 codes1 p P
    inc (fun _ => leafX M (onHist (seenV T))) (fun _ => leafX M (onHist (seenV T))) C0 C1 D0 D1
    M (19 * r + 3 * q)
    (fun _ _ _ _ _ _ _ _ => Nat.mul_le_mul_left M (verdict_le _ _))
    (fun _ _ _ _ _ _ _ _ => Nat.mul_le_mul_left M (verdict_le _ _)) b0 b1 d0 d1
    (carry_sec codes0 codes1 same p P inc T M C0 C1 b0 b1)

/-- The last session with a late answer: a bad outcome. The game is the stopped game
`ChainBad.badLast` with a late answer. Counted: a leaf in which the receiver accepted a data
packet of the adversary or the copies of some piece diverged (`badSplit`); a matched early
answer, in full; an adversary's own sending accepted by Bob, by the same verdict with a mark of
forgery; a matched late answer, by the payoff `D`, any payoff of at most one per variant
(including the whole bad outcome). The estimate is `11r + 2q + (p + 3r)`. The condition is that
of `ChainBad.last_bad`: the strategy reads at most `m` channels in every sending. -/
theorem late_last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded 1 (D kd)) :
    SecBound s w p
      (fun kd k pool => lateGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p P
        pool)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q + (p + 3 * r)) := by
  have e1 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
      veilG (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes (leafX 1 (onHist badSplit))
        (stopX 1 (onHist badSplit)) k (init p) [] [] [] Watch.start State.start [] P pool
        (fun _ => none)) = badLast codes p P :=
    funext (fun kd => funext (fun k => funext (fun pool =>
      (veilG_stop (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes 1 (onHist badSplit) k P
        (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)).trans
        (Nat.one_mul _))))
  have hb : SecBound s w p
      (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        veilG (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes (leafX 1 (onHist badSplit))
          (stopX 1 (onHist badSplit)) k (init p) [] [] [] Watch.start State.start [] P pool
          (fun _ => none))
      (1 * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q) := by
    rw [e1, Nat.one_mul]
    exact last_bad codes p P inc
  have fin := stream_late_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd) codes
    p P inc (fun _ => leafX 1 (onHist badSplit)) (fun _ => stopX 1 (onHist badSplit)) D 1
    (11 * r + 2 * q)
    (fun _ _ _ _ _ _ _ _ => Nat.mul_le_mul_left 1 (verdict_le _ _))
    (fun _ e r q stop k s mm air lost g st hist next pool fl =>
      stopX_le 1 e (onHist badSplit) stop k s mm air lost g st hist next pool fl) hD hb
  rw [Nat.one_mul] at fin
  exact fin

/-- The game of a device that composes the blocks itself, with a late answer: `Compose.madeGame`
in which the course is a game with a late answer and `D` are the payoffs after a matched late
answer. -/
def lateMade (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => lateGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
    (Compose.madeText codes p T) (L kd)
    (afterMark (afters NS (codes.length + 2^(8 * (s+1))) (sumCont (List.range N) (C kd))))
    (D kd) k p P pool

/-- A step of a chain with a late answer: a session with a rollover in which the device
composes the blocks. A comparison of two worlds. The estimate is the estimate of
`Compose.compose_roll` plus `2 · (p + 3r)`: the fraction of matched late answers in each world.
The next stage is any pair of games with an estimate `β` (`hΓ`), among them games with a late
answer. The conditions are those of `compose_roll`; the payoffs `D0`, `D1` after a matched late
answer are any bounded ones. -/
theorem late_made (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes1.length + 2^(8 * (s+1))) P0)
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
      (lateMade codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
        (annotate R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (lateMade codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1
        (annotate R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r)) :=
  device_late_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (Compose.madeText codes0 p T) (Compose.madeText codes1 p T) p _
    (annotate_incomplete R _ P0 inc) _ _
    (fun kd => afterMark (afters (List.range R) (codes0.length + 2^(8 * (s+1)))
      (sumCont (List.range N) (C0 kd))))
    (fun kd => afterMark (afters (List.range R) (codes1.length + 2^(8 * (s+1)))
      (sumCont (List.range N) (C1 kd)))) D0 D1 N _
    (Spare.leaf_le ctl R p t _ gs A0 B0 H0 _ Rf N a0 bb0 h0 (fun ℓ _ => (hΓ ℓ _).le0 _ _ _) hR)
    (Spare.leaf_le ctl R p t _ gs A1 B1 H1 _ Rf N a1 bb1 h1 (fun ℓ _ => (hΓ ℓ _).le1 _ _ _) hR)
    (fun kd => chainCont_bounded N _ _ (C0 kd) (b0 kd))
    (fun kd => chainCont_bounded N _ _ (C1 kd) (b1 kd)) d0 d1
    (Compose.compose_roll codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1 tkIn hr
      P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1 B0 B1
      a0 a1 bb0 bb1 C0 C1 b0 b1)

/-- The same for a bad outcome: the estimate of `Compose.compose_bad` plus `p + 3r`. -/
theorem late_made_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat)
    (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + 2^(8 * (s+1))) P0)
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
      (lateMade codes p T (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
          (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
        N (fun _ _ => allCont) D
        (annotate R (Compose.tkMade codes.length (8 * (s+1)) kind tk0) P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r)) :=
  device_late_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (Compose.madeText codes p T) p _ (annotate_incomplete R _ P0 inc) _
    (fun _ => afterMark (afters (List.range R) (codes.length + 2^(8 * (s+1)))
      (sumCont (List.range N) (fun _ => allCont)))) D N _
    (Spare.leaf_le ctl R p t _ gs (fun _ => allLeaf N) (fun _ => allLeaf N) (fun _ _ => N) _
      (fun _ => 0) N (fun _ _ _ _ _ _ _ _ => Nat.le_refl _)
      (fun _ _ _ _ _ _ _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
      (fun ℓ _ => (hΓ ℓ _).le _ _ _) (fun _ => Nat.zero_le _))
    (fun _ => chainCont_bounded N _ _ (fun _ => allCont) (fun _ => allCont_bounded)) hD
    (Compose.compose_bad codes R t ht p hw tk0 ctl kind T hT link tkIn hr P0 inc sk res p2 rest
      κ fit F hF gs a γ len hγ Γ N β hΓ)

end Steps

/-! ## Alice's ledger after a non-matching answer -/

section Ledger

theorem lapse_spare (x : Slot) : decide (lapse x = .spare) = decide (x = .spare) := by
  cases x <;> rfl

theorem lapseK_held (x : Hold) : decide (lapseK x = .held) = decide (x = .held) := by
  cases x <;> rfl

/-- A non-matching answer on the ledger of the devices. After it the real Alice clears the
wait: the places of the two new masks and of the piece become empty. In the game with a late
answer the ledger does not change after a non-matching late answer. The lemma names what is the
same in the two ledgers: Bob's ledger, the list of attempts, Alice's spare masks and Alice's
issued keys.

This is all that is proved here. That the steps of the game read nothing else, namely the wait
marks and the list of waiting attempts, is not written as a lemma. The delivery step also reads
the lengths of Alice's lists of masks and pieces; they are the same in the two ledgers
(`Resume.upd_length`). The observer `Fidelity.Watch` at the answer step reads the mark of the
piece of the waiting attempt found. The block-picking rule and the payoffs receive the whole
ledger. -/
theorem reject_quiet (s : Sys) (i : Nat) :
    (step s (.confirm i false)).bob = s.bob ∧
      (step s (.confirm i false)).tries = s.tries ∧
      (∀ j, decide (look Slot.off j (step s (.confirm i false)).alice.masks = .spare) =
        decide (look Slot.off j s.alice.masks = .spare)) ∧
      (∀ n, holdsA (step s (.confirm i false)) n = holdsA s n) := by
  rw [step_confirm]
  cases findP i s.alice.pend with
  | none => exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | some e =>
    refine ⟨rfl, rfl, fun j => ?_, fun n => ?_⟩
    · show decide (look Slot.off j (upd lapse (e.born + 1) (upd lapse e.born s.alice.masks)) =
        .spare) = decide (look Slot.off j s.alice.masks = .spare)
      rw [look_upd Slot.off lapse rfl, look_upd Slot.off lapse rfl]
      by_cases h1 : j = e.born + 1
      · rw [ite_eq_left h1]
        by_cases h2 : j = e.born
        · rw [ite_eq_left h2, lapse_spare, lapse_spare]
        · rw [ite_eq_right h2, lapse_spare]
      · rw [ite_eq_right h1]
        by_cases h2 : j = e.born
        · rw [ite_eq_left h2, lapse_spare]
        · rw [ite_eq_right h2]
    · show decide (look Hold.off n (upd lapseK e.chunk s.alice.keys) = .held) =
        decide (look Hold.off n s.alice.keys = .held)
      rw [look_upd Hold.off lapseK rfl]
      by_cases h1 : n = e.chunk
      · rw [ite_eq_left h1, lapseK_held]
      · rw [ite_eq_right h1]

end Ledger

/-! ## Checking the definitions on small parameters -/

section Small

/-- The channel in flight is not read. Bob refuses the attempt: a tag share is replaced (for
the constant hash of the example `late_counts` this suffices). At delivery the adversary brings
Alice nothing, and then brings the string `z`. -/
def lateRun (z : BitVec 3) : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.shift 0) .nil) (.cons (.overwrite 1) .nil) (fun _ _ => none)
      (fun _ _ => .early 0 z .done) .done) .done

/-- The only channel is read whole in flight; the late answer is composed from what was
seen. -/
def lateSpy : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons true .nil)
    (fun ko _ => .land 0 (.cons (.shift 0) .nil) (.cons (.overwrite 1) .nil) (fun _ _ => none)
      (fun _ _ => .early 0 (confOf (d := 0) (v := 0) (outOf (Veil.seenOne ko))) .done) .done) .done

/-- The definitions are non-empty, and there is an example at the boundary of the condition on
the channels read. One channel (`m = 0`), a confirmation string of three bits, a constant hash,
one shared mask at the start. In the run `lateRun` the channel is not read: a late answer by
guessing matches in 4 variants out of 32, which is `1 / 2^c`; the estimate
`(p + 3r) / 2^c = 4 / 8` holds. In the run `lateSpy` the channel is read (the condition
`Incomplete` is violated): the late answer matches in all 32 variants, and the estimate does not
hold. -/
theorem late_counts :
    lateHit (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 () (init 1) [] [] [] Watch.start State.start []
        (lateRun 5) [(some 0, some 0)] (fun _ => none) [] [] = 4 ∧
      lateHit (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 () (init 1) [] [] [] Watch.start State.start []
        lateSpy [(some 0, some 0)] (fun _ => none) [] [] = 32 ∧
      (veilSize (((0 + 0) + 3) + (1 + 1)) 1 0)^1 = 32 := by
  decide

end Small

end Late
end Retry
