import LateAck
import Probe

set_option autoImplicit false

/-!
# When the sender starts waiting for an answer

Question. The same session and the same stream of records as in `LateAck.lean`: the shared secret
is already loaded, one direction (from Alice to Bob), the stream is fixed, Bob's answer arrives
at any time, the devices restart. In the game of `LateAck.lean`, a request to send an attempt put
its number into the list of attempts in flight even when Alice had no mask under that number; a
restart of Alice after such a request suppressed the answer to a later valid attempt under the
same number (`old_rule_counts`). And a string brought to Alice before Bob had checked the attempt
changed nothing there, although a real Alice waits for an answer from the moment of sending.
Here a different game is given. In it the wait arises exactly when a sending takes place, a
refusal to send leaves no trace, and an early answer is compared with Alice's string. For this
game the failure bound is derived afresh from `Resume.resume_forgery_bound`; theorem T27 remains
a theorem about its own game and is not used here. Everything said refers to the model; there is
no proof for the bench code.

## The sender's state and the steps of the game

Alice's state in the game consists of three parts.

* The place ledger `Sys` of `Resume.lean`: marks of masks and pieces, and the pending attempts
  that Bob has already checked.
* The list `air`: numbers of attempts in flight, which Alice has sent and Bob has not yet
  processed.
* The list `lost`: attempts in flight for whose answer Alice no longer waits.

Alice waits for an answer to the attempt in flight under number `i` when `i` is in `air` and not
in `lost` (`awaits`). After delivery the wait keeps the place ledger, as in `Resume.lean`.

The adversary's strategy is `TPlan`. Steps that are absent from `LateAck.SPlan` or changed:

* `start i`: a request to send under mask `i`. The sending takes place if the mask is spare
  according to the ledger and no attempt under this number is in flight (`mayStart`). Then the
  attempt leaves, its number is put into `air`, and Alice waits for an answer (`start_sent`).
  Otherwise it is a refusal: the ledger, the memo, the lists, the state of the game and the
  history do not change, and there is no step in the tree (`start_refused`). A repeated request
  under the number of an attempt in flight is a refusal (`sent_blocks`); a request under a spent
  mask is a refusal (`used_blocks`, `land_burns`).
* `land i`: the attempt under mask `i` is delivered to Bob. If it is in flight, Bob checks it,
  and its number leaves both lists. If Alice was still waiting for it, the wait passes into the
  place ledger, and Bob's answer is brought by the step `confirm`. If she was no longer waiting,
  no answer is brought to her (`quiet`). If no attempt under this number is in flight, the step
  does nothing (`land_absent`). There is no combined step "send and deliver" in this game: Bob
  processes only what Alice sent earlier.
* `early i z`: Alice is brought the string `z` as the answer to attempt `i`, which Bob has not
  yet processed. If Alice is waiting, this is one comparison with the attempt's confirmation
  string (`early_asked`). If it matches, the game ends with the failure event: Alice would issue
  the key of an attempt that Bob does not have. If it does not match, the wait is cleared, and
  Bob's real answer afterwards will not yield a key (`early_kills`). If Alice is not waiting,
  the step changes nothing (`early_idle`).
* `restartA`: Alice forgets all waits: for attempts in flight (all of them move to `lost`) and
  for attempts already checked by Bob (the place ledger).

The steps `send`, `deliver`, `confirm`, `restartB`, `solo` are as in `LateAck.lean`.

Two empty steps. The step `confirm i` before the delivery of attempt `i` does nothing: Bob's
answer does not exist yet, and a string that the adversary would bring on its own is expressed
by the step `early`. The step `early i z` after the delivery of attempt `i` also does nothing:
the answer to a delivered attempt is brought only by the step `confirm`, with the content set
by the rule `echo` of the step `land`. A string chosen after Bob's answer is not expressed by
the game (see "What is not here").

Who sees the outcome of a local step. The outcome of a request to send is reported to the
strategy by the two branches of the step `start`: the adversary sees whether packets left, and
knowing a refusal only strengthens it. The step `land` is told whether the attempt was in
flight. After the step `early` the game continues only if there was no match; whether Alice was
waiting, the strategy knows itself: it sees the sendings and chooses the restarts and answers.

The place ledger and the device. The device spends a mask at sending. The place ledger marks
the spending at delivery, because new places appear in the order of deliveries. Between these
moments the mask is spare according to the ledger, and sending under it is impossible: its
number is in `air`. An attempt delivered after Alice stopped waiting for it leaves in the place
ledger a pending record without the content of an answer; until Alice's next restart it affects
nothing.

## Three numbers

* `e`: a bound on the number of completed sendings on a path. It does not enter the estimate.
* `r`: a bound on the number of deliveries of attempts in flight and adversary injections on a
  path.
* `q`: a bound on the number of `early` steps on a path, including those Alice does not wait for.

Refused sendings, deliveries without an attempt in flight, `confirm` steps, restarts, sealing of
blocks and deliveries of data packets are unbounded and use none of these numbers.

## What is proved

* `settle_flyT`: the settled tree of the game without stops at a match is the game `Resume.sim`
  for the translated strategy `lowerT` with the receiver's private history. The translation
  follows the ledger, so the equality requires the condition `Good` on the ledger; from the
  initial ledger it holds (`good_init`, `good_step`). There are no premises about the course of
  the game. `settle_watchT` is the same for the game with the watcher of `Fidelity.lean`.
* `await_le_bad`, `await_sum`, `await_bound`, `toeplitz_await`: the failure event (a wrong
  publication, a bad outcome, or a match of an early answer) occurs with probability at most
  `r · bound / |dkeys| + 4r · (1 / 2^(D+v+c+2w) + share / |keys|) + q / 2^c`. The first two
  terms are the same as in `Publish.publish_bound` and `LateAck.late_bound`; the third is the
  price of early answers. `pilot_early`: with the parameters of `IC-PILOT-2` this is
  `5r / 2^64 + r / 2^8446 + q / 2^64 ≤ 6(r + q) / 2^64`.
* `quiet_exact`, `quiet_le_bad`, `early_hits`: the two parts of the event separately. In the
  game without stops at a match, a wrong publication or a bad outcome has probability at most
  the bad outcome of the game `Resume.play` (this is a statement about the authenticity of what
  was issued). The count of matches of an early answer is at most the fraction `q / 2^c` (this
  is a bound on a false issue of a key). There are no bounds on delivery.
* `await_no_slip`, `await_no_gap`: in the game without stops at a match (`mute`) from `p` shared
  masks there is not one variant with a watcher mark: an attempt in flight according to the
  ledger while at delivery the stock has neither it nor Alice's mask; Bob accepted an attempt
  under a mask that the ledger says he does not have; Alice issued the key of a piece that she
  does not have in the game at that moment.
* `Synced`, `sent_real`, `await_sent`: a sending that took place according to the ledger takes a
  mask from the game's stock and creates an attempt in flight, and a delivery finds it in
  flight, for every hash key and every stock made of shared masks. So the comparison of an early
  answer that Alice waits for also takes place: the attempt in flight exists. The count passes
  by the comparisons, as in the game without stops.
* `start_refused`, `start_sent`, `land_absent`, `early_idle`, `early_asked`: the rule of a
  step; equalities from the definition of the game.
* `Tidy`, `tidy_start`, `tidy_land`, `tidy_early`, `tidy_confirm`, `tidy_restartA`,
  `desk_tidy`: only attempts in flight are forgotten, and the mask of each attempt in flight is
  spare according to the ledger; this holds in every leaf of the game without stops at a match
  for any strategy, hash key, stock and randomness.
* `ask_same`, `ask_publishes`: a request under a mask that does not exist yet, made before a
  restart, does not change the game; an attempt under this mask then passes, and its key is used
  for the record.
* `lost_recovers`: an attempt is sent, Alice is restarted before Bob processes it; the late
  answer does not issue a key, and the record goes under the next attempt.
* `early_kills`, `early_cost`, `guess_counts`: an early answer that does not match clears the
  wait; a match costs `1 / 2^c`, and for `c = 1` this fraction is attained.
* `old_rule_counts`: how the T27 game differs on the same run for small parameters.

## Comparison with T27

The formula is the same, with the addition `q / 2^c`. The bound here is derived for all
strategies of the new game on the same ground as T27, not carried over from it: an equality
with the T27 game for an arbitrary schedule does not exist and is not claimed. The discrepancy
is shown on one run: in the T27 game a request under a mask that does not exist yet, before a
restart, deprives Alice of the key of a later attempt (`old_rule_counts`, small parameters); in
the new game it changes nothing (`ask_same`, `ask_publishes`, any parameters). The number `r`
counts the same thing as in T27, except for one case: the step `land` without an attempt in
flight now does nothing and does not use `r`. The number `e` counts only completed sendings.

## Assumptions that stand in the statements and in the definitions

* The shared secret is already loaded: at the start there are `p` shared masks; the hash keys of
  the round and of the data tag are uniform, independent and unknown to the adversary; Alice's
  randomness in each attempt is uniform and independent.
* The source is unchanged, the blocks satisfy `Fits` (as in `Publish.lean`).
* Before the delivery of an attempt the strategy receives no observations of it (as in
  `Defer.lean`). Hence the string of an early answer does not depend on the attempt's
  randomness. Without this assumption the bound on the number of matches is not proved.
* One comparison falls to each attempt: the first answer, early or late, clears the wait.
* The content of the answer after delivery is fixed by the adversary no later than Bob's answer
  (the rule `echo`), as in `Resume.lean`.
* A restart falls into the gap between steps.
* Channels and edits are as in `Retry.lean`: in each delivery of an attempt at most `m` channels
  out of `m + 1` are read, a packet is shifted or replaced only as a whole, the mask number is
  not forged, packets of different attempts are not mixed.

## What is not here

* Games after a match of an early answer. What Alice does with the key of an attempt that Bob
  does not have is not played out: the match is counted wholly into the failure event. So the
  third term bounds the match itself (a false issue of a key), not its consequences for the
  publication.
* A reply string chosen after Bob's answer on the basis of later observations.
* An adversary that uses observation of an attempt in flight; a restart in the middle of a step.
* A link between the names of masks and material on the device and the numbers of places and
  pieces in the ledger, when the order of delivery of attempts differs from the order of
  sending (as in `LateAck.lean`). On the device the number of names is bounded by the depth of
  the name tree; in the model there are as many numbers as needed.
* A correspondence between the ledger and the stock of masks in the game with stops beyond the
  paths up to the first match: `await_no_slip`, `await_no_gap`, `await_sent` and `desk_tidy`
  are stated for the game without stops; that the game with stops follows the same paths up to
  the first match is not stated as a separate theorem (the link between the counts is
  `Probe.flyQ_le`).
* Secrecy of data for this game in one theorem. Confirmation to the sender that a record has
  been issued. A run through a broker with the Toeplitz hash. Proofs for the bench code.
-/

namespace Retry
namespace Await

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize)
open Retry.Data
open Retry.Resume (Sys Memo Slot Hold Ev APlan look step init deadIx memoFind gives holdsA
  aliceSends aliceChecks sim play)
open Retry.Defer (DExp settle flyX flySum noFlights defer_exact flySum_exact Flights)
open Retry.Publish
open Retry.Fidelity (Watch acompile watch slipW gapW)
open Retry.LateAck (quiet without FedA fed_sim checks_toBob)
open Retry.Probe

section Game

variable {d v w c m : Nat}

/-- Adversary strategy for a stream, when the sender starts waiting at an actual sending: at most
`e` completed sendings, at most `r` deliveries of attempts in flight and adversary injections,
and at most `q` early answers on each path.

* `send n j`, `deliver n p`, `confirm i`, `restartA`, `restartB`, `solo` — as in
  `Retry.LateAck.SPlan`.
* `start i` — a request to send the attempt under mask number `i`. The branch `next`: the
  sending took place; the branch `refused`: refusal. After a refusal the stock of sendings is
  unchanged.
* `land i` — delivery to Bob of the attempt under mask `i`: the attack and the rule `echo` are
  the same as in `Resume.APlan.attempt`. The branch `next`: the attempt was in flight and has
  been delivered; the continuation receives the observation and Bob's string. The branch
  `absent`: no attempt under this number is in flight; the stock of deliveries is unchanged.
* `early i z` — Alice is brought the string `z` as the answer to attempt `i` before Bob has
  processed it. The continuation receives nothing: it runs only if there was no match.

The strategy contains no texts: the stream supplies them. -/
inductive TPlan (d v w c m : Nat) : Nat → Nat → Nat → Type where
  | done {e r q : Nat} : TPlan d v w c m e r q
  | send {e r q : Nat} (n : Nat) (j : Nat) (next : Packet d v → TPlan d v w c m e r q) :
      TPlan d v w c m e r q
  | deliver {e r q : Nat} (n : Nat) (packet : Packet d v)
      (next : Bool → TPlan d v w c m e r q) : TPlan d v w c m e r q
  | start {e r q : Nat} (i : Nat) (next : TPlan d v w c m e r q)
      (refused : TPlan d v w c m (e+1) r q) : TPlan d v w c m (e+1) r q
  | land {e r q : Nat} (i : Nat) (attack : Attack (((d + v) + c) + (w + w)) m w)
      (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Option (BitVec c))
      (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → TPlan d v w c m e r q)
      (absent : TPlan d v w c m e (r+1) q) : TPlan d v w c m e (r+1) q
  | early {e r q : Nat} (i : Nat) (z : BitVec c) (next : TPlan d v w c m e r q) :
      TPlan d v w c m e r (q+1)
  | confirm {e r q : Nat} (i : Nat) (next : Bool → TPlan d v w c m e r q) :
      TPlan d v w c m e r q
  | restartA {e r q : Nat} (next : TPlan d v w c m e r q) : TPlan d v w c m e r q
  | restartB {e r q : Nat} (next : TPlan d v w c m e r q) : TPlan d v w c m e r q
  | solo {e r q : Nat} (i : Nat) (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w)
      (next : TPlan d v w c m e r q) : TPlan d v w c m e (r+1) q

/-- In each delivery of an attempt the adversary reads at most `m` channels out of `m + 1`. -/
def TPlan.Incomplete : {e r q : Nat} → TPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, (next p).Incomplete
  | _, _, _, .deliver _ _ next => ∀ ok, (next ok).Incomplete
  | _, _, _, .start _ next refused => next.Incomplete ∧ refused.Incomplete
  | _, _, _, .land _ attack _ next absent =>
    Multipath.tapped attack.taps ≤ m ∧ (∀ vw rp, (next vw rp).Incomplete) ∧ absent.Incomplete
  | _, _, _, .early _ _ next => next.Incomplete
  | _, _, _, .confirm _ next => ∀ b, (next b).Incomplete
  | _, _, _, .restartA next => next.Incomplete
  | _, _, _, .restartB next => next.Incomplete
  | _, _, _, .solo _ _ _ next => next.Incomplete

/-- Whether the attempt under mask number `i` can be sent: the mask is spare according to the
ledger, and no attempt under this number is in flight. -/
def mayStart (s : Sys) (air : List Nat) (i : Nat) : Bool :=
  decide (look Slot.off i s.alice.masks = .spare) && !air.contains i

/-- The attempt under mask number `i` is in flight. The second check (the mask is spare
according to the ledger) holds in all states of the game without stops (`Tidy`, the lemmas
`tidy_*`, `desk_tidy`); it stands in the definition so that the translation into the game
`Resume.sim` is correct in any state. -/
def inAir (s : Sys) (air : List Nat) (i : Nat) : Bool :=
  air.contains i && decide (look Slot.off i s.alice.masks = .spare)

/-- Alice waits for the answer to the attempt in flight under mask number `i`. -/
def awaits (air lost : List Nat) (i : Nat) : Bool := air.contains i && !lost.contains i

/-- Comparison of an early answer: the confirmation string from the round output equals `z`. -/
def confTest (z : BitVec c) : BitVec ((d + v) + c) → Bool := fun out => decide (confOf out = z)

/-- Shape of the memo: by the mask number of an attempt, whether the content of the answer is
assigned. Whether it matches Alice's string, the shape does not store. -/
abbrev Shape : Type := List (Nat × Bool)

/-- Whether the content of the answer is assigned for the attempt under mask number `i`. -/
def shapeFind (i : Nat) : Shape → Bool
  | [] => false
  | (j, b) :: l => if j = i then b else shapeFind i l

/-- Shape of the memo. -/
def shapeOf : Memo → Shape
  | [] => []
  | (j, a) :: l => (j, a.isSome) :: shapeOf l

/-- Verdict by the state of the data game and the receiver's history. -/
def onHist (V : State d v w c m → List (BitVec d) → Bool) :
    Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool :=
  fun _ _ _ _ st hist => V st hist

/-- Verdict by the devices' ledger, the watcher's records and the state of the data game. -/
def onLedger (W : Sys → Watch → State d v w c m → Bool) :
    Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool :=
  fun s _ _ g st _ => W s g st

/-- Verdict by the sender's state: the ledger and the lists of attempts in flight. -/
def onDesk (U : Sys → List Nat → List Nat → Bool) :
    Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool :=
  fun s air lost _ _ _ => U s air lost

/-- The real game: the tree `Retry.Probe.QExp` with the steps of sending and delivering attempts
and with the comparisons of early answers. The game is driven by the place ledger `s` (the rules
of `Resume.step`), the memo `mm` of the content of answers, the lists `air` (attempts in flight)
and `lost` (attempts in flight that Alice no longer waits for), the watcher `g` of
`Fidelity.lean`, the state `st` of the data game and the receiver's private history `hist`. The
verdict `W` is delivered in the leaves; neither it nor the watcher affects the course of the game.

* `send n j`, `deliver n p`, `confirm i`, `restartB`, `solo` — as in `Retry.LateAck.flyS`.
* `start i`. If `mayStart`, the tree has a sending step under number `i`, and the number is
  written into `air`. Otherwise there is no step, and the game follows the branch `refused` with
  the same state.
* `land i`. If the attempt is in flight (`inAir`), the tree has a delivery step under number
  `i`: the ledger performs the step `attempt`, and the memo records whether what the adversary
  decided to bring matches Alice's string; for an attempt from `lost` it brings nothing. The
  number leaves both lists. The branch of the delivery step for the case when the game's stock
  has neither an attempt in flight nor Alice's mask is a leaf with the verdict at that moment
  and a watcher mark; from `p` shared masks it is not reached (`await_no_slip`). If no attempt
  is in flight, there is no step, and the game follows the branch
  `absent`.
* `early i z`. If Alice waits (`awaits`), the tree has a step comparing the round output of the
  attempt with the string `z`, and the number is written into `lost`. Otherwise the tree has a
  comparison that never matches, and the state is unchanged.
* `restartA`. The ledger performs the step `restartA`; all attempts in flight move to `lost`. -/
def flyT (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) →
      Bool) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → TPlan d v w c m e r q → QExp ((d + v) + c) w m e r q
  | _, _, _, s, _, air, lost, g, st, hist, .done => .leaf (W s air lost g st hist)
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next =>
    feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          flyT h codes W s mm air lost g st hist (next (0, 0))
        else
          flyT h codes W s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      (flyT h codes W s mm air lost g st hist (next (0, 0)))
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next =>
    flyT h codes W s mm air lost g (stepCheck h n p st).2 (note hist (opened h n p st))
      (next (stepCheck h n p st).1)
  | _, _, _, s, mm, air, lost, g, st, hist, .start i next refused =>
    if mayStart s air i then .emit i (flyT h codes W s mm (i :: air) lost g st hist next)
    else flyT h codes W s mm air lost g st hist refused
  | _, _, _, s, mm, air, lost, g, st, hist, .land i attack echo next absent =>
    if inAir s air i then
      .deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
        (fun vw a b => flyT h codes W (step s (.attempt i vw.2.2))
          ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
              some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
          (without i air) (without i lost) (g.tried s i vw.2.2)
          (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
            (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
        (.leaf (W s air lost g.slipped st hist))
    else flyT h codes W s mm air lost g st hist absent
  | _, _, _, s, mm, air, lost, g, st, hist, .early i z next =>
    if awaits air lost i then
      .probe i (confTest z) (flyT h codes W s mm air (i :: lost) g st hist next)
    else .probe i (fun _ => false) (flyT h codes W s mm air lost g st hist next)
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next =>
    feed (memoFind i mm)
      (fun ok => flyT h codes W (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
      (flyT h codes W s mm air lost g st hist (next false))
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next =>
    flyT h codes W (step s .restartA) mm air air g st hist next
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next =>
    flyT h codes W (step s .restartB) mm air lost g st hist next
  | _, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next =>
    .solo i key tg (W s air lost g ⟨st.cells, true, st.log⟩ hist)
      (flyT h codes W (step s (.stray i)) mm air lost g st hist next)

/-- Translation of a strategy into a strategy `Resume.APlan`. The translation maintains the
ledger `s` and the shape `sh` of the memo by the same steps as the game, and by them decides
whether a sending took place, whether an attempt is in flight and whether Alice waits. The steps
`start` and `early` disappear in the translation; the step `land` of an attempt in flight
becomes an atomic attempt, and for an attempt from `lost` an attempt with the answer rule
"nothing, ever" (`quiet`); in the step `send n j` the text of block number `j` is substituted.
The continuation of the step `confirm` in the game `Resume.sim` is told only whether Alice
issued the key; by this the translation also continues the ledger. Under the condition `Good`
this is the same ledger as the game's (`good_confirm`). -/
def lowerT (codes : List (BitVec d)) :
    {e r q : Nat} → Sys → Shape → List Nat → List Nat → TPlan d v w c m e r q →
      APlan d v w c m r
  | _, _, _, _, _, _, _, .done => .done
  | _, _, _, s, sh, air, lost, .send n j next =>
    feed codes[j]? (fun x => .send n x (fun p => lowerT codes s sh air lost (next p)))
      (lowerT codes s sh air lost (next (0, 0)))
  | _, _, _, s, sh, air, lost, .deliver n p next =>
    .deliver n p (fun ok => lowerT codes s sh air lost (next ok))
  | _, _, _, s, sh, air, lost, .start i next refused =>
    if mayStart s air i then lowerT codes s sh (i :: air) lost next
    else lowerT codes s sh air lost refused
  | _, _, _, s, sh, air, lost, .land i attack echo next absent =>
    if inAir s air i then
      .attempt i attack (quiet (lost.contains i) echo)
        (fun vw rp => lowerT codes (step s (.attempt i vw.2.2))
          ((i, (quiet (lost.contains i) echo vw rp).isSome) :: sh)
          (without i air) (without i lost) (next vw rp))
        .done
    else lowerT codes s sh air lost absent
  | _, _, _, s, sh, air, lost, .early i _ next =>
    if awaits air lost i then lowerT codes s sh air (i :: lost) next
    else lowerT codes s sh air lost next
  | _, _, _, s, sh, air, lost, .confirm i next =>
    .confirm i (fun b =>
      lowerT codes (if shapeFind i sh then step s (.confirm i b) else s) sh air lost (next b))
  | _, _, _, s, sh, air, _, .restartA next =>
    .restartA (lowerT codes (step s .restartA) sh air air next)
  | _, _, _, s, sh, air, lost, .restartB next =>
    .restartB (lowerT codes (step s .restartB) sh air lost next)
  | _, _, _, s, sh, air, lost, .solo i key tg next =>
    .solo i key tg (lowerT codes (step s (.stray i)) sh air lost next)

/-- The game from the start with a verdict by the state and the receiver's history: the ledger
starts with `p` spare masks on each side, no answers, no attempts in flight, no pieces, empty
history. The game's mask stock is a separate parameter of the count; the bounds take it from
the `p` shared masks. -/
def game (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) (p : Nat) {e r q : Nat}
    (P : TPlan d v w c m e r q) : QExp ((d + v) + c) w m e r q :=
  flyT h codes (onHist V) (init p) [] [] [] Watch.start State.start [] P

/-- The same game from the start with a verdict by the devices' ledger and the watcher's records. -/
def watched (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → Watch → State d v w c m → Bool) (p : Nat) {e r q : Nat}
    (P : TPlan d v w c m e r q) : QExp ((d + v) + c) w m e r q :=
  flyT h codes (onLedger W) (init p) [] [] [] Watch.start State.start [] P

/-- The translated strategy from the start of the game. -/
def lowered (codes : List (BitVec d)) (p : Nat) {e r q : Nat} (P : TPlan d v w c m e r q) :
    APlan d v w c m r :=
  lowerT codes (init p) [] [] [] P

end Game

/-! ## The ledger by which the translation goes -/

section Ledger

open Retry.Resume (Pend Lined PendOk findP dropP issued lined_init lined_step pendOk_find
  look_upd look_append look_lt step_attempt step_confirm upd issue lapseK)

/-- A pending attempt found by mask number is in the list and goes under that mask. -/
theorem findP_mem (i : Nat) : ∀ (l : List Pend) (e : Pend), findP i l = some e →
    e ∈ l ∧ e.mask = i
  | [], _, h => nomatch h
  | q :: l, e, h => by
    have h2 : (if q.mask = i then some q else findP i l) = some e := h
    by_cases eq : q.mask = i
    · rw [ite_eq_left eq] at h2
      have e' : q = e := Option.some.inj h2
      rw [← e']
      exact ⟨List.mem_cons_self, eq⟩
    · rw [ite_eq_right eq] at h2
      have ih := findP_mem i l e h2
      exact ⟨List.mem_cons_of_mem q ih.1, ih.2⟩

/-- A pending attempt left after removing the attempts under mask `i` was in the list and goes
under a different mask. -/
theorem dropP_mem (i : Nat) : ∀ (l : List Pend) (e : Pend), e ∈ dropP i l →
    e ∈ l ∧ e.mask ≠ i
  | [], _, h => nomatch h
  | q :: l, e, h => by
    have h2 : e ∈ (if q.mask = i then dropP i l else q :: dropP i l) := h
    by_cases eq : q.mask = i
    · rw [ite_eq_left eq] at h2
      have ih := dropP_mem i l e h2
      exact ⟨List.mem_cons_of_mem q ih.1, ih.2⟩
    · rw [ite_eq_right eq] at h2
      cases List.mem_cons.mp h2 with
      | inl e' =>
        rw [e']
        exact ⟨List.mem_cons_self, eq⟩
      | inr hm =>
        have ih := dropP_mem i l e hm
        exact ⟨List.mem_cons_of_mem q ih.1, ih.2⟩

/-- Each pending attempt in the list remembers the piece number of the attempt under its mask. -/
theorem pendOk_mem (tries : List Nat) : ∀ (l : List Pend) (e : Pend), PendOk tries l →
    e ∈ l → getAt e.chunk tries = some e.mask
  | [], _, _, h => nomatch h
  | q :: l, e, ok, h => by
    cases List.mem_cons.mp h with
    | inl e' =>
      rw [e']
      exact ok.1
    | inr hm => exact pendOk_mem tries l e ok.2 hm

/-- The ledger the translation works with: it is consistent (`Resume.Lined`), and the piece of
each pending attempt still waits. From the initial ledger this holds after any events
(`good_step`). -/
def Good (s : Sys) : Prop :=
  Lined s ∧ ∀ e : Pend, e ∈ s.alice.pend → look Hold.off e.chunk s.alice.keys = .wait

/-- The initial ledger satisfies the condition `Good`. -/
theorem good_init (p : Nat) : Good (init p) := ⟨lined_init p, fun _ h => nomatch h⟩

/-- An event preserves the condition `Good`. -/
theorem good_step (s : Sys) (ev : Ev) (good : Good s) : Good (step s ev) := by
  refine ⟨lined_step s ev good.1, ?_⟩
  cases ev with
  | attempt i acc =>
    rw [step_attempt]
    split
    · intro e he
      have he' : e ∈ (⟨i, s.alice.keys.length, s.alice.masks.length⟩ : Pend) :: s.alice.pend := he
      show look Hold.off e.chunk (s.alice.keys ++ [Hold.wait]) = .wait
      cases List.mem_cons.mp he' with
      | inl e' =>
        rw [e']
        exact Fidelity.look_snoc Hold.off Hold.wait _ _ rfl
      | inr hm =>
        have hw := good.2 e hm
        have lt : e.chunk < s.alice.keys.length :=
          look_lt Hold.off e.chunk s.alice.keys (by rw [hw]; exact fun e' => Hold.noConfusion e')
        rw [look_append Hold.off e.chunk s.alice.keys _ lt]
        exact hw
    · exact good.2
  | confirm i ok =>
    cases hf : findP i s.alice.pend with
    | none =>
      have e1 : step s (.confirm i ok) = s := by
        rw [step_confirm, hf]
      rw [e1]
      exact good.2
    | some e0 =>
      have e1 : step s (.confirm i ok) =
          ⟨⟨upd (if ok then Resume.grant else Resume.lapse) (e0.born + 1)
              (upd (if ok then Resume.grant else Resume.lapse) e0.born s.alice.masks),
            upd (if ok then issue else lapseK) e0.chunk s.alice.keys, dropP i s.alice.pend⟩,
            s.bob, s.tries⟩ := by
        rw [step_confirm, hf]
      rw [e1]
      intro e he
      have hm := dropP_mem i s.alice.pend e he
      have h0 := findP_mem i s.alice.pend e0 hf
      have ne : e.chunk ≠ e0.chunk := by
        intro eq
        have a1 := pendOk_mem s.tries s.alice.pend e good.1.2 hm.1
        have a2 := pendOk_mem s.tries s.alice.pend e0 good.1.2 h0.1
        rw [eq, a2] at a1
        exact hm.2 ((Option.some.inj a1).symm.trans h0.2)
      show look Hold.off e.chunk (upd (if ok then issue else lapseK) e0.chunk s.alice.keys) = .wait
      rw [look_upd Hold.off _ (by cases ok <;> rfl), ite_eq_right ne]
      exact good.2 e hm.1
  | stray i => exact good.2
  | restartA => exact fun _ h => nomatch h
  | restartB => exact good.2

/-- Under the condition `Good` the ledger after an answer is determined by whether Alice issued
the key: the step with comparison outcome `ok` coincides with the step in which "key issued" is
substituted for `ok`. -/
theorem good_confirm (s : Sys) (i : Nat) (ok : Bool) (good : Good s) :
    step s (.confirm i (gives s i ok)) = step s (.confirm i ok) := by
  cases ok with
  | false => rfl
  | true =>
    cases hf : findP i s.alice.pend with
    | none => rw [step_confirm, step_confirm, hf]
    | some e0 =>
      have hw := good.2 e0 (findP_mem i s.alice.pend e0 hf).1
      have hg : gives s i true = true := by
        show (match findP i s.alice.pend with
          | some e => if look Hold.off e.chunk s.alice.keys = Hold.wait then some e.chunk else none
          | none => none).isSome = true
        rw [hf]
        show (if look Hold.off e0.chunk s.alice.keys = Hold.wait then some e0.chunk
          else none).isSome = true
        rw [ite_eq_left hw]
        rfl
      rw [hg]

end Ledger

/-! ## Shape of the memo -/

section Shapes

/-- The shape of the memo answers "is the content of the answer assigned" as the memo does. -/
theorem shape_find (i : Nat) : ∀ mm : Memo, shapeFind i (shapeOf mm) = (memoFind i mm).isSome
  | [] => rfl
  | (j, a) :: l => by
    show (if j = i then a.isSome else shapeFind i (shapeOf l)) =
      (if j = i then a else memoFind i l).isSome
    by_cases e : j = i
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e]
      exact shape_find i l

/-- The shape of a new memo entry. -/
theorem shapeOf_land (i : Nat) (b x : Bool) (mm : Memo) :
    shapeOf ((i, if b then some x else none) :: mm) = (i, b) :: shapeOf mm := by
  cases b <;> rfl

end Shapes

/-! ## Properties of the translation -/

section Lower

variable {d v w c m : Nat}

/-- The translation seals only the texts of the stream. -/
theorem fedA_lowerT (codes : List (BitVec d)) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (sh : Shape) (air lost : List Nat),
      FedA codes (lowerT codes s sh air lost P)
  | _, _, _, .done, _, _, _, _ => trivial
  | _, _, _, .send n j next, s, sh, air, lost => by
    show FedA codes (feed codes[j]?
      (fun x => APlan.send n x (fun p => lowerT codes s sh air lost (next p)))
      (lowerT codes s sh air lost (next (0, 0))))
    cases hj : codes[j]? with
    | none => exact fedA_lowerT codes (next (0, 0)) s sh air lost
    | some x =>
      exact ⟨List.mem_of_getElem? hj, fun p => fedA_lowerT codes (next p) s sh air lost⟩
  | _, _, _, .deliver _ _ next, s, sh, air, lost =>
    fun ok => fedA_lowerT codes (next ok) s sh air lost
  | _, _, _, .start i next refused, s, sh, air, lost => by
    show FedA codes (if mayStart s air i then lowerT codes s sh (i :: air) lost next
      else lowerT codes s sh air lost refused)
    split
    · exact fedA_lowerT codes next s sh (i :: air) lost
    · exact fedA_lowerT codes refused s sh air lost
  | _, _, _, .land i attack echo next absent, s, sh, air, lost => by
    show FedA codes (if inAir s air i then
        APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => lowerT codes (step s (.attempt i vw.2.2))
            ((i, (quiet (lost.contains i) echo vw rp).isSome) :: sh)
            (without i air) (without i lost) (next vw rp))
          APlan.done
      else lowerT codes s sh air lost absent)
    split
    · exact ⟨fun vw rp => fedA_lowerT codes (next vw rp) _ _ _ _, trivial⟩
    · exact fedA_lowerT codes absent s sh air lost
  | _, _, _, .early i _ next, s, sh, air, lost => by
    show FedA codes (if awaits air lost i then lowerT codes s sh air (i :: lost) next
      else lowerT codes s sh air lost next)
    split
    · exact fedA_lowerT codes next s sh air (i :: lost)
    · exact fedA_lowerT codes next s sh air lost
  | _, _, _, .confirm _ next, _, _, _, _ => fun b => fedA_lowerT codes (next b) _ _ _ _
  | _, _, _, .restartA next, _, _, _, _ => fedA_lowerT codes next _ _ _ _
  | _, _, _, .restartB next, _, _, _, _ => fedA_lowerT codes next _ _ _ _
  | _, _, _, .solo _ _ _ next, _, _, _, _ => fedA_lowerT codes next _ _ _ _

/-- The translation reads the same number of channels in each attempt. -/
theorem lowerT_incomplete (codes : List (BitVec d)) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (sh : Shape) (air lost : List Nat),
      P.Incomplete → (lowerT codes s sh air lost P).Incomplete
  | _, _, _, .done, _, _, _, _, _ => trivial
  | _, _, _, .send n j next, s, sh, air, lost, inc => by
    show APlan.Incomplete (feed codes[j]?
      (fun x => APlan.send n x (fun p => lowerT codes s sh air lost (next p)))
      (lowerT codes s sh air lost (next (0, 0))))
    cases codes[j]? with
    | none => exact lowerT_incomplete codes (next (0, 0)) s sh air lost (inc (0, 0))
    | some x => exact fun p => lowerT_incomplete codes (next p) s sh air lost (inc p)
  | _, _, _, .deliver _ _ next, s, sh, air, lost, inc =>
    fun ok => lowerT_incomplete codes (next ok) s sh air lost (inc ok)
  | _, _, _, .start i next refused, s, sh, air, lost, inc => by
    show APlan.Incomplete (if mayStart s air i then lowerT codes s sh (i :: air) lost next
      else lowerT codes s sh air lost refused)
    split
    · exact lowerT_incomplete codes next s sh (i :: air) lost inc.1
    · exact lowerT_incomplete codes refused s sh air lost inc.2
  | _, _, _, .land i attack echo next absent, s, sh, air, lost, inc => by
    show APlan.Incomplete (if inAir s air i then
        APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => lowerT codes (step s (.attempt i vw.2.2))
            ((i, (quiet (lost.contains i) echo vw rp).isSome) :: sh)
            (without i air) (without i lost) (next vw rp))
          APlan.done
      else lowerT codes s sh air lost absent)
    split
    · exact ⟨inc.1, fun vw rp => lowerT_incomplete codes (next vw rp) _ _ _ _ (inc.2.1 vw rp),
        trivial⟩
    · exact lowerT_incomplete codes absent s sh air lost inc.2.2
  | _, _, _, .early i _ next, s, sh, air, lost, inc => by
    show APlan.Incomplete (if awaits air lost i then lowerT codes s sh air (i :: lost) next
      else lowerT codes s sh air lost next)
    split
    · exact lowerT_incomplete codes next s sh air (i :: lost) inc
    · exact lowerT_incomplete codes next s sh air lost inc
  | _, _, _, .confirm _ next, _, _, _, _, inc =>
    fun b => lowerT_incomplete codes (next b) _ _ _ _ (inc b)
  | _, _, _, .restartA next, _, _, _, _, inc => lowerT_incomplete codes next _ _ _ _ inc
  | _, _, _, .restartB next, _, _, _, _, inc => lowerT_incomplete codes next _ _ _ _ inc
  | _, _, _, .solo _ _ _ next, _, _, _, _, inc => lowerT_incomplete codes next _ _ _ _ inc

/-- At most `2^(d+v)` of the `2^(d+v+c)` round outputs have the confirmation string `z`: the
string is a part of the uniform output. -/
theorem conf_rare (z : BitVec c) :
    2^c * mass (words ((d + v) + c))
        (fun u => if confTest (d := d) (v := v) z u then 1 else 0) ≤ 2^((d + v) + c) := by
  have pt : ∀ (o : BitVec (d + v)) (p : BitVec c),
      (if confTest (d := d) (v := v) z (KeyGrowth.joinKey o p) then 1 else 0) =
        (if p = z then 1 else 0) := by
    intro o p
    show (if decide (padOf (KeyGrowth.joinKey o p) = z) then 1 else 0) = _
    rw [KeyGrowth.padOf_joinKey]
    by_cases e : p = z
    · rw [ite_eq_left e, decide_eq_true e]
      rfl
    · rw [ite_eq_right e, decide_eq_false e]
      rfl
  rw [KeyGrowth.mass_split,
    mass_congr _ (fun o => (mass_congr _ (fun p => pt o p)).trans (one_word z)), mass_const,
    WC.words_length, Nat.mul_one, Nat.pow_add 2 (d + v) c, Nat.mul_comm (2^c) (2^(d + v))]
  exact Nat.le_refl _

/-- In the game tree each comparison of an early answer is rare: at most the fraction `1 / 2^c`
of round outputs has the confirmation string. -/
theorem rare_flyT (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) →
      Bool) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)),
      Rare c (flyT h codes W s mm air lost g st hist P)
  | _, _, _, .done, _, _, _, _, _, _, _ => trivial
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist => by
    show Rare c (feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          flyT h codes W s mm air lost g st hist (next (0, 0))
        else
          flyT h codes W s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      (flyT h codes W s mm air lost g st hist (next (0, 0))))
    cases codes[j]? with
    | none => exact rare_flyT h codes W (next (0, 0)) s mm air lost g st hist
    | some x =>
      show Rare c (if !holdsA s n && aliceSends toBob s n then
          flyT h codes W s mm air lost g st hist (next (0, 0))
        else
          flyT h codes W s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      split
      · exact rare_flyT h codes W (next (0, 0)) s mm air lost g st hist
      · exact rare_flyT h codes W (next _) s mm air lost g _ hist
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist =>
    rare_flyT h codes W (next _) s mm air lost g _ _
  | _, _, _, .start i next refused, s, mm, air, lost, g, st, hist => by
    show Rare c (if mayStart s air i then
        QExp.emit i (flyT h codes W s mm (i :: air) lost g st hist next)
      else flyT h codes W s mm air lost g st hist refused)
    split
    · exact rare_flyT h codes W next s mm (i :: air) lost g st hist
    · exact rare_flyT h codes W refused s mm air lost g st hist
  | _, _, _, .land i attack echo next absent, s, mm, air, lost, g, st, hist => by
    show Rare c (if inAir s air i then
        QExp.deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => flyT h codes W (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
          (QExp.leaf (W s air lost g.slipped st hist))
      else flyT h codes W s mm air lost g st hist absent)
    split
    · exact ⟨fun vw a b => rare_flyT h codes W (next _ _) _ _ _ _ _ _ hist, trivial⟩
    · exact rare_flyT h codes W absent s mm air lost g st hist
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist => by
    show Rare c (if awaits air lost i then
        QExp.probe i (confTest z) (flyT h codes W s mm air (i :: lost) g st hist next)
      else QExp.probe i (fun _ => false) (flyT h codes W s mm air lost g st hist next))
    split
    · exact ⟨conf_rare z, rare_flyT h codes W next s mm air (i :: lost) g st hist⟩
    · refine ⟨?_, rare_flyT h codes W next s mm air lost g st hist⟩
      show 2^c * mass (words ((d + v) + c)) (fun _ => 0) ≤ _
      rw [mass_const, Nat.mul_zero, Nat.mul_zero]
      exact Nat.zero_le _
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist => by
    show Rare c (feed (memoFind i mm)
      (fun ok => flyT h codes W (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
      (flyT h codes W s mm air lost g st hist (next false)))
    cases memoFind i mm with
    | none => exact rare_flyT h codes W (next false) s mm air lost g st hist
    | some ok => exact rare_flyT h codes W (next _) _ mm air lost _ st hist
  | _, _, _, .restartA next, s, mm, air, _, g, st, hist =>
    rare_flyT h codes W next _ mm air air g st hist
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist =>
    rare_flyT h codes W next _ mm air lost g st hist
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist =>
    rare_flyT h codes W next _ mm air lost g st hist

end Lower

/-! ## The settled game tree -/

section Settle

variable {d v w c m : Nat}

/-- From the mark "attempt in flight" it follows that the mask is spare according to the ledger. -/
theorem inAir_spare (s : Sys) (air : List Nat) (i : Nat) (h : inAir s air i = true) :
    look Slot.off i s.alice.masks = .spare := by
  have h2 : (air.contains i && decide (look Slot.off i s.alice.masks = .spare)) = true := h
  rw [Bool.and_eq_true] at h2
  exact of_decide_eq_true h2.2

/-- The settled tree of the game without stops at a match is the game of `RetryData.lean` with
the receiver's private history (`Publish.pcompile`) for the strategy `Resume.sim` of the
translated strategy `lowerT`. True for any strategy, any ledger with the condition `Good`, any
memo, lists, watcher records, state and history: this is a property of the construction. -/
theorem settle_flyT (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)), Good s →
      settle (mute (flyT h codes (onHist V) s mm air lost g st hist P)) =
        pcompile h V st hist (sim toBob s mm (lowerT codes s (shapeOf mm) air lost P))
  | _, _, _, .done, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (feed codes[j]?
        (fun x =>
          if !holdsA s n && aliceSends toBob s n then
            flyT h codes (onHist V) s mm air lost g st hist (next (0, 0))
          else
            flyT h codes (onHist V) s mm air lost g (stepSend h n x st).2 hist
              (next (stepSend h n x st).1))
        (flyT h codes (onHist V) s mm air lost g st hist (next (0, 0))))) =
      pcompile h V st hist (sim toBob s mm (feed codes[j]?
        (fun x => APlan.send n x (fun p => lowerT codes s (shapeOf mm) air lost (next p)))
        (lowerT codes s (shapeOf mm) air lost (next (0, 0)))))
    cases codes[j]? with
    | none => exact settle_flyT h codes V (next (0, 0)) s mm air lost g st hist good
    | some x =>
      show settle (mute (if !holdsA s n && aliceSends toBob s n then
          flyT h codes (onHist V) s mm air lost g st hist (next (0, 0))
        else
          flyT h codes (onHist V) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))) =
        pcompile h V st hist (sim toBob s mm
          (APlan.send n x (fun p => lowerT codes s (shapeOf mm) air lost (next p))))
      rw [sim]
      split
      · exact settle_flyT h codes V (next (0, 0)) s mm air lost g st hist good
      · exact settle_flyT h codes V (next _) s mm air lost g _ hist good
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (flyT h codes (onHist V) s mm air lost g (stepCheck h n p st).2
        (note hist (opened h n p st)) (next (stepCheck h n p st).1))) =
      pcompile h V st hist (sim toBob s mm
        (APlan.deliver n p (fun ok => lowerT codes s (shapeOf mm) air lost (next ok))))
    rw [sim, checks_toBob, Bool.and_false]
    exact settle_flyT h codes V (next _) s mm air lost g _ _ good
  | _, _, _, .start i next refused, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (if mayStart s air i then
        QExp.emit i (flyT h codes (onHist V) s mm (i :: air) lost g st hist next)
      else flyT h codes (onHist V) s mm air lost g st hist refused)) =
      pcompile h V st hist (sim toBob s mm (if mayStart s air i then
        lowerT codes s (shapeOf mm) (i :: air) lost next
      else lowerT codes s (shapeOf mm) air lost refused))
    split
    · exact settle_flyT h codes V next s mm (i :: air) lost g st hist good
    · exact settle_flyT h codes V refused s mm air lost g st hist good
  | _, _, _, .land i attack echo next absent, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (if inAir s air i then
        QExp.deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => flyT h codes (onHist V) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
          (QExp.leaf (V st hist))
      else flyT h codes (onHist V) s mm air lost g st hist absent)) =
      pcompile h V st hist (sim toBob s mm (if inAir s air i then
        APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => lowerT codes (step s (.attempt i vw.2.2))
            ((i, (quiet (lost.contains i) echo vw rp).isSome) :: shapeOf mm)
            (without i air) (without i lost) (next vw rp))
          APlan.done
      else lowerT codes s (shapeOf mm) air lost absent))
    split
    · rename_i hin
      have sp := inAir_spare s air i hin
      show Exp.round i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => settle (mute (flyT h codes (onHist V) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))))
          (Exp.leaf (V st hist)) =
        pcompile h V st hist (sim toBob s mm
          (APlan.attempt i attack (quiet (lost.contains i) echo)
            (fun vw rp => lowerT codes (step s (.attempt i vw.2.2))
              ((i, (quiet (lost.contains i) echo vw rp).isSome) :: shapeOf mm)
              (without i air) (without i lost) (next vw rp))
            APlan.done))
      rw [sim, ite_eq_left sp]
      show _ = Exp.round i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => pcompile h V
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist
            (sim toBob (step s (.attempt i vw.2.2))
              ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                  some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
              (lowerT codes (step s (.attempt i vw.2.2))
                ((i, (quiet (lost.contains i) echo vw (replyOf vw b)).isSome) :: shapeOf mm)
                (without i air) (without i lost) (next vw (replyOf vw b)))))
          (Exp.leaf (V st hist))
      congr 1
      funext vw a b
      have ih := settle_flyT h codes V (next vw (replyOf vw b)) (step s (.attempt i vw.2.2))
        ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
            some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
        (without i air) (without i lost) (g.tried s i vw.2.2)
        (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
          (chunkOf a) (chunkOf b)) hist (good_step s _ good)
      rw [shapeOf_land] at ih
      exact ih
    · exact settle_flyT h codes V absent s mm air lost g st hist good
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (if awaits air lost i then
        QExp.probe i (confTest z) (flyT h codes (onHist V) s mm air (i :: lost) g st hist next)
      else QExp.probe i (fun _ => false)
        (flyT h codes (onHist V) s mm air lost g st hist next))) =
      pcompile h V st hist (sim toBob s mm (if awaits air lost i then
        lowerT codes s (shapeOf mm) air (i :: lost) next
      else lowerT codes s (shapeOf mm) air lost next))
    split
    · exact settle_flyT h codes V next s mm air (i :: lost) g st hist good
    · exact settle_flyT h codes V next s mm air lost g st hist good
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (feed (memoFind i mm)
        (fun ok => flyT h codes (onHist V) (step s (.confirm i ok)) mm air lost
          (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
        (flyT h codes (onHist V) s mm air lost g st hist (next false)))) =
      pcompile h V st hist (sim toBob s mm
        (APlan.confirm i (fun b => lowerT codes
          (if shapeFind i (shapeOf mm) then step s (.confirm i b) else s) (shapeOf mm) air lost
          (next b))))
    rw [sim, shape_find]
    cases memoFind i mm with
    | none => exact settle_flyT h codes V (next false) s mm air lost g st hist good
    | some ok =>
      show settle (mute (flyT h codes (onHist V) (step s (.confirm i ok)) mm air lost
          (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))) =
        pcompile h V st hist (sim toBob (step s (.confirm i ok)) mm
          (lowerT codes (step s (.confirm i (gives s i ok))) (shapeOf mm) air lost
            (next (gives s i ok))))
      rw [good_confirm s i ok good]
      exact settle_flyT h codes V (next _) _ mm air lost _ st hist (good_step s _ good)
  | _, _, _, .restartA next, s, mm, air, _, g, st, hist, good =>
    settle_flyT h codes V next _ mm air air g st hist (good_step s _ good)
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, good =>
    settle_flyT h codes V next _ mm air lost g st hist (good_step s _ good)
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, good => by
    show Exp.solo i key tg (V ⟨st.cells, true, st.log⟩ hist)
        (settle (mute (flyT h codes (onHist V) (step s (.stray i)) mm air lost g st hist
          next))) =
      Exp.solo i key tg (V ⟨st.cells, true, st.log⟩ hist)
        (pcompile h V st hist (sim toBob (step s (.stray i)) mm
          (lowerT codes (step s (.stray i)) (shapeOf mm) air lost next)))
    rw [settle_flyT h codes V next _ mm air lost g st hist (good_step s _ good)]

/-- The settled tree of the game with a verdict by the ledger and the watcher's records: the game
with the watcher `Fidelity.acompile` for the translated strategy `lowerT`. A property of the
construction, like
`settle_flyT`. -/
theorem settle_watchT (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → Watch → State d v w c m → Bool) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)), Good s →
      settle (mute (flyT h codes (onLedger W) s mm air lost g st hist P)) =
        acompile h toBob W s mm g st (lowerT codes s (shapeOf mm) air lost P)
  | _, _, _, .done, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (feed codes[j]?
        (fun x =>
          if !holdsA s n && aliceSends toBob s n then
            flyT h codes (onLedger W) s mm air lost g st hist (next (0, 0))
          else
            flyT h codes (onLedger W) s mm air lost g (stepSend h n x st).2 hist
              (next (stepSend h n x st).1))
        (flyT h codes (onLedger W) s mm air lost g st hist (next (0, 0))))) =
      acompile h toBob W s mm g st (feed codes[j]?
        (fun x => APlan.send n x (fun p => lowerT codes s (shapeOf mm) air lost (next p)))
        (lowerT codes s (shapeOf mm) air lost (next (0, 0))))
    cases codes[j]? with
    | none => exact settle_watchT h codes W (next (0, 0)) s mm air lost g st hist good
    | some x =>
      show settle (mute (if !holdsA s n && aliceSends toBob s n then
          flyT h codes (onLedger W) s mm air lost g st hist (next (0, 0))
        else
          flyT h codes (onLedger W) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))) =
        acompile h toBob W s mm g st
          (APlan.send n x (fun p => lowerT codes s (shapeOf mm) air lost (next p)))
      rw [acompile]
      split
      · exact settle_watchT h codes W (next (0, 0)) s mm air lost g st hist good
      · exact settle_watchT h codes W (next _) s mm air lost g _ hist good
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (flyT h codes (onLedger W) s mm air lost g (stepCheck h n p st).2
        (note hist (opened h n p st)) (next (stepCheck h n p st).1))) =
      acompile h toBob W s mm g st
        (APlan.deliver n p (fun ok => lowerT codes s (shapeOf mm) air lost (next ok)))
    rw [acompile, checks_toBob, Bool.and_false]
    exact settle_watchT h codes W (next _) s mm air lost g _ _ good
  | _, _, _, .start i next refused, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (if mayStart s air i then
        QExp.emit i (flyT h codes (onLedger W) s mm (i :: air) lost g st hist next)
      else flyT h codes (onLedger W) s mm air lost g st hist refused)) =
      acompile h toBob W s mm g st (if mayStart s air i then
        lowerT codes s (shapeOf mm) (i :: air) lost next
      else lowerT codes s (shapeOf mm) air lost refused)
    split
    · exact settle_watchT h codes W next s mm (i :: air) lost g st hist good
    · exact settle_watchT h codes W refused s mm air lost g st hist good
  | _, _, _, .land i attack echo next absent, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (if inAir s air i then
        QExp.deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => flyT h codes (onLedger W) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
          (QExp.leaf (W s g.slipped st))
      else flyT h codes (onLedger W) s mm air lost g st hist absent)) =
      acompile h toBob W s mm g st (if inAir s air i then
        APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => lowerT codes (step s (.attempt i vw.2.2))
            ((i, (quiet (lost.contains i) echo vw rp).isSome) :: shapeOf mm)
            (without i air) (without i lost) (next vw rp))
          APlan.done
      else lowerT codes s (shapeOf mm) air lost absent)
    split
    · rename_i hin
      have sp := inAir_spare s air i hin
      show Exp.round i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => settle (mute (flyT h codes (onLedger W) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))))
          (Exp.leaf (W s g.slipped st)) =
        acompile h toBob W s mm g st
          (APlan.attempt i attack (quiet (lost.contains i) echo)
            (fun vw rp => lowerT codes (step s (.attempt i vw.2.2))
              ((i, (quiet (lost.contains i) echo vw rp).isSome) :: shapeOf mm)
              (without i air) (without i lost) (next vw rp))
            APlan.done)
      rw [acompile, ite_eq_left sp]
      show _ = Exp.round i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => acompile h toBob W (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b))
            (lowerT codes (step s (.attempt i vw.2.2))
              ((i, (quiet (lost.contains i) echo vw (replyOf vw b)).isSome) :: shapeOf mm)
              (without i air) (without i lost) (next vw (replyOf vw b))))
          (Exp.leaf (W s g.slipped st))
      congr 1
      funext vw a b
      have ih := settle_watchT h codes W (next vw (replyOf vw b)) (step s (.attempt i vw.2.2))
        ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
            some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
        (without i air) (without i lost) (g.tried s i vw.2.2)
        (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
          (chunkOf a) (chunkOf b)) hist (good_step s _ good)
      rw [shapeOf_land] at ih
      exact ih
    · exact settle_watchT h codes W absent s mm air lost g st hist good
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (if awaits air lost i then
        QExp.probe i (confTest z)
          (flyT h codes (onLedger W) s mm air (i :: lost) g st hist next)
      else QExp.probe i (fun _ => false)
        (flyT h codes (onLedger W) s mm air lost g st hist next))) =
      acompile h toBob W s mm g st (if awaits air lost i then
        lowerT codes s (shapeOf mm) air (i :: lost) next
      else lowerT codes s (shapeOf mm) air lost next)
    split
    · exact settle_watchT h codes W next s mm air (i :: lost) g st hist good
    · exact settle_watchT h codes W next s mm air lost g st hist good
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (feed (memoFind i mm)
        (fun ok => flyT h codes (onLedger W) (step s (.confirm i ok)) mm air lost
          (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
        (flyT h codes (onLedger W) s mm air lost g st hist (next false)))) =
      acompile h toBob W s mm g st
        (APlan.confirm i (fun b => lowerT codes
          (if shapeFind i (shapeOf mm) then step s (.confirm i b) else s) (shapeOf mm) air lost
          (next b)))
    rw [acompile, shape_find]
    cases memoFind i mm with
    | none => exact settle_watchT h codes W (next false) s mm air lost g st hist good
    | some ok =>
      show settle (mute (flyT h codes (onLedger W) (step s (.confirm i ok)) mm air lost
          (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))) =
        acompile h toBob W (step s (.confirm i ok)) mm (g.answered toBob s i ok st.cells) st
          (lowerT codes (step s (.confirm i (gives s i ok))) (shapeOf mm) air lost
            (next (gives s i ok)))
      rw [good_confirm s i ok good]
      exact settle_watchT h codes W (next _) _ mm air lost _ st hist (good_step s _ good)
  | _, _, _, .restartA next, s, mm, air, _, g, st, hist, good => by
    show settle (mute (flyT h codes (onLedger W) (step s .restartA) mm air air g st hist
        next)) =
      acompile h toBob W s mm g st
        (APlan.restartA (lowerT codes (step s .restartA) (shapeOf mm) air air next))
    rw [acompile]
    exact settle_watchT h codes W next _ mm air air g st hist (good_step s _ good)
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, good => by
    show settle (mute (flyT h codes (onLedger W) (step s .restartB) mm air lost g st hist
        next)) =
      acompile h toBob W s mm g st
        (APlan.restartB (lowerT codes (step s .restartB) (shapeOf mm) air lost next))
    rw [acompile]
    exact settle_watchT h codes W next _ mm air lost g st hist (good_step s _ good)
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, good => by
    show Exp.solo i key tg (W s g ⟨st.cells, true, st.log⟩)
        (settle (mute (flyT h codes (onLedger W) (step s (.stray i)) mm air lost g st hist
          next))) =
      acompile h toBob W s mm g st
        (APlan.solo i key tg (lowerT codes (step s (.stray i)) (shapeOf mm) air lost next))
    rw [acompile, settle_watchT h codes W next _ mm air lost g st hist (good_step s _ good)]

end Settle

/-! ## Sums over hash keys and stock -/

section Sums

variable {K : Type} {g w m : Nat}

/-- The real game with early answers for a uniform hash key and a mask stock of the form `S`. -/
def qSum (keys : List K) (hash : K → BitVec (g + (w + w)) → BitVec w) (S : List MSym)
    {e r q : Nat} (D : QExp g w m e r q) : Nat :=
  mass keys fun k => cellsSum (mconc w) S fun pool => flyQ hash D k pool (noFlights g w m)

/-- An inequality `a · F ≤ b · G + c` at every point gives an inequality for the sums over the
stock. -/
theorem cells_affine {S C : Type} (conc : S → List C) (ss : List S) (a b c : Nat)
    (F G : List C → Nat) (h : ∀ cells, a * F cells ≤ b * G cells + c) :
    a * cellsSum conc ss F ≤ b * cellsSum conc ss G + cellsSize conc ss * c := by
  rw [← Confirm.Loss.cellsSum_scale_left, ← Confirm.Loss.cellsSum_scale_left,
    ← Confirm.Loss.cellsSum_const conc ss c, ← Confirm.Loss.cellsSum_add]
  exact Confirm.Loss.cellsSum_mono conc ss h

/-- Joining the bound with early answers and the bound for the game `Resume.play`: arithmetic. -/
theorem combine (a A Mq Re Mr B Dd : Nat) (summed : a * Mq ≤ a * Re * Mr + Dd)
    (old : A * Mr ≤ B) : a * (A * Mq) ≤ a * (Re * B) + A * Dd := by
  have s1 := Nat.mul_le_mul_left A summed
  have s2 := Nat.mul_le_mul_left (a * Re) old
  have e1 : a * (A * Mq) = A * (a * Mq) := by ac_rfl
  have e2 : A * (a * Re * Mr + Dd) = a * Re * (A * Mr) + A * Dd := by
    rw [Nat.mul_add]
    have e2' : A * (a * Re * Mr) = a * Re * (A * Mr) := by ac_rfl
    rw [e2']
  have e3 : a * (Re * B) = a * Re * B := (Nat.mul_assoc _ _ _).symm
  rw [e1, e3]
  refine Nat.le_trans s1 ?_
  rw [e2]
  exact Nat.add_le_add_right s2 _

end Sums

/-! ## Wrong publication, bad outcome or false issue by an early answer -/

section Main

variable {K KD : Type} {size v w c m : Nat}

/-- The failure event and the bad outcome of the earlier game, by execution. A stream `files`
with the condition `Fits`, any strategy `P`, any hashes, hash key `k` and mask stock; the ledger
starts with `p` shared masks. The failure event of the real game `game` with the verdict
`failV`: the receiver issued a list of records that is not a prefix of the stream; or a bad
outcome occurred; or an early answer matched Alice's string (then the game ends, and what follows
is not played out). The number of such variants, multiplied by `2^c`, is at most the number of
variants with a bad outcome in the game `Resume.play` for the translated strategy (with factors
`2^c` and `roundSize^e`) plus `q` full counts. In fractions: the failure event is at most as
frequent as the bad outcome of the earlier game plus `q / 2^c`. -/
theorem await_le_bad (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (files : List (List (List (BitVec 8))))
    (fits : Fits size files) (k : K) (p : Nat) {e r q : Nat}
    (P : TPlan (8 * size) v w c m e r q) (pool : List (MCell w)) :
    2^c * flyQ hash (game h (codes size files) (failV size files) p P) k pool
        (noFlights _ _ _) ≤
      2^c * ((roundSize (((8 * size + v) + c) + (w + w)) m)^e *
        realX hash (compile h toBob badV State.start
          (play toBob p (lowered (codes size files) p P))) k pool) +
        q * (roundSize (((8 * size + v) + c) + (w + w)) m)^(e + r) := by
  have h1 := probe_bound hash c (game h (codes size files) (failV size files) p P)
    (rare_flyT h _ _ P _ _ _ _ _ _ _) k pool
  have h2 : settle (mute (game h (codes size files) (failV size files) p P)) =
      pcompile h (failV size files) State.start []
        (play toBob p (lowered (codes size files) p P)) :=
    settle_flyT h _ _ P (init p) [] [] [] Watch.start State.start [] (good_init p)
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (pcompile_le hash h (codes size files) (failV size files)
      (fun s hist hb clean => fail_clean size files fits s hist hb clean) k _ State.start []
      pool (fed_sim _ toBob _ _ _ (fedA_lowerT _ P _ _ _ _)) (inv_start _)))) _)

/-- The count of the game without stops at a match and of the game `Resume.play`. For any hash,
hash key, mask stock, texts, strategy and verdict `V`, the number of variants of the game without
stops with the verdict "yes" equals the number of such variants in the game `Resume.play` with
the receiver's private history for the translated strategy, multiplied by `roundSize^e`, the
number of variants of the completed sendings. In fractions it is one and the same number. -/
theorem quiet_exact {d : Nat} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) (p : Nat) {e r q : Nat}
    (P : TPlan d v w c m e r q) (k : K) (pool : List (MCell w)) :
    flyX hash (mute (game h codes V p P)) k pool (noFlights _ _ _) =
      (roundSize (((d + v) + c) + (w + w)) m)^e *
        realX hash (pcompile h V State.start [] (play toBob p (lowered codes p P))) k pool := by
  have h2 : settle (mute (game h codes V p P)) =
      pcompile h V State.start [] (play toBob p (lowered codes p P)) :=
    settle_flyT h _ _ P (init p) [] [] [] Watch.start State.start [] (good_init p)
  rw [defer_exact, h2]

/-- Authenticity of what was issued, separately from early answers. In the game without stops at
a match (an early answer only clears the wait) the number of variants with the event `failV`
(the receiver issued a list of records that is not a prefix of the stream, or a bad outcome
occurred) is at most the number of variants with a bad outcome in the game `Resume.play` for the
translated strategy, multiplied by `roundSize^e`. The conditions are the same as in
`await_le_bad`; early answers do not enter this inequality. -/
theorem quiet_le_bad (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (files : List (List (List (BitVec 8))))
    (fits : Fits size files) (k : K) (p : Nat) {e r q : Nat}
    (P : TPlan (8 * size) v w c m e r q) (pool : List (MCell w)) :
    flyX hash (mute (game h (codes size files) (failV size files) p P)) k pool
        (noFlights _ _ _) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^e *
        realX hash (compile h toBob badV State.start
          (play toBob p (lowered (codes size files) p P))) k pool := by
  have h2 : settle (mute (game h (codes size files) (failV size files) p P)) =
      pcompile h (failV size files) State.start []
        (play toBob p (lowered (codes size files) p P)) :=
    settle_flyT h _ _ P (init p) [] [] [] Watch.start State.start [] (good_init p)
  rw [defer_exact, h2]
  exact Nat.mul_le_mul_left _ (pcompile_le hash h (codes size files) (failV size files)
    (fun s hist hb clean => fail_clean size files fits s hist hb clean) k _ State.start []
    pool (fed_sim _ toBob _ _ _ (fedA_lowerT _ P _ _ _ _)) (inv_start _))

/-- Matches of an early answer separately from the publication. For any hashes, hash key, mask
stock, texts, strategy and verdict, the count of matches of an early answer with Alice's string,
multiplied by `2^c`, is at most `q` full counts. The match count `hitQ` is at least the number of
variants in which at least one early answer matched, so such variants form at most the fraction
`q / 2^c`. This is a bound on a false issue of a key by an early answer; it says nothing about
the publication. -/
theorem early_hits {d : Nat} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) (k : K) (p : Nat) {e r q : Nat}
    (P : TPlan d v w c m e r q) (pool : List (MCell w)) :
    2^c * hitQ hash (game h codes V p P) k pool (noFlights _ _ _) ≤
      q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r) :=
  hit_bound hash c _ (rare_flyT h _ _ P _ _ _ _ _ _ _) k pool

/-- The same for a uniform round hash key and a stock of `p` shared masks. -/
theorem await_sum (keys : List K)
    (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (files : List (List (List (BitVec 8))))
    (fits : Fits size files) (p : Nat) {e r q : Nat} (P : TPlan (8 * size) v w c m e r q) :
    2^c * qSum keys hash (start p) (game h (codes size files) (failV size files) p P) ≤
      2^c * ((roundSize (((8 * size + v) + c) + (w + w)) m)^e *
        realSum keys hash (start p) (compile h toBob badV State.start
          (play toBob p (lowered (codes size files) p P)))) +
        keys.length * (cellsSize (mconc w) (start p) *
          (q * (roundSize (((8 * size + v) + c) + (w + w)) m)^(e + r))) := by
  unfold qSum realSum
  have each : ∀ k : K, 2^c * cellsSum (mconc w) (start p) (fun pool =>
      flyQ hash (game h (codes size files) (failV size files) p P) k pool (noFlights _ _ _)) ≤
      2^c * (roundSize (((8 * size + v) + c) + (w + w)) m)^e *
        cellsSum (mconc w) (start p) (fun pool =>
          realX hash (compile h toBob badV State.start
            (play toBob p (lowered (codes size files) p P))) k pool) +
        cellsSize (mconc w) (start p) *
          (q * (roundSize (((8 * size + v) + c) + (w + w)) m)^(e + r)) := by
    intro k
    refine cells_affine _ _ _ _ _ _ _ (fun pool => ?_)
    rw [Nat.mul_assoc]
    exact await_le_bad hash h files fits k p P pool
  have all := mass_affine keys _ _ _ _ _ each
  rw [Nat.mul_assoc] at all
  exact all

/-- A bound on the failure probability when the sender's wait arises at an actual sending and
the answer may arrive before the attempt is delivered to the receiver. One session with a ready
shared secret of `p` shared masks. The round hash is an exact XOR-universal family, the data tag
hash is a family with the bound `bound`; the hash keys, the mask stock and Alice's randomness are
uniform and independent. The strategy `P` is arbitrary and in each delivery of an attempt reads
at most `m` channels out of `m + 1`. The failure event: the receiver issued a list of records
that is not a prefix of the stream `files`; or a bad outcome of the game occurred; or a string
brought to Alice before the attempt was delivered to Bob matched her confirmation string (Alice
would issue the key of an attempt that Bob does not have). The fraction of variants with this
event is at most
`r · bound / dkeys.length + 4r · (1 / 2^(8·size+v+c+2w) + share / keys.length) + q / 2^c`.
Here `r` is a bound on the number of deliveries of attempts to Bob and adversary injections on
each path, `q` is a bound on the number of early answers, `e` is a bound on the number of
completed sendings (it does not enter the bound). Requests to send that were refused, deliveries
without an attempt in flight, answers after delivery, restarts, sealing of blocks and deliveries
of data packets enter none of these numbers. Conditions on the inputs: the stream satisfies
`Fits`; `dkeys.length ≤ bound · 2^v`. The inequality is written in counts, with the factor
`2^c`; the fraction is obtained by dividing both sides by
`2^c · (|keys| · 2^(8·size+v+c+2w))^r · (2^(8·size+v+c))^r · |dkeys| · |keys| · cellsSize ·
roundSize^(e+r)`. The bound refers to the model; the model and the assumptions are listed in the
header of the module. -/
theorem await_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec (8 * size) → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (files : List (List (List (BitVec 8)))) (fits : Fits size files) (p : Nat) {e r q : Nat}
    (P : TPlan (8 * size) v w c m e r q) (incomplete : P.Incomplete) :
    2^c * ((keys.length * 2^(((8 * size + v) + c) + (w + w)))^r * (2^((8 * size + v) + c))^r *
        mass dkeys (fun kd => qSum keys hash (start p)
          (game (dhash kd) (codes size files) (failV size files) p P))) ≤
      2^c * ((roundSize (((8 * size + v) + c) + (w + w)) m)^e *
        ((keys.length * 2^(((8 * size + v) + c) + (w + w)))^r *
            (keys.length * (cellsSize (mconc w) (start p) *
              (r * bound * vol (8 * size) v w c m r))) +
          dkeys.length *
            (cellsSize (mconc w) (start p) * slack keys share ((8 * size + v) + c) w m r))) +
        (keys.length * 2^(((8 * size + v) + c) + (w + w)))^r * (2^((8 * size + v) + c))^r *
          (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
            (q * (roundSize (((8 * size + v) + c) + (w + w)) m)^(e + r))))) := by
  have summed := mass_affine dkeys (2^c)
    (2^c * (roundSize (((8 * size + v) + c) + (w + w)) m)^e)
    (keys.length * (cellsSize (mconc w) (start p) *
      (q * (roundSize (((8 * size + v) + c) + (w + w)) m)^(e + r))))
    (fun kd => qSum keys hash (start p)
      (game (dhash kd) (codes size files) (failV size files) p P))
    (fun kd => realSum keys hash (start p) (compile (dhash kd) toBob badV State.start
      (play toBob p (lowered (codes size files) p P))))
    (fun kd => by
      rw [Nat.mul_assoc]
      exact await_sum keys hash (dhash kd) files fits p P)
  have old := Resume.resume_forgery_bound xu axu big toBob p (lowered (codes size files) p P)
    (lowerT_incomplete _ P _ _ _ _ incomplete)
  exact combine _ _ _ _ _ _ _ summed old

end Main

/-! ## The Toeplitz profile -/

section Profile

variable {s v w c m : Nat}

/-- A bound on the failure probability for the Toeplitz profile, when the sender's wait arises at
an actual sending and the answer may arrive before the attempt is delivered to the receiver. A
block of `s + 1` bytes, a data tag of `v` bits, a round tag of `w + 1` bits, a confirmation
string of `c` bits; both hashes are Toeplitz, the keys are uniform and unknown to the adversary;
at the start there are `p` shared masks. For any stream `files` with the condition `Fits` and any
strategy `P` that in each delivery of an attempt reads at most `m` channels out of `m + 1`, the
fraction of variants with the failure event (the receiver issued a list of records that is not a
prefix of the stream; or a bad outcome of the game occurred; or an early answer matched Alice's
confirmation string) is at most
`r / 2^v + 4r · (1 / 2^(8(s+1)+v+c+2(w+1)) + 1 / 2^(w+1)) + q / 2^c`. Here `r` is a bound on the
number of deliveries of attempts to Bob and adversary injections on each path, `q` is a bound on
the number of early answers. With the parameters of the profile `IC-PILOT-2` (`s + 1 = 1024`,
`v = c = w + 1 = 64`) this is
`5r / 2^64 + r / 2^8446 + q / 2^64`, which is at most `6(r + q) / 2^64` (`pilot_early`). This is
a bound for the model, not for the bench code. The model and the assumptions are listed in the
header of the module. -/
theorem toeplitz_await (files : List (List (List (BitVec 8)))) (fits : Fits (s+1) files)
    (p : Nat) {e r q : Nat} (P : TPlan (8 * (s+1)) v (w+1) c m e r q)
    (incomplete : P.Incomplete) :
    2^c * (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^((8 * (s+1) + v) + c))^r *
        mass (pubDataKeys s v) (fun kd => qSum (pubKeys s v w c) (Toeplitz.hash (w+1))
          (start p) (game (Toeplitz.hash v kd) (codes (s+1) files) (failV (s+1) files) p P))) ≤
      2^c * ((roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
        (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
            ((pubKeys s v w c).length * (cellsSize (mconc (w+1)) (start p) *
              (r * 2^(8 * s + 7) * vol (8 * (s+1)) v (w+1) c m r))) +
          (pubDataKeys s v).length * (cellsSize (mconc (w+1)) (start p) *
            slack (pubKeys s v w c) (2^(pubBits s v w c)) ((8 * (s+1) + v) + c) (w+1) m r))) +
        ((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
          (2^((8 * (s+1) + v) + c))^r *
          ((pubDataKeys s v).length * ((pubKeys s v w c).length *
            (cellsSize (mconc (w+1)) (start p) *
              (q * (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^(e + r))))) :=
  await_bound (Toeplitz.exact_xu (w+1) (pubBits s v w c)) (Toeplitz.axu v (8 * s + 7))
    (by rw [Toeplitz.lists_length, Nat.pow_add]; exact Nat.le_refl _) files fits p P incomplete

/-- Arithmetic of the profile `IC-PILOT-2` with early answers, in units of `1 / 2^8448`: the bound
`r / 2^64 + 4r · (1 / 2^8448 + 1 / 2^64) + q / 2^64` equals
`5r / 2^64 + r / 2^8446 + q / 2^64` and is at most `6(r + q) / 2^64`. -/
theorem pilot_early (r q : Nat) :
    r * 2^8384 + 4 * r * (1 + 2^8384) + q * 2^8384 =
        5 * (r * 2^8384) + r * 4 + q * 2^8384 ∧
      5 * (r * 2^8384) + r * 4 + q * 2^8384 ≤ 6 * ((r + q) * 2^8384) := by
  have base := LateAck.pilot_numbers r
  refine ⟨by rw [base.1], ?_⟩
  have split : 6 * ((r + q) * 2^8384) = 6 * (r * 2^8384) + 6 * (q * 2^8384) := by
    rw [Nat.add_mul, Nat.mul_add]
  rw [split]
  exact Nat.add_le_add base.2 (Nat.le_mul_of_pos_left _ (by decide))

end Profile

/-! ## The ledger and the mask stock -/

section Agree

variable {K : Type} {d v w c m : Nat}

/-- The devices' ledger does not diverge from the game's mask stock. For a uniform round hash key
and `p` initial shared masks, for any strategy, any stream and any data hash, in the game without
stops at a match there is not one variant in which the watcher marked a divergence: an attempt
in flight according to the ledger while at delivery there is neither an attempt in flight nor
Alice's mask; Bob accepted an attempt under a mask that the ledger says he does not have. The
statement refers to the game without stops; for the game with stops the link of counts is given
by `Probe.flyQ_le`, and that it follows the same paths up to the first match of an early answer
is not stated as a separate theorem. -/
theorem await_no_slip (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (p : Nat) {e r q : Nat} (P : TPlan d v w c m e r q) :
    flySum keys hash (start p) (mute (watched h codes slipW p P)) = 0 := by
  have e1 : settle (mute (watched h codes slipW p P)) =
      watch h toBob slipW p (lowered codes p P) :=
    settle_watchT h codes slipW P (init p) [] [] [] Watch.start State.start [] (good_init p)
  rw [flySum_exact, e1, Fidelity.no_slip_sum, Nat.mul_zero]

/-- Issue of a key and the pieces of the game. Under the same conditions as in `await_no_slip`,
there is not one variant in which Alice issued the key of a piece while the game does not have
this piece. The mark is set at the moment the key is issued, at the step `confirm`; this theorem
does not say that the piece exists later too, when it is used to seal a text: a piece is spent
by the first sealing. -/
theorem await_no_gap (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (p : Nat) {e r q : Nat} (P : TPlan d v w c m e r q) :
    flySum keys hash (start p) (mute (watched h codes gapW p P)) = 0 := by
  have e1 : settle (mute (watched h codes gapW p P)) =
      watch h toBob gapW p (lowered codes p P) :=
    settle_watchT h codes gapW P (init p) [] [] [] Watch.start State.start [] (good_init p)
  rw [flySum_exact, e1, Fidelity.no_gap_sum, Nat.mul_zero]

end Agree

/-! ## The rule of the local start -/

section Rule

open Retry.Resume (look_upd look_append look_lt look_map step_attempt step_confirm upd burn
  upd_length findP)

variable {d v w c m : Nat}

/-- A refusal to send changes nothing. If Alice has no spare mask under number `i` or an attempt
under this number is already in flight, the game after the request is the same game as without
it: the ledger, the memo, the lists of attempts in flight, the state and the history are
unchanged, and there is no step in the tree. In particular, the mask is not spent, no wait is
created, and the request does not affect the fate of a later sending under the same number. -/
theorem start_refused (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    {e r q : Nat} (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (i : Nat) (next : TPlan d v w c m e r q)
    (refused : TPlan d v w c m (e+1) r q) (no : mayStart s air i = false) :
    flyT h codes W s mm air lost g st hist (.start i next refused) =
      flyT h codes W s mm air lost g st hist refused := by
  show (if mayStart s air i then _ else _) = _
  rw [no]
  rfl

/-- A sending that took place is one sending step in the tree: the attempt number is written into
the list of attempts in flight, the rest is unchanged. While the number is in this list and not
in the list of forgotten ones, Alice waits for the answer to this attempt. -/
theorem start_sent (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    {e r q : Nat} (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (i : Nat) (next : TPlan d v w c m e r q)
    (refused : TPlan d v w c m (e+1) r q) (yes : mayStart s air i = true) :
    flyT h codes W s mm air lost g st hist (.start i next refused) =
      QExp.emit i (flyT h codes W s mm (i :: air) lost g st hist next) := by
  show (if mayStart s air i then _ else _) = _
  rw [yes]
  rfl

/-- A delivery without an attempt in flight changes nothing: there is no step in the tree. -/
theorem land_absent (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    {e r q : Nat} (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (i : Nat)
    (attack : Attack (((d + v) + c) + (w + w)) m w)
    (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Option (BitVec c))
    (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → TPlan d v w c m e r q)
    (absent : TPlan d v w c m e (r+1) q) (no : inAir s air i = false) :
    flyT h codes W s mm air lost g st hist (.land i attack echo next absent) =
      flyT h codes W s mm air lost g st hist absent := by
  show (if inAir s air i then _ else _) = _
  rw [no]
  rfl

/-- An early answer to a number that is not among the pending attempts in flight
(`awaits = false`: the attempt is not in flight, the wait is already cleared, or the attempt is
already delivered, in which case the answer to it is brought only by the step `confirm`) changes
nothing: the tree has a comparison that never matches, and the state is unchanged. -/
theorem early_idle (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    {e r q : Nat} (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (i : Nat) (z : BitVec c)
    (next : TPlan d v w c m e r q) (no : awaits air lost i = false) :
    flyT h codes W s mm air lost g st hist (.early i z next) =
      QExp.probe i (fun _ => false) (flyT h codes W s mm air lost g st hist next) := by
  show (if awaits air lost i then _ else _) = _
  rw [no]
  rfl

/-- An early answer that Alice waits for: one comparison with the attempt's string, and the wait
is cleared under any outcome: the attempt number is written into the list of forgotten ones. -/
theorem early_asked (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    {e r q : Nat} (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (i : Nat) (z : BitVec c)
    (next : TPlan d v w c m e r q) (yes : awaits air lost i = true) :
    flyT h codes W s mm air lost g st hist (.early i z next) =
      QExp.probe i (confTest z) (flyT h codes W s mm air (i :: lost) g st hist next) := by
  show (if awaits air lost i then _ else _) = _
  rw [yes]
  rfl

/-- The sender's state is consistent: only attempts that are in flight are forgotten, and the
mask of each attempt in flight is still spare in the place ledger (the place ledger spends it at
delivery). -/
def Tidy (s : Sys) (air lost : List Nat) : Prop :=
  (∀ i, i ∈ lost → i ∈ air) ∧ ∀ i, i ∈ air → look Slot.off i s.alice.masks = .spare

/-- At the start of the game the sender's state is consistent. -/
theorem tidy_init (p : Nat) : Tidy (init p) [] [] :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-- A number remains in the list after removing `i` if it was there and is not `i`. -/
theorem mem_without (i j : Nat) (l : List Nat) : j ∈ without i l ↔ j ∈ l ∧ j ≠ i := by
  unfold without
  rw [List.mem_filter, bne_iff_ne]

/-- Sending is possible only under a mask that is spare according to the ledger. -/
theorem mayStart_spare (s : Sys) (air : List Nat) (i : Nat) (h : mayStart s air i = true) :
    look Slot.off i s.alice.masks = .spare := by
  have h2 : (decide (look Slot.off i s.alice.masks = .spare) && !air.contains i) = true := h
  rw [Bool.and_eq_true] at h2
  exact of_decide_eq_true h2.1

/-- A sending that took place preserves the consistency of the sender's state. -/
theorem tidy_start (s : Sys) (air lost : List Nat) (i : Nat) (t : Tidy s air lost)
    (yes : mayStart s air i = true) : Tidy s (i :: air) lost := by
  refine ⟨fun j hj => List.mem_cons_of_mem i (t.1 j hj), fun j hj => ?_⟩
  cases List.mem_cons.mp hj with
  | inl e' =>
    rw [e']
    exact mayStart_spare s air i yes
  | inr hm => exact t.2 j hm

/-- The delivery of an attempt preserves the consistency of the sender's state. -/
theorem tidy_land (s : Sys) (air lost : List Nat) (i : Nat) (acc : Bool) (t : Tidy s air lost) :
    Tidy (step s (.attempt i acc)) (without i air) (without i lost) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h1 := (mem_without i j lost).mp hj
    exact (mem_without i j air).mpr ⟨t.1 j h1.1, h1.2⟩
  · have h1 := (mem_without i j air).mp hj
    have sp := t.2 j h1.1
    have lt : j < s.alice.masks.length :=
      look_lt Slot.off j _ (by rw [sp]; exact fun e' => Slot.noConfusion e')
    rw [step_attempt]
    split
    · show look Slot.off j (upd burn i s.alice.masks ++ [.wait, .wait]) = .spare
      rw [look_append Slot.off j _ _ (by rw [upd_length]; exact lt), look_upd Slot.off burn rfl,
        ite_eq_right h1.2]
      exact sp
    · exact sp

/-- An early answer that Alice waits for preserves the consistency of the sender's state. -/
theorem tidy_early (s : Sys) (air lost : List Nat) (i : Nat) (t : Tidy s air lost)
    (yes : awaits air lost i = true) : Tidy s air (i :: lost) := by
  refine ⟨fun j hj => ?_, t.2⟩
  cases List.mem_cons.mp hj with
  | inl e' =>
    have h2 : (air.contains i && !lost.contains i) = true := yes
    rw [Bool.and_eq_true] at h2
    rw [e']
    exact List.contains_iff_mem.mp h2.1
  | inr hm => exact t.1 j hm

/-- An answer after delivery preserves consistency: a spare mask remains spare. -/
theorem tidy_confirm (s : Sys) (air lost : List Nat) (i : Nat) (ok : Bool)
    (t : Tidy s air lost) : Tidy (step s (.confirm i ok)) air lost := by
  refine ⟨t.1, fun j hj => ?_⟩
  have sp := t.2 j hj
  rw [step_confirm]
  cases findP i s.alice.pend with
  | none => exact sp
  | some e0 =>
    have keep : ∀ x : Slot, x = .spare →
        (if ok then Resume.grant else Resume.lapse) x = .spare := by
      intro x hx
      rw [hx]
      cases ok <;> rfl
    show look Slot.off j (upd (if ok then Resume.grant else Resume.lapse) (e0.born + 1)
      (upd (if ok then Resume.grant else Resume.lapse) e0.born s.alice.masks)) = .spare
    rw [look_upd Slot.off _ (by cases ok <;> rfl), look_upd Slot.off _ (by cases ok <;> rfl)]
    by_cases e1 : j = e0.born + 1
    · rw [ite_eq_left e1]
      by_cases e2 : j = e0.born
      · rw [ite_eq_left e2]
        exact keep _ (keep _ sp)
      · rw [ite_eq_right e2]
        exact keep _ sp
    · rw [ite_eq_right e1]
      by_cases e2 : j = e0.born
      · rw [ite_eq_left e2]
        exact keep _ sp
      · rw [ite_eq_right e2]
        exact sp

/-- A restart of Alice preserves consistency: exactly the attempts in flight are forgotten. -/
theorem tidy_restartA (s : Sys) (air lost : List Nat) (t : Tidy s air lost) :
    Tidy (step s .restartA) air air := by
  refine ⟨fun _ hj => hj, fun j hj => ?_⟩
  show look Slot.off j (s.alice.masks.map Resume.lapse) = .spare
  rw [look_map Slot.off Resume.lapse rfl, t.2 j hj]
  rfl

/-- An adversary injection to Bob does not change the sender's state. -/
theorem tidy_stray (s : Sys) (air lost : List Nat) (i : Nat) (t : Tidy s air lost) :
    Tidy (step s (.stray i)) air lost := t

/-- While an attempt is in flight, sending under its number once more is impossible. -/
theorem sent_blocks (s : Sys) (air : List Nat) (i : Nat) (h : i ∈ air) :
    mayStart s air i = false := by
  show (decide (look Slot.off i s.alice.masks = .spare) && !air.contains i) = false
  rw [List.contains_iff_mem.mpr h]
  exact Bool.and_false _

/-- After the delivery of an attempt its mask is spent in the ledger. A spent mask stays spent
after any events (`Resume.alice_used_stays`). Together with `sent_blocks` and `used_blocks`:
while the number is in the list of attempts in flight, and after delivery, a repeated request
under it is refused. A count of sending steps under one number on a path is not stated as a
separate theorem. -/
theorem land_burns (s : Sys) (air : List Nat) (i : Nat) (acc : Bool)
    (h : inAir s air i = true) :
    look Slot.off i (step s (.attempt i acc)).alice.masks = .used := by
  have sp := inAir_spare s air i h
  have lt : i < s.alice.masks.length :=
    look_lt Slot.off i _ (by rw [sp]; exact fun e' => Slot.noConfusion e')
  rw [step_attempt, ite_eq_left sp]
  show look Slot.off i (upd burn i s.alice.masks ++ [.wait, .wait]) = .used
  rw [look_append Slot.off i _ _ (by rw [upd_length]; exact lt), look_upd Slot.off burn rfl,
    ite_eq_left rfl, sp]
  rfl

/-- Under a spent mask there is no sending. -/
theorem used_blocks (s : Sys) (air : List Nat) (i : Nat)
    (h : look Slot.off i s.alice.masks = .used) : mayStart s air i = false := by
  show (decide (look Slot.off i s.alice.masks = .spare) && !air.contains i) = false
  rw [h]
  rfl

end Rule

/-! ## Consistency of the sender's state in all leaves of the game -/

section Desk

variable {K : Type} {d v w c m : Nat}

/-- A sending after which the count is always zero gives a zero count. -/
theorem tryEmit_zero {g w m : Nat}
    (cont : BitVec w → List (MCell w) → BitVec (g + (w + w)) →
      Tape (BitVec (g + (w + w))) m → Nat) (skip : Nat) (oa : Option (BitVec w))
    (rest : List (MCell w)) (hc : ∀ a rs key masks, cont a rs key masks = 0) (hs : skip = 0) :
    Defer.tryEmit cont skip oa rest = 0 := by
  cases oa with
  | none => exact hs
  | some a =>
    show Defer.fsum (g + (w + w)) m (fun key masks => cont a rest key masks) = 0
    rw [Defer.fsum_congr (fun key masks => hc a rest key masks), Defer.fsum_const, Nat.mul_zero]

/-- The sender's state is consistent in every leaf of the game. Let the verdict `U` look only at
the ledger and the lists of attempts in flight and not fire on consistent states (`Tidy`). Then
in the game without stops at a match, from a consistent state there is not one variant with the
verdict "yes", for any strategy, hashes, hash key, mask stock and attempts in flight. The theorem
speaks of leaves. For an intermediate state the conclusion is obtained by applying it to the
strategy stopped at that point by the step `done`: the path to the point is the same. Separately
each step preserves `Tidy` (`tidy_start`, `tidy_land`, `tidy_early`, `tidy_confirm`,
`tidy_restartA`,
`tidy_stray`). -/
theorem desk_tidy (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (U : Sys → List Nat → List Nat → Bool)
    (hU : ∀ s air lost, Tidy s air lost → U s air lost = false) (k : K) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : Flights ((d + v) + c) w m), Tidy s air lost →
      flyX hash (mute (flyT h codes (onDesk U) s mm air lost g st hist P)) k pool fl = 0
  | e, r, _, .done, s, _, air, lost, _, _, _, pool, fl, t => by
    show (if U s air lost then 1 else 0) * _ = 0
    rw [hU s air lost t]
    exact Nat.zero_mul _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, t => by
    show flyX hash (mute (feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          flyT h codes (onDesk U) s mm air lost g st hist (next (0, 0))
        else
          flyT h codes (onDesk U) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      (flyT h codes (onDesk U) s mm air lost g st hist (next (0, 0))))) k pool fl = 0
    cases codes[j]? with
    | none => exact desk_tidy hash h codes U hU k (next (0, 0)) s mm air lost g st hist pool fl t
    | some x =>
      show flyX hash (mute (if !holdsA s n && aliceSends toBob s n then
          flyT h codes (onDesk U) s mm air lost g st hist (next (0, 0))
        else
          flyT h codes (onDesk U) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))) k pool fl = 0
      split
      · exact desk_tidy hash h codes U hU k (next (0, 0)) s mm air lost g st hist pool fl t
      · exact desk_tidy hash h codes U hU k (next _) s mm air lost g _ hist pool fl t
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, t =>
    desk_tidy hash h codes U hU k (next _) s mm air lost g _ _ pool fl t
  | _, _, _, .start i next refused, s, mm, air, lost, g, st, hist, pool, fl, t => by
    show flyX hash (mute (if mayStart s air i then
        QExp.emit i (flyT h codes (onDesk U) s mm (i :: air) lost g st hist next)
      else flyT h codes (onDesk U) s mm air lost g st hist refused)) k pool fl = 0
    split
    · rename_i yes
      show Defer.tryEmit _ _ _ _ = 0
      exact tryEmit_zero _ _ _ _
        (fun a rs key masks => desk_tidy hash h codes U hU k next s mm (i :: air) lost g st hist
          rs _ (tidy_start s air lost i t yes))
        (by rw [desk_tidy hash h codes U hU k next s mm (i :: air) lost g st hist pool fl
          (tidy_start s air lost i t yes), Nat.mul_zero])
    · exact desk_tidy hash h codes U hU k refused s mm air lost g st hist pool fl t
  | e, _, _, .land (r := r) i attack echo next absent, s, mm, air, lost, g, st, hist, pool, fl,
      t => by
    show flyX hash (mute (if inAir s air i then
        QExp.deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => flyT h codes (onDesk U) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
          (QExp.leaf (U s air lost))
      else flyT h codes (onDesk U) s mm air lost g st hist absent)) k pool fl = 0
    split
    · have ih : ∀ vw a b ps fl', flyX hash (mute (flyT h codes (onDesk U)
          (step s (.attempt i vw.2.2))
          ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
              some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
          (without i air) (without i lost) (g.tried s i vw.2.2)
          (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
            (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))) k ps fl' = 0 :=
        fun vw a b ps fl' => desk_tidy hash h codes U hU k (next _ _) _ _ _ _ _ _ hist ps fl'
          (tidy_land s air lost i vw.2.2 t)
      show Defer.flyStep _ _ (fl i) = 0
      cases fl i with
      | some f =>
        show roundSize _ m * _ = 0
        refine Nat.mul_eq_zero.mpr (Or.inr ?_)
        exact ih _ _ _ _ _
      | none =>
        exact Fidelity.tryRound_zero _ _ hash attack k _ _
          (fun rs vw y z => ih vw (outOf y) (outOf z) _ fl)
          (fun rs => by
            show roundSize _ m * ((if U s air lost then 1 else 0) * _) = 0
            rw [hU s air lost t]
            show roundSize _ m * (0 * _) = 0
            rw [Nat.zero_mul, Nat.mul_zero])
    · exact desk_tidy hash h codes U hU k absent s mm air lost g st hist pool fl t
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, t => by
    show flyX hash (mute (if awaits air lost i then
        QExp.probe i (confTest z) (flyT h codes (onDesk U) s mm air (i :: lost) g st hist next)
      else QExp.probe i (fun _ => false)
        (flyT h codes (onDesk U) s mm air lost g st hist next))) k pool fl = 0
    split
    · rename_i yes
      exact desk_tidy hash h codes U hU k next s mm air (i :: lost) g st hist pool fl
        (tidy_early s air lost i t yes)
    · exact desk_tidy hash h codes U hU k next s mm air lost g st hist pool fl t
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, t => by
    show flyX hash (mute (feed (memoFind i mm)
      (fun ok => flyT h codes (onDesk U) (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
      (flyT h codes (onDesk U) s mm air lost g st hist (next false)))) k pool fl = 0
    cases memoFind i mm with
    | none => exact desk_tidy hash h codes U hU k (next false) s mm air lost g st hist pool fl t
    | some ok =>
      exact desk_tidy hash h codes U hU k (next _) _ mm air lost _ st hist pool fl
        (tidy_confirm s air lost i ok t)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, t =>
    desk_tidy hash h codes U hU k next _ mm air air g st hist pool fl (tidy_restartA s air lost t)
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, t =>
    desk_tidy hash h codes U hU k next _ mm air lost g st hist pool fl t
  | e, _, _, .solo (r := r) i key tg next, s, mm, air, lost, g, st, hist, pool, fl, t => by
    show trySolo ((if U s air lost then 1 else 0) * _) _ (hash k) key tg _ _ = 0
    exact Fidelity.trySolo_zero _ _ (hash k) key tg _ _
      (by rw [hU s air lost t]; exact Nat.zero_mul _)
      (fun rs => by
        show roundSize _ m * flyX hash (mute (flyT h codes (onDesk U) (step s (.stray i)) mm
          air lost g st hist next)) k rs fl = 0
        rw [desk_tidy hash h codes U hU k next _ mm air lost g st hist rs fl
          (tidy_stray s air lost i t), Nat.mul_zero])

end Desk

/-! ## A sending that took place takes a mask from the game's stock -/

section Sent

open Retry.Fidelity (FitS fitS_attempt fitS_confirm fitS_restartA fitS_stray fitS_init Common
  four look_len0 look_len1 look_len2 modifyAt_snd modifyAt_fst takeRound_some trySolo_at
  start_all)
open Retry.Resume (look_upd look_append look_lt upd_length)
open Retry.Defer (Flight takeA takeFly fsum fsum_congr fsum_const)

variable {K : Type} {g w m : Nat}

/-- A stock cell into which Alice's mask from an attempt in flight has been returned. -/
def backCell (flight : Option (Flight g w m)) (cl : MCell w) : MCell w :=
  match flight with
  | some f => (some f.pad, cl.2)
  | none => cl

/-- The ledger and the list of attempts in flight correspond to the game's mask stock and the
table of attempts in flight. There is a stock `Q` to which the ledger corresponds
(`Fidelity.FitS`) and which is obtained from the game's stock by returning Alice's masks from
the attempts in flight; the attempts in flight according to the table are exactly the numbers in
the list `air`, and all of them stand under numbers of stock cells. -/
def Synced (s : Sys) (mm : Memo) (air : List Nat) (pool : List (MCell w))
    (fl : Flights g w m) : Prop :=
  ∃ Q : List (MCell w), FitS s mm Q ∧ Q.length = pool.length ∧
    (∀ j, look (none, none) j Q = backCell (fl j) (look (none, none) j pool)) ∧
    (∀ j, fl j ≠ none → j ∈ air ∧ j < pool.length) ∧ (∀ j, j ∈ air → fl j ≠ none)

/-- At the start of the game, from a stock of shared masks, the ledger corresponds to the stock,
and nothing is in flight. -/
theorem synced_init (pool : List (MCell w)) (ok : Common pool) :
    Synced (init pool.length) [] [] pool (noFlights g w m) :=
  ⟨pool, fitS_init pool ok, rfl, fun _ => rfl, fun _ hj => absurd rfl hj,
    fun _ hj => (nomatch hj)⟩

/-- A sending that took place: Alice's mask under this number is in the game's stock, and after
the sending the ledger with the list of attempts in flight again corresponds to the stock and
the table of attempts in flight. -/
theorem synced_start (s : Sys) (mm : Memo) (air : List Nat) (pool : List (MCell w))
    (fl : Flights g w m) (i : Nat) (sy : Synced s mm air pool fl)
    (yes : mayStart s air i = true) :
    ∃ a, (look (none, none) i pool).1 = some a ∧
      ∀ (key : BitVec (g + (w + w))) (masks : Tape (BitVec (g + (w + w))) m),
        Synced s mm (i :: air) (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
          (Defer.upd fl i (some ⟨a, key, masks⟩)) := by
  obtain ⟨Q, fit, len, back, in4, in5⟩ := sy
  have sp := mayStart_spare s air i yes
  have nin : i ∉ air := by
    intro hm
    have h2 : (decide (look Slot.off i s.alice.masks = .spare) && !air.contains i) = true := yes
    rw [List.contains_iff_mem.mpr hm, Bool.and_eq_true] at h2
    exact nomatch h2.2
  have fn : fl i = none := by
    cases hf : fl i with
    | none => rfl
    | some f => exact absurd (in4 i (by rw [hf]; exact fun e' => nomatch e')).1 nin
  have hq : look (none, none) i Q = look (none, none) i pool := by
    rw [back i, fn]
    rfl
  have hA : (look (none, none) i pool).1 ≠ none := by
    rw [← hq]
    exact fit.2.2.1 i sp
  cases hcl : look (none, none) i pool with
  | mk x y =>
    rw [hcl] at hA
    cases x with
    | none => exact absurd rfl hA
    | some a =>
      have lt : i < pool.length :=
        look_lt (none, none) i pool (by rw [hcl]; exact fun e' => nomatch e')
      refine ⟨a, rfl, fun key masks => ⟨Q, fit, ?_, ?_, ?_, ?_⟩⟩
      · rw [upd_length]
        exact len
      · intro j
        rw [look_upd (none, none) (fun cl : MCell w => (takeA cl).2) rfl]
        by_cases e' : j = i
        · rw [ite_eq_left e', e', Defer.upd_same, hq, hcl]
          rfl
        · rw [ite_eq_right e', Defer.upd_other fl i j _ e']
          exact back j
      · intro j hj
        rw [upd_length]
        by_cases e' : j = i
        · rw [e']
          exact ⟨List.mem_cons_self, lt⟩
        · rw [Defer.upd_other fl i j _ e'] at hj
          exact ⟨List.mem_cons_of_mem i (in4 j hj).1, (in4 j hj).2⟩
      · intro j hj
        by_cases e' : j = i
        · rw [e', Defer.upd_same]
          exact fun e'' => nomatch e''
        · rw [Defer.upd_other fl i j _ e']
          cases List.mem_cons.mp hj with
          | inl e'' => exact absurd e'' e'
          | inr hm => exact in5 j hm

/-- The delivery of an attempt in flight: after it the ledger with the list of attempts in flight
again corresponds to the stock and the table of attempts in flight. The conditions on what is
substituted from the game are the same as in `Fidelity.fitS_attempt`. -/
theorem synced_land (s : Sys) (mm : Memo) (air : List Nat) (pool : List (MCell w))
    (fl : Flights g w m) (i : Nat) (f : Flight g w m) (sy : Synced s mm air pool fl)
    (yes : inAir s air i = true) (hf : fl i = some f) (acc ack : Bool) (mv : Option Bool)
    (hm : mv = some true → ack = true)
    (hacc : acc = true → (look (none, none) i pool).2 ≠ none) (y z : BitVec (g + (w + w))) :
    Synced (step s (.attempt i acc)) ((i, mv) :: mm) (without i air)
      (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) i pool) ack acc y z)
      (Defer.upd fl i none) := by
  obtain ⟨Q, fit, len, back, in4, in5⟩ := sy
  have sp := inAir_spare s air i yes
  have hqi : look (none, none) i Q = (some f.pad, (look (none, none) i pool).2) := by
    rw [back i, hf]
    rfl
  have far : ∀ j, pool.length ≤ j → Defer.upd fl i none j = none := by
    intro j hj
    by_cases e' : j = i
    · rw [e', Defer.upd_same]
    · rw [Defer.upd_other fl i j _ e']
      cases hfj : fl j with
      | none => rfl
      | some f' =>
        exact absurd (in4 j (by rw [hfj]; exact fun e'' => nomatch e'')).2 (Nat.not_lt.mpr hj)
  have lQ : (Resume.upd (fun cl : MCell w => (takeRound cl).2) i Q).length = pool.length := by
    rw [upd_length]
    exact len
  have lP : (Resume.upd (fun cl : MCell w => (takeFly cl).2) i pool).length = pool.length :=
    upd_length _ _ _
  refine ⟨grown (Resume.upd (fun cl : MCell w => (takeRound cl).2) i Q) ack acc y z,
    fitS_attempt s mm Q i fit sp acc ack mv hm (by
      intro ha
      rw [hqi]
      exact hacc ha) y z, ?_, ?_, ?_, ?_⟩
  · show (_ ++ [_, _]).length = (_ ++ [_, _]).length
    rw [List.length_append, List.length_append, lQ, lP]
  · intro j
    show look (none, none) j
        (Resume.upd (fun cl : MCell w => (takeRound cl).2) i Q ++
          [newCell ack acc (maskOne y) (maskOne z), newCell ack acc (maskTwo y) (maskTwo z)]) =
      backCell (Defer.upd fl i none j) (look (none, none) j
        (Resume.upd (fun cl : MCell w => (takeFly cl).2) i pool ++
          [newCell ack acc (maskOne y) (maskOne z), newCell ack acc (maskTwo y) (maskTwo z)]))
    cases four j pool.length with
    | inl lt =>
      rw [look_append (none, none) j _ _ (by rw [lQ]; exact lt),
        look_append (none, none) j _ _ (by rw [lP]; exact lt),
        look_upd (none, none) (fun cl : MCell w => (takeRound cl).2) rfl,
        look_upd (none, none) (fun cl : MCell w => (takeFly cl).2) rfl]
      by_cases e' : j = i
      · rw [ite_eq_left e', ite_eq_left e', e', Defer.upd_same,
          takeRound_some _ (by rw [hqi]; exact fun e'' => nomatch e'')]
        rfl
      · rw [ite_eq_right e', ite_eq_right e', Defer.upd_other fl i j _ e']
        exact back j
    | inr rest =>
      cases rest with
      | inl e0 =>
        rw [far j (by rw [e0]; exact Nat.le_refl _),
          look_len0 (none, none) _ _ j _ (by rw [lQ]; exact e0),
          look_len0 (none, none) _ _ j _ (by rw [lP]; exact e0)]
        rfl
      | inr rest2 =>
        cases rest2 with
        | inl e1 =>
          rw [far j (by rw [e1]; exact Nat.le_succ _),
            look_len1 (none, none) _ _ j _ (by rw [lQ]; exact e1),
            look_len1 (none, none) _ _ j _ (by rw [lP]; exact e1)]
          rfl
        | inr ge =>
          rw [far j (Nat.le_trans (Nat.le_add_right _ 2) ge),
            look_len2 (none, none) _ _ j _ (by rw [lQ]; exact ge),
            look_len2 (none, none) _ _ j _ (by rw [lP]; exact ge)]
          rfl
  · intro j hj
    have ne : j ≠ i := by
      intro e'
      rw [e', Defer.upd_same] at hj
      exact hj rfl
    rw [Defer.upd_other fl i j _ ne] at hj
    refine ⟨(mem_without i j air).mpr ⟨(in4 j hj).1, ne⟩, ?_⟩
    show j < (_ ++ [_, _]).length
    rw [List.length_append, lP]
    exact Nat.lt_of_lt_of_le (in4 j hj).2 (Nat.le_add_right _ _)
  · intro j hj
    have h1 := (mem_without i j air).mp hj
    rw [Defer.upd_other fl i j _ h1.2]
    exact in5 j h1.1

/-- An adversary injection that Bob rejected: the correspondence is preserved. -/
theorem synced_stray (s : Sys) (mm : Memo) (air : List Nat) (pool : List (MCell w))
    (fl : Flights g w m) (i : Nat) (sy : Synced s mm air pool fl) :
    Synced (step s (.stray i)) mm air
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool) fl := by
  obtain ⟨Q, fit, len, back, in4, in5⟩ := sy
  refine ⟨Resume.upd (fun cl : MCell w => (takeSolo cl).2) i Q, fitS_stray s mm Q i fit, ?_, ?_,
    ?_, in5⟩
  · rw [upd_length, upd_length]
    exact len
  · intro j
    rw [look_upd (none, none) (fun cl : MCell w => (takeSolo cl).2) rfl,
      look_upd (none, none) (fun cl : MCell w => (takeSolo cl).2) rfl]
    by_cases e' : j = i
    · rw [ite_eq_left e', ite_eq_left e', back j]
      cases fl j <;> rfl
    · rw [ite_eq_right e', ite_eq_right e']
      exact back j
  · intro j hj
    rw [upd_length]
    exact in4 j hj

/-- An answer after delivery: the game's stock and the table of attempts in flight do not change,
and the correspondence is preserved. -/
theorem synced_confirm (s : Sys) (mm : Memo) (air : List Nat) (pool : List (MCell w))
    (fl : Flights g w m) (i : Nat) (ok : Bool) (sy : Synced s mm air pool fl)
    (hm : memoFind i mm = some ok) : Synced (step s (.confirm i ok)) mm air pool fl := by
  obtain ⟨Q, fit, rest⟩ := sy
  exact ⟨Q, fitS_confirm s mm Q i ok fit hm, rest⟩

/-- A restart of Alice: the correspondence is preserved. -/
theorem synced_restartA (s : Sys) (mm : Memo) (air : List Nat) (pool : List (MCell w))
    (fl : Flights g w m) (sy : Synced s mm air pool fl) :
    Synced (step s .restartA) mm air pool fl := by
  obtain ⟨Q, fit, rest⟩ := sy
  exact ⟨Q, fitS_restartA s mm Q fit, rest⟩

end Sent

section SentGame

open Retry.Fidelity (Common modifyAt_snd modifyAt_fst trySolo_at start_all)
open Retry.Defer (Flight takeA takeFly fsum fsum_congr fsum_const)

variable {K : Type} {d v w c m : Nat}

/-- A sending that took place according to the ledger takes a mask from the game's stock, and the
delivery finds the attempt in flight, for every hash key and every stock. If the ledger with the
list of attempts in flight corresponds to the game's stock and the table of attempts in flight
(`Synced`), then in the game there is not one variant of Alice's private randomness in which a
sending step did not find Alice's mask in the stock or a delivery step did not find the attempt
in flight (`Probe.missQ`). The count passes by the comparisons of early answers, as in the game
without stops at a match. True for any strategy, hashes, verdict, state of the data game and
history. -/
theorem sent_real (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    (k : K) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : Flights ((d + v) + c) w m), Synced s mm air pool fl →
      missQ hash (flyT h codes W s mm air lost g st hist P) k pool fl = 0
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, sy => by
    show missQ hash (feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          flyT h codes W s mm air lost g st hist (next (0, 0))
        else
          flyT h codes W s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      (flyT h codes W s mm air lost g st hist (next (0, 0)))) k pool fl = 0
    cases codes[j]? with
    | none => exact sent_real hash h codes W k (next (0, 0)) s mm air lost g st hist pool fl sy
    | some x =>
      show missQ hash (if !holdsA s n && aliceSends toBob s n then
          flyT h codes W s mm air lost g st hist (next (0, 0))
        else
          flyT h codes W s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1)) k pool fl = 0
      split
      · exact sent_real hash h codes W k (next (0, 0)) s mm air lost g st hist pool fl sy
      · exact sent_real hash h codes W k (next _) s mm air lost g _ hist pool fl sy
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, sy =>
    sent_real hash h codes W k (next _) s mm air lost g _ _ pool fl sy
  | _, _, _, .start i next refused, s, mm, air, lost, g, st, hist, pool, fl, sy => by
    show missQ hash (if mayStart s air i then
        QExp.emit i (flyT h codes W s mm (i :: air) lost g st hist next)
      else flyT h codes W s mm air lost g st hist refused) k pool fl = 0
    split
    · rename_i yes
      obtain ⟨a, ha, sy'⟩ := synced_start s mm air pool fl i sy yes
      show Defer.tryEmit _ _ (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2 = 0
      rw [modifyAt_fst takeA none (none, none) rfl i pool, modifyAt_snd]
      show Defer.tryEmit _ _ (look (none, none) i pool).1 _ = 0
      rw [ha]
      show fsum _ m (fun key masks => missQ hash
        (flyT h codes W s mm (i :: air) lost g st hist next) k _ _) = 0
      rw [fsum_congr (fun key masks => sent_real hash h codes W k next s mm (i :: air) lost g
        st hist _ _ (sy' key masks)), fsum_const, Nat.mul_zero]
    · exact sent_real hash h codes W k refused s mm air lost g st hist pool fl sy
  | _, _, _, .land i attack echo next absent, s, mm, air, lost, g, st, hist, pool, fl, sy => by
    show missQ hash (if inAir s air i then
        QExp.deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => flyT h codes W (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
          (QExp.leaf (W s air lost g.slipped st hist))
      else flyT h codes W s mm air lost g st hist absent) k pool fl = 0
    split
    · rename_i yes
      have hmem : i ∈ air := by
        have h2 : (air.contains i && decide (look Slot.off i s.alice.masks = .spare)) = true :=
          yes
        rw [Bool.and_eq_true] at h2
        exact List.contains_iff_mem.mp h2.1
      have hfl : fl i ≠ none := by
        obtain ⟨_, _, _, _, _, in5⟩ := sy
        exact in5 i hmem
      show Defer.flyStep _ _ (fl i) = 0
      cases hf : fl i with
      | none => exact absurd hf hfl
      | some f =>
        show roundSize _ m * afterR _ _ (modifyAt takeFly none i pool).2
          (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
          (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) = 0
        rw [modifyAt_fst takeFly none (none, none) rfl i pool, modifyAt_snd]
        refine Nat.mul_eq_zero.mpr (Or.inr ?_)
        show afterR _ _ _ (tryView hash attack k f.pad (look (none, none) i pool).2 f.key
          f.masks) f.key (theirKey hash attack k f.pad (look (none, none) i pool).2 f.key
          f.masks) = 0
        have hacc : (tryView hash attack k f.pad (look (none, none) i pool).2 f.key
            f.masks).2.2 = true → (look (none, none) i pool).2 ≠ none := by
          intro hv hn
          rw [hn] at hv
          cases hv
        generalize tryView hash attack k f.pad (look (none, none) i pool).2 f.key f.masks = vw
          at hacc ⊢
        generalize theirKey hash attack k f.pad (look (none, none) i pool).2 f.key f.masks = z
        unfold afterR
        refine sent_real hash h codes W k (next vw _) _ _ _ _ _ _ hist _ _
          (synced_land s mm air pool fl i f sy yes hf vw.2.2
            (ackOf (quiet (lost.contains i) echo) vw (outOf f.key) (outOf z)) _ ?_ hacc f.key z)
        intro hmv
        by_cases hs : (quiet (lost.contains i) echo vw (replyOf vw (outOf z))).isSome = true
        · rw [ite_eq_left hs] at hmv
          exact Option.some.inj hmv
        · rw [ite_eq_right hs] at hmv
          cases hmv
    · exact sent_real hash h codes W k absent s mm air lost g st hist pool fl sy
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, sy => by
    show missQ hash (if awaits air lost i then
        QExp.probe i (confTest z) (flyT h codes W s mm air (i :: lost) g st hist next)
      else QExp.probe i (fun _ => false) (flyT h codes W s mm air lost g st hist next))
      k pool fl = 0
    split
    · exact sent_real hash h codes W k next s mm air (i :: lost) g st hist pool fl sy
    · exact sent_real hash h codes W k next s mm air lost g st hist pool fl sy
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, sy => by
    show missQ hash (feed (memoFind i mm)
      (fun ok => flyT h codes W (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
      (flyT h codes W s mm air lost g st hist (next false))) k pool fl = 0
    cases hm : memoFind i mm with
    | none => exact sent_real hash h codes W k (next false) s mm air lost g st hist pool fl sy
    | some ok =>
      exact sent_real hash h codes W k (next _) _ mm air lost _ st hist pool fl
        (synced_confirm s mm air pool fl i ok sy hm)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, sy =>
    sent_real hash h codes W k next _ mm air air g st hist pool fl
      (synced_restartA s mm air pool fl sy)
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, sy =>
    sent_real hash h codes W k next _ mm air lost g st hist pool fl sy
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, sy => by
    show trySolo 0 _ (hash k) key tg (modifyAt takeSolo none i pool).1
      (modifyAt takeSolo none i pool).2 = 0
    rw [modifyAt_snd]
    refine trySolo_at _ _ (hash k) key tg _ _ rfl ?_
    show roundSize _ m * missQ hash (flyT h codes W (step s (.stray i)) mm air lost g st hist
      next) k (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool) fl = 0
    rw [sent_real hash h codes W k next _ mm air lost g st hist _ fl
      (synced_stray s mm air pool fl i sy), Nat.mul_zero]

/-- A sending that took place takes a mask from the game's stock, from the start of the game. For
a uniform round hash key and `p` initial shared masks, for any strategy, any texts, data hash
and verdict, in the game there is not one variant in which a sending step did not find Alice's
mask in the stock or a delivery step did not find the attempt in flight. In the game a sending
step stands only where the sending took place according to the ledger, and a delivery step only
for an attempt that is in flight according to the ledger. So each such sending spends a real
mask and creates an attempt in flight, and each such delivery finds it; a refusal to send gives
no step and has nothing to spend (`start_refused`). The count passes by the comparisons of early
answers. -/
theorem await_sent (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    (p : Nat) {e r q : Nat} (P : TPlan d v w c m e r q) :
    mass keys (fun k => cellsSum (mconc w) (start p) (fun pool =>
      missQ hash (flyT h codes W (init p) [] [] [] Watch.start State.start [] P) k pool
        (noFlights _ _ _))) = 0 := by
  have each : ∀ k : K, cellsSum (mconc w) (start p) (fun pool =>
      missQ hash (flyT h codes W (init p) [] [] [] Watch.start State.start [] P) k pool
        (noFlights _ _ _)) = 0 := by
    intro k
    refine start_all (fun pool => missQ hash
      (flyT h codes W (init p) [] [] [] Watch.start State.start [] P) k pool
        (noFlights _ _ _)) p [] trivial ?_
    intro pool ok hl
    have hp : pool.length = p := by
      rw [hl]
      exact Nat.zero_add p
    subst hp
    exact sent_real hash h codes W k P (init pool.length) [] [] [] Watch.start State.start []
      pool (noFlights _ _ _) (synced_init pool ok)
  rw [mass_congr _ each, mass_const, Nat.mul_zero]

end SentGame

/-! ## Examples -/

section Example

open Retry.LateAck (exactV calmV usedV exact_clean calm_clean one_published sealed_zero
  silent_attempt_zero SPlan)

variable {K : Type} {size v w c m : Nat}

/-- The count of the game without early answers is zero if the count of the game `Resume.play`
for the translated strategy is zero. -/
theorem plain_zero {d : Nat} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) (p : Nat) {e r : Nat}
    (P : TPlan d v w c m e r 0) (k : K) (pool : List (MCell w))
    (z : realX hash (pcompile h V State.start [] (play toBob p (lowered codes p P))) k pool =
      0) :
    flyQ hash (game h codes V p P) k pool (noFlights _ _ _) = 0 := by
  have h1 := probe_bound hash c (game h codes V p P) (rare_flyT h _ _ P _ _ _ _ _ _ _) k pool
  have h2 : settle (mute (game h codes V p P)) =
      pcompile h V State.start [] (play toBob p (lowered codes p P)) :=
    settle_flyT h _ _ P (init p) [] [] [] Watch.start State.start [] (good_init p)
  rw [h2, z, Nat.mul_zero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at h1
  cases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h1) with
  | inl hp => exact absurd hp (Nat.ne_of_gt (Nat.two_pow_pos c))
  | inr hq => exact hq

/-- The count of the game without stops at a match is zero if the count of the game
`Resume.play` for the translated strategy is zero. -/
theorem quiet_zero {d : Nat} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) (p : Nat) {e r q : Nat}
    (P : TPlan d v w c m e r q) (k : K) (pool : List (MCell w))
    (z : realX hash (pcompile h V State.start [] (play toBob p (lowered codes p P))) k pool =
      0) :
    flyX hash (mute (game h codes V p P)) k pool (noFlights _ _ _) = 0 := by
  rw [quiet_exact, z, Nat.mul_zero]

/-- A run after a restart, without an extra request. At the start the sides have one shared mask,
number 0. Alice restarts, sends an attempt under mask 0, Bob accepts it, Alice receives the
answer and with it two new masks (numbers 1 and 2). Then she sends an attempt under mask 1, Bob
accepts it too, Alice receives the answer. Under the piece of this second attempt the single
block of the record is sealed, and the packet is brought to the receiver. -/
def plainRun (size : Nat) (taps : Tape Bool (m+1)) : TPlan (8 * size) v w c m 2 2 0 :=
  .restartA (.start 0 (.land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
    .confirm 0 (fun _ => .start 1 (.land 1 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
      .confirm 1 (fun _ => .send 1 0 (fun p => .deliver 1 p (fun _ => .done))))
      .done) .done))
    .done) .done)

/-- The same run, but at the very start, before the restart, Alice is asked to send under mask 1,
which she does not have yet. -/
def askRun (size : Nat) (taps : Tape Bool (m+1)) : TPlan (8 * size) v w c m 2 2 0 :=
  .start 1 .done (plainRun size taps)

/-- A request under a mask that does not exist yet does not change the game. For any verdict,
stream and data hash, the game from the ledger with one mask for the run `askRun` is the same
tree as for the run `plainRun`: all counts and all observations of the strategy coincide. The
restart stands in both runs; only the request is compared. In the T27 game (`LateAck.flyS`) such
a request on the same run changed the outcome: `old_rule_counts` (small parameters). -/
theorem ask_same (h : BitVec (8 * size) → BitVec v) (codes : List (BitVec (8 * size)))
    (W : Sys → List Nat → List Nat → Watch → State (8 * size) v w c m →
      List (BitVec (8 * size)) → Bool) (taps : Tape Bool (m+1)) :
    flyT h codes W (init 1) [] [] [] Watch.start State.start [] (askRun size taps) =
      flyT h codes W (init 1) [] [] [] Watch.start State.start [] (plainRun size taps) :=
  start_refused h codes W (init 1) [] [] [] Watch.start State.start [] 1 .done
    (plainRun size taps) rfl

/-- A substantive example: a request without a mask, a restart, then the same mask appears, and
its answer is used. A record of one piece `c0`; at the start one shared mask `a0`. In the run
`askRun`, for any round hash, hash key `k`, data tag hash, Alice's private randomness and set of
channels read, if the record fits in a block, there is not one variant in which the receiver
issued anything other than exactly the one record `c0` or a bad outcome occurred. The record
`c0` is arbitrary, including non-empty. In the run the single sealing of a text stands under the
piece of the attempt under mask 1, the very one for which a sending was refused at the start of
the run; since the record was issued, Alice received and used the key of this attempt: the
refusal did not affect it. -/
theorem ask_publishes (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 : List (BitVec 8))
    (fit : c0.length + 6 ≤ size) (short : c0.length < 32768) (k : K) (a0 : BitVec w) :
    flyQ hash (game h (codes size [[c0]]) (exactV size [c0]) 1 (askRun size taps)) k
        [(some a0, some a0)] (noFlights _ _ _) = 0 := by
  have same : game h (codes size [[c0]]) (exactV size [c0]) 1 (askRun size taps) =
      game h (codes size [[c0]]) (exactV size [c0]) 1 (plainRun (v := v) (w := w) (c := c)
        size taps) := ask_same h _ _ taps
  rw [same]
  apply plain_zero
  refine honest_attempt_zero hash h _ taps State.start [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  refine honest_attempt_zero hash h _ taps _ [] _ _ k [(none, none)] _ (maskOne key0) ?_
  intro o1 t1 key1
  refine sealed_zero hash h _ k _ (code size ⟨0, true, c0⟩) (chunkOf (outOf key1)) [_] _ false _
    [] _ ?_
  show (if exactV size [c0] ⟨_, false, _⟩ [code size ⟨0, true, c0⟩] then 1 else 0) * _ = 0
  rw [exact_clean size [c0] _ _ _ (one_published size c0 fit short)]
  exact Nat.zero_mul _

/-- An attempt is sent, and Alice is restarted before Bob has processed it. At the start there
are two shared masks. Alice sends an attempt under mask 0 and restarts. Then the attempt is
delivered, Bob accepts it; his answer is brought to Alice, and the strategy tries to seal block
0 under piece 0. Then Alice sends an attempt under mask 1, Bob accepts it, Alice receives the
answer; block 0 is sealed under piece 1, and the packet is brought to the receiver. -/
def lostRun (size : Nat) (taps : Tape Bool (m+1)) : TPlan (8 * size) v w c m 2 2 0 :=
  .start 0 (.restartA (.land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
    .confirm 0 (fun _ => .send 0 0 (fun _ =>
      .start 1 (.land 1 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
        .confirm 1 (fun _ => .send 1 0 (fun p => .deliver 1 p (fun _ => .done))))
        .done) .done)))
    .done)) .done

/-- A substantive example: a late answer does not issue a forgotten key, and the work continues
under the next mask. A record of one piece `c0`; at the start two shared masks. In the run
`lostRun`, for any hashes, hash key, Alice's private randomness and set of channels read, if the
record fits in a block, there is not one variant in which the receiver issued anything other
than exactly the one record `c0`, a bad outcome occurred, the sender sealed anything under piece
0, or the receiver does not have piece 0. The wait for the attempt under mask 0 disappeared at
the restart: Bob's answer that came later did not give Alice a key, and the attempt to seal a
block under this piece did nothing; the piece remained untouched at Bob. The record went under
the key of the attempt under mask 1. -/
theorem lost_recovers (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 : List (BitVec 8))
    (fit : c0.length + 6 ≤ size) (short : c0.length < 32768) (k : K) (a0 a1 : BitVec w) :
    flyQ hash (game h (codes size [[c0]]) (calmV size [c0] 0) 2 (lostRun size taps)) k
        [(some a0, some a0), (some a1, some a1)] (noFlights _ _ _) = 0 := by
  apply plain_zero
  refine silent_attempt_zero hash h _ taps State.start [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  refine honest_attempt_zero hash h _ taps _ [] _ _ k [(none, none)] _ a1 ?_
  intro o1 t1 key1
  refine sealed_zero hash h _ k _ (code size ⟨0, true, c0⟩) (chunkOf (outOf key1)) [_] _ false _
    [] _ ?_
  show (if calmV size [c0] 0
      ⟨[⟨none, some (chunkOf (outOf key0)), none⟩,
        ⟨none, none, some (code size ⟨0, true, c0⟩)⟩], false, _⟩
      [code size ⟨0, true, c0⟩]
    then 1 else 0) * _ = 0
  rw [calm_clean size [c0] 0 _ _ _ (one_published size c0 fit short) rfl rfl]
  exact Nat.zero_mul _

/-- An early answer. Alice sends an attempt under mask 0; before the attempt reaches Bob, Alice
is brought the string `z`. Then the attempt is delivered, Bob accepts it; Alice is brought his
real answer, and the strategy tries to seal block 0 under piece 0. -/
def earlyRun (size : Nat) (taps : Tape Bool (m+1)) (z : BitVec c) :
    TPlan (8 * size) v w c m 1 1 1 :=
  .start 0 (.early 0 z (.land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
    .confirm 0 (fun _ => .send 0 0 (fun _ => .done)))
    .done)) .done

/-- An early answer clears the wait. In the run `earlyRun`, for any hashes, hash key, shared
initial mask, Alice's private randomness, set of channels read and string `z`, in the game
without stops at a match (an early answer clears the wait under any outcome of the comparison,
and the game goes on) there is not one variant in which something is sealed under piece 0, the
receiver issued anything, a bad outcome occurred, or the receiver does not have piece 0. In
particular, there is no such variant among those in which the string `z` did not match Alice's
string. The wait for the attempt was cleared by the very first answer, so Bob's real answer that
came later did not give Alice a key; the piece remained untouched at Bob. -/
theorem early_kills (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (z : BitVec c)
    (c0 : List (BitVec 8)) (k : K) (a0 : BitVec w) :
    flyX hash (mute (game h (codes size [[c0]]) (calmV size [] 0) 1 (earlyRun size taps z))) k
        [(some a0, some a0)] (noFlights _ _ _) = 0 := by
  apply quiet_zero
  refine silent_attempt_zero hash h _ taps State.start [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  show (if calmV size [] 0
      ⟨[⟨none, some (chunkOf (outOf key0)), none⟩], false, _⟩ []
    then 1 else 0) * _ = 0
  rw [calm_clean size [] 0 _ _ [] rfl rfl rfl]
  exact Nat.zero_mul _

/-- The price of an early answer in the run `earlyRun`. For any hashes, hash key, shared initial
mask, set of channels read and string `z`, the number of variants of Alice's private randomness
in which anything listed in `early_kills` happened or the string `z` matched Alice's string is at
most the fraction `1 / 2^c` of all variants: `2^c` such counts are at most one full count. -/
theorem early_cost (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (z : BitVec c)
    (c0 : List (BitVec 8)) (k : K) (a0 : BitVec w) :
    2^c * flyQ hash (game h (codes size [[c0]]) (calmV size [] 0) 1 (earlyRun size taps z)) k
        [(some a0, some a0)] (noFlights _ _ _) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^(1 + 1) := by
  have h1 := Nat.mul_le_mul_left (2^c) (flyQ_le hash
    (game h (codes size [[c0]]) (calmV size [] 0) 1 (earlyRun size taps z)) k
    [(some a0, some a0)] (noFlights _ _ _))
  rw [early_kills hash h taps z c0 k a0, Nat.zero_add] at h1
  have h2 := hit_bound hash c
    (game h (codes size [[c0]]) (calmV size [] 0) 1 (earlyRun size taps z))
    (rare_flyT h _ _ _ _ _ _ _ _ _ _) k [(some a0, some a0)]
  rw [Nat.one_mul] at h2
  exact Nat.le_trans h1 h2

/-- An early answer by guess for `c = 1`, the attempt is never delivered. -/
def guessRun (z : BitVec 1) : TPlan 0 0 1 1 0 1 0 1 := .start 0 (.early 0 z .done) .done

/-- The definitions are non-empty, and the term `q / 2^c` is attained. In the run `guessRun`
(`q = 1`, `c = 1`), under a verdict that by itself never fires, the early answer matches Alice's
string in 4 of the 8 variants of her private randomness, for each of the two strings `z`: for
`c = 1` this is one half, that is, `1 / 2^c`. The attempt is not delivered to Bob, so without
accounting for early answers such an issue of a key would not occur in the game at all. -/
theorem guess_counts :
    flyQ (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
        (game (fun x => x) [] (fun _ _ => false) 1 (guessRun 0)) () [(some 0, some 0)]
        (noFlights _ _ _) = 4 ∧
      flyQ (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
        (game (fun x => x) [] (fun _ _ => false) 1 (guessRun 1)) () [(some 0, some 0)]
        (noFlights _ _ _) = 4 ∧
      (roundSize (((0 + 0) + 1) + (1 + 1)) 0)^(1 + 0) = 8 := by
  decide

/-- A T27 run after a restart: two honest attempts, the answer to the second is used. -/
def oldAfter : SPlan 0 0 1 1 0 0 2 :=
  .restartA (.land 0 (Attack.passive (.cons false .nil)) (fun _ x => x) (fun _ _ =>
    .confirm 0 (fun _ => .land 1 (Attack.passive (.cons false .nil)) (fun _ x => x) (fun _ _ =>
      .confirm 1 (fun _ => .send 1 0 (fun _ => .done))) .done)) .done)

/-- The count of variants of the T27 game in which a text is sealed under piece 1. -/
def oldUsed {e : Nat} (P : SPlan 0 0 1 1 0 e 2) : Nat :=
  flyX (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (LateAck.game (fun x => x) [0] (fun st _ => usedV 1 st) 1 P) ()
    [(some 0, some 0)] (noFlights _ _ _)

/-- How the T27 game differs from the game of this module. In the T27 game a request to send
under a mask that does not exist yet put its number into the list of attempts in flight, and a
restart of Alice put it into the list of forgotten ones. In the run `oldAfter` from one shared
mask the piece of the second attempt is used in all 64 variants out of 64; with such a request
before the same run, in none of 512. In the game of this module a refused request changes
nothing (`ask_same`, `ask_publishes`). The T27 bound is proved for the T27 game; for the game of
this module a bound of the same form with the addition `q / 2^c` is proved (`await_bound`). The
games differ in which run of the devices the strategy answers. The run here is the same as
`plainRun`, but for small parameters and in the notation of the T27 strategy. -/
theorem old_rule_counts : oldUsed oldAfter = 64 ∧ oldUsed (.emit 1 oldAfter) = 0 := by
  decide

end Example

end Await
end Retry
