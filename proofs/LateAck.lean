import Publish

set_option autoImplicit false

/-!
# Publishing records with a late acknowledgement and restarts

Question. The same session and the same stream of records as in `Publish.lean`: the shared
secret is already loaded, one direction (from Alice to Bob), the stream is given. But now Bob's
answer to an attempt reaches Alice at any time, including after the next attempt, and the
devices restart. What is the probability that the receiver publishes a list of records that is
not a prefix of what was sent?

What there was. In `Publish.lean` the acknowledgement is part of the delivery of the attempt,
and there are no restarts. In `Resume.lean` there are a late answer and restarts, but the
attempt is atomic, and there is no stream or publication. Here these two games are joined, and
the bound of `Publish.lean` is carried over to the joined game. Everything said below refers
to the model; there is no proof for the code of the bench.

## The game

The adversary strategy is `SPlan`. The steps: seal a block of the stream under a piece
(`send n j`), bring a data packet to the receiver (`deliver`), send an attempt (`emit`),
deliver an attempt to Bob (`land`), bring Alice an answer to an attempt (`confirm`), restart
Alice or Bob (`restartA`, `restartB`), bring Bob the adversary's own sending (`solo`). The
order of the steps is arbitrary.

The rules of the devices are `Resume.step`: an attempt only under a spare mask; an answer is
recognized by the mask number of the attempt; one comparison falls to each attempt; Alice issues
the key of a piece only on a matching answer, while the attempt is waiting. The sender seals a
block under a piece only if the key of this piece is issued at Alice.

The real game is `flyS` (from the start, `game`): the tree `Retry.Defer.DExp`, in which an
attempt is sent and delivered by two different steps. The receiver keeps a private history of
plaintexts, as in `Publish.lean`; the publication and the events `wrongV`, `failV` are the
same. What Alice is to do, the game decides by the device ledger `Sys`. This reading is correct
as long as the ledger corresponds to the mask reserve of the game; for a reserve of `p` shared
masks this is proved also with attempts in flight (`flights_no_slip`, `flights_no_gap`).

## Three numbers

* The name of an attempt is the number of the mask `i` under which it goes. A mask is consumed
  once (`Resume.alice_mask_once`), so the number names one attempt. This number stands in the
  steps `emit i`, `land i` and in the answer `confirm i`.
* The piece number `n` is the ordinal number of the attempt among those delivered to Bob, in
  delivery order: the piece number `n` was given by the attempt under the mask `tries[n]` of
  the ledger (`Resume.answer_names_attempt`). With this number the steps `send n j` and
  `deliver n p` name the piece.
* The block number `j` is the place of the block in the stream. It is also written inside the
  protected text (`Records.Block.seq`), and the receiver assembles the records by it.

The strategy links them: the step `send n j` means "block `j` under piece `n`". The sender
executes it only if the key of piece `n` is issued by the ledger, that is, if a matching answer
arrived for the attempt under the mask `tries[n]` while it was waiting. In the example
`cross_publishes` the name of an attempt and the number of its piece differ. On the device the
piece is called by the name of the mask of its attempt (`Devices.lean`, bench). The agreement of
the memory by names with the ledger by places is proved for an atomic attempt
(`Devices.devices_match_ledger`); for a run in which the delivery order of attempts differs from
the sending order, it is not proved.

## What is kept at a restart

In the model:

* A restart does not change: the hash keys; the mask reserve of the game; the marks of masks and
  pieces in the ledger, except the places allotted to waiting attempts; the state of the game
  with data, that is, the pieces themselves and the marks "a text is already sealed under the
  piece", "a packet is already checked under the piece"; the receiver's history, that is, all
  accepted blocks and everything issued. The sender's stream is given once and is the same after
  a restart.
* A restart of Alice erases the attempts for which she is waiting for an answer, both those
  already delivered to Bob and those in flight; the places allotted to their new masks and piece
  are marked empty. Alice will no longer issue the key of such an attempt, and its new masks will
  not come to Alice. At Bob the piece and the masks remain; Alice does not use them, while the
  adversary may still bring Bob a packet under this piece or an own sending under these masks. A
  restart of Bob changes nothing.
* A restart is possible between any two steps of the game: between the sending of an attempt and
  its delivery, between Bob's answer and the arrival of the answer at Alice, between the sealing
  of a block and the delivery of the packet. There is no restart in the middle of a step.
* The strategy is told: at the step `send`, the sender's packet (zero if the step is not
  executed); at the step `deliver`, the receiver's answer; at the step `land`, the observation
  of the attempt and Bob's string, but not whether the answer will match Alice's string; at the
  step `confirm`, whether Alice issued the key. It chooses the restarts itself. It does not
  receive the receiver's history or the values of pieces and masks.

## Delay of a whole attempt

The delay between the sending and the delivery of an attempt from `Publish.lean` is kept: the
steps `emit` and `land` stand anywhere in the strategy relative to answers and restarts (an
example is `cross_publishes`). Three reservations.

* Before the delivery of an attempt the strategy receives no observations of it (as in
  `Defer.lean`).
* An answer to an attempt has content only after its delivery to Bob: before that the step
  `confirm` changes nothing (`early_answer_inert`). A string that the adversary would bring to
  Alice before Bob's answer is not played by the game. This is the remaining gap: the real
  Alice waits for an answer from the moment of sending and would compare such a string with her
  own.
* A restart of Alice with an attempt in flight is an explicit transition. The numbers of
  attempts in flight are kept in the list `air`; at a restart all of them move to the list
  `lost`. An attempt from `lost` is delivered to Bob as usual, and he may accept it; no answer
  to it is brought to Alice, as if the adversary had decided to bring nothing (`quiet`). An
  example is `flight_forgotten`. The lists are kept by the steps of the strategy: a step
  `emit i` placed where Alice has no spare mask `i` sends nothing, but the number `i` counts as
  "in flight" until the step `land i`. If an Alice restart stands between them, a subsequent
  attempt under the mask `i` is played without an answer, although the devices would have played
  it with an answer. That run of the devices is expressed by a strategy without the superfluous
  step `emit`; this remark is about reading the model and is not formalized as a theorem.

The device ledger `Sys` is the bookkeeping of the game by places; an attempt enters it at
delivery. Between the steps `emit i` and `land i` the mask `i` is still spare by the ledger,
while it is already not in the reserve of the game: a repeated sending under it sends nothing,
and the delivery delivers that very attempt.

## What is proved

* `settle_flyS`: the settled tree of the real game coincides with the game from `RetryData.lean`
  with the receiver's private history for the strategy `Resume.sim` of the translated strategy
  `lowerS`. From the start this is `Resume.play`. The equality follows from the construction
  and is not an assumption. `game_exact`: the count of the real game equals the count of the
  game `Resume.play` with the private history, multiplied by `roundSize^e`.
* `settle_watch`, `flights_no_slip`, `flights_no_gap`: the same correspondence for the game with
  the observer from `Fidelity.lean`. From `p` shared masks, in the real game there is no
  variant in which the device ledger diverged from the mask reserve of the game or Alice issued
  the key of a piece that she does not have in the game.
* `fed_sim`, `fedA_lowerS`: the translated strategy seals only texts of the stream.
* `late_le_bad`: for each hash key and each mask reserve, the event `failV` (a wrong publication
  or a bad outcome) is, as a fraction, no more frequent than the bad outcome of the game
  `Resume.play`.
* `late_bound`, `toeplitz_late`: the quantitative bound. The numbers are the same as in
  `Publish.publish_bound` and `Publish.toeplitz_publish`. The number `r` still counts only the
  steps `land` and `solo`: answers and restarts of steps do not take part, because whether the
  answer matches Alice's string is already determined at the delivery of the attempt, where the
  step is counted.
* `pilot_numbers`: the arithmetic at the parameters of the profile `IC-PILOT-2`: the bound equals
  `5r / 2^64 + r / 2^8446` and is at most `6r / 2^64`.
* `published_complete`: if the receiver's history contains the texts of all blocks of the stream
  and no others, all records of the stream are issued.
* `late_publishes`, `unanswered_idle`, `cross_publishes`: the answer came after the next
  attempt, a block is sealed under its piece, a record is issued; without an answer the block is
  not sealed; the same for an attempt delivered after a later one.
* `restart_keeps`, `restart_recovers`, `restart_ledger`: Alice is restarted before the expected
  answer is processed; what was issued earlier remains, nothing is sealed under the piece of the
  forgotten attempt, and the next record goes out under the key of a new attempt.
* `flight_forgotten`: a restart with an attempt in flight.

## Assumptions that stand in the statements and in the definitions

* The shared secret is already loaded: the start is `p` shared masks, the round and data-tag
  hash keys are uniform, independent and unknown to the adversary. Alice's randomness in each
  attempt is uniform and independent.
* The source is unchanged. The stream `files` is one argument of the game: before and after any
  restart the sender seals the codes of blocks of the same stream. Which block, under which
  piece and when, is chosen by the strategy. The blocks satisfy the condition `Fits`. A device
  that after a restart seals blocks of another stream violates this condition; without it the
  statement is false (`Publish.stray_example`).
* Pieces. The sender seals at most one text under one piece; the receiver checks one packet
  under each piece. These marks survive a restart.
* The answer. What to bring to Alice in answer to an attempt, the adversary decides no later than
  Bob's answer to it (the rule `echo`); later it decides only when to bring it and whether to
  bring it. A string chosen from later observations, and a decision to bring later a
  knowingly wrong string in place of the assigned one, the game does not express (as in
  `Resume.lean`).
* A restart falls into the interval between steps: the write to persistent memory is finished
  before the next action of the device.
* Channels and modifications, as in `Retry.lean`: in each delivery of an attempt at most `m`
  channels out of `m + 1` are read, a packet is shifted or replaced only as a whole, the mask
  number is not substituted, packets of different attempts are not mixed.
* All pieces go from Alice to Bob, one stream per session.

## What is not here

* An answer to Alice before the attempt is delivered to Bob; an adversary that uses the
  observation of an attempt in flight; an answer string chosen after Bob's answer; a restart in
  the middle of a step.
* Observer marks at the steps `emit`. That a sending step under the number `deadIx` sends
  nothing is not checked by a separate mark: it does not take part in the count
  (`Defer.defer_exact`), and a delivery under this number would be marked and does not occur.
  The agreement of the ledger with the reserve is proved about the presence of masks and
  pieces, not about their values, and from a reserve of `p` shared masks.
* The link between the names of material on the device and the piece numbers, when the delivery
  order of attempts differs from the sending order.
* Deliveries: if a block did not arrive, its frame was changed or the key of the attempt was lost
  at a restart, the record is not issued until the block goes out under another key. That a
  sender without interference eventually delivers the whole stream is proved only on examples.
* Secrecy of the data for this game as one theorem: it is proved in `Resume.lean` for an atomic
  attempt and in `Defer.lean` with a condition on the correspondence of the tree.
* An acknowledgement to the sender that a record has been issued. A launch through a
  broker with the Toeplitz hash.
* A link with the code of the bench: the correspondence of the Python processes to this model is
  checked by reference bytes and scenarios, not by a proof.
-/

namespace Retry
namespace LateAck

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize)
open Retry.Data
open Retry.Resume (Sys Memo Slot Hold Ev APlan look step init deadIx memoFind gives holdsA
  aliceSends aliceChecks sim play)
open Retry.Defer (DExp settle flyX flySum noFlights defer_exact flySum_exact)
open Retry.Publish
open Retry.Fidelity (realX_leaf Watch acompile watch slipW gapW no_slip_sum no_gap_sum)

section Game

variable {d v w c m : Nat}

/-- The adversary strategy for a stream with a late acknowledgement and restarts: at most `e`
early sendings and at most `r` deliveries of attempts and sendings on the path.

* `send n j`: the sender seals the block with number `j` of its stream under the piece with
  number `n`; the continuation receives the packet. If the step is not executed (there is no
  block with this number, or the key of the piece is not issued at Alice), the continuation
  receives a zero packet.
* `deliver n p`: the packet `p` is brought to the receiver of piece `n`; the continuation
  receives the answer.
* `emit i`: Alice sends an attempt under the mask number `i`; the continuation receives nothing.
* `land i`: the attempt under the mask `i` is delivered to Bob. The attack and the rule `echo`
  are the same as in `Resume.APlan.attempt`: `echo`, from the observation and Bob's string,
  sets what the adversary will bring Alice in answer to this attempt (`none`: nothing, ever).
  The continuation receives the observation and Bob's string; whether Alice accepts the answer
  it does not learn at this moment (in `Publish.LPlan` the continuation received this). If
  there is no attempt in flight under this number, the step sends and delivers it at once; the
  branch `idle` is taken if Alice has no spare mask under this number.
* `confirm i`: the answer to the attempt under the mask `i` is brought to Alice: the content
  fixed for it by the rule `echo`. The continuation receives whether Alice issued the key. The
  step may be placed anywhere and any number of times.
* `restartA`, `restartB`: a restart of Alice and of Bob between steps.
* `solo`: an adversary's own sending to Bob.

There are no texts in the strategy: they come from the stream. The number `r` counts the steps
`land` and `solo`; the steps `emit` are counted by `e`; the other steps are not bounded. -/
inductive SPlan (d v w c m : Nat) : Nat → Nat → Type where
  | done {e r : Nat} : SPlan d v w c m e r
  | send {e r : Nat} (n : Nat) (j : Nat) (next : Packet d v → SPlan d v w c m e r) :
      SPlan d v w c m e r
  | deliver {e r : Nat} (n : Nat) (packet : Packet d v) (next : Bool → SPlan d v w c m e r) :
      SPlan d v w c m e r
  | emit {e r : Nat} (i : Nat) (next : SPlan d v w c m e r) : SPlan d v w c m (e+1) r
  | land {e r : Nat} (i : Nat) (attack : Attack (((d + v) + c) + (w + w)) m w)
      (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Option (BitVec c))
      (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → SPlan d v w c m e r)
      (idle : SPlan d v w c m e r) : SPlan d v w c m e (r+1)
  | confirm {e r : Nat} (i : Nat) (next : Bool → SPlan d v w c m e r) : SPlan d v w c m e r
  | restartA {e r : Nat} (next : SPlan d v w c m e r) : SPlan d v w c m e r
  | restartB {e r : Nat} (next : SPlan d v w c m e r) : SPlan d v w c m e r
  | solo {e r : Nat} (i : Nat) (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w)
      (next : SPlan d v w c m e r) : SPlan d v w c m e (r+1)

/-- In each delivery of an attempt the adversary reads at most `m` channels out of `m + 1`. -/
def SPlan.Incomplete : {e r : Nat} → SPlan d v w c m e r → Prop
  | _, _, .done => True
  | _, _, .send _ _ next => ∀ p, (next p).Incomplete
  | _, _, .deliver _ _ next => ∀ ok, (next ok).Incomplete
  | _, _, .emit _ next => next.Incomplete
  | _, _, .land _ attack _ next idle =>
    Multipath.tapped attack.taps ≤ m ∧ (∀ vw rp, (next vw rp).Incomplete) ∧ idle.Incomplete
  | _, _, .confirm _ next => ∀ b, (next b).Incomplete
  | _, _, .restartA next => next.Incomplete
  | _, _, .restartB next => next.Incomplete
  | _, _, .solo _ _ _ next => next.Incomplete

/-- The answer rule for an attempt that Alice has forgotten: nothing is brought to her. For the
other attempts the rule of the strategy does not change. -/
def quiet (lost : Bool)
    (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Option (BitVec c)) :
    View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Option (BitVec c) :=
  if lost then fun _ _ => none else echo

/-- The list of numbers without the number `i`. -/
def without (i : Nat) (l : List Nat) : List Nat := l.filter fun j => j != i

/-- Translation of a strategy for a stream into a strategy `Resume.APlan`. The sending steps are
removed, the delivery of an attempt has become an atomic attempt, and the text of the block with
number `j` from the list `codes` is substituted into the step `send n j` (if there is no block
with this number, the step does nothing, and the continuation receives a zero packet).

The translation keeps two lists of mask numbers. `air` holds the attempts in flight: a number
enters the list at the step `emit` and leaves it at the step `land` with the same number.
`lost` holds the attempts in flight that Alice has forgotten: at the step `restartA` the whole
list `air` becomes it. An attempt from the list `lost` is translated into an attempt with the
answer rule "nothing, ever" (`quiet`): Bob checks it and may accept it, while Alice will not
process an answer to it. The lists are kept by the steps of the strategy: whether Alice had a
mask at the moment of the step `emit`, the translation does not check. In the ledger `Sys` the
waiting for such an attempt appears at delivery and stays until the next restart; no answer to it
is brought, so neither a key nor masks are issued for it. -/
def lowerS (codes : List (BitVec d)) :
    {e r : Nat} → List Nat → List Nat → SPlan d v w c m e r → APlan d v w c m r
  | _, _, _, _, .done => .done
  | _, _, air, lost, .send n j next =>
    feed codes[j]? (fun x => .send n x (fun p => lowerS codes air lost (next p)))
      (lowerS codes air lost (next (0, 0)))
  | _, _, air, lost, .deliver n p next =>
    .deliver n p (fun ok => lowerS codes air lost (next ok))
  | _, _, air, lost, .emit i next => lowerS codes (i :: air) lost next
  | _, _, air, lost, .land i attack echo next idle =>
    .attempt i attack (quiet (lost.contains i) echo)
      (fun vw rp => lowerS codes (without i air) (without i lost) (next vw rp))
      (lowerS codes (without i air) (without i lost) idle)
  | _, _, air, lost, .confirm i next => .confirm i (fun b => lowerS codes air lost (next b))
  | _, _, air, _, .restartA next => .restartA (lowerS codes air air next)
  | _, _, air, lost, .restartB next => .restartB (lowerS codes air lost next)
  | _, _, air, lost, .solo i key tg next => .solo i key tg (lowerS codes air lost next)

/-- The real game for a stream with a late acknowledgement and restarts: the tree
`Retry.Defer.DExp` with steps of sending and delivering attempts. The game is driven by the
device ledger `s` (the rules `Resume.step`), the memo `mm` of the contents of answers, the lists
`air` and `lost` (as in `lowerS`), the observer `g` from `Fidelity.lean`, the state of the game
with data `st` and the receiver's private history `hist`. The verdict `W` is passed in the
leaves and sees the ledger, the observer's records, the state and the history; neither the
verdict nor the observer influences the course of the game.

* `send n j`. If there is no block `j` in the stream, the step does nothing. If the piece `n`
  exists but its key is not issued at Alice by the ledger, the step also does nothing. In both
  cases the continuation receives a zero packet. Otherwise the step is executed: the text of
  block `j` is sealed under the piece; if there is no piece with this number at all, nothing is
  sealed.
* `deliver n p`. The receiver checks the packet; the plaintext is appended to the history.
* `emit i`. The attempt goes out if by the ledger the mask `i` is spare at Alice; otherwise the
  sending step goes under the number `deadIx`, under which by the ledger there is no spare mask.
  The ledger does not change at this step: the attempt enters it at delivery.
* `land i`. If by the ledger the mask `i` is spare at Alice, the attempt is delivered to Bob; the
  ledger makes the step `attempt`, and the memo records whether what the adversary decided to
  bring will match Alice's string. For an attempt from the list `lost` the adversary brings
  nothing. Otherwise the step goes under the number `deadIx`, under which by the ledger there is
  no spare mask, and the game continues along the branch `idle`; if an attempt under this number
  does take place, the game ends with a verdict, as in `Resume.sim`.
* `confirm i`. If the memo has an answer content for the attempt `i`, the ledger makes the step
  `confirm`; otherwise nothing happens.
* `restartA`. The ledger makes the step `restartA`: Alice's waits vanish, and the places
  allotted to waiting attempts are marked empty. All attempts that are in flight at this moment
  move to the list `lost`.
* `restartB`. The ledger makes the step `restartB`, which changes nothing.
* `solo`. An adversary's own sending; if Bob accepted it, the game ends with a verdict on the state
  with the forgery mark.

The observer sets the mark `slip` in the same places as in `Fidelity.acompile`: the mask is spare
by the ledger and there is nothing to deliver (no attempt in flight and no mask at Alice); a
delivery under the number `deadIx` took place; Bob accepted an attempt under a mask that by the
ledger he does not have. From `p` shared masks there are no such variants (`flights_no_slip`).

The state of the game with data and the receiver's history do not change at restarts: in the
model this is persistent memory. -/
def flyS (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → Watch → State d v w c m → List (BitVec d) → Bool) :
    {e r : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → SPlan d v w c m e r → DExp ((d + v) + c) w m e r
  | _, _, s, _, _, _, g, st, hist, .done => .leaf (W s g st hist)
  | _, _, s, mm, air, lost, g, st, hist, .send n j next =>
    feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          flyS h codes W s mm air lost g st hist (next (0, 0))
        else
          flyS h codes W s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      (flyS h codes W s mm air lost g st hist (next (0, 0)))
  | _, _, s, mm, air, lost, g, st, hist, .deliver n p next =>
    flyS h codes W s mm air lost g (stepCheck h n p st).2 (note hist (opened h n p st))
      (next (stepCheck h n p st).1)
  | _, _, s, mm, air, lost, g, st, hist, .emit i next =>
    .emit (if look Slot.off i s.alice.masks = .spare then i else deadIx s.alice.masks)
      (flyS h codes W s mm (i :: air) lost g st hist next)
  | _, _, s, mm, air, lost, g, st, hist, .land i attack echo next idle =>
    if look Slot.off i s.alice.masks = .spare then
      .deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
        (fun vw a b => flyS h codes W (step s (.attempt i vw.2.2))
          ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
              some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
          (without i air) (without i lost) (g.tried s i vw.2.2)
          (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
            (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
        (flyS h codes W s mm (without i air) (without i lost) g.slipped st hist idle)
    else
      .deliver (deadIx s.alice.masks) attack
        (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
        (fun vw a b => .leaf (W s g.slipped (st.grow toBob (deadIx s.alice.masks)
          ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
          (chunkOf a) (chunkOf b)) hist))
        (flyS h codes W s mm (without i air) (without i lost) g st hist idle)
  | _, _, s, mm, air, lost, g, st, hist, .confirm i next =>
    feed (memoFind i mm)
      (fun ok => flyS h codes W (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
      (flyS h codes W s mm air lost g st hist (next false))
  | _, _, s, mm, air, _, g, st, hist, .restartA next =>
    flyS h codes W (step s .restartA) mm air air g st hist next
  | _, _, s, mm, air, lost, g, st, hist, .restartB next =>
    flyS h codes W (step s .restartB) mm air lost g st hist next
  | _, _, s, mm, air, lost, g, st, hist, .solo i key tg next =>
    .solo i key tg (W s g ⟨st.cells, true, st.log⟩ hist)
      (flyS h codes W (step s (.stray i)) mm air lost g st hist next)

/-- A verdict on the state of the game with data and on the receiver's history; it does not see
the ledger or the observer's records. -/
def onHist (V : State d v w c m → List (BitVec d) → Bool) :
    Sys → Watch → State d v w c m → List (BitVec d) → Bool :=
  fun _ _ st hist => V st hist

/-- A verdict on the device ledger, the observer's records and the state of the game with data;
it does not see the receiver's history. -/
def onLedger (W : Sys → Watch → State d v w c m → Bool) :
    Sys → Watch → State d v w c m → List (BitVec d) → Bool :=
  fun s g st _ => W s g st

/-- The game from the start with a verdict on the state and the receiver's history: the parties
have `p` shared spare masks, there were no answers, no attempts in flight, no pieces, and the
history is empty. -/
def game (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) (p : Nat) {e r : Nat}
    (P : SPlan d v w c m e r) : DExp ((d + v) + c) w m e r :=
  flyS h codes (onHist V) (init p) [] [] [] Watch.start State.start [] P

/-- The same game from the start with a verdict on the device ledger and the observer's
records. The tree is the same as that of `game`, up to the verdicts in the leaves and in the
steps `solo`. -/
def watched (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → Watch → State d v w c m → Bool) (p : Nat) {e r : Nat}
    (P : SPlan d v w c m e r) : DExp ((d + v) + c) w m e r :=
  flyS h codes (onLedger W) (init p) [] [] [] Watch.start State.start [] P

/-- In a strategy `Resume.APlan` the sender seals only texts from the list `codes`. -/
def FedA (codes : List (BitVec d)) : {r : Nat} → APlan d v w c m r → Prop
  | _, .done => True
  | _, .send _ x next => x ∈ codes ∧ ∀ p, FedA codes (next p)
  | _, .deliver _ _ next => ∀ ok, FedA codes (next ok)
  | _, .attempt _ _ _ next idle => (∀ vw rp, FedA codes (next vw rp)) ∧ FedA codes idle
  | _, .confirm _ next => ∀ b, FedA codes (next b)
  | _, .restartA next => FedA codes next
  | _, .restartB next => FedA codes next
  | _, .solo _ _ _ next => FedA codes next

/-- The translation `Resume.sim` keeps the condition on the source: if the strategy seals only
texts from `codes`, the same holds for the strategy in the game from `RetryData.lean`. -/
theorem fed_sim (codes : List (BitVec d)) (dir : Nat → Bool) :
    ∀ {r : Nat} (plan : APlan d v w c m r) (s : Sys) (mm : Memo),
      FedA codes plan → Fed codes (sim dir s mm plan)
  | _, .done, _, _, _ => trivial
  | _, .send n x next, s, mm, fed => by
    rw [sim]
    split
    · exact fed_sim codes dir (next (0, 0)) s mm (fed.2 _)
    · exact ⟨fed.1, fun p => fed_sim codes dir (next p) s mm (fed.2 p)⟩
  | _, .deliver n p next, s, mm, fed => by
    rw [sim]
    split
    · exact fed_sim codes dir (next false) s mm (fed _)
    · exact fun ok => fed_sim codes dir (next ok) s mm (fed ok)
  | _, .attempt i attack echo next idle, s, mm, fed => by
    rw [sim]
    split
    · exact ⟨fun vw rp ak => fed_sim codes dir (next vw rp) _ _ (fed.1 vw rp),
        fed_sim codes dir idle s mm fed.2⟩
    · exact ⟨fun _ _ _ => trivial, fed_sim codes dir idle s mm fed.2⟩
  | _, .confirm i next, s, mm, fed => by
    rw [sim]
    split
    · exact fed_sim codes dir (next _) _ mm (fed _)
    · exact fed_sim codes dir (next false) s mm (fed _)
  | _, .restartA next, s, mm, fed => fed_sim codes dir next _ mm fed
  | _, .restartB next, s, mm, fed => fed_sim codes dir next _ mm fed
  | _, .solo i key tg next, s, mm, fed => fed_sim codes dir next _ mm fed

/-- The translation of a strategy for a stream seals only texts of the stream. -/
theorem fedA_lowerS (codes : List (BitVec d)) :
    ∀ {e r : Nat} (P : SPlan d v w c m e r) (air lost : List Nat),
      FedA codes (lowerS codes air lost P)
  | _, _, .done, _, _ => trivial
  | _, _, .send n j next, air, lost => by
    show FedA codes (feed codes[j]?
      (fun x => APlan.send n x (fun p => lowerS codes air lost (next p)))
      (lowerS codes air lost (next (0, 0))))
    cases hj : codes[j]? with
    | none => exact fedA_lowerS codes (next (0, 0)) air lost
    | some x => exact ⟨List.mem_of_getElem? hj, fun p => fedA_lowerS codes (next p) air lost⟩
  | _, _, .deliver _ _ next, air, lost => fun ok => fedA_lowerS codes (next ok) air lost
  | _, _, .emit i next, air, lost => fedA_lowerS codes next (i :: air) lost
  | _, _, .land _ _ _ next idle, _, _ =>
    ⟨fun vw rp => fedA_lowerS codes (next vw rp) _ _, fedA_lowerS codes idle _ _⟩
  | _, _, .confirm _ next, air, lost => fun b => fedA_lowerS codes (next b) air lost
  | _, _, .restartA next, air, _ => fedA_lowerS codes next air air
  | _, _, .restartB next, air, lost => fedA_lowerS codes next air lost
  | _, _, .solo _ _ _ next, air, lost => fedA_lowerS codes next air lost

/-- The translation of a strategy reads the same number of channels in each attempt. -/
theorem lowerS_incomplete (codes : List (BitVec d)) :
    ∀ {e r : Nat} (P : SPlan d v w c m e r) (air lost : List Nat),
      P.Incomplete → (lowerS codes air lost P).Incomplete
  | _, _, .done, _, _, _ => trivial
  | _, _, .send n j next, air, lost, inc => by
    show APlan.Incomplete (feed codes[j]?
      (fun x => APlan.send n x (fun p => lowerS codes air lost (next p)))
      (lowerS codes air lost (next (0, 0))))
    cases codes[j]? with
    | none => exact lowerS_incomplete codes (next (0, 0)) air lost (inc (0, 0))
    | some x => exact fun p => lowerS_incomplete codes (next p) air lost (inc p)
  | _, _, .deliver _ _ next, air, lost, inc =>
    fun ok => lowerS_incomplete codes (next ok) air lost (inc ok)
  | _, _, .emit i next, air, lost, inc => lowerS_incomplete codes next (i :: air) lost inc
  | _, _, .land _ _ _ next idle, _, _, inc =>
    ⟨inc.1, fun vw rp => lowerS_incomplete codes (next vw rp) _ _ (inc.2.1 vw rp),
      lowerS_incomplete codes idle _ _ inc.2.2⟩
  | _, _, .confirm _ next, air, lost, inc =>
    fun b => lowerS_incomplete codes (next b) air lost (inc b)
  | _, _, .restartA next, air, _, inc => lowerS_incomplete codes next air air inc
  | _, _, .restartB next, air, lost, inc => lowerS_incomplete codes next air lost inc
  | _, _, .solo _ _ _ next, air, lost, inc => lowerS_incomplete codes next air lost inc

/-- When all pieces go from Alice to Bob, the receiver under any piece is Bob. -/
theorem checks_toBob (s : Sys) (n : Nat) : aliceChecks toBob s n = false := by
  unfold aliceChecks
  cases getAt n s.tries <;> rfl

/-- The settled tree of the real game with a verdict on the state and the history is the game
from `RetryData.lean` with the receiver's private history for the strategy given by the
translation `Resume.sim` of the translated strategy `lowerS`. It holds for any strategy, any
ledger, memo, lists, observer records, state and history: this is a property of the
construction, not an assumption. -/
theorem settle_flyS (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) :
    ∀ {e r : Nat} (P : SPlan d v w c m e r) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)),
      settle (flyS h codes (onHist V) s mm air lost g st hist P) =
        pcompile h V st hist (sim toBob s mm (lowerS codes air lost P))
  | _, _, .done, _, _, _, _, _, _, _ => rfl
  | _, _, .send n j next, s, mm, air, lost, g, st, hist => by
    show settle (feed codes[j]?
        (fun x =>
          if !holdsA s n && aliceSends toBob s n then
            flyS h codes (onHist V) s mm air lost g st hist (next (0, 0))
          else
            flyS h codes (onHist V) s mm air lost g (stepSend h n x st).2 hist
              (next (stepSend h n x st).1))
        (flyS h codes (onHist V) s mm air lost g st hist (next (0, 0)))) =
      pcompile h V st hist (sim toBob s mm (feed codes[j]?
        (fun x => APlan.send n x (fun p => lowerS codes air lost (next p)))
        (lowerS codes air lost (next (0, 0)))))
    cases codes[j]? with
    | none => exact settle_flyS h codes V (next (0, 0)) s mm air lost g st hist
    | some x =>
      show settle (if !holdsA s n && aliceSends toBob s n then
          flyS h codes (onHist V) s mm air lost g st hist (next (0, 0))
        else
          flyS h codes (onHist V) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1)) =
        pcompile h V st hist (sim toBob s mm
          (APlan.send n x (fun p => lowerS codes air lost (next p))))
      rw [sim]
      split
      · exact settle_flyS h codes V (next (0, 0)) s mm air lost g st hist
      · exact settle_flyS h codes V (next _) s mm air lost g _ hist
  | _, _, .deliver n p next, s, mm, air, lost, g, st, hist => by
    show settle (flyS h codes (onHist V) s mm air lost g (stepCheck h n p st).2
        (note hist (opened h n p st)) (next (stepCheck h n p st).1)) =
      pcompile h V st hist (sim toBob s mm
        (APlan.deliver n p (fun ok => lowerS codes air lost (next ok))))
    rw [sim, checks_toBob, Bool.and_false]
    exact settle_flyS h codes V (next _) s mm air lost g _ _
  | _, _, .emit i next, s, mm, air, lost, g, st, hist =>
    settle_flyS h codes V next s mm (i :: air) lost g st hist
  | _, _, .land i attack echo next idle, s, mm, air, lost, g, st, hist => by
    show settle (if look Slot.off i s.alice.masks = .spare then
        DExp.deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => flyS h codes (onHist V) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
          (flyS h codes (onHist V) s mm (without i air) (without i lost) g.slipped st hist idle)
      else
        DExp.deliver (deadIx s.alice.masks) attack
          (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => DExp.leaf (V (st.grow toBob (deadIx s.alice.masks)
            ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
            (chunkOf a) (chunkOf b)) hist))
          (flyS h codes (onHist V) s mm (without i air) (without i lost) g st hist idle)) =
      pcompile h V st hist (sim toBob s mm
        (APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => lowerS codes (without i air) (without i lost) (next vw rp))
          (lowerS codes (without i air) (without i lost) idle)))
    rw [sim]
    split
    · show Exp.round i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => settle (flyS h codes (onHist V) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b))))
          (settle (flyS h codes (onHist V) s mm (without i air) (without i lost) g.slipped st
            hist idle)) =
        Exp.round i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => pcompile h V
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist
            (sim toBob (step s (.attempt i vw.2.2))
              ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                  some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
              (lowerS codes (without i air) (without i lost) (next vw (replyOf vw b)))))
          (pcompile h V st hist
            (sim toBob s mm (lowerS codes (without i air) (without i lost) idle)))
      rw [settle_flyS h codes V idle s mm (without i air) (without i lost) g.slipped st hist]
      congr 1
      funext vw a b
      exact settle_flyS h codes V (next _ _) _ _ _ _ _ _ hist
    · show Exp.round (deadIx s.alice.masks) attack
          (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => Exp.leaf (V (st.grow toBob (deadIx s.alice.masks)
            ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
            (chunkOf a) (chunkOf b)) hist))
          (settle (flyS h codes (onHist V) s mm (without i air) (without i lost) g st hist
            idle)) =
        Exp.round (deadIx s.alice.masks) attack
          (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => Exp.leaf (V (st.grow toBob (deadIx s.alice.masks)
            ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
            (chunkOf a) (chunkOf b)) hist))
          (pcompile h V st hist
            (sim toBob s mm (lowerS codes (without i air) (without i lost) idle)))
      rw [settle_flyS h codes V idle s mm (without i air) (without i lost) g st hist]
  | _, _, .confirm i next, s, mm, air, lost, g, st, hist => by
    show settle (feed (memoFind i mm)
        (fun ok => flyS h codes (onHist V) (step s (.confirm i ok)) mm air lost
          (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
        (flyS h codes (onHist V) s mm air lost g st hist (next false))) =
      pcompile h V st hist (sim toBob s mm
        (APlan.confirm i (fun b => lowerS codes air lost (next b))))
    rw [sim]
    cases memoFind i mm with
    | none => exact settle_flyS h codes V (next false) s mm air lost g st hist
    | some ok => exact settle_flyS h codes V (next _) _ mm air lost _ st hist
  | _, _, .restartA next, s, mm, air, _, g, st, hist =>
    settle_flyS h codes V next _ mm air air g st hist
  | _, _, .restartB next, s, mm, air, lost, g, st, hist =>
    settle_flyS h codes V next _ mm air lost g st hist
  | _, _, .solo i key tg next, s, mm, air, lost, g, st, hist => by
    show Exp.solo i key tg (V ⟨st.cells, true, st.log⟩ hist)
        (settle (flyS h codes (onHist V) (step s (.stray i)) mm air lost g st hist next)) =
      Exp.solo i key tg (V ⟨st.cells, true, st.log⟩ hist)
        (pcompile h V st hist (sim toBob (step s (.stray i)) mm (lowerS codes air lost next)))
    rw [settle_flyS h codes V next _ mm air lost g st hist]

/-- The settled tree of the real game with a verdict on the ledger and the observer's records
is the game with the observer `Fidelity.acompile` for the translated strategy `lowerS`. It
holds for any strategy, any ledger, memo, lists, observer records, state and history: this is a
property of the construction. -/
theorem settle_watch (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → Watch → State d v w c m → Bool) :
    ∀ {e r : Nat} (P : SPlan d v w c m e r) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)),
      settle (flyS h codes (onLedger W) s mm air lost g st hist P) =
        acompile h toBob W s mm g st (lowerS codes air lost P)
  | _, _, .done, _, _, _, _, _, _, _ => rfl
  | _, _, .send n j next, s, mm, air, lost, g, st, hist => by
    show settle (feed codes[j]?
        (fun x =>
          if !holdsA s n && aliceSends toBob s n then
            flyS h codes (onLedger W) s mm air lost g st hist (next (0, 0))
          else
            flyS h codes (onLedger W) s mm air lost g (stepSend h n x st).2 hist
              (next (stepSend h n x st).1))
        (flyS h codes (onLedger W) s mm air lost g st hist (next (0, 0)))) =
      acompile h toBob W s mm g st (feed codes[j]?
        (fun x => APlan.send n x (fun p => lowerS codes air lost (next p)))
        (lowerS codes air lost (next (0, 0))))
    cases codes[j]? with
    | none => exact settle_watch h codes W (next (0, 0)) s mm air lost g st hist
    | some x =>
      show settle (if !holdsA s n && aliceSends toBob s n then
          flyS h codes (onLedger W) s mm air lost g st hist (next (0, 0))
        else
          flyS h codes (onLedger W) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1)) =
        acompile h toBob W s mm g st
          (APlan.send n x (fun p => lowerS codes air lost (next p)))
      rw [acompile]
      split
      · exact settle_watch h codes W (next (0, 0)) s mm air lost g st hist
      · exact settle_watch h codes W (next _) s mm air lost g _ hist
  | _, _, .deliver n p next, s, mm, air, lost, g, st, hist => by
    show settle (flyS h codes (onLedger W) s mm air lost g (stepCheck h n p st).2
        (note hist (opened h n p st)) (next (stepCheck h n p st).1)) =
      acompile h toBob W s mm g st
        (APlan.deliver n p (fun ok => lowerS codes air lost (next ok)))
    rw [acompile, checks_toBob, Bool.and_false]
    exact settle_watch h codes W (next _) s mm air lost g _ _
  | _, _, .emit i next, s, mm, air, lost, g, st, hist =>
    settle_watch h codes W next s mm (i :: air) lost g st hist
  | _, _, .land i attack echo next idle, s, mm, air, lost, g, st, hist => by
    show settle (if look Slot.off i s.alice.masks = .spare then
        DExp.deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => flyS h codes (onLedger W) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
          (flyS h codes (onLedger W) s mm (without i air) (without i lost) g.slipped st hist
            idle)
      else
        DExp.deliver (deadIx s.alice.masks) attack
          (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => DExp.leaf (W s g.slipped (st.grow toBob (deadIx s.alice.masks)
            ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
            (chunkOf a) (chunkOf b))))
          (flyS h codes (onLedger W) s mm (without i air) (without i lost) g st hist idle)) =
      acompile h toBob W s mm g st
        (APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => lowerS codes (without i air) (without i lost) (next vw rp))
          (lowerS codes (without i air) (without i lost) idle))
    rw [acompile]
    split
    · show Exp.round i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => settle (flyS h codes (onLedger W) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b))))
          (settle (flyS h codes (onLedger W) s mm (without i air) (without i lost) g.slipped st
            hist idle)) =
        Exp.round i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => acompile h toBob W (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b))
            (lowerS codes (without i air) (without i lost) (next vw (replyOf vw b))))
          (acompile h toBob W s mm g.slipped st
            (lowerS codes (without i air) (without i lost) idle))
      rw [settle_watch h codes W idle s mm (without i air) (without i lost) g.slipped st hist]
      congr 1
      funext vw a b
      exact settle_watch h codes W (next _ _) _ _ _ _ _ _ hist
    · show Exp.round (deadIx s.alice.masks) attack
          (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => Exp.leaf (W s g.slipped (st.grow toBob (deadIx s.alice.masks)
            ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
            (chunkOf a) (chunkOf b))))
          (settle (flyS h codes (onLedger W) s mm (without i air) (without i lost) g st hist
            idle)) =
        Exp.round (deadIx s.alice.masks) attack
          (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => Exp.leaf (W s g.slipped (st.grow toBob (deadIx s.alice.masks)
            ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
            (chunkOf a) (chunkOf b))))
          (acompile h toBob W s mm g st (lowerS codes (without i air) (without i lost) idle))
      rw [settle_watch h codes W idle s mm (without i air) (without i lost) g st hist]
  | _, _, .confirm i next, s, mm, air, lost, g, st, hist => by
    show settle (feed (memoFind i mm)
        (fun ok => flyS h codes (onLedger W) (step s (.confirm i ok)) mm air lost
          (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
        (flyS h codes (onLedger W) s mm air lost g st hist (next false))) =
      acompile h toBob W s mm g st
        (APlan.confirm i (fun b => lowerS codes air lost (next b)))
    rw [acompile]
    cases memoFind i mm with
    | none => exact settle_watch h codes W (next false) s mm air lost g st hist
    | some ok => exact settle_watch h codes W (next _) _ mm air lost _ st hist
  | _, _, .restartA next, s, mm, air, _, g, st, hist => by
    show settle (flyS h codes (onLedger W) (step s .restartA) mm air air g st hist next) =
      acompile h toBob W s mm g st (APlan.restartA (lowerS codes air air next))
    rw [acompile]
    exact settle_watch h codes W next _ mm air air g st hist
  | _, _, .restartB next, s, mm, air, lost, g, st, hist => by
    show settle (flyS h codes (onLedger W) (step s .restartB) mm air lost g st hist next) =
      acompile h toBob W s mm g st (APlan.restartB (lowerS codes air lost next))
    rw [acompile]
    exact settle_watch h codes W next _ mm air lost g st hist
  | _, _, .solo i key tg next, s, mm, air, lost, g, st, hist => by
    show Exp.solo i key tg (W s g ⟨st.cells, true, st.log⟩)
        (settle (flyS h codes (onLedger W) (step s (.stray i)) mm air lost g st hist next)) =
      acompile h toBob W s mm g st (APlan.solo i key tg (lowerS codes air lost next))
    rw [acompile, settle_watch h codes W next _ mm air lost g st hist]

/-- The count of the real game and of the game `Resume.play`. For any hash, hash key, mask
reserve, strategy and verdict `V`, the number of variants of the real game `game` with the
verdict "yes" equals the number of such variants in the game `Resume.play` with the private
history of the receiver for the translated strategy, multiplied by `roundSize^e`, the number of
variants of the early sendings. As a fraction this is the same number. -/
theorem game_exact {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) (p : Nat) {e r : Nat}
    (P : SPlan d v w c m e r) (k : K) (pool : List (MCell w)) :
    flyX hash (game h codes V p P) k pool (noFlights _ _ _) =
      (roundSize (((d + v) + c) + (w + w)) m)^e *
        realX hash (pcompile h V State.start [] (play toBob p (lowerS codes [] [] P))) k pool := by
  unfold game
  rw [defer_exact, settle_flyS]
  rfl

/-- The device ledger does not diverge from the mask reserve of the game even with attempts in
flight. With a uniform round hash key and `p` shared initial masks, for any strategy `SPlan`,
any stream and any data hash, in the real game there is no variant in which the observer marked
a divergence: the mask is spare by the ledger and there is nothing to deliver (no attempt in
flight and no mask at Alice); a delivery under the number `deadIx` took place; Bob accepted an
attempt under a mask that by the ledger he does not have. Therefore the branch of the step
`land` under the number `deadIx`, on which the game ends with a verdict, is not reached in any
variant. The observer sets no marks at the steps `emit`: a sending step under the number
`deadIx` does not take part in the count (`Defer.defer_exact`), and its delivery would be
marked. -/
theorem flights_no_slip {K : Type} (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (p : Nat) {e r : Nat} (P : SPlan d v w c m e r) :
    flySum keys hash (start p) (watched h codes slipW p P) = 0 := by
  unfold watched
  rw [flySum_exact, settle_watch]
  show _ * realSum keys hash (start p) (watch h toBob slipW p (lowerS codes [] [] P)) = 0
  rw [no_slip_sum, Nat.mul_zero]

/-- Key issue and the pieces of the game with attempts in flight. Under the same conditions as
in `flights_no_slip`, there is no variant in which Alice issued the key of a piece that she does
not have in the game at that moment. The mark is set at the moment the key is issued, at the
step `confirm`. About later steps `send` the theorem says nothing: the ledger remembers the
issue, while a piece is consumed by the first sealing of a text, so a repeated step `send` under
the same piece is let through by the ledger but no longer seals a text. -/
theorem flights_no_gap {K : Type} (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (p : Nat) {e r : Nat} (P : SPlan d v w c m e r) :
    flySum keys hash (start p) (watched h codes gapW p P) = 0 := by
  unfold watched
  rw [flySum_exact, settle_watch]
  show _ * realSum keys hash (start p) (watch h toBob gapW p (lowerS codes [] [] P)) = 0
  rw [no_gap_sum, Nat.mul_zero]

/-- As long as the memo has no answer content for the attempt `i`, the step `confirm i` changes
nothing, and the continuation receives "key not issued". An entry in the memo appears only at
the step `land`, so before the attempt is delivered to Bob the answer to it is empty: a string
that the adversary would bring to Alice before Bob's answer is not played by this game. The same
holds for an attempt that Alice forgot at a restart. -/
theorem early_answer_inert (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → Watch → State d v w c m → List (BitVec d) → Bool) {e r : Nat} (s : Sys)
    (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (i : Nat) (next : Bool → SPlan d v w c m e r)
    (absent : memoFind i mm = none) :
    flyS h codes W s mm air lost g st hist (.confirm i next) =
      flyS h codes W s mm air lost g st hist (next false) := by
  show feed (memoFind i mm) _ _ = _
  rw [absent]
  rfl

end Game

/-! ## A wrong publication implies a bad outcome -/

section Main

variable {K KD : Type} {size v w c m : Nat}

/-- A wrong publication implies a bad outcome, with a late acknowledgement and restarts, by
execution. The stream `files` with the condition `Fits`, any strategy `P`, any round hash, any
data-tag hash, any hash key `k` and mask reserve; the device ledger starts with `p` shared
masks. The number of variants of the real game `game` with the event `failV` (the receiver
published a list of records that is not a prefix of the stream, or a bad outcome occurred) is at
most the number of variants with a bad outcome in the game `Resume.play` for the translated
strategy, multiplied by `roundSize^e`; the real game has `roundSize^e` times more variants, so
as a fraction this event is no more frequent than the bad outcome. The bad outcome: the
receiver accepted a packet under a piece under which the sender sealed nothing or sealed another
text, or Bob accepted an adversary's own sending; in the latter case the game ends, and later issues
are not played. The game ends with a verdict at this moment and on the branch of the step `land`
under the number `deadIx`, if an attempt under it took place. The reserve `pool` is arbitrary
here. From a reserve of `p` shared masks there are no variants with such a branch:
`flights_no_slip`. -/
theorem late_le_bad (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (files : List (List (List (BitVec 8))))
    (fits : Fits size files) (k : K) (p : Nat) {e r : Nat} (P : SPlan (8 * size) v w c m e r)
    (pool : List (MCell w)) :
    flyX hash (game h (codes size files) (failV size files) p P) k pool (noFlights _ _ _) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^e *
        realX hash (compile h toBob badV State.start
          (play toBob p (lowerS (codes size files) [] [] P))) k pool := by
  rw [game_exact]
  exact Nat.mul_le_mul_left _ (pcompile_le hash h (codes size files) (failV size files)
    (fun s hist hb clean => fail_clean size files fits s hist hb clean) k _ State.start [] pool
    (fed_sim _ toBob _ _ _ (fedA_lowerS _ P [] [])) (inv_start _))

/-- A bound on the probability of a wrong publication with a late acknowledgement and restarts,
for one session with a ready shared secret of `p` shared masks. The round hash is an exact
XOR-universal family, the data-tag hash is a family with the bound `bound`; the hash keys, the
mask reserve and Alice's randomness are uniform and independent. The strategy `P` is arbitrary
and reads at most `m` channels out of `m + 1` in each delivery of an attempt. The fraction of
variants with the event `failV` (the receiver published a list of records that is not a prefix
of the stream `files`, or a bad outcome of the game occurred) is at most
`r · bound / dkeys.length + 4r · (1 / 2^(8·size+v+c+2w) + share / keys.length)`: the same bound
as without a late acknowledgement and restarts. Here `r` is the bound on the number of steps
`land` and `solo` on each path; the steps `confirm`, `restartA`, `restartB`, `emit`, `send`,
`deliver` do not enter it. The inequality is written in counts: on the left the count of the
real game with the previous multipliers, on the right the right-hand side of
`Resume.resume_forgery_bound` multiplied by `roundSize^e`. The branch of the step `land` under the
number `deadIx`, on which the game ends without a bad-outcome mark, is not reached in any
variant with this reserve (`flights_no_slip`). The bound refers to the model; the model and the
assumptions are listed in the module header. -/
theorem late_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec (8 * size) → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (files : List (List (List (BitVec 8)))) (fits : Fits size files) (p : Nat) {e r : Nat}
    (P : SPlan (8 * size) v w c m e r) (incomplete : P.Incomplete) :
    (keys.length * 2^(((8 * size + v) + c) + (w + w)))^r * (2^((8 * size + v) + c))^r *
        mass dkeys (fun kd => flySum keys hash (start p)
          (game (dhash kd) (codes size files) (failV size files) p P)) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^e *
        ((keys.length * 2^(((8 * size + v) + c) + (w + w)))^r *
            (keys.length * (cellsSize (mconc w) (start p) *
              (r * bound * vol (8 * size) v w c m r))) +
          dkeys.length *
            (cellsSize (mconc w) (start p) * slack keys share ((8 * size + v) + c) w m r)) := by
  have each : ∀ kd, flySum keys hash (start p)
      (game (dhash kd) (codes size files) (failV size files) p P) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^e * realSum keys hash (start p)
        (compile (dhash kd) toBob badV State.start
          (play toBob p (lowerS (codes size files) [] [] P))) := by
    intro kd
    unfold flySum realSum
    rw [← mass_scale_left]
    apply mass_mono
    intro k
    rw [← Confirm.Loss.cellsSum_scale_left]
    apply Confirm.Loss.cellsSum_mono
    intro pool
    exact late_le_bad hash (dhash kd) files fits k p P pool
  have summed : mass dkeys (fun kd => flySum keys hash (start p)
      (game (dhash kd) (codes size files) (failV size files) p P)) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^e * mass dkeys (fun kd =>
        realSum keys hash (start p)
          (compile (dhash kd) toBob badV State.start
            (play toBob p (lowerS (codes size files) [] [] P)))) := by
    rw [← mass_scale_left]
    exact mass_mono _ each
  have old := Resume.resume_forgery_bound xu axu big toBob p (lowerS (codes size files) [] [] P)
    (lowerS_incomplete _ P [] [] incomplete)
  have step1 := Nat.mul_le_mul_left
    ((keys.length * 2^(((8 * size + v) + c) + (w + w)))^r * (2^((8 * size + v) + c))^r) summed
  have step2 := Nat.mul_le_mul_left ((roundSize (((8 * size + v) + c) + (w + w)) m)^e) old
  have el : ∀ A B R X : Nat, A * B * (R * X) = R * (A * B * X) := by
    intro A B R X
    ac_rfl
  rw [el] at step1
  exact Nat.le_trans step1 step2

end Main

/-! ## The Toeplitz profile -/

section Profile

variable {s v w c m : Nat}

/-- A bound on the probability of a wrong publication with a late acknowledgement and restarts
for the Toeplitz profile. A block of `s + 1` bytes, a data tag of `v` bits, a round tag of
`w + 1` bits, a confirmation string of `c` bits; both hashes are Toeplitz, the keys are uniform
and unknown to the adversary; at the start `p` shared masks. For any stream `files` with the
condition `Fits` and any strategy `P` that in each delivery of an attempt reads at most `m`
channels out of `m + 1`, the fraction of variants with the event `failV` (the receiver published
a list of records that is not a prefix of the stream, or a bad outcome of the game occurred) is
at most `r / 2^v + 4r · (1 / 2^(8(s+1)+v+c+2(w+1)) + 1 / 2^(w+1))`. Here `r` is the bound on the
number of steps `land` and `solo` on each path: deliveries of attempts to Bob and adversary
sendings; answers to Alice, restarts, sendings, the sealing of blocks and deliveries of data
packets do not enter it. At the parameters of the profile `IC-PILOT-2` (`s + 1 = 1024`,
`v = c = w + 1 = 64`) this is `5r / 2^64 + r / 2^8446`, which is at most `6r / 2^64`
(`pilot_numbers`). This is a bound for the model, not for the code of the bench. The model and
the assumptions are listed in the module header; among them: the shared secret is already
loaded; before the delivery of an attempt the strategy receives no observations of it; the
content of the answer to Alice is fixed no later than Bob's answer, and an answer before the
attempt is delivered to Bob is not played; a restart falls into the interval between steps; for
an attempt that was in flight at a restart of Alice, no answer is brought to her. -/
theorem toeplitz_late (files : List (List (List (BitVec 8)))) (fits : Fits (s+1) files)
    (p : Nat) {e r : Nat} (P : SPlan (8 * (s+1)) v (w+1) c m e r) (incomplete : P.Incomplete) :
    ((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^((8 * (s+1) + v) + c))^r *
        mass (pubDataKeys s v) (fun kd => flySum (pubKeys s v w c) (Toeplitz.hash (w+1))
          (start p) (game (Toeplitz.hash v kd) (codes (s+1) files) (failV (s+1) files) p P)) ≤
      (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
        (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
            ((pubKeys s v w c).length * (cellsSize (mconc (w+1)) (start p) *
              (r * 2^(8 * s + 7) * vol (8 * (s+1)) v (w+1) c m r))) +
          (pubDataKeys s v).length * (cellsSize (mconc (w+1)) (start p) *
            slack (pubKeys s v w c) (2^(pubBits s v w c)) ((8 * (s+1) + v) + c) (w+1) m r)) :=
  late_bound (Toeplitz.exact_xu (w+1) (pubBits s v w c)) (Toeplitz.axu v (8 * s + 7))
    (by rw [Toeplitz.lists_length, Nat.pow_add]; exact Nat.le_refl _) files fits p P incomplete

/-- The arithmetic of the profile `IC-PILOT-2` in units of `1 / 2^8448`: at `v = w + 1 = 64` and
the exponent `8(s+1) + v + c + 2(w+1) = 8448`, the bound `r / 2^64 + 4r · (1 / 2^8448 + 1 / 2^64)`
equals `5r / 2^64 + r / 2^8446` and is at most `6r / 2^64`. -/
theorem pilot_numbers (r : Nat) :
    r * 2^8384 + 4 * r * (1 + 2^8384) = 5 * (r * 2^8384) + r * 4 ∧
      5 * (r * 2^8384) + r * 4 ≤ 6 * (r * 2^8384) := by
  have units : ∀ k : Nat, 4 ≤ k →
      r * k + 4 * r * (1 + k) = 5 * (r * k) + r * 4 ∧ 5 * (r * k) + r * 4 ≤ 6 * (r * k) := by
    intro k hk
    have a : 4 * r * (1 + k) = 4 * r + 4 * (r * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have b : r * 4 ≤ r * k := Nat.mul_le_mul_left r hk
    omega
  have pow4 : ∀ n : Nat, 2 ≤ n → 4 ≤ 2^n := fun n hn =>
    Nat.le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hn)
  exact units _ (pow4 8384 (by decide))

end Profile

/-! ## Steps of a run without interference -/

section Steps

open Multipath (split observe)

variable {K : Type} {d v w c m : Nat}

/-- A step by an index in the middle of a list: exactly the element with this index changes. -/
theorem modifyAt_mid {α β : Type} (f : α → β × α) (dflt : β) (a : α) (post : List α) :
    ∀ pre : List α,
      modifyAt f dflt pre.length (pre ++ a :: post) = ((f a).1, pre ++ (f a).2 :: post)
  | [] => rfl
  | b :: pre => by
    show ((modifyAt f dflt pre.length (pre ++ a :: post)).1,
      b :: (modifyAt f dflt pre.length (pre ++ a :: post)).2) = _
    rw [modifyAt_mid f dflt a post pre]
    rfl

/-- An element in the middle of a list stands at the index equal to the length of the prefix. -/
theorem getAt_mid {α : Type} (a : α) (post : List α) :
    ∀ pre : List α, getAt pre.length (pre ++ a :: post) = some a
  | [] => rfl
  | _ :: pre => getAt_mid a post pre

/-- A block is sealed under a shared unused piece and the packet is brought to the receiver
unchanged: the packet is accepted, the bad-outcome mark does not change, the piece is consumed
at both parties, and the plaintext is appended to the receiver's history. -/
theorem seal_open_step (h : BitVec d → BitVec v) (V : State d v w c m → List (BitVec d) → Bool)
    (x : BitVec d) (u : BitVec (d + v)) (pre post : List (Cell d v)) (bad : Bool)
    (log : List (Event d v w c m)) (hist : List (BitVec d)) {r : Nat}
    (next : Bool → Plan d v w c m r) :
    pcompile h V ⟨pre ++ ⟨some u, some u, none⟩ :: post, bad, log⟩ hist
        (.send pre.length x (fun p => .deliver pre.length p next)) =
      pcompile h V
        ⟨pre ++ ⟨none, none, some x⟩ :: post, bad,
          .inr (.checked pre.length (sealPacket h u x) true) ::
            .inr (.sent pre.length (sealPacket h u x)) :: log⟩
        (hist ++ [x]) (next true) := by
  have e1 : stepSend h pre.length x
      (⟨pre ++ ⟨some u, some u, none⟩ :: post, bad, log⟩ : State d v w c m) =
      (sealPacket h u x, ⟨pre ++ ⟨none, some u, some x⟩ :: post, bad,
        .inr (.sent pre.length (sealPacket h u x)) :: log⟩) := by
    show ((modifyAt (sendCell h x) (0, 0) pre.length
        (pre ++ ⟨some u, some u, none⟩ :: post)).1,
      (⟨(modifyAt (sendCell h x) (0, 0) pre.length
          (pre ++ ⟨some u, some u, none⟩ :: post)).2, bad,
        .inr (.sent pre.length (modifyAt (sendCell h x) (0, 0) pre.length
          (pre ++ ⟨some u, some u, none⟩ :: post)).1) :: log⟩ : State d v w c m)) = _
    rw [modifyAt_mid]
    rfl
  have t : (sealPacket h u x).1 ^^^ outOf u = x := xor_cancel_right x (outOf u)
  have e2 : ∀ lg : List (Event d v w c m), stepCheck h pre.length (sealPacket h u x)
      (⟨pre ++ ⟨none, some u, some x⟩ :: post, bad, lg⟩ : State d v w c m) =
      (true, ⟨pre ++ ⟨none, none, some x⟩ :: post, bad,
        .inr (.checked pre.length (sealPacket h u x) true) :: lg⟩) := by
    intro lg
    show ((modifyAt (checkCell h (sealPacket h u x)) (false, false) pre.length
        (pre ++ ⟨none, some u, some x⟩ :: post)).1.1,
      (⟨(modifyAt (checkCell h (sealPacket h u x)) (false, false) pre.length
          (pre ++ ⟨none, some u, some x⟩ :: post)).2,
        bad || (modifyAt (checkCell h (sealPacket h u x)) (false, false) pre.length
          (pre ++ ⟨none, some u, some x⟩ :: post)).1.2,
        .inr (.checked pre.length (sealPacket h u x)
          (modifyAt (checkCell h (sealPacket h u x)) (false, false) pre.length
            (pre ++ ⟨none, some u, some x⟩ :: post)).1.1) :: lg⟩ : State d v w c m)) = _
    rw [modifyAt_mid]
    show (verify h u (sealPacket h u x),
      (⟨pre ++ ⟨none, none, some x⟩ :: post,
        bad || (verify h u (sealPacket h u x) &&
          decide ((sealPacket h u x).1 ^^^ outOf u ≠ x)),
        .inr (.checked pre.length (sealPacket h u x) (verify h u (sealPacket h u x))) ::
          lg⟩ : State d v w c m)) = _
    rw [KeyUse.verify_seal, t, decide_eq_false (fun ne => ne rfl)]
    show (true, (⟨pre ++ ⟨none, none, some x⟩ :: post, bad || false,
      .inr (.checked pre.length (sealPacket h u x) true) :: lg⟩ : State d v w c m)) = _
    rw [Bool.or_false]
  have e3 : ∀ lg : List (Event d v w c m), opened h pre.length (sealPacket h u x)
      (⟨pre ++ ⟨none, some u, some x⟩ :: post, bad, lg⟩ : State d v w c m) = some x := by
    intro lg
    show ((getAt pre.length (pre ++ ⟨none, some u, some x⟩ :: post)).bind fun cell =>
      cell.rcv.bind fun k => openPacket h k (sealPacket h u x)) = _
    rw [getAt_mid]
    exact KeyUse.open_seal h u x
  show pcompile h V
      (stepCheck h pre.length
        (stepSend h pre.length x ⟨pre ++ ⟨some u, some u, none⟩ :: post, bad, log⟩).1
        (stepSend h pre.length x ⟨pre ++ ⟨some u, some u, none⟩ :: post, bad, log⟩).2).2
      (note hist (opened h pre.length
        (stepSend h pre.length x ⟨pre ++ ⟨some u, some u, none⟩ :: post, bad, log⟩).1
        (stepSend h pre.length x ⟨pre ++ ⟨some u, some u, none⟩ :: post, bad, log⟩).2))
      (next (stepCheck h pre.length
        (stepSend h pre.length x ⟨pre ++ ⟨some u, some u, none⟩ :: post, bad, log⟩).1
        (stepSend h pre.length x ⟨pre ++ ⟨some u, some u, none⟩ :: post, bad, log⟩).2).1) = _
  rw [e1]
  show pcompile h V
      (stepCheck h pre.length (sealPacket h u x)
        ⟨pre ++ ⟨none, some u, some x⟩ :: post, bad,
          .inr (.sent pre.length (sealPacket h u x)) :: log⟩).2
      (note hist (opened h pre.length (sealPacket h u x)
        ⟨pre ++ ⟨none, some u, some x⟩ :: post, bad,
          .inr (.sent pre.length (sealPacket h u x)) :: log⟩))
      (next (stepCheck h pre.length (sealPacket h u x)
        ⟨pre ++ ⟨none, some u, some x⟩ :: post, bad,
          .inr (.sent pre.length (sealPacket h u x)) :: log⟩).1) = _
  rw [e2, e3]
  rfl

/-- The same step in the count: if after it the count is zero, then it is zero together with
it. -/
theorem sealed_zero (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (V : State d v w c m → List (BitVec d) → Bool) (k : K)
    (pool : List (MCell w)) (x : BitVec d) (u : BitVec (d + v)) (pre post : List (Cell d v))
    (bad : Bool) (log : List (Event d v w c m)) (hist : List (BitVec d)) {r : Nat}
    (next : Bool → Plan d v w c m r)
    (zero : realX hash (pcompile h V
        ⟨pre ++ ⟨none, none, some x⟩ :: post, bad,
          .inr (.checked pre.length (sealPacket h u x) true) ::
            .inr (.sent pre.length (sealPacket h u x)) :: log⟩
        (hist ++ [x]) (next true)) k pool = 0) :
    realX hash (pcompile h V ⟨pre ++ ⟨some u, some u, none⟩ :: post, bad, log⟩ hist
      (.send pre.length x (fun p => .deliver pre.length p next))) k pool = 0 := by
  rw [seal_open_step]
  exact zero

/-- An attempt without interference whose answer is not brought to Alice: Bob accepts it and
receives a piece and two new masks, and Alice gets nothing. If after it the count is zero for
any round key, then it is zero together with it. -/
theorem silent_attempt_zero (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (V : State d v w c m → List (BitVec d) → Bool)
    (taps : Tape Bool (m+1)) {r : Nat} (s : State d v w c m) (hist : List (BitVec d))
    (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool → Plan d v w c m r)
    (idle : Plan d v w c m r) (k : K) (pre post : List (MCell w)) (x : BitVec w)
    (zero : ∀ (o : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1)) (t : BitVec w)
      (key : BitVec (((d + v) + c) + (w + w))),
      realX hash (pcompile h V
        (s.grow toBob pre.length ⟨(o, t, true), some (confOf (outOf key)), false⟩
          (chunkOf (outOf key)) (chunkOf (outOf key))) hist
        (next (o, t, true) (some (confOf (outOf key))) false)) k
        (grown (pre ++ (none, none) :: post) false true key key) = 0) :
    realX hash (pcompile h V s hist
      (.attempt pre.length (Attack.passive taps) (fun _ _ => none) next idle)) k
      (pre ++ (some x, some x) :: post) = 0 := by
  refine honest_zero hash taps _ _ _ k pre post x ?_
  intro key masks
  exact zero _ _ key

end Steps

/-! ## Examples -/

section Example

variable {K : Type} {size v w c m : Nat}

/-- The verdict "not that": the receiver published something other than the list `want`, or a
bad outcome of the game occurred. -/
def exactV (size : Nat) (want : List (List (BitVec 8))) (st : State (8 * size) v w c m)
    (hist : List (BitVec (8 * size))) : Bool :=
  decide (published size hist ≠ want) || st.bad

/-- Under the piece number `n` the sender sealed some text. -/
def usedV {d : Nat} (n : Nat) (st : State d v w c m) : Bool :=
  ((getAt n st.cells).bind fun cell => cell.msg).isSome

/-- The piece number `n` exists at the receiver, and no packet has yet been checked under it. -/
def keptV {d : Nat} (n : Nat) (st : State d v w c m) : Bool :=
  ((getAt n st.cells).bind fun cell => cell.rcv).isSome

/-- The verdict "not that, or piece `n` touched": the receiver published something other than the
list `want`, or a bad outcome of the game occurred, or under the piece number `n` the sender
sealed something, or the receiver does not have this piece or a packet has already been checked
under it. -/
def calmV (size : Nat) (want : List (List (BitVec 8))) (n : Nat)
    (st : State (8 * size) v w c m) (hist : List (BitVec (8 * size))) : Bool :=
  exactV size want st hist || usedV n st || !keptV n st

/-- The verdict `exactV` does not fire when exactly the list `want` is published and there is no
bad outcome. -/
theorem exact_clean (size : Nat) (want : List (List (BitVec 8)))
    (cells : List (Cell (8 * size) v)) (log : List (Event (8 * size) v w c m))
    (hist : List (BitVec (8 * size))) (pub : published size hist = want) :
    exactV size want (⟨cells, false, log⟩ : State (8 * size) v w c m) hist = false := by
  show (decide (published size hist ≠ want) || false) = false
  rw [pub, decide_eq_false (fun ne => ne rfl)]
  rfl

/-- The verdict `calmV` does not fire when exactly the list `want` is published, there is no bad
outcome, nothing is sealed under the piece `n`, and the piece `n` is intact at the receiver. -/
theorem calm_clean (size : Nat) (want : List (List (BitVec 8))) (n : Nat)
    (cells : List (Cell (8 * size) v)) (log : List (Event (8 * size) v w c m))
    (hist : List (BitVec (8 * size))) (pub : published size hist = want)
    (idle : ((getAt n cells).bind fun cell => cell.msg) = none)
    (kept : ((getAt n cells).bind fun cell => cell.rcv).isSome = true) :
    calmV size want n (⟨cells, false, log⟩ : State (8 * size) v w c m) hist = false := by
  show (exactV size want (⟨cells, false, log⟩ : State (8 * size) v w c m) hist ||
    ((getAt n cells).bind fun cell => cell.msg).isSome ||
    !((getAt n cells).bind fun cell => cell.rcv).isSome) = false
  rw [exact_clean size want cells log hist pub, idle, kept]
  rfl

/-- If the receiver's history contains the texts of all blocks of the stream and no other texts,
all records of the stream are issued. The order of the texts in the history and repeats do not
matter. -/
theorem published_complete (size : Nat) (files : List (List (List (BitVec 8))))
    (fits : Fits size files) (hist : List (BitVec (8 * size)))
    (clean : ∀ x, x ∈ hist → x ∈ codes size files)
    (all : ∀ x, x ∈ codes size files → x ∈ hist) :
    published size hist = files.map List.flatten := by
  apply Records.texts_complete size files _ fits
  · intro t ht
    obtain ⟨x, hx, e⟩ := List.mem_map.mp ht
    obtain ⟨b, hb, eb⟩ := List.mem_map.mp (clean x hx)
    refine ⟨b, hb, ?_⟩
    rw [← e, ← eb]
    exact bytes_code size b (fits b hb).2.1
  · intro b hb
    have hx : code size b ∈ hist := all _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    rw [← bytes_code size b (fits b hb).2.1]
    exact List.mem_map.mpr ⟨_, hx, rfl⟩

/-- From the text of the only block of a record, the receiver issues this record. -/
theorem one_published (size : Nat) (c0 : List (BitVec 8)) (fit : c0.length + 6 ≤ size)
    (short : c0.length < 32768) : published size [code size ⟨0, true, c0⟩] = [c0] := by
  have fits : Fits size [[c0]] := by
    intro b hb
    have hb' : b ∈ [(⟨0, true, c0⟩ : Records.Block (BitVec 8))] := hb
    rw [List.mem_singleton.mp hb']
    exact ⟨(by decide : (0 : Nat) < 4294967296), fit, short⟩
  have e := published_complete size [[c0]] fits (codes size [[c0]]) (fun _ hx => hx)
    (fun _ hx => hx)
  have f : ([[c0]] : List (List (List (BitVec 8)))).map List.flatten = [c0] := by
    show [c0 ++ []] = [c0]
    rw [List.append_nil]
  rw [← f]
  exact e

/-- From the texts of the blocks of two records of one piece, the receiver issues both
records. -/
theorem two_published (size : Nat) (c0 c1 : List (BitVec 8)) (fits : Fits size [[c0], [c1]]) :
    published size [code size ⟨0, true, c0⟩, code size ⟨1, true, c1⟩] = [c0, c1] := by
  have e := published_complete size [[c0], [c1]] fits (codes size [[c0], [c1]])
    (fun _ hx => hx) (fun _ hx => hx)
  have f : ([[c0], [c1]] : List (List (List (BitVec 8)))).map List.flatten = [c0, c1] := by
    show [c0 ++ [], c1 ++ []] = [c0, c1]
    rw [List.append_nil, List.append_nil]
  rw [← f]
  exact e

/-- A late acknowledgement. Alice sends an attempt under the mask 0, Bob accepts it and answers;
the answer is delayed. Alice sends the next attempt, under the mask 1, and Bob accepts it too.
Only after that is the answer to the first attempt brought to Alice, and she issues the key of
the piece 0. Under this piece the only block of the record is sealed, and the packet is brought
to the receiver. -/
def lateRun (size : Nat) (taps : Tape Bool (m+1)) : SPlan (8 * size) v w c m 2 2 :=
  .emit 0 (.land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
    .emit 1 (.land 1 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
      .confirm 0 (fun _ => .send 0 0 (fun p => .deliver 0 p (fun _ => .done))))
      .done))
    .done)

/-- The same run, but the answer to the first attempt was never brought to Alice. -/
def unansweredRun (size : Nat) (taps : Tape Bool (m+1)) : SPlan (8 * size) v w c m 2 2 :=
  .emit 0 (.land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
    .emit 1 (.land 1 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
      .send 0 0 (fun _ => .done))
      .done))
    .done)

/-- A substantive example of a late acknowledgement. A record of one piece `c0`. In the run
`lateRun` the answer to the attempt under the mask 0 reaches Alice after the next attempt has
been sent and accepted by Bob. For any round hash, hash key `k`, data-tag hash, two shared
initial masks `a0`, `a1`, Alice's private randomness and set of read channels, if the record
fits into a block, there is no variant in which the receiver published anything other than
exactly the one record `c0` or a bad outcome occurred. Alice obtains the key of the piece 0 from
the late answer and uses it: without this answer the block is not sealed (`unanswered_idle`). -/
theorem late_publishes (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 : List (BitVec 8))
    (fit : c0.length + 6 ≤ size) (short : c0.length < 32768) (k : K) (a0 a1 : BitVec w) :
    flyX hash (game h (codes size [[c0]]) (exactV size [c0]) 2 (lateRun size taps)) k
        [(some a0, some a0), (some a1, some a1)] (noFlights _ _ _) = 0 := by
  rw [game_exact]
  suffices z : realX hash (pcompile h (exactV size [c0]) State.start []
      (play toBob 2 (lowerS (codes size [[c0]]) [] [] (lateRun size taps)))) k
      [(some a0, some a0), (some a1, some a1)] = 0 by
    rw [z, Nat.mul_zero]
  refine honest_attempt_zero hash h _ taps State.start [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  refine honest_attempt_zero hash h _ taps _ [] _ _ k [(none, none)] _ a1 ?_
  intro o1 t1 key1
  refine sealed_zero hash h _ k _ (code size ⟨0, true, c0⟩) (chunkOf (outOf key0)) [] _ false _
    [] _ ?_
  show (if exactV size [c0] ⟨_, false, _⟩ [code size ⟨0, true, c0⟩] then 1 else 0) * _ = 0
  rw [exact_clean size [c0] _ _ _ (one_published size c0 fit short)]
  exact Nat.zero_mul _

/-- Without an answer the key is not issued. In the run `unansweredRun` Bob accepted both
attempts, but the answer to the first was not brought to Alice. For any hashes, hash key, two
shared initial masks, Alice's private randomness and set of read channels, there is no variant
in which something is sealed under the piece 0, the receiver published something, a bad outcome
occurred, or the receiver does not have the piece 0: the step "seal block 0 under piece 0" does
nothing, and the piece stays intact at Bob. -/
theorem unanswered_idle (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 : List (BitVec 8)) (k : K)
    (a0 a1 : BitVec w) :
    flyX hash (game h (codes size [[c0]]) (calmV size [] 0) 2 (unansweredRun size taps)) k
        [(some a0, some a0), (some a1, some a1)] (noFlights _ _ _) = 0 := by
  rw [game_exact]
  suffices z : realX hash (pcompile h (calmV size [] 0) State.start []
      (play toBob 2 (lowerS (codes size [[c0]]) [] [] (unansweredRun size taps)))) k
      [(some a0, some a0), (some a1, some a1)] = 0 by
    rw [z, Nat.mul_zero]
  refine honest_attempt_zero hash h _ taps State.start [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  refine honest_attempt_zero hash h _ taps _ [] _ _ k [(none, none)] _ a1 ?_
  intro o1 t1 key1
  show (if calmV size [] 0
      ⟨[⟨some (chunkOf (outOf key0)), some (chunkOf (outOf key0)), none⟩,
        ⟨some (chunkOf (outOf key1)), some (chunkOf (outOf key1)), none⟩], false, _⟩ []
    then 1 else 0) * _ = 0
  rw [calm_clean size [] 0 _ _ [] rfl rfl rfl]
  exact Nat.zero_mul _

/-- A late answer to an attempt delivered after a later one. Alice sends attempts under the
masks 0 and 1. To Bob the second is delivered first, then the first; both are accepted. After
that the answer to the attempt under the mask 0 is brought to Alice. The piece of this attempt
in the game is number 1, because it was delivered second; under it the only block of the record
is sealed, and the packet is brought to the receiver. -/
def crossRun (size : Nat) (taps : Tape Bool (m+1)) : SPlan (8 * size) v w c m 2 2 :=
  .emit 0 (.emit 1 (.land 1 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
    .land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
      .confirm 0 (fun _ => .send 1 0 (fun p => .deliver 1 p (fun _ => .done))))
      .done)
    .done))

/-- Delay of a whole attempt together with a late answer. A record of one piece `c0`. In the run
`crossRun` the attempt under the mask 0 is delivered to Bob after the attempt under the mask 1,
and the answer to it reaches Alice after both deliveries. For any round hash, hash key `k`,
data-tag hash, two shared initial masks, Alice's private randomness and set of read channels, if
the record fits into a block, there is no variant in which the receiver published anything
other than exactly the one record `c0` or a bad outcome occurred. The name of the attempt (mask
0) and the number of its piece (1) differ here: the block is sealed under the piece number 1. -/
theorem cross_publishes (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 : List (BitVec 8))
    (fit : c0.length + 6 ≤ size) (short : c0.length < 32768) (k : K) (a0 a1 : BitVec w) :
    flyX hash (game h (codes size [[c0]]) (exactV size [c0]) 2 (crossRun size taps)) k
        [(some a0, some a0), (some a1, some a1)] (noFlights _ _ _) = 0 := by
  rw [game_exact]
  suffices z : realX hash (pcompile h (exactV size [c0]) State.start []
      (play toBob 2 (lowerS (codes size [[c0]]) [] [] (crossRun size taps)))) k
      [(some a0, some a0), (some a1, some a1)] = 0 by
    rw [z, Nat.mul_zero]
  refine honest_attempt_zero hash h _ taps State.start [] _ _ k [(some a0, some a0)] _ a1 ?_
  intro o1 t1 key1
  refine honest_attempt_zero hash h _ taps _ [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  refine sealed_zero hash h _ k _ (code size ⟨0, true, c0⟩) (chunkOf (outOf key0)) [_] _ false _
    [] _ ?_
  show (if exactV size [c0] ⟨_, false, _⟩ [code size ⟨0, true, c0⟩] then 1 else 0) * _ = 0
  rw [exact_clean size [c0] _ _ _ (one_published size c0 fit short)]
  exact Nat.zero_mul _

/-- A restart of Alice before the expected answer is processed. The first record is passed in
the usual order: the attempt under the mask 0, the answer, block 0 under the piece 0, the packet
at the receiver. Then Alice begins an attempt under the mask 1, Bob accepts it and answers;
before the answer arrives, Alice is restarted. The answer arrives after the restart. The
strategy tries to seal block 1 under the piece 1. Then Alice begins an attempt under the mask 2
(the first of the masks received on the answer to the attempt 0), receives the answer, and
block 1 is sealed under the piece 2; the packet is brought to the receiver. -/
def restartRun (size : Nat) (taps : Tape Bool (m+1)) : SPlan (8 * size) v w c m 0 3 :=
  .land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
    .confirm 0 (fun _ => .send 0 0 (fun p0 => .deliver 0 p0 (fun _ =>
      .land 1 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
        .restartA (.confirm 1 (fun _ => .send 1 1 (fun _ =>
          .land 2 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
            .confirm 2 (fun _ => .send 2 1 (fun p1 => .deliver 2 p1 (fun _ => .done))))
            .done))))
        .done))))
    .done

/-- The beginning of the run `restartRun` up to the moment right after the restart, the delayed
answer and the try to seal block 1 under the piece 1. -/
def restartCut (size : Nat) (taps : Tape Bool (m+1)) : SPlan (8 * size) v w c m 0 2 :=
  .land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
    .confirm 0 (fun _ => .send 0 0 (fun p0 => .deliver 0 p0 (fun _ =>
      .land 1 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
        .restartA (.confirm 1 (fun _ => .send 1 1 (fun _ => .done))))
        .done))))
    .done

/-- What is issued by the time of the restart and what became of the awaited key. A stream of
two records `c0` and `c1`, each of one piece. In the run `restartCut`, for any hashes, hash
key, two shared initial masks, Alice's private randomness and set of read channels, if the
record `c0` fits into a block, there is no variant in which the receiver published anything
other than exactly the one record `c0`, a bad outcome occurred, something is sealed under the
piece 1, or the receiver does not have the piece 1. The first record is issued and remains
issued; the wait for the attempt under the mask 1 vanished at the restart, the answer that
arrived after the restart gave no key, and the try to seal a block under this piece did
nothing. The piece 1 stayed intact at Bob. -/
theorem restart_keeps (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 c1 : List (BitVec 8))
    (fit : c0.length + 6 ≤ size) (short : c0.length < 32768) (k : K) (a0 a1 : BitVec w) :
    flyX hash (game h (codes size [[c0], [c1]]) (calmV size [c0] 1) 2 (restartCut size taps)) k
        [(some a0, some a0), (some a1, some a1)] (noFlights _ _ _) = 0 := by
  rw [game_exact]
  suffices z : realX hash (pcompile h (calmV size [c0] 1) State.start []
      (play toBob 2 (lowerS (codes size [[c0], [c1]]) [] [] (restartCut size taps)))) k
      [(some a0, some a0), (some a1, some a1)] = 0 by
    rw [z, Nat.mul_zero]
  refine honest_attempt_zero hash h _ taps State.start [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  refine sealed_zero hash h _ k _ (code size ⟨0, true, c0⟩) (chunkOf (outOf key0)) [] _ false _
    [] _ ?_
  refine honest_attempt_zero hash h _ taps _ _ _ _ k [(none, none)] _ a1 ?_
  intro o1 t1 key1
  show (if calmV size [c0] 1
      ⟨[⟨none, none, some (code size ⟨0, true, c0⟩)⟩,
        ⟨some (chunkOf (outOf key1)), some (chunkOf (outOf key1)), none⟩], false, _⟩
      [code size ⟨0, true, c0⟩]
    then 1 else 0) * _ = 0
  rw [calm_clean size [c0] 1 _ _ _ (one_published size c0 fit short) rfl rfl]
  exact Nat.zero_mul _

/-- A substantive example of recovery after a restart. A stream of two records `c0` and `c1`,
each of one piece. In the run `restartRun`, for any hashes, hash key, two shared initial masks,
Alice's private randomness and set of read channels, if the records fit into a block, there is
no variant in which the receiver published anything other than exactly the two records `c0`,
`c1`, a bad outcome occurred, something is sealed under the piece 1, or the receiver does not
have the piece 1. The second record is sealed under the piece 2, that is, under the key of a new
attempt; the attempt under the mask 1, whose answer arrived after the restart, gave Alice no
key, and its piece stayed intact at Bob. The ledger events for such a run are written out in
`restart_ledger`. -/
theorem restart_recovers (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 c1 : List (BitVec 8))
    (fits : Fits size [[c0], [c1]]) (k : K) (a0 a1 : BitVec w) :
    flyX hash (game h (codes size [[c0], [c1]]) (calmV size [c0, c1] 1) 2
        (restartRun size taps)) k
        [(some a0, some a0), (some a1, some a1)] (noFlights _ _ _) = 0 := by
  rw [game_exact]
  suffices z : realX hash (pcompile h (calmV size [c0, c1] 1) State.start []
      (play toBob 2 (lowerS (codes size [[c0], [c1]]) [] [] (restartRun size taps)))) k
      [(some a0, some a0), (some a1, some a1)] = 0 by
    rw [z, Nat.mul_zero]
  refine honest_attempt_zero hash h _ taps State.start [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  refine sealed_zero hash h _ k _ (code size ⟨0, true, c0⟩) (chunkOf (outOf key0)) [] _ false _
    [] _ ?_
  refine honest_attempt_zero hash h _ taps _ _ _ _ k [(none, none)] _ a1 ?_
  intro o1 t1 key1
  refine honest_attempt_zero hash h _ taps _ _ _ _ k [(none, none), (none, none)] _
    (maskOne key0) ?_
  intro o2 t2 key2
  refine sealed_zero hash h _ k _ (code size ⟨1, true, c1⟩) (chunkOf (outOf key2)) [_, _] _
    false _ _ _ ?_
  show (if calmV size [c0, c1] 1
      ⟨[⟨none, none, some (code size ⟨0, true, c0⟩)⟩,
        ⟨some (chunkOf (outOf key1)), some (chunkOf (outOf key1)), none⟩,
        ⟨none, none, some (code size ⟨1, true, c1⟩)⟩], false, _⟩
      [code size ⟨0, true, c0⟩, code size ⟨1, true, c1⟩]
    then 1 else 0) * _ = 0
  rw [calm_clean size [c0, c1] 1 _ _ _ (two_published size c0 c1 fits) rfl rfl]
  exact Nat.zero_mul _

/-- The device ledger after a list of events: three attempts accepted by Bob, matching answers to
the first and the third, a restart of Alice after the second attempt and the answer to it after
the restart. The wait for the attempt under the mask 1 vanished: the piece number 1 is marked at
Alice "absent and will not be"; Bob has it; the two new masks of this attempt (places 4 and 5)
are empty at Alice and spare at Bob. The pieces 0 and 2 are issued to both parties, and Alice
has no waits left. These are the events that the ledger receives in the run `restartRun`, when
Bob accepts each attempt and the string brought matches Alice's string; the list is written out
by hand, and its link with the game is not formalized as a theorem. -/
theorem restart_ledger :
    Resume.run (init 2) [.attempt 0 true, .confirm 0 true, .attempt 1 true, .restartA,
        .confirm 1 true, .attempt 2 true, .confirm 2 true] =
      ⟨⟨[.used, .used, .used, .spare, .off, .off, .spare, .spare], [.held, .off, .held], []⟩,
        ⟨[.used, .used, .used, .spare, .spare, .spare, .spare, .spare], [.held, .held, .held]⟩,
        [0, 1, 2]⟩ := by
  decide

/-- A restart of Alice while her attempt is in flight. Alice sends an attempt under the mask 0
and is restarted before the attempt reached Bob. Then the attempt is delivered and Bob accepts
it; the strategy brings Alice the answer and tries to seal block 0 under the piece 0. -/
def flightRun (size : Nat) (taps : Tape Bool (m+1)) : SPlan (8 * size) v w c m 1 1 :=
  .emit 0 (.restartA (.land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ =>
    .confirm 0 (fun _ => .send 0 0 (fun _ => .done)))
    .done))

/-- A boundary example of the restart rule. In the run `flightRun`, for any hashes, hash key,
shared initial mask, Alice's private randomness and set of read channels, there is no variant in
which something is sealed under the piece 0, the receiver published something, a bad outcome
occurred, or the receiver does not have the piece 0. The example shows the rule of the model: an
attempt that was in flight at a restart is forgotten by Alice; Bob accepted it and holds the
piece, while the answer to it is not brought to Alice, and the step "seal block 0 under piece
0" does nothing. In the run `lateRun`, where there is no restart, the answer gives Alice the key
and the block is sealed (`late_publishes`). -/
theorem flight_forgotten (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 : List (BitVec 8)) (k : K)
    (a0 : BitVec w) :
    flyX hash (game h (codes size [[c0]]) (calmV size [] 0) 1 (flightRun size taps)) k
        [(some a0, some a0)] (noFlights _ _ _) = 0 := by
  rw [game_exact]
  suffices z : realX hash (pcompile h (calmV size [] 0) State.start []
      (play toBob 1 (lowerS (codes size [[c0]]) [] [] (flightRun size taps)))) k
      [(some a0, some a0)] = 0 by
    rw [z, Nat.mul_zero]
  refine silent_attempt_zero hash h _ taps State.start [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  show (if calmV size [] 0
      ⟨[⟨none, some (chunkOf (outOf key0)), none⟩], false, _⟩ []
    then 1 else 0) * _ = 0
  rw [calm_clean size [] 0 _ _ [] rfl rfl rfl]
  exact Nat.zero_mul _

end Example

end LateAck
end Retry
