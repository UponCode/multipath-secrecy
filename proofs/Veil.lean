import Await

set_option autoImplicit false

/-!
# An attempt the adversary reads in flight (stage M25, statement T29)

In `Await.lean` the adversary's strategy between the sending of an attempt and its delivery
learns nothing about the attempt: the step `start` reports only whether the sending took place,
and the round observation and Alice's tag appear only at the step `land`. On the wire an attempt
travels over `m + 1` routes, and an adversary sitting on a route reads its frames at the moment
of sending. Before delivery it can do anything: bring Alice an early answer, bring Bob its own
sending, deliver another attempt, restart Alice. Here this is part of the model.

## What changes in the protocol

The attempt's tag no longer travels as an open header. It is split into `m + 1` shares in the
same way as the round key: `m` random masks and a last share that completes the sum to the tag.
A tag share travels over the same route as the key packet. Bob adds up the key packets, adds up
the tag shares, and checks the tag with his mask. The number of variants of the randomness of one
attempt for which the adversary, reading in flight on at most `m` routes, sees given values does
not depend on the round key (`flight_view_secrecy`).

For the protocol with an open tag (the header frame of the profile `IC-PILOT-2`) the statements
of this module are not proved: this is not a refutation, only the absence of a proof.

## Model

* The adversary's strategy is the tree `VPlan`. Step `start i taps`: the adversary names the set
  of routes it reads and, if the sending took place, immediately receives the key packets and
  tag shares on those routes. Step `land i`: the adversary delivers the attempt to Bob and, for
  each route, chooses an edit of the key packet and an edit of the tag share (a shift or a
  complete replacement, `AuthRound.Edit`), including on routes it did not read. It chooses the
  edits knowing what it read and everything that happened between sending and delivery. The
  other steps are as in `Retry.Await.TPlan`.
* The game `veilX` keeps the same ledger of the devices, memo, lists of attempts in flight and
  pool of masks as `Retry.Await.flyT`, and a state of the data game whose log contains no round
  observations: of an attempt it keeps Bob's answer, his string, and whether Alice received the
  confirmation, while the data packets and the answers to them are recorded as in `flyT`
  (`strip`). The count is the number of variants of the attempts' randomness (key packets and
  tag-splitting masks) for which the game ends with the verdict "yes".
* Two assumptions are changed relative to `Await.lean`. An observation of an attempt in flight
  now exists. The set of routes read for an attempt is named when it is sent, not when it is
  delivered, is the same for key packets and tag shares, and does not change after sending. The
  rest is as before: in each attempt at most `m` routes out of `m + 1` are read
  (`VPlan.Incomplete`); the hash keys, the initial masks and the randomness of the attempts are
  uniform, independent, and unknown to the adversary; the shared secret is already loaded.

What the type `VPlan` does not give the adversary (these are assumptions of the model). To
choose or change the routes read for an attempt after it is sent: neither by what it saw in
that attempt nor by events before delivery. To replace part of a packet while keeping the rest.
To insert into an attempt an unread packet or share of another attempt (read ones can be
inserted: that is a replacement by a known value). To deliver an attempt in parts or to lose
one route: all `m + 1` routes are delivered in one step. To substitute the mask number at
delivery. To choose Alice's string after Bob's answer: the rule `echo` is fixed at delivery.
To see the parties' randomness or the content of a route it did not read. In the theorems the
verdict does not depend on the round observations in the log of the data game (the condition
`blind`: the verdict is the same on a state and on its image under `strip`). The verdicts
`failV` and `exactV` are such: they read the receiver's history and the forgery flag, not the
log. So is any check of the log without round observations, of the form `T ∘ strip`
(`Conceal.seenV`).

## What is proved

* `veil_exact` is an exact equality of counts. The sum over all guesses of the count of the
  `Await` game for the translated strategy equals the count of the game of this module
  multiplied by a constant. A guess is a tuple of key packets and tag shares; the translation
  `lift` substitutes the values of the guess for what was read in flight in the continuation,
  and recomputes the edits at delivery into an attack of the `Await` game (`veilAttack`). The
  equality holds for any hash and hash key, provided the strategy reads at most `m` routes in
  every sending, the ledger is consistent with the pool and the attempts in flight
  (`Await.Synced`, `Coupled`), and the verdict does not depend on the round observations in the
  log. From the start of the game, for a pool of shared masks (`veil_start`, `veil_sum_exact`).
* `veil_total`, `veil_total_sum`, `flyQ_full`, `await_total` give completeness of the count:
  for the verdict "always yes" the count equals the number of all variants. These are the
  denominators of the fractions in the bounds.
* `veil_bound`, `toeplitz_veil` give a bound on the failure probability, of the same size as in
  `Await.await_bound` for the game without reading in flight and with an open tag.
* `lift_incomplete`: the translated strategy reads at most `m` channels in every delivery.
* `flight_view_secrecy`: what is read in flight for one attempt (at most `m` routes, no edits)
  does not depend on the round key, even if the adversary knows the hash key and the mask.
  Bob's answer and the data packets are not covered by this theorem.
* `read_publishes`: a run without edits but with reading in flight: the record is delivered
  exactly, and there is no bad outcome.
* `veil_refused`: a refusal to send does not change the state, and the adversary gets no shares.
  The strategy does learn the fact of the refusal itself: the step `start` has two
  continuations.
* `spy_counts`: the definitions are non-empty; also an example showing that the bound does not
  hold when all routes are read.

## What is not here

Not here: choosing the routes to read after an attempt is sent; inserting an unread packet of
another attempt; delivering an attempt in parts (the rule for assembling frames is in
`Frames.lean`); the game after a matching early answer (it ends with the verdict "yes", as in
`Await.lean`) and after an own sending of the adversary accepted by Bob (it ends with a verdict on
the state with the forgery flag); loading the shared secret; guarantees for the code of the bench.
Secrecy of the content for this game is proved not here but in `Conceal.lean`
(`Conceal.veil_secrecy`; a conditional bound for any continuation after the game is stopped is
`Conceal.veil_secrecy_any`); in this module only `flight_view_secrecy` concerns the content.
Also not here is everything named in the section "What is not here" of the module `Await.lean`,
except for an adversary that uses the observation of an attempt in flight. The bounds refer to
the model.
-/

namespace Retry
namespace Veil

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize)
open Retry.Data
open Retry.Resume (Sys Memo Slot Hold Ev APlan look step init memoFind gives holdsA aliceSends)
open Retry.Defer (Flight Flights noFlights takeA takeFly fsum fsum_congr fsum_scale)
open Retry.Publish
open Retry.Fidelity (Watch Common modifyAt_snd modifyAt_fst)
open Retry.LateAck (quiet without)
open Retry.Probe
open Retry.Await (TPlan mayStart inAir awaits confTest flyT Synced synced_init synced_start
  synced_land synced_stray synced_confirm synced_restartA)

/-! ## Tuples of packets: mix and correction -/

section Tapes

variable {L : Nat}

/-- Mix of two tuples of packets: on the read channels (mark `true`) the packet of the guess `γ`
stands, on the others the packet of the tuple `P`. -/
def mix : {n : Nat} → Tape Bool n → Tape (BitVec L) n → Tape (BitVec L) n → Tape (BitVec L) n
  | _, .nil, .nil, .nil => .nil
  | _, .cons tap taps, .cons g γ, .cons p P => .cons (if tap then g else p) (mix taps γ P)

/-- Correction of a tuple: the difference `δ` is added to the first unread packet, and the other
packets stay as they were. If there are no unread channels, the tuple does not change. -/
def bump : {n : Nat} → Tape Bool n → BitVec L → Tape (BitVec L) n → Tape (BitVec L) n
  | _, .nil, _, .nil => .nil
  | _, .cons true taps, δ, .cons x rest => .cons x (bump taps δ rest)
  | _, .cons false _, δ, .cons x rest => .cons (x ^^^ δ) rest

/-- Sum of the differences between the guess and the observation over the read channels. -/
def tdiff : {n : Nat} → Tape (BitVec L) n → Tape (Option (BitVec L)) n → BitVec L
  | _, .nil, .nil => 0
  | _, .cons g γ, .cons (some p) obs => (g ^^^ p) ^^^ tdiff γ obs
  | _, .cons _ γ, .cons none obs => tdiff γ obs

/-- Edit for a packet shifted by `d`: `d` is added to the shift, a replacement stays a
replacement. -/
def shiftBy (d : BitVec L) : Edit L → Edit L
  | .shift δ => .shift (δ ^^^ d)
  | .overwrite value => .overwrite value

/-- Translation of the edits of a closed attempt into edits of the packets of the `Await` game.
The case split is on the observation: on a read channel the edit is shifted by the difference
between the guess and the actual packet, on the first unread one by `Δ`, and on the other
unread ones it is unchanged. -/
def transl : {n : Nat} → Tape (BitVec L) n → BitVec L → Tape (Edit L) n →
    Tape (Option (BitVec L)) n → Tape (Edit L) n
  | _, .nil, _, .nil, .nil => .nil
  | _, .cons g γ, Δ, .cons e es, .cons (some p) obs =>
    .cons (shiftBy (g ^^^ p) e) (transl γ Δ es obs)
  | _, .cons _ γ, Δ, .cons e es, .cons none obs => .cons (shiftBy Δ e) (transl γ 0 es obs)

/-- Tuple of marks in which no channel is read. -/
def noTaps : (n : Nat) → Tape Bool n
  | 0 => .nil
  | n+1 => .cons false (noTaps n)

end Tapes

section Game

variable {d v w c m : Nat}

/-- A guess about a closed attempt: a tuple of key packets and a tuple of tag shares over all
`m + 1` channels. -/
abbrev Adv (L w m : Nat) : Type := Tape (BitVec L) (m+1) × Tape (BitVec w) (m+1)

/-- All guesses, each once. -/
def advs (L w m : Nat) : List (Adv L w m) :=
  pairs (tapes (words L) (m+1)) (tapes (words w) (m+1))

/-- The attack of the `Await` game that corresponds to the edits of a closed attempt under the
guess `α`. The edits of the key packets are translated by `transl`. The tag that reaches Bob is
the sum of the tag shares after the edits; the shares are built from the guess and Alice's tag
(`bump`). The channels read are the same. -/
def veilAttack {L w m : Nat} (taps : Tape Bool (m+1)) (α : Adv L w m)
    (edits : Tape (Edit L) (m+1)) (tagEdits : Tape (Edit w) (m+1)) : Attack L m w :=
  ⟨taps, fun obs t => (transl α.1 (tdiff α.1 obs) edits obs,
    combine (AuthRound.deliver tagEdits (bump taps (t ^^^ combine α.2) α.2)))⟩

/-- Strategy of an adversary that reads the attempt in flight: at most `e` sendings that take
place, at most `r` deliveries of attempts and the adversary's own sendings, and at most `q` early
answers on each path.

* `send`, `deliver`, `early`, `confirm`, `restartA`, `restartB`, `solo` are as in
  `Retry.Await.TPlan`.
* `start i taps` is a request to send the attempt under the mask with number `i`. The adversary
  names the set of channels `taps` to read before sending. In the branch `next` the sending took
  place: the continuation immediately receives the key packets and tag shares from the channels
  read. In the branch `refused` the sending was refused; the pool of sendings is unchanged.
* `land i` is the delivery to Bob of the attempt under mask `i`: edits of the key packets and
  edits of the tag shares per channel (a shift or a complete replacement, including on unread
  channels) and the rule `echo`, which says what to bring Alice given Bob's answer and his
  string. The continuation receives Bob's answer and his string. In the branch `absent` there is
  no attempt under this number in flight; the pool of deliveries is unchanged.

What the type does not give the adversary. The set of channels read for an attempt is the same
for key packets and tag shares, is named at sending, and does not change afterwards: neither by
what was seen in this attempt nor by events before its delivery (in `Await.TPlan` the set was
named at delivery). An edit of a channel is a shift or a replacement by a value the adversary
names itself: it cannot replace part of a packet while keeping the rest, or insert an unread
packet of another attempt; a read one can be inserted. All `m + 1` channels of an attempt are
delivered in one step; the mask number at delivery is the same as at sending. The rule `echo` is
fixed no later than Bob's answer. The adversary does not see the parties' randomness. The strategy
contains no texts: they are supplied by the stream. -/
inductive VPlan (d v w c m : Nat) : Nat → Nat → Nat → Type where
  | done {e r q : Nat} : VPlan d v w c m e r q
  | send {e r q : Nat} (n : Nat) (j : Nat) (next : Packet d v → VPlan d v w c m e r q) :
      VPlan d v w c m e r q
  | deliver {e r q : Nat} (n : Nat) (packet : Packet d v)
      (next : Bool → VPlan d v w c m e r q) : VPlan d v w c m e r q
  | start {e r q : Nat} (i : Nat) (taps : Tape Bool (m+1))
      (next : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1) →
        Tape (Option (BitVec w)) (m+1) → VPlan d v w c m e r q)
      (refused : VPlan d v w c m (e+1) r q) : VPlan d v w c m (e+1) r q
  | land {e r q : Nat} (i : Nat) (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
      (tagEdits : Tape (Edit w) (m+1))
      (echo : Bool → Option (BitVec c) → Option (BitVec c))
      (next : Bool → Option (BitVec c) → VPlan d v w c m e r q)
      (absent : VPlan d v w c m e (r+1) q) : VPlan d v w c m e (r+1) q
  | early {e r q : Nat} (i : Nat) (z : BitVec c) (next : VPlan d v w c m e r q) :
      VPlan d v w c m e r (q+1)
  | confirm {e r q : Nat} (i : Nat) (next : Bool → VPlan d v w c m e r q) :
      VPlan d v w c m e r q
  | restartA {e r q : Nat} (next : VPlan d v w c m e r q) : VPlan d v w c m e r q
  | restartB {e r q : Nat} (next : VPlan d v w c m e r q) : VPlan d v w c m e r q
  | solo {e r q : Nat} (i : Nat) (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w)
      (next : VPlan d v w c m e r q) : VPlan d v w c m e (r+1) q

/-- In each sending the adversary names at most `m` channels to read out of `m + 1`. -/
def VPlan.Incomplete : {e r q : Nat} → VPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, (next p).Incomplete
  | _, _, _, .deliver _ _ next => ∀ ok, (next ok).Incomplete
  | _, _, _, .start _ taps next refused =>
    tapped taps ≤ m ∧ (∀ ko to, (next ko to).Incomplete) ∧ refused.Incomplete
  | _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, (next acc rp).Incomplete) ∧ absent.Incomplete
  | _, _, _, .early _ _ next => next.Incomplete
  | _, _, _, .confirm _ next => ∀ b, (next b).Incomplete
  | _, _, _, .restartA next => next.Incomplete
  | _, _, _, .restartB next => next.Incomplete
  | _, _, _, .solo _ _ _ next => next.Incomplete

/-- Table of guesses of the translation: by the mask number of an attempt in flight, the set of
channels read and the guess. -/
abbrev Tab (L w m : Nat) : Type := Nat → Option (Tape Bool (m+1) × Adv L w m)

/-- Translation of a strategy into a strategy of the `Await` game for given guesses, one for
each sending that takes place. At the step `start`, instead of what was read in flight, the
continuation is given the values of the guess on the channels read; the set of channels and the
guess are remembered in the table. At the step `land` the edits are translated into the attack
`veilAttack`; it uses the observation and Alice's tag that the `Await` game provides at
delivery, while only Bob's answer and his string are passed on to the continuation. If the table
has nothing under this number, a delivery without reading and without edits is put, nothing is
brought to Alice, and the continuation is the leaf `done`; when the ledger is consistent with
the pool (`Await.Synced`) and the table with the attempts in flight (`Coupled`), the game never
enters this branch. The other steps translate into themselves. -/
def lift : {e r q : Nat} → Tab (((d + v) + c) + (w + w)) w m →
    Tape (Adv (((d + v) + c) + (w + w)) w m) e → VPlan d v w c m e r q → TPlan d v w c m e r q
  | _, _, _, _, _, .done => .done
  | _, _, _, tab, αs, .send n j next => .send n j (fun p => lift tab αs (next p))
  | _, _, _, tab, αs, .deliver n p next => .deliver n p (fun ok => lift tab αs (next ok))
  | _, _, _, tab, .cons α αs, .start i taps next refused =>
    .start i (lift (Defer.upd tab i (some (taps, α))) αs
        (next (observe taps α.1) (observe taps α.2)))
      (lift tab (.cons α αs) refused)
  | _, _, _, tab, αs, .land i edits tagEdits echo next absent =>
    feed (tab i)
      (fun ta => .land i (veilAttack ta.1 ta.2 edits tagEdits) (fun vw rp => echo vw.2.2 rp)
        (fun vw rp => lift (Defer.upd tab i none) αs (next vw.2.2 rp)) (lift tab αs absent))
      (.land i (Attack.passive (noTaps (m+1))) (fun _ _ => none) (fun _ _ => .done)
        (lift tab αs absent))
  | _, _, _, tab, αs, .early i z next => .early i z (lift tab αs next)
  | _, _, _, tab, αs, .confirm i next => .confirm i (fun b => lift tab αs (next b))
  | _, _, _, tab, αs, .restartA next => .restartA (lift tab αs next)
  | _, _, _, tab, αs, .restartB next => .restartB (lift tab αs next)
  | _, _, _, tab, αs, .solo i key tg next => .solo i key tg (lift tab αs next)

/-- A closed attempt in flight: Alice's mask, the channels read, the key packets and tag shares
over all channels. The round key is the sum of the key packets. -/
structure VFlight (L w m : Nat) where
  pad : BitVec w
  taps : Tape Bool (m+1)
  packets : Tape (BitVec L) (m+1)
  tags : Tape (BitVec w) (m+1)

/-- Closed attempts in flight by mask number; at most one under each number. -/
abbrev VFlights (L w m : Nat) : Type := Nat → Option (VFlight L w m)

/-- Tuple of observations in which no channel is read. -/
def noObs (L : Nat) : (n : Nat) → Tape (Option (BitVec L)) n
  | 0 => .nil
  | n+1 => .cons none (noObs L n)

/-- A log entry without a round observation. Of an attempt, Bob's answer, his string, and whether
Alice received the confirmation remain; the packets read and the tag are erased. The entries
about data packets and the answers to them do not change. -/
def stripEv : Event d v w c m → Event d v w c m
  | .inl t => .inl ⟨(noObs _ (m+1), 0, t.view.2.2), t.reply, t.ack⟩
  | .inr o => .inr o

/-- State of the data game whose log contains no round observations. The pieces and the forgery
flag are as before. -/
def strip (st : State d v w c m) : State d v w c m := ⟨st.cells, st.bad, st.log.map stripEv⟩

/-- Number of variants of the randomness of one closed attempt: `m + 1` key packets and `m`
tag-splitting masks. -/
def veilSize (L w m : Nat) : Nat := (2^L)^(m+1) * (2^w)^m

section Land

variable {K : Type} {L : Nat}

/-- Bob's answer to a closed attempt: the tag of the key he assembled under Bob's mask equals the
sum of the tag shares that arrived. If Bob has no mask under this number, he refuses without
checking. -/
def vAcc (hash : K → BitVec L → BitVec w) (k : K) (ob : Option (BitVec w))
    (f : VFlight L w m) (edits : Tape (Edit L) (m+1)) (tagEdits : Tape (Edit w) (m+1)) : Bool :=
  match ob with
  | some b => decide (tag (hash k) b (combine (AuthRound.deliver edits f.packets)) =
      combine (AuthRound.deliver tagEdits f.tags))
  | none => false

/-- The key on Bob's side: the one he assembled if he accepted the attempt, otherwise (by
convention) Alice's key. -/
def vTheir (hash : K → BitVec L → BitVec w) (k : K) (ob : Option (BitVec w))
    (f : VFlight L w m) (edits : Tape (Edit L) (m+1)) (tagEdits : Tape (Edit w) (m+1)) :
    BitVec L :=
  if vAcc hash k ob f edits tagEdits then combine (AuthRound.deliver edits f.packets)
  else combine f.packets

end Land

/-- The string Bob returns openly: it exists only if he accepted the attempt. -/
def vReply (acc : Bool) (b : BitVec ((d + v) + c)) : Option (BitVec c) :=
  if acc then some (confOf b) else none

/-- What the adversary brings to Alice: for an attempt that Alice no longer awaits, nothing;
otherwise what the rule `echo` dictates given Bob's answer and his string. -/
def vEcho (lostHere : Bool) (echo : Bool → Option (BitVec c) → Option (BitVec c)) (acc : Bool)
    (rp : Option (BitVec c)) : Option (BitVec c) :=
  if lostHere then none else echo acc rp

/-- Whether Alice received the confirmation: what was brought equals her string. -/
def vAck (lostHere : Bool) (echo : Bool → Option (BitVec c) → Option (BitVec c)) (acc : Bool)
    (a b : BitVec ((d + v) + c)) : Bool :=
  decide (vEcho lostHere echo acc (vReply acc b) = some (confOf a))

/-- State of the data game after an attempt: a piece with the next number appears, and the log
records Bob's answer, his string, and whether Alice received the confirmation. The round
observations are not written to the log: the adversary received what was read in flight at
sending. -/
def vGrow (st : State d v w c m) (ack acc : Bool) (ca cb : BitVec (d + v))
    (rp : Option (BitVec c)) : State d v w c m :=
  ⟨st.cells ++ [newChunk true ack acc ca cb], st.bad,
    .inl ⟨(noObs _ (m+1), 0, acc), rp, ack⟩ :: st.log⟩

/-- The game with reading of the attempt in flight. The number of variants of the randomness of
the closed attempts for which the game ends with the verdict "yes"; the hash key `k`, the pool of
masks, and the closed attempts in flight `fl` are given. The game is played with the same
ledger `s`, memo `mm`, lists `air` and `lost`, watcher `g`, and receiver's history `hist` as in
`Retry.Await.flyT`, and a state of the data game `st` whose log has no round observations
written to it.

* `start i taps`. If the ledger allows the sending (`mayStart`), Alice's mask `a` is taken from
  the pool and the attempt's randomness is chosen: `m + 1` key packets `P` and `m`
  tag-splitting masks. The tag `tag (hash k) a (combine P)` is split into `m + 1` shares. The
  continuation receives the key packets and tag shares from the channels `taps`. If the ledger
  allows the sending but the pool has no mask, the count is zero. Otherwise the game goes
  along the branch `refused`.
* `land i`. If the attempt is in flight (`inAir`), Bob applies the edits, assembles the key and
  the tag, and answers (`vAcc`); the ledger, memo, lists, and new masks change as in `flyT`,
  and Bob's answer, his string, and Alice's confirmation are written to the log (`vGrow`). If
  by the ledger the attempt is in flight but is absent from `fl`, the count is zero.
  Otherwise the game goes along the branch `absent`.
* `early i z`. If Alice awaits an answer (`awaits`), the string `z` is compared with the
  confirmation string from the attempt's key; on a match the game ends with the verdict "yes".
* `solo`. If Bob has the mask and the tag matches, the game ends with a verdict on the state
  with the forgery flag.
* The other steps are as in `flyT`.

A leaf and a stop multiply the count by the number of variants of the remaining sendings. In the
game from the start with a pool of shared masks, the two branches with zero count occur in no
variant, and the full count equals `veilSize^e` (`veil_total`); for an arbitrary ledger and pool
this is not claimed. -/
def veilX {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Nat
  | e, _, _, s, _, air, lost, g, st, hist, .done, _, _ =>
    (if W s air lost g st hist then 1 else 0) * (veilSize (((d + v) + c) + (w + w)) w m)^e
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl =>
    feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          veilX hash h codes W k s mm air lost g st hist (next (0, 0)) pool fl
        else
          veilX hash h codes W k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl)
      (veilX hash h codes W k s mm air lost g st hist (next (0, 0)) pool fl)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl =>
    veilX hash h codes W k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            veilX hash h codes W k s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)))
        0
    else veilX hash h codes W k s mm air lost g st hist refused pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl =>
    if inAir s air i then
      feed (fl i) (fun f =>
        veilX hash h codes W k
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
          (Defer.upd fl i none)) 0
    else veilX hash h codes W k s mm air lost g st hist absent pool fl
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            (veilSize (((d + v) + c) + (w + w)) w m)^e
          else veilX hash h codes W k s mm air (i :: lost) g st hist next pool fl)
        (veilX hash h codes W k s mm air (i :: lost) g st hist next pool fl)
    else veilX hash h codes W k s mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl =>
    feed (memoFind i mm)
      (fun ok => veilX hash h codes W k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl)
      (veilX hash h codes W k s mm air lost g st hist (next false) pool fl)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl =>
    veilX hash h codes W k (step s .restartA) mm air air g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl =>
    veilX hash h codes W k (step s .restartB) mm air lost g st hist next pool fl
  | e, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl =>
    trySolo ((if W s air lost g ⟨st.cells, true, st.log⟩ hist then 1 else 0) *
        (veilSize (((d + v) + c) + (w + w)) w m)^e)
      (fun rest => veilX hash h codes W k (step s (.stray i)) mm air lost g st hist next rest fl)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

end Game

/-! ## Lemmas about tuples of packets -/

section TapeLemmas

variable {L : Nat}

/-- The difference added to a packet gives the guess. -/
theorem xor_back (g p : BitVec L) : p ^^^ (g ^^^ p) = g := by
  rw [BitVec.xor_comm g p]
  exact xor_cancel_left p g

/-- Shift by zero on the right. -/
theorem xor_zero_r (x : BitVec L) : x ^^^ 0 = x := BitVec.xor_zero

/-- Shift by zero on the left. -/
theorem zero_xor_l (x : BitVec L) : 0 ^^^ x = x := BitVec.zero_xor

/-- An edit after a shift of the packet is a shifted edit of the packet itself. -/
theorem apply_shiftBy (dd : BitVec L) (e : Edit L) (p : BitVec L) :
    (shiftBy dd e).apply p = e.apply (p ^^^ dd) := by
  cases e with
  | shift δ =>
    show p ^^^ (δ ^^^ dd) = (p ^^^ dd) ^^^ δ
    rw [BitVec.xor_comm δ dd, BitVec.xor_assoc]
  | overwrite value => rfl

/-- A shift by zero changes nothing. -/
theorem bump_zero : ∀ {n : Nat} (taps : Tape Bool n) (Q : Tape (BitVec L) n),
    bump taps 0 Q = Q
  | _, .nil, .nil => rfl
  | _, .cons true taps, .cons x rest => by
    show Tape.cons x (bump taps 0 rest) = Tape.cons x rest
    rw [bump_zero taps rest]
  | _, .cons false _, .cons x rest => by
    show Tape.cons (x ^^^ 0) rest = Tape.cons x rest
    rw [xor_zero_r]

/-- On the read channels the mix shows the guess. -/
theorem observe_mix : ∀ {n : Nat} (taps : Tape Bool n) (γ P : Tape (BitVec L) n),
    observe taps (mix taps γ P) = observe taps γ
  | _, .nil, .nil, .nil => rfl
  | _, .cons tap taps, .cons g γ, .cons p P => by
    show Tape.cons (if tap then some (if tap then g else p) else none)
        (observe taps (mix taps γ P)) =
      Tape.cons (if tap then some g else none) (observe taps γ)
    rw [observe_mix taps γ P]
    cases tap <;> rfl

/-- Shifting the first unread packet does not change the observation. -/
theorem observe_bump : ∀ {n : Nat} (taps : Tape Bool n) (δ : BitVec L)
    (Q : Tape (BitVec L) n), observe taps (bump taps δ Q) = observe taps Q
  | _, .nil, _, .nil => rfl
  | _, .cons true taps, δ, .cons x rest => by
    show Tape.cons (some x) (observe taps (bump taps δ rest)) =
      Tape.cons (some x) (observe taps rest)
    rw [observe_bump taps δ rest]
  | _, .cons false _, _, .cons _ _ => rfl

/-- If there is an unread channel, shifting the first such packet shifts the sum. -/
theorem combine_bump : ∀ {n : Nat} (taps : Tape Bool n) (δ : BitVec L)
    (Q : Tape (BitVec L) n), tapped taps < n → combine (bump taps δ Q) = combine Q ^^^ δ
  | _, .nil, _, .nil, h => absurd h (Nat.lt_irrefl 0)
  | n+1, .cons true taps, δ, .cons x rest, h => by
    have h' : tapped taps < n := by
      have h2 : 1 + tapped taps < n + 1 := h
      omega
    show x ^^^ combine (bump taps δ rest) = (x ^^^ combine rest) ^^^ δ
    rw [combine_bump taps δ rest h', BitVec.xor_assoc]
  | _, .cons false _, δ, .cons x rest, _ => by
    show (x ^^^ δ) ^^^ combine rest = (x ^^^ combine rest) ^^^ δ
    rw [BitVec.xor_assoc, BitVec.xor_comm δ, BitVec.xor_assoc]

/-- The sum of the mix differs from the sum of the packets by the sum of the differences over the
read channels. -/
theorem combine_mix : ∀ {n : Nat} (taps : Tape Bool n) (γ P : Tape (BitVec L) n),
    combine (mix taps γ P) = combine P ^^^ tdiff γ (observe taps P)
  | _, .nil, .nil, .nil => by
    show (0 : BitVec L) = 0 ^^^ 0
    rw [xor_zero_r]
  | _, .cons true taps, .cons g γ, .cons p P => by
    show g ^^^ combine (mix taps γ P) =
      (p ^^^ combine P) ^^^ ((g ^^^ p) ^^^ tdiff γ (observe taps P))
    rw [combine_mix taps γ P]
    have e : (p ^^^ combine P) ^^^ ((g ^^^ p) ^^^ tdiff γ (observe taps P)) =
        (p ^^^ (g ^^^ p)) ^^^ (combine P ^^^ tdiff γ (observe taps P)) := by
      ac_rfl
    rw [e, xor_back]
  | _, .cons false taps, .cons _ γ, .cons p P => by
    show p ^^^ combine (mix taps γ P) = (p ^^^ combine P) ^^^ tdiff γ (observe taps P)
    rw [combine_mix taps γ P, BitVec.xor_assoc]

/-- The bound packets of a closed attempt give the same key. -/
theorem combine_veil {n : Nat} (taps : Tape Bool n) (γ P : Tape (BitVec L) n)
    (open_ : tapped taps < n) :
    combine (bump taps (tdiff γ (observe taps P)) (mix taps γ P)) = combine P := by
  rw [combine_bump taps _ _ open_, combine_mix]
  exact xor_cancel_right _ _

/-- The edits of the bound packets and the translated edits of the actual packets give the same
packets at Bob. -/
theorem deliver_transl : ∀ {n : Nat} (taps : Tape Bool n) (γ : Tape (BitVec L) n)
    (Δ : BitVec L) (es : Tape (Edit L) n) (P : Tape (BitVec L) n),
    AuthRound.deliver es (bump taps Δ (mix taps γ P)) =
      AuthRound.deliver (transl γ Δ es (observe taps P)) P
  | _, .nil, .nil, _, .nil, .nil => rfl
  | _, .cons true taps, .cons g γ, Δ, .cons e es, .cons p P => by
    show Tape.cons (e.apply g) (AuthRound.deliver es (bump taps Δ (mix taps γ P))) =
      Tape.cons ((shiftBy (g ^^^ p) e).apply p)
        (AuthRound.deliver (transl γ Δ es (observe taps P)) P)
    rw [deliver_transl taps γ Δ es P, apply_shiftBy, xor_back]
  | _, .cons false taps, .cons _ γ, Δ, .cons e es, .cons p P => by
    show Tape.cons (e.apply (p ^^^ Δ)) (AuthRound.deliver es (mix taps γ P)) =
      Tape.cons ((shiftBy Δ e).apply p)
        (AuthRound.deliver (transl γ 0 es (observe taps P)) P)
    have ih := deliver_transl taps γ 0 es P
    rw [bump_zero] at ih
    rw [ih, apply_shiftBy]

/-- Splitting with a first mask: the first packet is the mask, the rest is the splitting of the
shifted key. -/
theorem split_cons' {m : Nat} (key a : BitVec L) (rest : Tape (BitVec L) m) :
    split key (.cons a rest) = .cons a (split (key ^^^ a) rest) := by
  show Tape.cons a (Multipath.snoc rest (key ^^^ (a ^^^ combine rest))) =
    Tape.cons a (Multipath.snoc rest ((key ^^^ a) ^^^ combine rest))
  rw [BitVec.xor_assoc]

end TapeLemmas

section TapeSums

variable {L : Nat}

/-- The sum over guesses and packets of the mix is the number of guesses times the sum over
packets. -/
theorem mass_mix : ∀ {n : Nat} (taps : Tape Bool n) (H : Tape (BitVec L) n → Nat),
    mass (tapes (words L) n) (fun γ => mass (tapes (words L) n) (fun P => H (mix taps γ P))) =
      (2^L)^n * mass (tapes (words L) n) H
  | 0, .nil, H => by
    rw [mass_tapes_zero, mass_tapes_zero, mass_tapes_zero, Nat.pow_zero, Nat.one_mul]
    rfl
  | n+1, .cons tap taps, H => by
    rw [mass_tapes, mass_tapes (words L) n H]
    have inner : ∀ g : BitVec L, mass (tapes (words L) n) (fun γ =>
        mass (tapes (words L) (n+1)) (fun P => H (mix (.cons tap taps) (.cons g γ) P))) =
        mass (words L) (fun p => (2^L)^n * mass (tapes (words L) n)
          (fun T => H (.cons (if tap then g else p) T))) := by
      intro g
      rw [mass_congr _ (fun γ => mass_tapes (words L) n
        (fun P => H (mix (.cons tap taps) (.cons g γ) P)))]
      rw [mass_swap]
      apply mass_congr
      intro p
      exact mass_mix taps (fun T => H (.cons (if tap then g else p) T))
    rw [mass_congr _ inner]
    cases tap with
    | true =>
      show mass (words L) (fun g => mass (words L) (fun _ => (2^L)^n *
        mass (tapes (words L) n) (fun T => H (.cons g T)))) = _
      rw [mass_congr _ (fun g => mass_const (words L) _), WC.words_length, mass_scale_left,
        mass_scale_left, Nat.pow_succ]
      ac_rfl
    | false =>
      show mass (words L) (fun _ => mass (words L) (fun p => (2^L)^n *
        mass (tapes (words L) n) (fun T => H (.cons p T)))) = _
      rw [mass_const, WC.words_length, mass_scale_left, Nat.pow_succ]
      ac_rfl

/-- The sum over guesses and actual packets of the bound packets of a closed attempt is the
number of guesses times the sum over all packets. At least one unread channel is needed. -/
theorem mass_veil : ∀ {n : Nat} (taps : Tape Bool n) (κ : BitVec L)
    (H : Tape (BitVec L) n → Nat), tapped taps < n →
    mass (tapes (words L) n) (fun γ => mass (tapes (words L) n) (fun P =>
        H (bump taps (κ ^^^ tdiff γ (observe taps P)) (mix taps γ P)))) =
      (2^L)^n * mass (tapes (words L) n) H
  | 0, .nil, _, _, h => absurd h (Nat.lt_irrefl 0)
  | n+1, .cons true taps, κ, H, h => by
    have h' : tapped taps < n := by
      have h2 : 1 + tapped taps < n + 1 := h
      omega
    rw [mass_tapes, mass_tapes (words L) n H]
    have inner : ∀ g : BitVec L, mass (tapes (words L) n) (fun γ =>
        mass (tapes (words L) (n+1)) (fun P =>
          H (bump (.cons true taps) (κ ^^^ tdiff (.cons g γ) (observe (.cons true taps) P))
            (mix (.cons true taps) (.cons g γ) P)))) =
        mass (words L) (fun _ => (2^L)^n * mass (tapes (words L) n)
          (fun T => H (.cons g T))) := by
      intro g
      rw [mass_congr _ (fun γ => mass_tapes (words L) n (fun P =>
        H (bump (.cons true taps) (κ ^^^ tdiff (.cons g γ) (observe (.cons true taps) P))
          (mix (.cons true taps) (.cons g γ) P))))]
      rw [mass_swap]
      apply mass_congr
      intro p
      have ih := mass_veil taps (κ ^^^ (g ^^^ p)) (fun T => H (.cons g T)) h'
      rw [← ih]
      apply mass_congr
      intro γ
      apply mass_congr
      intro P
      show H (.cons g (bump taps (κ ^^^ ((g ^^^ p) ^^^ tdiff γ (observe taps P)))
        (mix taps γ P))) = _
      rw [← BitVec.xor_assoc]
    rw [mass_congr _ inner, mass_congr _ (fun g => mass_const (words L) _), WC.words_length,
      mass_scale_left, mass_scale_left, Nat.pow_succ]
    ac_rfl
  | n+1, .cons false taps, κ, H, _ => by
    rw [mass_tapes, mass_tapes (words L) n H]
    have inner : ∀ g : BitVec L, mass (tapes (words L) n) (fun γ =>
        mass (tapes (words L) (n+1)) (fun P =>
          H (bump (.cons false taps) (κ ^^^ tdiff (.cons g γ) (observe (.cons false taps) P))
            (mix (.cons false taps) (.cons g γ) P)))) =
        mass (words L) (fun p => (2^L)^n * mass (tapes (words L) n)
          (fun T => H (.cons p T))) := by
      intro g
      rw [mass_congr _ (fun γ => mass_tapes (words L) n (fun P =>
        H (bump (.cons false taps) (κ ^^^ tdiff (.cons g γ) (observe (.cons false taps) P))
          (mix (.cons false taps) (.cons g γ) P))))]
      have turn : ∀ γ : Tape (BitVec L) n, mass (words L) (fun p =>
          mass (tapes (words L) n) (fun P =>
            H (bump (.cons false taps)
              (κ ^^^ tdiff (.cons g γ) (observe (.cons false taps) (.cons p P)))
              (mix (.cons false taps) (.cons g γ) (.cons p P))))) =
          mass (tapes (words L) n) (fun P => mass (words L) (fun p =>
            H (.cons p (mix taps γ P)))) := by
        intro γ
        rw [mass_swap]
        apply mass_congr
        intro P
        show mass (words L) (fun p =>
          H (.cons (p ^^^ (κ ^^^ tdiff γ (observe taps P))) (mix taps γ P))) = _
        rw [mass_congr _ (fun p => by rw [BitVec.xor_comm p])]
        exact xor_mass _ (fun p => H (.cons p (mix taps γ P)))
      rw [mass_congr _ turn]
      have back : ∀ γ : Tape (BitVec L) n, mass (tapes (words L) n) (fun P =>
          mass (words L) (fun p => H (.cons p (mix taps γ P)))) =
          mass (words L) (fun p => mass (tapes (words L) n) (fun P =>
            H (.cons p (mix taps γ P)))) := fun γ => mass_swap _ _ _
      rw [mass_congr _ back, mass_swap]
      apply mass_congr
      intro p
      exact mass_mix taps (fun T => H (.cons p T))
    rw [mass_congr _ inner, mass_const, WC.words_length, mass_scale_left, Nat.pow_succ]
    ac_rfl

end TapeSums

section SplitSums

variable {L : Nat}

/-- A condition on a sum carries over to a summand. -/
theorem ite_xor (y cc t : BitVec L) (A : Nat) :
    (if y ^^^ cc = t then A else 0) = (if y = t ^^^ cc then A else 0) := by
  by_cases e : y = t ^^^ cc
  · rw [ite_eq_left e, ite_eq_left ((xor_eq_iff y cc t).mpr e)]
  · rw [ite_eq_right e, ite_eq_right (fun e' => e ((xor_eq_iff y cc t).mp e'))]

/-- The same condition, written through the other summand. -/
theorem ite_xor_left (a cc t : BitVec L) (A : Nat) :
    (if cc = t ^^^ a then A else 0) = (if a ^^^ cc = t then A else 0) := by
  rw [BitVec.xor_comm a cc]
  exact (ite_xor cc a t A).symm

/-- The sum over splitting masks equals the sum over tuples of packets with a given sum:
splitting is a one-to-one correspondence between masks and such tuples. -/
theorem mass_split_tape : ∀ {m : Nat} (t : BitVec L) (H : Tape (BitVec L) (m+1) → Nat),
    mass (tapes (words L) m) (fun sm => H (split t sm)) =
      mass (tapes (words L) (m+1)) (fun T => if combine T = t then H T else 0)
  | 0, t, H => by
    rw [mass_tapes_zero, mass_tapes]
    show H (Tape.cons (t ^^^ 0) .nil) = mass (words L) (fun x =>
      mass (tapes (words L) 0) (fun xs =>
        if combine (Tape.cons x xs) = t then H (.cons x xs) else 0))
    rw [mass_congr _ (fun x => mass_tapes_zero (words L) _), xor_zero_r]
    show H (.cons t .nil) = mass (words L) (fun x =>
      if x ^^^ 0 = t then H (.cons x .nil) else 0)
    rw [mass_congr _ (fun x => by rw [xor_zero_r])]
    exact (mass_pick t (fun x => H (.cons x .nil))).symm
  | m+1, t, H => by
    rw [mass_tapes, mass_tapes (words L) (m+1)]
    apply mass_congr
    intro a
    rw [mass_congr _ (fun rest => by rw [split_cons']),
      mass_split_tape (t ^^^ a) (fun T' => H (.cons a T'))]
    apply mass_congr
    intro T'
    exact ite_xor_left a (combine T') t (H (.cons a T'))

/-- The sum over guesses of tag packets of the corrected packets: each corrected deal occurs
`2^L` times. At least one unread channel is needed. -/
theorem mass_fix : ∀ {n : Nat} (taps : Tape Bool n) (t : BitVec L)
    (H : Tape (BitVec L) n → Nat), tapped taps < n →
    mass (tapes (words L) n) (fun τ => H (bump taps (t ^^^ combine τ) τ)) =
      2^L * mass (tapes (words L) n) (fun T => if combine T = t then H T else 0)
  | 0, .nil, _, _, h => absurd h (Nat.lt_irrefl 0)
  | n+1, .cons true taps, t, H, h => by
    have h' : tapped taps < n := by
      have h2 : 1 + tapped taps < n + 1 := h
      omega
    rw [mass_tapes, mass_tapes (words L) n (fun T => if combine T = t then H T else 0),
      ← mass_scale_left]
    apply mass_congr
    intro x
    show mass (tapes (words L) n) (fun τ' =>
        H (.cons x (bump taps (t ^^^ (x ^^^ combine τ')) τ'))) =
      2^L * mass (tapes (words L) n) (fun T' =>
        if x ^^^ combine T' = t then H (.cons x T') else 0)
    rw [mass_congr _ (fun τ' => by rw [← BitVec.xor_assoc]),
      mass_fix taps (t ^^^ x) (fun T' => H (.cons x T')) h']
    congr 1
    apply mass_congr
    intro T'
    exact ite_xor_left x (combine T') t (H (.cons x T'))
  | n+1, .cons false taps, t, H, _ => by
    have cancel : ∀ x cc : BitVec L, x ^^^ (t ^^^ (x ^^^ cc)) = t ^^^ cc := by
      intro x cc
      have e : x ^^^ (t ^^^ (x ^^^ cc)) = x ^^^ (x ^^^ (t ^^^ cc)) := by ac_rfl
      rw [e]
      exact xor_cancel_left x _
    rw [mass_tapes]
    have flat : ∀ x : BitVec L, mass (tapes (words L) n) (fun τ' =>
        H (bump (.cons false taps) (t ^^^ combine (Tape.cons x τ')) (.cons x τ'))) =
        mass (tapes (words L) n) (fun τ' => H (.cons (t ^^^ combine τ') τ')) := by
      intro x
      apply mass_congr
      intro τ'
      show H (.cons (x ^^^ (t ^^^ (x ^^^ combine τ'))) τ') = _
      rw [cancel]
    rw [mass_congr _ flat, mass_const, WC.words_length]
    congr 1
    rw [mass_tapes, mass_swap]
    apply mass_congr
    intro τ'
    show H (.cons (t ^^^ combine τ') τ') = mass (words L) (fun y =>
      if y ^^^ combine τ' = t then H (.cons y τ') else 0)
    rw [mass_congr _ (fun y => ite_xor y (combine τ') t (H (.cons y τ')))]
    exact (mass_pick (t ^^^ combine τ') (fun y => H (.cons y τ'))).symm

/-- The sum over guesses of tag packets and the sum over tag-splitting masks. -/
theorem mass_tags {m : Nat} (taps : Tape Bool (m+1)) (t : BitVec L)
    (H : Tape (BitVec L) (m+1) → Nat) (open_ : tapped taps < m + 1) :
    mass (tapes (words L) (m+1)) (fun τ => H (bump taps (t ^^^ combine τ) τ)) =
      2^L * mass (tapes (words L) m) (fun sm => H (split t sm)) := by
  rw [mass_fix taps t H open_, mass_split_tape]

/-- The sum over the key and the splitting masks is the sum over tuples of packets. -/
theorem mass_packets {m : Nat} (F : Tape (BitVec L) (m+1) → Nat) :
    mass (words L) (fun key => mass (tapes (words L) m) (fun masks => F (split key masks))) =
      mass (tapes (words L) (m+1)) F := by
  rw [mass_congr _ (fun key => mass_split_tape key F), mass_swap]
  apply mass_congr
  intro T
  have turn : ∀ key : BitVec L, (if combine T = key then F T else 0) =
      (if key = combine T then F T else 0) := by
    intro key
    by_cases e : key = combine T
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e e'.symm)]
  rw [mass_congr _ turn]
  exact mass_pick (combine T) (fun _ => F T)

end SplitSums

/-! ## Count of the sending step -/

section StartSums

variable {L w m : Nat}

/-- The sum over guesses and actual packets of the bound packets of a closed attempt. -/
theorem mass_veil0 {n : Nat} (taps : Tape Bool n) (H : Tape (BitVec L) n → Nat)
    (open_ : tapped taps < n) :
    mass (tapes (words L) n) (fun γ => mass (tapes (words L) n) (fun P =>
        H (bump taps (tdiff γ (observe taps P)) (mix taps γ P)))) =
      (2^L)^n * mass (tapes (words L) n) H := by
  rw [← mass_veil taps 0 H open_]
  apply mass_congr
  intro γ
  apply mass_congr
  intro P
  rw [zero_xor_l]

/-- The sum over a list and the sum over the randomness of one attempt can be interchanged. -/
theorem mass_fsum {X : Type} (xs : List X) (F : X → BitVec L → Tape (BitVec L) m → Nat) :
    mass xs (fun x => fsum L m (F x)) =
      fsum L m (fun key masks => mass xs (fun x => F x key masks)) := by
  unfold fsum
  rw [mass_swap xs (words L) (fun x key => mass (tapes (words L) m) (fun masks => F x key masks))]
  apply mass_congr
  intro key
  exact mass_swap xs (tapes (words L) m) (fun x masks => F x key masks)

/-- Number of guesses about a closed attempt. -/
theorem advs_length : (advs L w m).length = (2^L)^(m+1) * (2^w)^(m+1) := by
  unfold advs
  rw [pairs_length, WC.tapes_length, WC.tapes_length, WC.words_length, WC.words_length]

/-- Count of the sending step. The sum over guesses and over the attempt's actual randomness of
the bound key packets and tag equals the sum over the key packets and tag-splitting masks of the
closed attempt, multiplied by `2^w · roundSize`. At least one unread channel is needed. -/
theorem mass_start (taps : Tape Bool (m+1)) (open_ : tapped taps ≤ m) (tg : BitVec L → BitVec w)
    (G : Tape (BitVec L) (m+1) → Tape (BitVec w) (m+1) → Nat) :
    mass (advs L w m) (fun α => fsum L m (fun key masks =>
      G (bump taps (tdiff α.1 (observe taps (split key masks))) (mix taps α.1 (split key masks)))
        (bump taps (tg key ^^^ combine α.2) α.2))) =
      2^w * roundSize L m * mass (tapes (words L) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm => G P (split (tg (combine P)) sm))) := by
  have lt : tapped taps < m + 1 := Nat.lt_succ_of_le open_
  unfold advs
  rw [mass_pairs]
  have s1 : ∀ (γ : Tape (BitVec L) (m+1)) (τ : Tape (BitVec w) (m+1)),
      fsum L m (fun key masks =>
        G (bump taps (tdiff γ (observe taps (split key masks))) (mix taps γ (split key masks)))
          (bump taps (tg key ^^^ combine τ) τ)) =
      mass (tapes (words L) (m+1)) (fun P =>
        G (bump taps (tdiff γ (observe taps P)) (mix taps γ P))
          (bump taps (tg (combine (bump taps (tdiff γ (observe taps P)) (mix taps γ P))) ^^^
            combine τ) τ)) := by
    intro γ τ
    refine Eq.trans ?_ (mass_packets (fun P =>
      G (bump taps (tdiff γ (observe taps P)) (mix taps γ P))
        (bump taps (tg (combine (bump taps (tdiff γ (observe taps P)) (mix taps γ P))) ^^^
          combine τ) τ)))
    apply mass_congr
    intro key
    apply mass_congr
    intro masks
    show G _ (bump taps (tg key ^^^ combine τ) τ) =
      G _ (bump taps (tg (combine (bump taps (tdiff γ (observe taps (split key masks)))
        (mix taps γ (split key masks)))) ^^^ combine τ) τ)
    rw [combine_veil taps γ (split key masks) lt, Multipath.combine_split]
  rw [mass_congr _ (fun γ => mass_congr _ (fun τ => s1 γ τ))]
  rw [mass_congr _ (fun γ => mass_swap (tapes (words w) (m+1)) (tapes (words L) (m+1))
    (fun τ P => G (bump taps (tdiff γ (observe taps P)) (mix taps γ P))
      (bump taps (tg (combine (bump taps (tdiff γ (observe taps P)) (mix taps γ P))) ^^^
        combine τ) τ)))]
  rw [mass_veil0 taps (fun Q => mass (tapes (words w) (m+1)) (fun τ =>
    G Q (bump taps (tg (combine Q) ^^^ combine τ) τ))) lt]
  rw [mass_congr _ (fun Q => mass_tags taps (tg (combine Q)) (fun T => G Q T) lt),
    mass_scale_left]
  show (2^L)^(m+1) * (2^w * _) = 2^w * (2^L * (2^L)^m) * _
  rw [Nat.pow_succ]
  ac_rfl

/-- Number of variants of a leaf: the guesses and the actual randomness against the randomness
of the closed attempts. -/
theorem leaf_count (e r b : Nat) :
    ((2^L)^(m+1) * (2^w)^(m+1))^e * (b * (roundSize L m)^(e + r)) =
      (2^w * roundSize L m)^e * (roundSize L m)^r * (b * (veilSize L w m)^e) := by
  have base : (2^L)^(m+1) * (2^w)^(m+1) * roundSize L m =
      2^w * roundSize L m * veilSize L w m := by
    unfold veilSize
    rw [Nat.pow_succ (2^w) m]
    ac_rfl
  have left : ((2^L)^(m+1) * (2^w)^(m+1))^e * (b * (roundSize L m)^(e + r)) =
      ((2^L)^(m+1) * (2^w)^(m+1) * roundSize L m)^e * (b * (roundSize L m)^r) := by
    rw [Nat.pow_add (roundSize L m) e r,
      Nat.mul_pow ((2^L)^(m+1) * (2^w)^(m+1)) (roundSize L m) e]
    ac_rfl
  rw [left, base, Nat.mul_pow (2^w * roundSize L m) (veilSize L w m) e]
  ac_rfl

/-- Number of variants of a stop: `leaf_count` for the verdict "yes". -/
theorem hit_count (e r : Nat) :
    ((2^L)^(m+1) * (2^w)^(m+1))^e * (roundSize L m)^(e + r) =
      (2^w * roundSize L m)^e * (roundSize L m)^r * (veilSize L w m)^e := by
  have h := leaf_count (L := L) (w := w) (m := m) e r 1
  rw [Nat.one_mul, Nat.one_mul] at h
  exact h

/-- Factor of one delivery step. -/
theorem step_count (A R r X : Nat) : R * (A * R^r * X) = A * R^(r+1) * X := by
  rw [Nat.pow_succ]
  ac_rfl

/-- Factor of one sending step. -/
theorem start_count (B R e r X : Nat) :
    (B * R)^e * R^r * (B * R * X) = (B * R)^(e+1) * R^r * X := by
  rw [Nat.pow_succ]
  ac_rfl

end StartSums

/-! ## Coupling of the attempts in flight -/

section Couple

variable {d v w c m : Nat}

variable {K : Type} {g : Nat}

/-- A closed attempt coupled with an attempt of the `Await` game and a guess. Key packets: on the
read channels the guess, on the unread ones the actual packets, with the first unread one
corrected so that the key stays the same. Tag shares: all from the guess, with the first unread
one corrected so that the sum is Alice's tag. -/
def veilOf (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K) (taps : Tape Bool (m+1))
    (α : Adv (g + (w + w)) w m) (f : Flight g w m) : VFlight (g + (w + w)) w m :=
  ⟨f.pad, taps,
    bump taps (tdiff α.1 (observe taps (split f.key f.masks)))
      (mix taps α.1 (split f.key f.masks)),
    bump taps (tag (hash k) f.pad f.key ^^^ combine α.2) α.2⟩

/-- The key of a coupled closed attempt is the key of the attempt of the `Await` game. -/
theorem veil_key (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K) (taps : Tape Bool (m+1))
    (α : Adv (g + (w + w)) w m) (f : Flight g w m) (open_ : tapped taps ≤ m) :
    combine (veilOf hash k taps α f).packets = f.key := by
  show combine (bump taps (tdiff α.1 (observe taps (split f.key f.masks)))
    (mix taps α.1 (split f.key f.masks))) = f.key
  rw [combine_veil taps α.1 (split f.key f.masks) (Nat.lt_succ_of_le open_),
    Multipath.combine_split]

/-- In flight, on the read channels of a coupled attempt the packets of the guess are visible. -/
theorem veil_obs_packets (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (taps : Tape Bool (m+1)) (α : Adv (g + (w + w)) w m) (f : Flight g w m) :
    observe taps (veilOf hash k taps α f).packets = observe taps α.1 := by
  show observe taps (bump taps (tdiff α.1 (observe taps (split f.key f.masks)))
    (mix taps α.1 (split f.key f.masks))) = observe taps α.1
  rw [observe_bump, observe_mix]

/-- In flight, on the read channels of a coupled attempt the tag shares of the guess are
visible. -/
theorem veil_obs_tags (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (taps : Tape Bool (m+1)) (α : Adv (g + (w + w)) w m) (f : Flight g w m) :
    observe taps (veilOf hash k taps α f).tags = observe taps α.2 := by
  show observe taps (bump taps (tag (hash k) f.pad f.key ^^^ combine α.2) α.2) =
    observe taps α.2
  rw [observe_bump]

/-- The key that Bob assembles in the `Await` game under the translated attack is the key he
assembles from the coupled closed attempt after the edits. -/
theorem veil_bobKey (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (taps : Tape Bool (m+1)) (α : Adv (g + (w + w)) w m) (f : Flight g w m)
    (edits : Tape (Edit (g + (w + w))) (m+1)) (tagEdits : Tape (Edit w) (m+1)) :
    bobKey hash (veilAttack taps α edits tagEdits) k f.pad f.key f.masks =
      combine (AuthRound.deliver edits (veilOf hash k taps α f).packets) := by
  show combine (AuthRound.deliver
      (transl α.1 (tdiff α.1 (observe taps (split f.key f.masks))) edits
        (observe taps (split f.key f.masks))) (split f.key f.masks)) =
    combine (AuthRound.deliver edits
      (bump taps (tdiff α.1 (observe taps (split f.key f.masks)))
        (mix taps α.1 (split f.key f.masks))))
  rw [deliver_transl]

/-- Bob's answer in the `Await` game under the translated attack is his answer to the coupled
closed attempt. -/
theorem veil_accepts (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (taps : Tape Bool (m+1)) (α : Adv (g + (w + w)) w m) (f : Flight g w m)
    (edits : Tape (Edit (g + (w + w))) (m+1)) (tagEdits : Tape (Edit w) (m+1))
    (ob : Option (BitVec w)) :
    bobAccepts hash (veilAttack taps α edits tagEdits) k f.pad ob f.key f.masks =
      vAcc hash k ob (veilOf hash k taps α f) edits tagEdits := by
  cases ob with
  | none => rfl
  | some b =>
    show decide (tag (hash k) b
        (bobKey hash (veilAttack taps α edits tagEdits) k f.pad f.key f.masks) =
        (received hash (veilAttack taps α edits tagEdits) k f.pad f.key f.masks).2) =
      decide (tag (hash k) b
        (combine (AuthRound.deliver edits (veilOf hash k taps α f).packets)) =
        combine (AuthRound.deliver tagEdits (veilOf hash k taps α f).tags))
    rw [veil_bobKey]
    rfl

/-- The key on Bob's side in the `Await` game under the translated attack is the key on his side
after the coupled closed attempt. -/
theorem veil_their (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (taps : Tape Bool (m+1)) (α : Adv (g + (w + w)) w m) (f : Flight g w m)
    (edits : Tape (Edit (g + (w + w))) (m+1)) (tagEdits : Tape (Edit w) (m+1))
    (ob : Option (BitVec w)) (open_ : tapped taps ≤ m) :
    theirKey hash (veilAttack taps α edits tagEdits) k f.pad ob f.key f.masks =
      vTheir hash k ob (veilOf hash k taps α f) edits tagEdits := by
  show (if bobAccepts hash (veilAttack taps α edits tagEdits) k f.pad ob f.key f.masks then
      bobKey hash (veilAttack taps α edits tagEdits) k f.pad f.key f.masks else f.key) =
    (if vAcc hash k ob (veilOf hash k taps α f) edits tagEdits then
      combine (AuthRound.deliver edits (veilOf hash k taps α f).packets)
      else combine (veilOf hash k taps α f).packets)
  rw [veil_accepts, veil_bobKey, veil_key hash k taps α f open_]

/-- The table of guesses, the attempts in flight of the `Await` game, and the closed attempts in
flight are consistent: under each number there is either neither attempt, or the closed attempt
is coupled with the attempt of the `Await` game through a guess from the table, and at most `m`
channels are read. -/
def Coupled (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (tab : Tab (g + (w + w)) w m) (fl : Flights g w m) (flS : VFlights (g + (w + w)) w m) :
    Prop :=
  (∀ j, fl j = none → flS j = none) ∧
    ∀ j f, fl j = some f → ∃ taps α, tab j = some (taps, α) ∧ tapped taps ≤ m ∧
      flS j = some (veilOf hash k taps α f)

/-- At the start of the game the tables are empty and consistent. -/
theorem coupled_none (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K) :
    Coupled hash k (fun _ => none) (noFlights g w m) (fun _ => none) :=
  ⟨fun _ _ => rfl, fun _ _ hj => nomatch hj⟩

/-- After a sending the tables are consistent: the new closed attempt is coupled with the new
attempt of the `Await` game through the guess recorded in the table. -/
theorem coupled_start (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (tab : Tab (g + (w + w)) w m) (fl : Flights g w m) (flS : VFlights (g + (w + w)) w m)
    (cp : Coupled hash k tab fl flS) (i : Nat) (taps : Tape Bool (m+1))
    (α : Adv (g + (w + w)) w m) (f : Flight g w m) (open_ : tapped taps ≤ m) :
    Coupled hash k (Defer.upd tab i (some (taps, α))) (Defer.upd fl i (some f))
      (Defer.upd flS i (some (veilOf hash k taps α f))) := by
  refine ⟨fun j hj => ?_, fun j f' hj => ?_⟩
  · by_cases e' : j = i
    · subst e'
      rw [Defer.upd_same] at hj
      exact nomatch hj
    · rw [Defer.upd_other fl i j _ e'] at hj
      rw [Defer.upd_other flS i j _ e']
      exact cp.1 j hj
  · by_cases e' : j = i
    · subst e'
      rw [Defer.upd_same] at hj
      rw [Defer.upd_same, Defer.upd_same]
      cases Option.some.inj hj
      exact ⟨taps, α, rfl, open_, rfl⟩
    · rw [Defer.upd_other fl i j _ e'] at hj
      rw [Defer.upd_other tab i j _ e', Defer.upd_other flS i j _ e']
      exact cp.2 j f' hj

/-- After a delivery the tables are consistent: the attempt is removed from all three. -/
theorem coupled_land (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (tab : Tab (g + (w + w)) w m) (fl : Flights g w m) (flS : VFlights (g + (w + w)) w m)
    (cp : Coupled hash k tab fl flS) (i : Nat) :
    Coupled hash k (Defer.upd tab i none) (Defer.upd fl i none) (Defer.upd flS i none) := by
  refine ⟨fun j hj => ?_, fun j f' hj => ?_⟩
  · by_cases e' : j = i
    · subst e'
      exact Defer.upd_same _ _ _
    · rw [Defer.upd_other fl i j _ e'] at hj
      rw [Defer.upd_other flS i j _ e']
      exact cp.1 j hj
  · by_cases e' : j = i
    · subst e'
      rw [Defer.upd_same] at hj
      exact nomatch hj
    · rw [Defer.upd_other fl i j _ e'] at hj
      rw [Defer.upd_other tab i j _ e', Defer.upd_other flS i j _ e']
      exact cp.2 j f' hj

/-- The answer rule of the translated strategy for an attempt that Alice does not await and the
rule `vEcho` give the same result. -/
theorem quiet_veil (lh : Bool) (echo : Bool → Option (BitVec c) → Option (BitVec c))
    (vw : View (((d + v) + c) + (w + w)) m w) (rp : Option (BitVec c)) :
    quiet lh (fun (vw : View (((d + v) + c) + (w + w)) m w) rp => echo vw.2.2 rp) vw rp =
      vEcho lh echo vw.2.2 rp := by
  cases lh <;> rfl

/-- Alice's confirmation in the `Await` game for the translated strategy is `vAck`. -/
theorem ack_veil (lh : Bool) (echo : Bool → Option (BitVec c) → Option (BitVec c))
    (vw : View (((d + v) + c) + (w + w)) m w) (a b : BitVec ((d + v) + c)) :
    ackOf (quiet lh
        (fun (vw : View (((d + v) + c) + (w + w)) m w) rp => echo vw.2.2 rp)) vw a b =
      vAck lh echo vw.2.2 a b := by
  show decide (quiet lh (fun (vw : View (((d + v) + c) + (w + w)) m w) rp => echo vw.2.2 rp) vw
      (replyOf vw b) = some (confOf a)) =
    decide (vEcho lh echo vw.2.2 (replyOf vw b) = some (confOf a))
  rw [quiet_veil]

end Couple

/-! ## Exact equality of counts -/

section Exact

variable {K : Type} {d v w c m : Nat}

/-- Exact equality of counts. The sum over all tuples of guesses `αs` of the count of the game
`Await.flyT` for the translated strategy `lift tab αs P` equals the count of the game `veilX`
for the strategy `P`, multiplied by `(2^w · roundSize)^e · roundSize^r`. Conditions: in every
sending the strategy reads at most `m` channels; the ledger is consistent with the pool of masks
and the attempts in flight (`Await.Synced`); the table of guesses is consistent with the
attempts in flight of both games (`Coupled`); the verdict `W` does not depend on the round
observations in the log (`blind`). Otherwise the hash, the hash key, and the texts are
arbitrary; this is an equality, not a bound. Meaning: to each pair of a guess and a variant of
the `Await` game there corresponds a variant of the closed game in which the adversary reads
in flight the values of the guess, and Bob, after the edits, gets the same key and tag. For
each sending, each variant of a closed attempt is obtained `2^w · roundSize` times; the factor
`roundSize^r` is a normalization of the deliveries in the count of the `Await` game. -/
theorem veil_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    (blind : ∀ s air lost g st hist, W s air lost g st hist = W s air lost g (strip st) hist)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (tab : Tab (((d + v) + c) + (w + w)) w m)
      (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
      (hist : List (BitVec d)) (pool : List (MCell w)) (fl : Flights ((d + v) + c) w m)
      (flS : VFlights (((d + v) + c) + (w + w)) w m),
      P.Incomplete → Synced s mm air pool fl → Coupled hash k tab fl flS →
      mass (tapes (advs (((d + v) + c) + (w + w)) w m) e) (fun αs =>
        flyQ hash (flyT h codes W s mm air lost g st hist (lift tab αs P)) k pool fl) =
      (2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
        (roundSize (((d + v) + c) + (w + w)) m)^r *
        veilX hash h codes W k s mm air lost g (strip st) hist P pool flS
  | e, r, q, .done, tab, s, mm, air, lost, g, st, hist, pool, fl, flS, _, _, _ => by
    have e1 : ∀ αs : Tape (Adv (((d + v) + c) + (w + w)) w m) e,
        flyQ hash (flyT h codes W s mm air lost g st hist
          (lift tab αs (.done : VPlan d v w c m e r q))) k pool fl =
          (if W s air lost g st hist then 1 else 0) *
            (roundSize (((d + v) + c) + (w + w)) m)^(e + r) := by
      intro αs
      rw [lift]
      rfl
    rw [mass_congr _ e1, mass_const, WC.tapes_length, advs_length, blind s air lost g st hist]
    exact leaf_count e r _
  | _, _, _, .send n j next, tab, s, mm, air, lost, g, st, hist, pool, fl, flS, inc, sy, cp => by
    cases hc : codes[j]? with
    | none =>
      have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
            (lift tab αs (.send n j next))) k pool fl =
          flyQ hash (flyT h codes W s mm air lost g st hist (lift tab αs (next (0, 0))))
            k pool fl := by
        intro αs
        rw [lift]
        show flyQ hash (feed codes[j]? _ _) k pool fl = _
        rw [hc]
        rfl
      have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.send n j next) pool
            flS =
          veilX hash h codes W k s mm air lost g (strip st) hist (next (0, 0)) pool flS := by
        show feed codes[j]? _ _ = _
        rw [hc]
        rfl
      rw [mass_congr _ e1, e2]
      exact veil_exact hash h codes W blind k (next (0, 0)) tab s mm air lost g st hist pool fl
        flS (inc _) sy cp
    | some x =>
      by_cases hb : (!holdsA s n && aliceSends toBob s n) = true
      · have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
              (lift tab αs (.send n j next))) k pool fl =
            flyQ hash (flyT h codes W s mm air lost g st hist (lift tab αs (next (0, 0))))
              k pool fl := by
          intro αs
          rw [lift]
          show flyQ hash (feed codes[j]? _ _) k pool fl = _
          rw [hc]
          show flyQ hash (if (!holdsA s n && aliceSends toBob s n) = true then _ else _) k pool
            fl = _
          rw [ite_eq_left hb]
        have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.send n j next) pool
              flS =
            veilX hash h codes W k s mm air lost g (strip st) hist (next (0, 0)) pool flS := by
          show feed codes[j]? _ _ = _
          rw [hc]
          show (if (!holdsA s n && aliceSends toBob s n) = true then _ else _) = _
          rw [ite_eq_left hb]
        rw [mass_congr _ e1, e2]
        exact veil_exact hash h codes W blind k (next (0, 0)) tab s mm air lost g st hist pool fl
          flS (inc _) sy cp
      · have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
              (lift tab αs (.send n j next))) k pool fl =
            flyQ hash (flyT h codes W s mm air lost g (stepSend h n x st).2 hist
              (lift tab αs (next (stepSend h n x st).1))) k pool fl := by
          intro αs
          rw [lift]
          show flyQ hash (feed codes[j]? _ _) k pool fl = _
          rw [hc]
          show flyQ hash (if (!holdsA s n && aliceSends toBob s n) = true then _ else _) k pool
            fl = _
          rw [ite_eq_right hb]
        have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.send n j next) pool
              flS =
            veilX hash h codes W k s mm air lost g (strip (stepSend h n x st).2) hist
              (next (stepSend h n x st).1) pool flS := by
          show feed codes[j]? _ _ = _
          rw [hc]
          show (if (!holdsA s n && aliceSends toBob s n) = true then _ else _) = _
          rw [ite_eq_right hb]
          rfl
        rw [mass_congr _ e1, e2]
        exact veil_exact hash h codes W blind k (next _) tab s mm air lost g _ hist pool fl
          flS (inc _) sy cp
  | _, _, _, .deliver n p next, tab, s, mm, air, lost, g, st, hist, pool, fl, flS, inc, sy,
      cp => by
    have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
          (lift tab αs (.deliver n p next))) k pool fl =
        flyQ hash (flyT h codes W s mm air lost g (stepCheck h n p st).2
          (note hist (opened h n p st)) (lift tab αs (next (stepCheck h n p st).1))) k pool
          fl := by
      intro αs
      rw [lift]
      rfl
    rw [mass_congr _ e1]
    exact veil_exact hash h codes W blind k (next _) tab s mm air lost g _ _ pool fl flS (inc _)
      sy cp
  | _, r, _, .start (e := e) i taps next refused, tab, s, mm, air, lost, g, st, hist, pool, fl,
      flS, inc, sy, cp => by
    rw [mass_tapes]
    by_cases yes : mayStart s air i = true
    · obtain ⟨a, ha, sy'⟩ := synced_start s mm air pool fl i sy yes
      have e1 : ∀ (α : Adv (((d + v) + c) + (w + w)) w m)
          (αs : Tape (Adv (((d + v) + c) + (w + w)) w m) e),
          flyQ hash (flyT h codes W s mm air lost g st hist
            (lift tab (.cons α αs) (.start i taps next refused))) k pool fl =
          fsum (((d + v) + c) + (w + w)) m (fun key masks =>
            flyQ hash (flyT h codes W s mm (i :: air) lost g st hist
              (lift (Defer.upd tab i (some (taps, α))) αs
                (next (observe taps α.1) (observe taps α.2)))) k
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, key, masks⟩))) := by
        intro α αs
        rw [lift]
        show flyQ hash (if mayStart s air i = true then QExp.emit i _ else _) k pool fl = _
        rw [ite_eq_left yes]
        show Defer.tryEmit _ _ (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2 = _
        rw [modifyAt_fst takeA none (none, none) rfl i pool, modifyAt_snd]
        show Defer.tryEmit _ _ (look (none, none) i pool).1 _ = _
        rw [ha]
        rfl
      have ih : ∀ (α : Adv (((d + v) + c) + (w + w)) w m)
          (key : BitVec (((d + v) + c) + (w + w)))
          (masks : Tape (BitVec (((d + v) + c) + (w + w))) m),
          mass (tapes (advs (((d + v) + c) + (w + w)) w m) e) (fun αs =>
            flyQ hash (flyT h codes W s mm (i :: air) lost g st hist
              (lift (Defer.upd tab i (some (taps, α))) αs
                (next (observe taps α.1) (observe taps α.2)))) k
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, key, masks⟩))) =
          (2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
            (roundSize (((d + v) + c) + (w + w)) m)^r *
            veilX hash h codes W k s mm (i :: air) lost g (strip st) hist
              (next (observe taps (veilOf hash k taps α ⟨a, key, masks⟩).packets)
                (observe taps (veilOf hash k taps α ⟨a, key, masks⟩).tags))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd flS i (some (veilOf hash k taps α ⟨a, key, masks⟩))) := by
        intro α key masks
        rw [veil_obs_packets, veil_obs_tags]
        exact veil_exact hash h codes W blind k (next (observe taps α.1) (observe taps α.2))
          (Defer.upd tab i (some (taps, α))) s mm (i :: air) lost g st hist _
          (Defer.upd fl i (some ⟨a, key, masks⟩))
          (Defer.upd flS i (some (veilOf hash k taps α ⟨a, key, masks⟩))) (inc.2.1 _ _)
          (sy' key masks) (coupled_start hash k tab fl flS cp i taps α ⟨a, key, masks⟩ inc.1)
      rw [mass_congr _ (fun α => mass_congr _ (fun αs => e1 α αs)),
        mass_congr _ (fun α => mass_fsum _ _),
        mass_congr _ (fun α => fsum_congr (fun key masks => ih α key masks)),
        mass_congr _ (fun α => fsum_scale _ _), mass_scale_left]
      have cnt := mass_start (L := ((d + v) + c) + (w + w)) taps inc.1
        (fun key => tag (hash k) a key)
        (fun P T => veilX hash h codes W k s mm (i :: air) lost g (strip st) hist
          (next (observe taps P) (observe taps T))
          (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
          (Defer.upd flS i (some ⟨a, taps, P, T⟩)))
      have e2 : veilX hash h codes W k s mm air lost g (strip st) hist
            (.start i taps next refused) pool flS =
          mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            mass (tapes (words w) m) (fun sm =>
              veilX hash h codes W k s mm (i :: air) lost g (strip st) hist
                (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
                (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
                (Defer.upd flS i
                  (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)))) := by
        show (if mayStart s air i = true then feed (look (none, none) i pool).1 _ _ else _) = _
        rw [ite_eq_left yes, ha]
        rfl
      rw [e2]
      refine Eq.trans (congrArg (fun x => _ * x) cnt) ?_
      exact start_count _ _ _ _ _
    · have e1 : ∀ (α : Adv (((d + v) + c) + (w + w)) w m)
          (αs : Tape (Adv (((d + v) + c) + (w + w)) w m) e),
          flyQ hash (flyT h codes W s mm air lost g st hist
            (lift tab (.cons α αs) (.start i taps next refused))) k pool fl =
          flyQ hash (flyT h codes W s mm air lost g st hist (lift tab (.cons α αs) refused))
            k pool fl := by
        intro α αs
        rw [lift]
        show flyQ hash (if mayStart s air i = true then QExp.emit i _ else _) k pool fl = _
        rw [ite_eq_right yes]
      have e2 : veilX hash h codes W k s mm air lost g (strip st) hist
            (.start i taps next refused) pool flS =
          veilX hash h codes W k s mm air lost g (strip st) hist refused pool flS := by
        show (if mayStart s air i = true then _ else _) = _
        rw [ite_eq_right yes]
      rw [mass_congr _ (fun α => mass_congr _ (fun αs => e1 α αs)), e2]
      refine Eq.trans (mass_tapes (advs (((d + v) + c) + (w + w)) w m) e (fun αs' =>
        flyQ hash (flyT h codes W s mm air lost g st hist (lift tab αs' refused)) k pool
          fl)).symm ?_
      exact veil_exact hash h codes W blind k refused tab s mm air lost g st hist pool fl flS
        inc.2.2 sy cp
  | _, _, _, .land (e := e) (r := r) i edits tagEdits echo next absent, tab, s, mm, air, lost,
      g, st, hist, pool, fl, flS, inc, sy, cp => by
    by_cases yes : inAir s air i = true
    · have hmem : i ∈ air := by
        have h2 : (air.contains i && decide (look Slot.off i s.alice.masks = .spare)) = true :=
          yes
        rw [Bool.and_eq_true] at h2
        exact List.contains_iff_mem.mp h2.1
      have hfl : fl i ≠ none := by
        obtain ⟨_, _, _, _, _, in5⟩ := sy
        exact in5 i hmem
      cases hf : fl i with
      | none => exact absurd hf hfl
      | some f =>
        obtain ⟨taps, α, htab, open_, hS⟩ := cp.2 i f hf
        have main : ∀ (vw : View (((d + v) + c) + (w + w)) m w)
            (aKey their : BitVec (((d + v) + c) + (w + w))),
            vw.2.2 = vAcc hash k (look (none, none) i pool).2 (veilOf hash k taps α f) edits
              tagEdits →
            aKey = combine (veilOf hash k taps α f).packets →
            their = vTheir hash k (look (none, none) i pool).2 (veilOf hash k taps α f) edits
              tagEdits →
            mass (tapes (advs (((d + v) + c) + (w + w)) w m) e) (fun αs =>
              roundSize (((d + v) + c) + (w + w)) m *
                flyQ hash (flyT h codes W (step s (.attempt i vw.2.2))
                  ((i, if (quiet (lost.contains i) (fun vw rp => echo vw.2.2 rp) vw
                      (replyOf vw (outOf their))).isSome then
                      some (ackOf (quiet (lost.contains i) (fun vw rp => echo vw.2.2 rp)) vw
                        (outOf aKey) (outOf their))
                    else none) :: mm)
                  (without i air) (without i lost) (g.tried s i vw.2.2)
                  (st.grow toBob i ⟨vw, replyOf vw (outOf their),
                    ackOf (quiet (lost.contains i) (fun vw rp => echo vw.2.2 rp)) vw
                      (outOf aKey) (outOf their)⟩
                    (chunkOf (outOf aKey)) (chunkOf (outOf their))) hist
                  (lift (Defer.upd tab i none) αs (next vw.2.2 (replyOf vw (outOf their))))) k
                  (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) i pool)
                    (ackOf (quiet (lost.contains i) (fun vw rp => echo vw.2.2 rp)) vw
                      (outOf aKey) (outOf their)) vw.2.2 aKey their)
                  (Defer.upd fl i none)) =
            (2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
              (roundSize (((d + v) + c) + (w + w)) m)^(r+1) *
              veilX hash h codes W k s mm air lost g (strip st) hist
                (.land i edits tagEdits echo next absent) pool flS := by
          intro vw aKey their h1 h2 h3
          have a1 := ack_veil (d := d) (v := v) (lost.contains i) echo vw (outOf aKey)
            (outOf their)
          have q1 := quiet_veil (d := d) (v := v) (lost.contains i) echo vw
            (replyOf vw (outOf their))
          rw [a1, q1]
          obtain ⟨obs, t, acc⟩ := vw
          have h1' : acc = vAcc hash k (look (none, none) i pool).2 (veilOf hash k taps α f)
              edits tagEdits := h1
          have hm : (if (vEcho (lost.contains i) echo acc
                (vReply acc (outOf their))).isSome then
              some (vAck (lost.contains i) echo acc (outOf aKey) (outOf their)) else none) =
                some true →
              vAck (lost.contains i) echo acc (outOf aKey) (outOf their) = true := by
            intro hmv
            by_cases hs : (vEcho (lost.contains i) echo acc
                (vReply acc (outOf their))).isSome = true
            · rw [ite_eq_left hs] at hmv
              exact Option.some.inj hmv
            · rw [ite_eq_right hs] at hmv
              cases hmv
          have hacc : acc = true → (look (none, none) i pool).2 ≠ none := by
            intro hv hn
            rw [h1', hn] at hv
            cases hv
          have ihh := veil_exact hash h codes W blind k
            (next acc (vReply acc (outOf their))) (Defer.upd tab i none)
            (step s (.attempt i acc))
            ((i, if (vEcho (lost.contains i) echo acc (vReply acc (outOf their))).isSome then
                some (vAck (lost.contains i) echo acc (outOf aKey) (outOf their))
              else none) :: mm)
            (without i air) (without i lost) (g.tried s i acc)
            (st.grow toBob i ⟨(obs, t, acc), vReply acc (outOf their),
              vAck (lost.contains i) echo acc (outOf aKey) (outOf their)⟩
              (chunkOf (outOf aKey)) (chunkOf (outOf their))) hist
            (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) i pool)
              (vAck (lost.contains i) echo acc (outOf aKey) (outOf their)) acc aKey their)
            (Defer.upd fl i none) (Defer.upd flS i none) (inc.1 _ _)
            (synced_land s mm air pool fl i f sy yes hf acc
              (vAck (lost.contains i) echo acc (outOf aKey) (outOf their)) _ hm hacc aKey their)
            (coupled_land hash k tab fl flS cp i)
          rw [mass_scale_left]
          refine Eq.trans (congrArg
            (fun x => roundSize (((d + v) + c) + (w + w)) m * x) ihh) ?_
          subst h1' h2 h3
          show _ = _ * (if inAir s air i = true then feed (flS i) _ _ else _)
          rw [ite_eq_left yes, hS]
          exact step_count _ _ _ _
        refine Eq.trans (mass_congr _ (fun αs => ?_))
          (main (tryView hash (veilAttack taps α edits tagEdits) k f.pad
              (look (none, none) i pool).2 f.key f.masks) f.key
            (theirKey hash (veilAttack taps α edits tagEdits) k f.pad
              (look (none, none) i pool).2 f.key f.masks)
            (veil_accepts hash k taps α f edits tagEdits _)
            (veil_key hash k taps α f open_).symm
            (veil_their hash k taps α f edits tagEdits _ open_))
        show flyQ hash (flyT h codes W s mm air lost g st hist
          (lift tab αs (.land i edits tagEdits echo next absent))) k pool fl = _
        rw [lift, htab]
        show flyQ hash (if inAir s air i = true then QExp.deliver i _ _ _ _ else _) k pool fl = _
        rw [ite_eq_left yes]
        show Defer.flyStep _ _ (fl i) = _
        rw [hf]
        show roundSize _ m * afterR _ _ (modifyAt takeFly none i pool).2
          (tryView hash _ k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
          (theirKey hash _ k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) = _
        rw [modifyAt_fst takeFly none (none, none) rfl i pool, modifyAt_snd]
        rfl
    · have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
            (lift tab αs (.land i edits tagEdits echo next absent))) k pool fl =
          flyQ hash (flyT h codes W s mm air lost g st hist (lift tab αs absent)) k pool fl := by
        intro αs
        rw [lift]
        cases tab i with
        | none =>
          show flyQ hash (if inAir s air i = true then _ else _) k pool fl = _
          rw [ite_eq_right yes]
        | some ta =>
          show flyQ hash (if inAir s air i = true then _ else _) k pool fl = _
          rw [ite_eq_right yes]
      have e2 : veilX hash h codes W k s mm air lost g (strip st) hist
            (.land i edits tagEdits echo next absent) pool flS =
          veilX hash h codes W k s mm air lost g (strip st) hist absent pool flS := by
        show (if inAir s air i = true then _ else _) = _
        rw [ite_eq_right yes]
      rw [mass_congr _ e1, e2]
      exact veil_exact hash h codes W blind k absent tab s mm air lost g st hist pool fl flS
        inc.2 sy cp
  | e, r, _, .early i z next, tab, s, mm, air, lost, g, st, hist, pool, fl, flS, inc, sy, cp => by
    by_cases aw : awaits air lost i = true
    · cases hf : fl i with
      | none =>
        have hS := cp.1 i hf
        have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
              (lift tab αs (.early i z next))) k pool fl =
            flyQ hash (flyT h codes W s mm air (i :: lost) g st hist (lift tab αs next)) k pool
              fl := by
          intro αs
          rw [lift]
          show flyQ hash (if awaits air lost i = true then QExp.probe i _ _ else _) k pool fl = _
          rw [ite_eq_left aw]
          show Defer.flyStep _ _ (fl i) = _
          rw [hf]
          rfl
        have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.early i z next) pool
              flS =
            veilX hash h codes W k s mm air (i :: lost) g (strip st) hist next pool flS := by
          show (if awaits air lost i = true then feed (flS i) _ _ else _) = _
          rw [ite_eq_left aw, hS]
          rfl
        rw [mass_congr _ e1, e2]
        exact veil_exact hash h codes W blind k next tab s mm air (i :: lost) g st hist pool fl
          flS inc sy cp
      | some f =>
        obtain ⟨taps, α, htab, open_, hS⟩ := cp.2 i f hf
        by_cases ht : confTest (d := d) (v := v) z (outOf f.key) = true
        · have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
                (lift tab αs (.early i z next))) k pool fl =
              (roundSize (((d + v) + c) + (w + w)) m)^(e + r) := by
            intro αs
            rw [lift]
            show flyQ hash (if awaits air lost i = true then QExp.probe i _ _ else _) k pool
              fl = _
            rw [ite_eq_left aw]
            show Defer.flyStep _ _ (fl i) = _
            rw [hf]
            show (if confTest (d := d) (v := v) z (outOf f.key) = true then _ else _) = _
            rw [ite_eq_left ht]
          have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.early i z next)
                pool flS = (veilSize (((d + v) + c) + (w + w)) w m)^e := by
            show (if awaits air lost i = true then feed (flS i) _ _ else _) = _
            rw [ite_eq_left aw, hS]
            show (if confTest (d := d) (v := v) z
              (outOf (combine (veilOf hash k taps α f).packets)) = true then _ else _) = _
            rw [veil_key hash k taps α f open_, ite_eq_left ht]
          rw [mass_congr _ e1, e2, mass_const, WC.tapes_length, advs_length]
          exact hit_count e r
        · have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
                (lift tab αs (.early i z next))) k pool fl =
              flyQ hash (flyT h codes W s mm air (i :: lost) g st hist (lift tab αs next)) k
                pool fl := by
            intro αs
            rw [lift]
            show flyQ hash (if awaits air lost i = true then QExp.probe i _ _ else _) k pool
              fl = _
            rw [ite_eq_left aw]
            show Defer.flyStep _ _ (fl i) = _
            rw [hf]
            show (if confTest (d := d) (v := v) z (outOf f.key) = true then _ else _) = _
            rw [ite_eq_right ht]
          have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.early i z next)
                pool flS =
              veilX hash h codes W k s mm air (i :: lost) g (strip st) hist next pool flS := by
            show (if awaits air lost i = true then feed (flS i) _ _ else _) = _
            rw [ite_eq_left aw, hS]
            show (if confTest (d := d) (v := v) z
              (outOf (combine (veilOf hash k taps α f).packets)) = true then _ else _) = _
            rw [veil_key hash k taps α f open_, ite_eq_right ht]
          rw [mass_congr _ e1, e2]
          exact veil_exact hash h codes W blind k next tab s mm air (i :: lost) g st hist pool
            fl flS inc sy cp
    · have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
            (lift tab αs (.early i z next))) k pool fl =
          flyQ hash (flyT h codes W s mm air lost g st hist (lift tab αs next)) k pool fl := by
        intro αs
        rw [lift]
        show flyQ hash (if awaits air lost i = true then _ else QExp.probe i _ _) k pool fl = _
        rw [ite_eq_right aw]
        show Defer.flyStep _ _ (fl i) = _
        cases fl i <;> rfl
      have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.early i z next) pool
            flS =
          veilX hash h codes W k s mm air lost g (strip st) hist next pool flS := by
        show (if awaits air lost i = true then _ else _) = _
        rw [ite_eq_right aw]
      rw [mass_congr _ e1, e2]
      exact veil_exact hash h codes W blind k next tab s mm air lost g st hist pool fl flS inc
        sy cp
  | _, _, _, .confirm i next, tab, s, mm, air, lost, g, st, hist, pool, fl, flS, inc, sy,
      cp => by
    cases hm : memoFind i mm with
    | none =>
      have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
            (lift tab αs (.confirm i next))) k pool fl =
          flyQ hash (flyT h codes W s mm air lost g st hist (lift tab αs (next false)))
            k pool fl := by
        intro αs
        rw [lift]
        show flyQ hash (feed (memoFind i mm) _ _) k pool fl = _
        rw [hm]
        rfl
      have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.confirm i next) pool
            flS =
          veilX hash h codes W k s mm air lost g (strip st) hist (next false) pool flS := by
        show feed (memoFind i mm) _ _ = _
        rw [hm]
        rfl
      rw [mass_congr _ e1, e2]
      exact veil_exact hash h codes W blind k (next false) tab s mm air lost g st hist pool fl
        flS (inc _) sy cp
    | some ok =>
      have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
            (lift tab αs (.confirm i next))) k pool fl =
          flyQ hash (flyT h codes W (step s (.confirm i ok)) mm air lost
            (g.answered toBob s i ok st.cells) st hist (lift tab αs (next (gives s i ok))))
            k pool fl := by
        intro αs
        rw [lift]
        show flyQ hash (feed (memoFind i mm) _ _) k pool fl = _
        rw [hm]
        rfl
      have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.confirm i next) pool
            flS =
          veilX hash h codes W k (step s (.confirm i ok)) mm air lost
            (g.answered toBob s i ok st.cells) (strip st) hist (next (gives s i ok)) pool
            flS := by
        show feed (memoFind i mm) _ _ = _
        rw [hm]
        rfl
      rw [mass_congr _ e1, e2]
      exact veil_exact hash h codes W blind k (next _) tab _ mm air lost _ st hist pool fl
        flS (inc _) (synced_confirm s mm air pool fl i ok sy hm) cp
  | _, _, _, .restartA next, tab, s, mm, air, lost, g, st, hist, pool, fl, flS, inc, sy, cp => by
    have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
          (lift tab αs (.restartA next))) k pool fl =
        flyQ hash (flyT h codes W (step s .restartA) mm air air g st hist (lift tab αs next))
          k pool fl := by
      intro αs
      rw [lift]
      rfl
    rw [mass_congr _ e1]
    exact veil_exact hash h codes W blind k next tab _ mm air air g st hist pool fl flS inc
      (synced_restartA s mm air pool fl sy) cp
  | _, _, _, .restartB next, tab, s, mm, air, lost, g, st, hist, pool, fl, flS, inc, sy, cp => by
    have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
          (lift tab αs (.restartB next))) k pool fl =
        flyQ hash (flyT h codes W (step s .restartB) mm air lost g st hist (lift tab αs next))
          k pool fl := by
      intro αs
      rw [lift]
      rfl
    rw [mass_congr _ e1]
    exact veil_exact hash h codes W blind k next tab _ mm air lost g st hist pool fl flS inc
      sy cp
  | e, _, _, .solo (r := r) i key tg next, tab, s, mm, air, lost, g, st, hist, pool, fl, flS,
      inc, sy, cp => by
    cases hb : (look (none, none) i pool).2 with
    | none =>
      have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
            (lift tab αs (.solo i key tg next))) k pool fl =
          roundSize (((d + v) + c) + (w + w)) m *
            flyQ hash (flyT h codes W (step s (.stray i)) mm air lost g st hist
              (lift tab αs next)) k (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)
              fl := by
        intro αs
        rw [lift]
        show trySolo _ _ (hash k) key tg (modifyAt takeSolo none i pool).1
          (modifyAt takeSolo none i pool).2 = _
        rw [modifyAt_fst takeSolo none (none, none) rfl i pool, modifyAt_snd]
        show trySolo _ _ (hash k) key tg (look (none, none) i pool).2 _ = _
        rw [hb]
        rfl
      have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.solo i key tg next)
            pool flS =
          veilX hash h codes W k (step s (.stray i)) mm air lost g (strip st) hist next
            (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool) flS := by
        show trySolo _ _ (hash k) key tg (look (none, none) i pool).2 _ = _
        rw [hb]
        rfl
      rw [mass_congr _ e1, mass_scale_left, e2,
        veil_exact hash h codes W blind k next tab (step s (.stray i)) mm air lost g st hist _
          fl flS inc (synced_stray s mm air pool fl i sy) cp]
      exact step_count _ _ _ _
    | some b =>
      by_cases ht : tag (hash k) b key = tg
      · have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
              (lift tab αs (.solo i key tg next))) k pool fl =
            (if W s air lost g ⟨st.cells, true, st.log⟩ hist then 1 else 0) *
              (roundSize (((d + v) + c) + (w + w)) m)^(e + (r+1)) := by
          intro αs
          rw [lift]
          show trySolo _ _ (hash k) key tg (modifyAt takeSolo none i pool).1
            (modifyAt takeSolo none i pool).2 = _
          rw [modifyAt_fst takeSolo none (none, none) rfl i pool, modifyAt_snd]
          show trySolo _ _ (hash k) key tg (look (none, none) i pool).2 _ = _
          rw [hb]
          show (if tag (hash k) b key = tg then _ else _) = _
          rw [ite_eq_left ht]
        have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.solo i key tg next)
              pool flS =
            (if W s air lost g (strip ⟨st.cells, true, st.log⟩) hist then 1 else 0) *
              (veilSize (((d + v) + c) + (w + w)) w m)^e := by
          show trySolo _ _ (hash k) key tg (look (none, none) i pool).2 _ = _
          rw [hb]
          show (if tag (hash k) b key = tg then _ else _) = _
          rw [ite_eq_left ht]
          rfl
        rw [mass_congr _ e1, e2, mass_const, WC.tapes_length, advs_length,
          blind s air lost g ⟨st.cells, true, st.log⟩ hist]
        exact leaf_count e (r+1) _
      · have e1 : ∀ αs, flyQ hash (flyT h codes W s mm air lost g st hist
              (lift tab αs (.solo i key tg next))) k pool fl =
            roundSize (((d + v) + c) + (w + w)) m *
              flyQ hash (flyT h codes W (step s (.stray i)) mm air lost g st hist
                (lift tab αs next)) k (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)
                fl := by
          intro αs
          rw [lift]
          show trySolo _ _ (hash k) key tg (modifyAt takeSolo none i pool).1
            (modifyAt takeSolo none i pool).2 = _
          rw [modifyAt_fst takeSolo none (none, none) rfl i pool, modifyAt_snd]
          show trySolo _ _ (hash k) key tg (look (none, none) i pool).2 _ = _
          rw [hb]
          show (if tag (hash k) b key = tg then _ else _) = _
          rw [ite_eq_right ht]
        have e2 : veilX hash h codes W k s mm air lost g (strip st) hist (.solo i key tg next)
              pool flS =
            veilX hash h codes W k (step s (.stray i)) mm air lost g (strip st) hist next
              (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool) flS := by
          show trySolo _ _ (hash k) key tg (look (none, none) i pool).2 _ = _
          rw [hb]
          show (if tag (hash k) b key = tg then _ else _) = _
          rw [ite_eq_right ht]
        rw [mass_congr _ e1, mass_scale_left, e2,
          veil_exact hash h codes W blind k next tab (step s (.stray i)) mm air lost g st hist _
            fl flS inc (synced_stray s mm air pool fl i sy) cp]
        exact step_count _ _ _ _

end Exact

/-! ## The translation preserves the restriction on reading -/

section Bound

open Retry.Await (game qSum await_bound onHist plain_zero pilot_early)
open Retry.Fidelity (common_append)
open Retry.Resume (play)
open Confirm.Loss (cellsSum_congr cellsSum_mass cellsSum_scale_left)
open Retry.LateAck (exactV exact_clean one_published sealed_zero)

variable {K KD : Type} {d size v w c m : Nat}

/-- A tuple without marks has no read channels. -/
theorem tapped_noTaps : ∀ n : Nat, tapped (noTaps n) = 0
  | 0 => rfl
  | n+1 => by
    show 0 + tapped (noTaps n) = 0
    rw [tapped_noTaps n]

/-- In the table of guesses, at most `m` channels are read for every attempt. -/
def TabOk {L : Nat} (tab : Tab L w m) : Prop :=
  ∀ j taps α, tab j = some (taps, α) → tapped taps ≤ m

/-- The condition holds for the empty table. -/
theorem tabOk_none {L : Nat} : TabOk (fun _ => none : Tab L w m) :=
  fun _ _ _ hj => nomatch hj

/-- The condition is preserved when an attempt with at most `m` channels read is recorded. -/
theorem tabOk_put {L : Nat} (tab : Tab L w m) (ok : TabOk tab) (i : Nat)
    (taps : Tape Bool (m+1)) (α : Adv L w m) (open_ : tapped taps ≤ m) :
    TabOk (Defer.upd tab i (some (taps, α))) := by
  intro j taps' α' hj
  by_cases e' : j = i
  · subst e'
    rw [Defer.upd_same] at hj
    cases Option.some.inj hj
    exact open_
  · rw [Defer.upd_other tab i j _ e'] at hj
    exact ok j taps' α' hj

/-- The condition is preserved when an attempt is removed. -/
theorem tabOk_drop {L : Nat} (tab : Tab L w m) (ok : TabOk tab) (i : Nat) :
    TabOk (Defer.upd tab i none) := by
  intro j taps' α' hj
  by_cases e' : j = i
  · subst e'
    rw [Defer.upd_same] at hj
    exact nomatch hj
  · rw [Defer.upd_other tab i j _ e'] at hj
    exact ok j taps' α' hj

/-- In every delivery the translated strategy reads at most `m` channels out of `m + 1`. -/
theorem lift_incomplete : ∀ {e r q : Nat} (P : VPlan d v w c m e r q)
    (tab : Tab (((d + v) + c) + (w + w)) w m)
    (αs : Tape (Adv (((d + v) + c) + (w + w)) w m) e), TabOk tab → P.Incomplete →
    (lift tab αs P).Incomplete
  | _, _, _, .done, tab, αs, _, _ => by
    rw [lift]
    exact trivial
  | _, _, _, .send n j next, tab, αs, ok, inc => by
    rw [lift]
    exact fun p => lift_incomplete (next p) tab αs ok (inc p)
  | _, _, _, .deliver n p next, tab, αs, ok, inc => by
    rw [lift]
    exact fun b => lift_incomplete (next b) tab αs ok (inc b)
  | _, _, _, .start i taps next refused, tab, .cons α αs, ok, inc => by
    rw [lift]
    exact ⟨lift_incomplete (next _ _) _ αs (tabOk_put tab ok i taps α inc.1) (inc.2.1 _ _),
      lift_incomplete refused tab (.cons α αs) ok inc.2.2⟩
  | _, _, _, .land i edits tagEdits echo next absent, tab, αs, ok, inc => by
    rw [lift]
    cases hta : tab i with
    | none =>
      refine ⟨?_, fun _ _ => trivial, lift_incomplete absent tab αs ok inc.2⟩
      show tapped (noTaps (m+1)) ≤ m
      rw [tapped_noTaps]
      exact Nat.zero_le m
    | some ta =>
      exact ⟨ok i ta.1 ta.2 hta,
        fun vw rp => lift_incomplete (next _ _) _ αs (tabOk_drop tab ok i) (inc.1 _ _),
        lift_incomplete absent tab αs ok inc.2⟩
  | _, _, _, .early i z next, tab, αs, ok, inc => by
    rw [lift]
    exact lift_incomplete next tab αs ok inc
  | _, _, _, .confirm i next, tab, αs, ok, inc => by
    rw [lift]
    exact fun b => lift_incomplete (next b) tab αs ok (inc b)
  | _, _, _, .restartA next, tab, αs, ok, inc => by
    rw [lift]
    exact lift_incomplete next tab αs ok inc
  | _, _, _, .restartB next, tab, αs, ok, inc => by
    rw [lift]
    exact lift_incomplete next tab αs ok inc
  | _, _, _, .solo i key tg next, tab, αs, ok, inc => by
    rw [lift]
    exact lift_incomplete next tab αs ok inc

/-! ## The game from the start -/

/-- The game with reading of the attempt in flight from the start, with a verdict on the state and
on the receiver's history: the number of variants of the randomness of the closed attempts for
which the game ends with the verdict "yes". The ledger starts with `p` spare masks at each
party; the pool of masks of the game is the parameter `pool`. -/
def veilGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) (k : K) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (pool : List (MCell w)) : Nat :=
  veilX hash h codes (onHist V) k (init p) [] [] [] Watch.start State.start [] P pool
    (fun _ => none)

/-- The same game with a uniform round hash key and a pool of `p` shared masks. -/
def veilSum (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) : Nat :=
  mass keys fun k => cellsSum (mconc w) (start p) fun pool =>
    veilGame hash h codes V k p P pool

/-- Exact equality of counts from the start of the game: a pool of shared masks, no attempts in
flight. Conditions: in every sending the strategy reads at most `m` channels; the verdict `V`
does not depend on the round observations in the log. The hash, the hash key, and the texts are
arbitrary. -/
theorem veil_start (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool)
    (blind : ∀ st hist, V st hist = V (strip st) hist) (k : K) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) (pool : List (MCell w))
    (ok : Common pool) :
    mass (tapes (advs (((d + v) + c) + (w + w)) w m) e) (fun αs =>
        flyQ hash (game h codes V pool.length (lift (fun _ => none) αs P)) k pool
          (noFlights _ _ _)) =
      (2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
        (roundSize (((d + v) + c) + (w + w)) m)^r *
        veilGame hash h codes V k pool.length P pool :=
  veil_exact hash h codes (onHist V) (fun _ _ _ _ st hist => blind st hist) k P (fun _ => none)
    (init pool.length) [] [] [] Watch.start State.start [] pool (noFlights _ _ _)
    (fun _ => none) inc (synced_init pool ok) (coupled_none hash k)

/-- The sums over the initial pool of `p` shared masks are equal if the counts are equal at
every pool of `p` shared masks. -/
theorem start_congr (F G : List (MCell w) → Nat) : ∀ (p : Nat) (pre : List (MCell w)),
    Common pre → (∀ pool, Common pool → pool.length = pre.length + p → F pool = G pool) →
    cellsSum (mconc w) (start p) (fun cells => F (pre ++ cells)) =
      cellsSum (mconc w) (start p) (fun cells => G (pre ++ cells))
  | 0, pre, okp, hz => by
    show F (pre ++ []) = G (pre ++ [])
    rw [List.append_nil]
    exact hz pre okp rfl
  | p+1, pre, okp, hz => by
    show mass ((words w).map fun x => (some x, some x)) (fun cell =>
        cellsSum (mconc w) (start p) (fun cells => F (pre ++ cell :: cells))) =
      mass ((words w).map fun x => (some x, some x)) (fun cell =>
        cellsSum (mconc w) (start p) (fun cells => G (pre ++ cell :: cells)))
    rw [mass_map, mass_map]
    apply mass_congr
    intro x
    have eF : ∀ cells : List (MCell w),
        F (pre ++ (some x, some x) :: cells) = F ((pre ++ [(some x, some x)]) ++ cells) := by
      intro cells
      rw [List.append_assoc]
      rfl
    have eG : ∀ cells : List (MCell w),
        G (pre ++ (some x, some x) :: cells) = G ((pre ++ [(some x, some x)]) ++ cells) := by
      intro cells
      rw [List.append_assoc]
      rfl
    rw [cellsSum_congr _ _ eF, cellsSum_congr _ _ eG]
    refine start_congr F G p (pre ++ [(some x, some x)])
      (common_append _ _ okp ⟨⟨x, rfl⟩, trivial⟩) ?_
    intro pool okc hl
    refine hz pool okc ?_
    rw [hl, List.length_append]
    show pre.length + 1 + p = pre.length + (p + 1)
    omega

/-- Exact equality of counts with a uniform round hash key and a pool of `p` shared masks. -/
theorem veil_sum_exact (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (V : State d v w c m → List (BitVec d) → Bool)
    (blind : ∀ st hist, V st hist = V (strip st) hist) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) :
    mass (tapes (advs (((d + v) + c) + (w + w)) w m) e) (fun αs =>
        qSum keys hash (start p) (game h codes V p (lift (fun _ => none) αs P))) =
      (2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
        (roundSize (((d + v) + c) + (w + w)) m)^r * veilSum keys hash h codes V p P := by
  unfold qSum veilSum
  rw [mass_swap, ← mass_scale_left]
  apply mass_congr
  intro k
  rw [← cellsSum_mass, ← cellsSum_scale_left]
  refine start_congr
    (fun pool => mass (tapes (advs (((d + v) + c) + (w + w)) w m) e) (fun αs =>
      flyQ hash (game h codes V p (lift (fun _ => none) αs P)) k pool (noFlights _ _ _)))
    (fun pool => (2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
      (roundSize (((d + v) + c) + (w + w)) m)^r * veilGame hash h codes V k p P pool)
    p [] trivial ?_
  intro pool okc hl
  have hp : pool.length = p := by
    rw [hl]
    exact Nat.zero_add p
  subst hp
  exact veil_start hash h codes V blind k P inc pool okc

/-! ## Bound -/

/-- Bound on the failure probability when the adversary reads the attempt in flight. One session
with a ready shared secret of `p` shared masks. The attempt's tag is split over the channels
together with the key. The round hash is an exactly XOR-universal family, the data-tag hash is a
family with bound `bound`; the hash keys, the pool of masks, and the randomness of the attempts
are uniform and independent. The strategy `P` is arbitrary and in every sending reads at most `m`
channels out of `m + 1`; it receives what it read at once and uses it arbitrarily: for early
answers, for its own sendings to Bob, for the order of steps, and for the edits at delivery.
The failure event is the same as in `Await.await_bound`: the receiver output a list of records
that is not a prefix of the stream `files`; or a bad outcome of the game occurred; or the string
brought to Alice before the attempt was delivered to Bob matched her confirmation string. The
fraction of variants with this event is at most
`r · bound / dkeys.length + 4r · (1 / 2^(8·size+v+c+2w) + share / keys.length) + q / 2^c` --
the same quantity as in `Await.await_bound` for the game without reading in flight and with an
open tag: with the tag split over the channels, reading in flight does not increase the bound.
Here `r` is the bound on the number of deliveries of attempts to Bob and of the adversary's own
sendings on each path, `q` is the bound on the number of early answers, and `e` is the bound on the
number of sendings that take place (it does not enter the bound). Conditions on the inputs: the
stream satisfies `Fits`; `dkeys.length ≤ bound · 2^v`. The inequality is written in counts; the
fraction is obtained by dividing both sides by `2^c · (|keys| · 2^L)^r · (2^(8·size+v+c))^r ·
(2^w · roundSize)^e · roundSize^r · |dkeys| · |keys| · cellsSize · veilSize^e`, where
`L = 8·size+v+c+2w`. That `|keys| · cellsSize · veilSize^e` is the full count of the game for
every key of the data hash is proved separately (`veil_total_sum`). In dividing the right-hand
side, the equality `(2^L)^(m+1) · (2^w)^(m+1) · roundSize = 2^w · roundSize · veilSize` is
used. The bound refers to the model; the model and the assumptions are listed in the module
header. -/
theorem veil_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec (8 * size) → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (files : List (List (List (BitVec 8)))) (fits : Fits size files) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * size) v w c m e r q) (incomplete : P.Incomplete) :
    2^c * ((keys.length * 2^(((8 * size + v) + c) + (w + w)))^r * (2^((8 * size + v) + c))^r *
        ((2^w * roundSize (((8 * size + v) + c) + (w + w)) m)^e *
          (roundSize (((8 * size + v) + c) + (w + w)) m)^r *
          mass dkeys (fun kd => veilSum keys hash (dhash kd) (codes size files)
            (failV size files) p P))) ≤
      ((2^(((8 * size + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
        (2^c * ((roundSize (((8 * size + v) + c) + (w + w)) m)^e *
          ((keys.length * 2^(((8 * size + v) + c) + (w + w)))^r *
              (keys.length * (cellsSize (mconc w) (start p) *
                (r * bound * vol (8 * size) v w c m r))) +
            dkeys.length *
              (cellsSize (mconc w) (start p) * slack keys share ((8 * size + v) + c) w m r))) +
          (keys.length * 2^(((8 * size + v) + c) + (w + w)))^r * (2^((8 * size + v) + c))^r *
            (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
              (q * (roundSize (((8 * size + v) + c) + (w + w)) m)^(e + r)))))) := by
  have summed := mass_mono (tapes (advs (((8 * size + v) + c) + (w + w)) w m) e)
    (fun αs => await_bound xu axu big files fits p (lift (fun _ => none) αs P)
      (lift_incomplete P _ αs tabOk_none incomplete))
  rw [mass_const, WC.tapes_length, advs_length, mass_scale_left, mass_scale_left, mass_swap,
    mass_congr _ (fun kd => veil_sum_exact keys hash (dhash kd) (codes size files)
      (failV size files) (fun _ _ => rfl) p P incomplete), mass_scale_left] at summed
  exact summed

end Bound

/-! ## What is observed in flight does not depend on the round key -/

section View

open Multipath (maskCount partial_view_perfect_secrecy)

variable {K : Type} {L w m : Nat}

/-- The number of variants of the randomness of a closed attempt (key-splitting masks and
tag-splitting masks) for which an adversary with access `taps` sees in flight exactly `o1` in
the key packets and `o2` in the tag packets, if the round key equals `key` and the tag equals
`t`. -/
def flightCount (taps : Tape Bool (m+1)) (key : BitVec L) (t : BitVec w)
    (o1 : Tape (Option (BitVec L)) (m+1)) (o2 : Tape (Option (BitVec w)) (m+1)) : Nat :=
  mass (tapes (words L) m) fun masks => mass (tapes (words w) m) fun sm =>
    if observe taps (split key masks) = o1 ∧ observe taps (split t sm) = o2 then 1 else 0

/-- The number of variants for a pair of observations is the product of the numbers of variants
for each observation: the key-splitting masks and the tag-splitting masks are chosen
independently. -/
theorem flight_count (taps : Tape Bool (m+1)) (key : BitVec L) (t : BitVec w)
    (o1 : Tape (Option (BitVec L)) (m+1)) (o2 : Tape (Option (BitVec w)) (m+1)) :
    flightCount taps key t o1 o2 = maskCount taps key o1 * maskCount taps t o2 := by
  unfold flightCount maskCount
  rw [countP_eq_mass, countP_eq_mass, ← mass_scale]
  apply mass_congr
  intro masks
  by_cases h1 : observe taps (split key masks) = o1
  · rw [ite_eq_left (decide_eq_true h1), Nat.one_mul]
    apply mass_congr
    intro sm
    by_cases h2 : observe taps (split t sm) = o2
    · rw [ite_eq_left (And.intro h1 h2), ite_eq_left (decide_eq_true h2)]
    · rw [ite_eq_right (fun hh : _ ∧ _ => h2 hh.2),
        ite_eq_right (fun hd => h2 (of_decide_eq_true hd))]
  · rw [ite_eq_right (fun hd => h1 (of_decide_eq_true hd)), Nat.zero_mul,
      mass_congr _ (fun sm => ite_eq_right (fun hh : _ ∧ _ => h1 hh.1)), mass_const,
      Nat.mul_zero]

/-- What is observed in flight does not depend on the round key (counting form). The adversary
reads at most `m` channels out of `m + 1`, is computationally unbounded, and knows the hash key
`k` and the mask `a`. Then for any two round keys and any observation (key packets and tag
packets on the read channels) the number of variants of the attempt's randomness that give this
observation is the same. For uniform randomness independent of the key, what is read in flight
does not change the distribution of the round key, whatever it is. The statement does not
describe edits in flight: for them see the theorem `veil_exact` and the bound `veil_bound`. -/
theorem flight_view_secrecy (hash : K → BitVec L → BitVec w) (k : K) (a : BitVec w)
    (taps : Tape Bool (m+1)) (incomplete : tapped taps ≤ m) (key key' : BitVec L)
    (o1 : Tape (Option (BitVec L)) (m+1)) (o2 : Tape (Option (BitVec w)) (m+1)) :
    flightCount taps key (tag (hash k) a key) o1 o2 =
      flightCount taps key' (tag (hash k) a key') o1 o2 := by
  rw [flight_count, flight_count, partial_view_perfect_secrecy taps incomplete key key' o1,
    partial_view_perfect_secrecy taps incomplete (tag (hash k) a key) (tag (hash k) a key') o2]

end View

/-! ## A run without interference -/

section Clear

variable {K : Type} {g w m : Nat}

/-- The attack leaves Bob with Alice's key and tag: whatever the adversary reads, Bob assembles
Alice's key and gets her tag. -/
def Clear (hash : K → BitVec (g + (w + w)) → BitVec w) (A : Attack (g + (w + w)) m w) (k : K) :
    Prop :=
  ∀ (x : BitVec w) (key : BitVec (g + (w + w))) (masks : Tape (BitVec (g + (w + w))) m),
    bobKey hash A k x key masks = key ∧ (received hash A k x key masks).2 = tag (hash k) x key

/-- Under an attack that leaves Bob with Alice's key and tag, under a shared mask Bob accepts the
round and assembles Alice's key. -/
theorem clear_try (hash : K → BitVec (g + (w + w)) → BitVec w) (A : Attack (g + (w + w)) m w)
    (k : K) (cl : Clear hash A k) (x : BitVec w) (key : BitVec (g + (w + w)))
    (masks : Tape (BitVec (g + (w + w))) m) :
    tryView hash A k x (some x) key masks =
        (observe A.taps (split key masks), tag (hash k) x key, true) ∧
      theirKey hash A k x (some x) key masks = key := by
  have acc : bobAccepts hash A k x (some x) key masks = true := by
    show decide (tag (hash k) x (bobKey hash A k x key masks) =
      (received hash A k x key masks).2) = true
    rw [(cl x key masks).1, (cl x key masks).2]
    exact decide_eq_true rfl
  refine ⟨?_, ?_⟩
  · show (observe A.taps (split key masks), tag (hash k) x key,
      bobAccepts hash A k x (some x) key masks) = _
    rw [acc]
  · show (if bobAccepts hash A k x (some x) key masks then bobKey hash A k x key masks
      else key) = key
    rw [acc, (cl x key masks).1]
    rfl

/-- An attempt under a shared mask with an attack that leaves Bob with Alice's key and tag: if
the count after it is zero for every round key and every splitting mask, it is zero together
with it. -/
theorem clear_zero (hash : K → BitVec (g + (w + w)) → BitVec w) (A : Attack (g + (w + w)) m w)
    {r : Nat} (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r) (idle : Exp g w m r)
    (k : K) (cl : Clear hash A k) (pre post : List (MCell w)) (x : BitVec w)
    (zero : ∀ (key : BitVec (g + (w + w))) (masks : Tape (BitVec (g + (w + w))) m),
      realX hash
        (next (observe A.taps (split key masks), tag (hash k) x key, true) (outOf key)
          (outOf key)) k
        (grown (pre ++ (none, none) :: post)
          (ack (observe A.taps (split key masks), tag (hash k) x key, true) (outOf key)
            (outOf key)) true key key) = 0) :
    realX hash (.round pre.length A ack next idle) k (pre ++ (some x, some x) :: post) = 0 := by
  show tryRound _ _ hash A k
    (modifyAt takeRound (none, none) pre.length (pre ++ (some x, some x) :: post)).1
    (modifyAt takeRound (none, none) pre.length (pre ++ (some x, some x) :: post)).2 = 0
  rw [Confirm.Loss.modifyAt_append]
  show mass (words (g + (w + w))) (fun key => mass (tapes (words (g + (w + w))) m)
    (fun masks => afterR ack (fun v a b ps => realX hash (next v a b) k ps)
      (pre ++ (none, none) :: post)
      (tryView hash A k x (some x) key masks) key
      (theirKey hash A k x (some x) key masks))) = 0
  have each : ∀ (key : BitVec (g + (w + w))) (masks : Tape (BitVec (g + (w + w))) m),
      afterR ack (fun v a b ps => realX hash (next v a b) k ps)
        (pre ++ (none, none) :: post)
        (tryView hash A k x (some x) key masks) key
        (theirKey hash A k x (some x) key masks) = 0 := by
    intro key masks
    rw [(clear_try hash A k cl x key masks).1, (clear_try hash A k cl x key masks).2]
    exact zero key masks
  rw [mass_congr _ (fun key => mass_congr _ (fun masks => each key masks)),
    mass_congr _ (fun _ => mass_const _ 0), mass_const, Nat.mul_zero, Nat.mul_zero]

/-- A tuple of edits that changes nothing leaves the packets as they were. -/
theorem deliver_same {L : Nat} : ∀ {n : Nat} (P : Tape (BitVec L) n),
    AuthRound.deliver (untouched L n) P = P
  | _, .nil => rfl
  | _, .cons p P => by
    show Tape.cons (p ^^^ 0) (AuthRound.deliver (untouched L _) P) = Tape.cons p P
    rw [xor_zero_r, deliver_same P]

/-- The translated attack without edits leaves Bob with Alice's key and tag, for every guess. -/
theorem veil_clear (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (taps : Tape Bool (m+1)) (α : Adv (g + (w + w)) w m) (open_ : tapped taps ≤ m) :
    Clear hash (veilAttack taps α (untouched (g + (w + w)) (m+1)) (untouched w (m+1))) k := by
  intro x key masks
  refine ⟨?_, ?_⟩
  · refine Eq.trans (veil_bobKey hash k taps α ⟨x, key, masks⟩ _ _) ?_
    rw [deliver_same]
    exact veil_key hash k taps α ⟨x, key, masks⟩ open_
  · show combine (AuthRound.deliver (untouched w (m+1))
      (bump taps (tag (hash k) x key ^^^ combine α.2) α.2)) = tag (hash k) x key
    rw [deliver_same, combine_bump taps _ _ (Nat.lt_succ_of_le open_)]
    exact xor_back _ _

end Clear

section Example

open Retry.Await (game plain_zero)
open Retry.LateAck (exactV exact_clean one_published sealed_zero)

variable {K : Type} {size v w c m : Nat}

/-- An attempt with an attack that leaves Bob with Alice's key and tag, in the game with a
private history: Bob accepts it, Alice receives the confirmation, the pieces of the parties are
equal. -/
theorem clear_attempt_zero {d : Nat}
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (V : State d v w c m → List (BitVec d) → Bool)
    (A : Attack (((d + v) + c) + (w + w)) m w) {r : Nat} (s : State d v w c m)
    (hist : List (BitVec d))
    (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool → Plan d v w c m r)
    (idle : Plan d v w c m r) (k : K) (cl : Clear hash A k) (pre post : List (MCell w))
    (x : BitVec w)
    (zero : ∀ (o : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1)) (t : BitVec w)
      (key : BitVec (((d + v) + c) + (w + w))),
      realX hash (pcompile h V
        (s.grow toBob pre.length ⟨(o, t, true), some (confOf (outOf key)), true⟩
          (chunkOf (outOf key)) (chunkOf (outOf key))) hist
        (next (o, t, true) (some (confOf (outOf key))) true)) k
        (grown (pre ++ (none, none) :: post) true true key key) = 0) :
    realX hash (pcompile h V s hist
      (.attempt pre.length A (fun _ rp => rp) next idle)) k
      (pre ++ (some x, some x) :: post) = 0 := by
  refine clear_zero hash A _ _ _ k cl pre post x ?_
  intro key masks
  show realX hash (pcompile h V
      (s.grow toBob pre.length ⟨(observe A.taps (split key masks), tag (hash k) x key, true),
        some (confOf (outOf key)),
        ackOf (fun _ rp => rp) (observe A.taps (split key masks), tag (hash k) x key, true)
          (outOf key) (outOf key)⟩ (chunkOf (outOf key)) (chunkOf (outOf key))) hist
      (next (observe A.taps (split key masks), tag (hash k) x key, true)
        (some (confOf (outOf key)))
        (ackOf (fun _ rp => rp) (observe A.taps (split key masks), tag (hash k) x key, true)
          (outOf key) (outOf key)))) k
      (grown (pre ++ (none, none) :: post)
        (ackOf (fun _ rp => rp) (observe A.taps (split key masks), tag (hash k) x key, true)
          (outOf key) (outOf key)) true key key) = 0
  rw [ack_honest]
  exact zero _ _ key

/-- A run without edits with reading in flight. At the start there is one shared mask. Alice
sends an attempt under mask 0; the adversary reads the channels `taps` in flight (key packets and
tag packets) and changes nothing. The attempt is delivered, Bob accepts, Alice receives the
answer; block 0 is sealed under piece 0, and the packet is delivered to the receiver. -/
def readRun (size : Nat) (taps : Tape Bool (m+1)) : VPlan (8 * size) v w c m 1 1 0 :=
  .start 0 taps (fun _ _ => .land 0 (untouched _ (m+1)) (untouched w (m+1)) (fun _ rp => rp)
    (fun _ _ => .confirm 0 (fun _ => .send 0 0 (fun p => .deliver 0 p (fun _ => .done))))
    .done) .done

/-- The constant factor of the equality of counts is positive. -/
theorem scale_pos (L w m e r : Nat) :
    0 < (2^w * roundSize L m)^e * (roundSize L m)^r :=
  Nat.mul_pos
    (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos w)
      (Nat.mul_pos (Nat.two_pow_pos L) (Nat.pow_pos (Nat.two_pow_pos L)))))
    (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos L) (Nat.pow_pos (Nat.two_pow_pos L))))

/-- Reading in flight does not hinder operation. A record consisting of one piece `c0`; at the
start there is one shared mask. In the run `readRun`, for any round hash, hash key, data-tag
hash, attempt randomness, and any set of channels read in flight of at most `m`, if the record
fits into a block, there is not a single variant in which the receiver output anything other
than exactly the one record `c0`, or in which a bad outcome occurred. The total number of
variants in this game is `veilSize` (`veil_total`), so the record is delivered exactly in all
of them. -/
theorem read_publishes (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (open_ : tapped taps ≤ m)
    (c0 : List (BitVec 8)) (fit : c0.length + 6 ≤ size) (short : c0.length < 32768) (k : K)
    (a0 : BitVec w) :
    veilGame hash h (codes size [[c0]]) (exactV size [c0]) k 1 (readRun size taps)
      [(some a0, some a0)] = 0 := by
  have each : ∀ αs : Tape (Adv (((8 * size + v) + c) + (w + w)) w m) 1,
      flyQ hash (game h (codes size [[c0]]) (exactV size [c0]) 1
        (lift (fun _ => none) αs (readRun size taps))) k [(some a0, some a0)]
        (noFlights _ _ _) = 0 := by
    intro αs
    cases αs with
    | cons α rest =>
      cases rest
      apply plain_zero
      refine clear_attempt_zero hash h _
        (veilAttack taps α (untouched _ (m+1)) (untouched w (m+1))) State.start [] _ _ k
        (veil_clear hash k taps α open_) [] _ a0 ?_
      intro o t key
      refine sealed_zero hash h _ k _ (code size ⟨0, true, c0⟩) (chunkOf (outOf key)) [] _ false
        _ [] _ ?_
      show (if exactV size [c0] ⟨_, false, _⟩ [code size ⟨0, true, c0⟩] then 1 else 0) * _ = 0
      rw [exact_clean size [c0] _ _ _ (one_published size c0 fit short)]
      exact Nat.zero_mul _
  have ex : mass (tapes (advs (((8 * size + v) + c) + (w + w)) w m) 1) (fun αs =>
        flyQ hash (game h (codes size [[c0]]) (exactV size [c0]) 1
          (lift (fun _ => none) αs (readRun size taps))) k [(some a0, some a0)]
          (noFlights _ _ _)) =
      (2^w * roundSize (((8 * size + v) + c) + (w + w)) m)^1 *
        (roundSize (((8 * size + v) + c) + (w + w)) m)^1 *
        veilGame hash h (codes size [[c0]]) (exactV size [c0]) k 1 (readRun size taps)
          [(some a0, some a0)] :=
    veil_start hash h (codes size [[c0]]) (exactV size [c0]) (fun _ _ => rfl) k
      (readRun size taps) ⟨open_, fun _ _ => ⟨fun _ _ _ _ _ => trivial, trivial⟩, trivial⟩
      [(some a0, some a0)] ⟨⟨a0, rfl⟩, trivial⟩
  rw [mass_congr _ each, mass_const, Nat.mul_zero] at ex
  cases Nat.mul_eq_zero.mp ex.symm with
  | inl hC => exact absurd hC (Nat.ne_of_gt (scale_pos _ w m 1 1))
  | inr hz => exact hz

end Example

/-! ## Completeness of the count -/

section Total

open Retry.Await (game)
open Confirm.Loss (cellsSum_const)
open Retry.Defer (fsum_const)

variable {K : Type} {g w m : Nat}

/-- All verdicts of the tree are "yes": both at the leaves and in the case of an adversary's own
sending accepted by Bob. -/
def Full : {e r q : Nat} → QExp g w m e r q → Prop
  | _, _, _, .leaf b => b = true
  | _, _, _, .emit _ next => Full next
  | _, _, _, .deliver _ _ _ next idle => (∀ v a b, Full (next v a b)) ∧ Full idle
  | _, _, _, .solo _ _ _ caught next => caught = true ∧ Full next
  | _, _, _, .probe _ _ next => Full next

/-- A continuation with a constant count gives that count. -/
theorem afterR_const (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (cont : View (g + (w + w)) m w → BitVec g → BitVec g → List (MCell w) → Nat) (n : Nat)
    (hc : ∀ v a b ps, cont v a b ps = n) (rest : List (MCell w)) (v : View (g + (w + w)) m w)
    (y z : BitVec (g + (w + w))) : afterR ack cont rest v y z = n :=
  hc _ _ _ _

/-- Completeness of the count of the game `Probe.flyQ`. If all verdicts of the tree are "yes",
the count equals the number of all variants, `roundSize^(e + r)`, for any hash, hash key, pool
of masks, and attempts in flight. No branch of the game loses variants: a step without
randomness multiplies the count by the number of variants of one attempt, and a stop by the
number of variants of the remaining steps. -/
theorem flyQ_full (hash : K → BitVec (g + (w + w)) → BitVec w) :
    ∀ {e r q : Nat} (D : QExp g w m e r q) (k : K) (pool : List (MCell w))
      (fl : Flights g w m), Full D →
      flyQ hash D k pool fl = (roundSize (g + (w + w)) m)^(e + r)
  | _, _, _, .leaf b, _, _, _, full => by
    show (if b then 1 else 0) * _ = _
    rw [show b = true from full]
    exact Nat.one_mul _
  | _, r, _, .emit (e := e) i next, k, pool, fl, full => by
    show Defer.tryEmit _ _ (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2 = _
    cases (modifyAt takeA none i pool).1 with
    | none =>
      show roundSize _ m * flyQ hash next k pool fl = _
      rw [flyQ_full hash next k pool fl full, pow_emit]
    | some a =>
      show fsum _ m (fun key masks => flyQ hash next k _ _) = _
      rw [fsum_congr (fun key masks => flyQ_full hash next k _ _ full), fsum_const, pow_emit]
  | e, _, _, .deliver (r := r) i attack ack next idle, k, pool, fl, full => by
    show Defer.flyStep _ _ (fl i) = _
    cases fl i with
    | some f =>
      show roundSize _ m * afterR ack
        (fun v a b ps => flyQ hash (next v a b) k ps (Defer.upd fl i none)) _ _ _ _ = _
      rw [afterR_const ack _ ((roundSize (g + (w + w)) m)^(e + r))
        (fun v a b ps => flyQ_full hash (next v a b) k ps _ (full.1 v a b)), pow_land]
    | none =>
      show tryRound _ _ hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 = _
      cases (modifyAt takeRound (none, none) i pool).1 with
      | mk oa ob =>
        cases oa with
        | none =>
          show roundSize _ m * flyQ hash idle k _ fl = _
          rw [flyQ_full hash idle k _ fl full.2, pow_land]
        | some a =>
          show fsum _ m (fun key masks => afterR ack
            (fun v a b ps => flyQ hash (next v a b) k ps fl) _ _ key _) = _
          rw [fsum_congr (fun key masks => afterR_const ack _
            ((roundSize (g + (w + w)) m)^(e + r))
            (fun v a b ps => flyQ_full hash (next v a b) k ps _ (full.1 v a b)) _ _ key _),
            fsum_const, pow_land]
  | e, _, _, .solo (r := r) i key tg caught next, k, pool, fl, full => by
    show trySolo _ _ (hash k) key tg (modifyAt takeSolo none i pool).1
      (modifyAt takeSolo none i pool).2 = _
    have hn : roundSize (g + (w + w)) m *
        flyQ hash next k (modifyAt takeSolo none i pool).2 fl =
        (roundSize (g + (w + w)) m)^(e + (r+1)) := by
      rw [flyQ_full hash next k _ fl full.2, pow_land]
    cases (modifyAt takeSolo none i pool).1 with
    | none => exact hn
    | some b =>
      show (if tag (hash k) b key = tg then (if caught then 1 else 0) * _ else _) = _
      by_cases ht : tag (hash k) b key = tg
      · rw [ite_eq_left ht, show caught = true from full.1]
        exact Nat.one_mul _
      · rw [ite_eq_right ht]
        exact hn
  | _, _, _, .probe i test next, k, pool, fl, full => by
    show Defer.flyStep _ _ (fl i) = _
    have hn := flyQ_full hash next k pool fl full
    cases fl i with
    | none => exact hn
    | some f =>
      show (if test (outOf f.key) = true then _ else flyQ hash next k pool fl) = _
      by_cases ht : test (outOf f.key) = true
      · rw [ite_eq_left ht]
      · rw [ite_eq_right ht]
        exact hn

end Total

section TotalGame

open Retry.Await (game)
open Confirm.Loss (cellsSum_const)

variable {K : Type} {d v w c m : Nat}

/-- In the `Await` game with the verdict "always yes" all verdicts of the tree are "yes". -/
theorem full_flyT (h : BitVec d → BitVec v) (codes : List (BitVec d)) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)),
      Full (flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g st hist P)
  | _, _, _, .done, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist => by
    show Full (feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g st hist (next (0, 0))
        else
          flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      (flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g st hist (next (0, 0))))
    cases codes[j]? with
    | none => exact full_flyT h codes (next (0, 0)) s mm air lost g st hist
    | some x =>
      show Full (if !holdsA s n && aliceSends toBob s n then
          flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g st hist (next (0, 0))
        else
          flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      split
      · exact full_flyT h codes (next (0, 0)) s mm air lost g st hist
      · exact full_flyT h codes (next _) s mm air lost g _ hist
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist =>
    full_flyT h codes (next _) s mm air lost g _ _
  | _, _, _, .start i next refused, s, mm, air, lost, g, st, hist => by
    show Full (if mayStart s air i then
        QExp.emit i (flyT h codes (fun _ _ _ _ _ _ => true) s mm (i :: air) lost g st hist next)
      else flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g st hist refused)
    split
    · exact full_flyT h codes next s mm (i :: air) lost g st hist
    · exact full_flyT h codes refused s mm air lost g st hist
  | _, _, _, .land i attack echo next absent, s, mm, air, lost, g, st, hist => by
    show Full (if inAir s air i then
        QExp.deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => flyT h codes (fun _ _ _ _ _ _ => true) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
          (QExp.leaf true)
      else flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g st hist absent)
    split
    · exact ⟨fun vw a b => full_flyT h codes (next _ _) _ _ _ _ _ _ hist, rfl⟩
    · exact full_flyT h codes absent s mm air lost g st hist
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist => by
    show Full (if awaits air lost i then
        QExp.probe i (confTest z)
          (flyT h codes (fun _ _ _ _ _ _ => true) s mm air (i :: lost) g st hist next)
      else QExp.probe i (fun _ => false)
        (flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g st hist next))
    split
    · exact full_flyT h codes next s mm air (i :: lost) g st hist
    · exact full_flyT h codes next s mm air lost g st hist
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist => by
    show Full (feed (memoFind i mm)
      (fun ok => flyT h codes (fun _ _ _ _ _ _ => true) (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
      (flyT h codes (fun _ _ _ _ _ _ => true) s mm air lost g st hist (next false)))
    cases memoFind i mm with
    | none => exact full_flyT h codes (next false) s mm air lost g st hist
    | some ok => exact full_flyT h codes (next _) _ mm air lost _ st hist
  | _, _, _, .restartA next, s, mm, air, _, g, st, hist =>
    full_flyT h codes next _ mm air air g st hist
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist =>
    full_flyT h codes next _ mm air lost g st hist
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist =>
    ⟨rfl, full_flyT h codes next _ mm air lost g st hist⟩

/-- Full count of the `Await` game: for the verdict "always yes" the count equals
`roundSize^(e + r)` for any strategy, hashes, hash key, and pool of masks. This is the
denominator of the fractions in the bounds of `Await.lean`. -/
theorem await_total (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p : Nat) {e r q : Nat}
    (P : TPlan d v w c m e r q) (k : K) (pool : List (MCell w)) :
    flyQ hash (game h codes (fun _ _ => true) p P) k pool (noFlights _ _ _) =
      (roundSize (((d + v) + c) + (w + w)) m)^(e + r) :=
  flyQ_full hash _ k pool _ (full_flyT h codes P _ _ _ _ _ _ _)

/-- Full count of the game with reading in flight. For the verdict "always yes" the count equals
the number of all variants of the randomness, `veilSize^e`, for any hash, hash key, and texts,
for a pool of shared masks and a strategy that in every sending reads at most `m` channels. So
the branches of the game `veilX` with zero count (a sending with no mask in the pool, a delivery
without a closed attempt) occur in no variant of such a game, and `veilSize^e` is the
denominator of the fractions. -/
theorem veil_total (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (k : K) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) (pool : List (MCell w))
    (ok : Common pool) :
    veilGame hash h codes (fun _ _ => true) k pool.length P pool =
      (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  have ex := veil_start hash h codes (fun _ _ => true) (fun _ _ => rfl) k P inc pool ok
  rw [mass_congr _ (fun αs => await_total hash h codes pool.length
    (lift (fun _ => none) αs P) k pool), mass_const, WC.tapes_length, advs_length,
    hit_count] at ex
  exact (Nat.eq_of_mul_eq_mul_left (scale_pos _ w m e r) ex).symm

/-- Full count with a uniform round hash key and a pool of `p` shared masks: the number of keys
times the number of pools times `veilSize^e`. -/
theorem veil_total_sum (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q)
    (inc : P.Incomplete) :
    veilSum keys hash h codes (fun _ _ => true) p P =
      keys.length * (cellsSize (mconc w) (start p) *
        (veilSize (((d + v) + c) + (w + w)) w m)^e) := by
  unfold veilSum
  rw [← mass_const keys]
  apply mass_congr
  intro k
  rw [← cellsSum_const (mconc w) (start p)]
  refine start_congr (fun pool => veilGame hash h codes (fun _ _ => true) k p P pool)
    (fun _ => (veilSize (((d + v) + c) + (w + w)) w m)^e) p [] trivial ?_
  intro pool okc hl
  have hp : pool.length = p := by
    rw [hl]
    exact Nat.zero_add p
  subst hp
  exact veil_total hash h codes k P inc pool okc

end TotalGame

/-! ## Toeplitz profile -/

section Profile

variable {s v w c m : Nat}

/-- Bound on the failure probability for the Toeplitz profile when the adversary reads the
attempt in flight. A block of `s + 1` bytes, a data tag of `v` bits, a round tag of `w + 1`
bits, a confirmation string of `c` bits; both hashes are Toeplitz, the keys are uniform and
unknown to the adversary; at the start there are `p` shared masks; the attempt's tag is split
over the channels together with the key. For any stream `files` with the condition `Fits` and
any strategy `P` that in every sending reads at most `m` channels out of `m + 1`, the fraction
of variants with the failure event (the receiver output a list of records that is not a prefix
of the stream; or a bad outcome of the game occurred; or an early answer matched Alice's
confirmation string) is at most
`r / 2^v + 4r · (1 / 2^(8(s+1)+v+c+2(w+1)) + 1 / 2^(w+1)) + q / 2^c`. For the parameters of the
profile `IC-PILOT-3` (`s + 1 = 1024`, `v = c = w + 1 = 64`) this is
`5r / 2^64 + r / 2^8446 + q / 2^64`, which is at most `6(r + q) / 2^64` (`Await.pilot_early`).
The normalization of the count is as in `veil_bound`. This is a bound for the model, not for the
code of the bench. -/
theorem toeplitz_veil (files : List (List (List (BitVec 8)))) (fits : Fits (s+1) files)
    (p : Nat) {e r q : Nat} (P : VPlan (8 * (s+1)) v (w+1) c m e r q)
    (incomplete : P.Incomplete) :
    2^c * (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^((8 * (s+1) + v) + c))^r *
        ((2^(w+1) * roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
          (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^r *
          mass (pubDataKeys s v) (fun kd => veilSum (pubKeys s v w c) (Toeplitz.hash (w+1))
            (Toeplitz.hash v kd) (codes (s+1) files) (failV (s+1) files) p P))) ≤
      ((2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^(m+1) * (2^(w+1))^(m+1))^e *
        (2^c * ((roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
          (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
              ((pubKeys s v w c).length * (cellsSize (mconc (w+1)) (start p) *
                (r * 2^(8 * s + 7) * vol (8 * (s+1)) v (w+1) c m r))) +
            (pubDataKeys s v).length * (cellsSize (mconc (w+1)) (start p) *
              slack (pubKeys s v w c) (2^(pubBits s v w c)) ((8 * (s+1) + v) + c) (w+1) m r))) +
          ((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
            (2^((8 * (s+1) + v) + c))^r *
            ((pubDataKeys s v).length * ((pubKeys s v w c).length *
              (cellsSize (mconc (w+1)) (start p) *
                (q * (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^(e + r)))))) :=
  veil_bound (Toeplitz.exact_xu (w+1) (pubBits s v w c)) (Toeplitz.axu v (8 * s + 7))
    (by rw [Toeplitz.lists_length, Nat.pow_add]; exact Nat.le_refl _) files fits p P incomplete

end Profile

/-! ## The sender's rule and the boundary of the assumption -/

section Rule

variable {K : Type} {d v w c m : Nat}

/-- A refusal to send changes nothing: if by the ledger the sending is impossible, the game for
the step `start` is the game for the branch `refused` with the same state, pool, and attempts in
flight. The adversary has named the channels to read, but received no shares. It does observe the
refusal itself: the game goes along a separate continuation. -/
theorem veil_refused (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    (k : K) (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) {e r q : Nat} (i : Nat) (taps : Tape Bool (m+1))
    (next : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1) →
      Tape (Option (BitVec w)) (m+1) → VPlan d v w c m e r q)
    (refused : VPlan d v w c m (e+1) r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (no : mayStart s air i = false) :
    veilX hash h codes W k s mm air lost g st hist (.start i taps next refused) pool fl =
      veilX hash h codes W k s mm air lost g st hist refused pool fl := by
  show (if mayStart s air i = true then _ else _) = _
  rw [no]
  rfl

end Rule

section Small

/-- The first packet seen. -/
def seenOne {L : Nat} : Tape (Option (BitVec L)) 1 → BitVec L
  | .cons (some x) _ => x
  | .cons none _ => 0

/-- The single channel is read in full in flight; the early answer is composed from what was
seen. -/
def spyRun : VPlan 0 0 1 1 0 1 0 1 :=
  .start 0 (.cons true .nil)
    (fun ko _ => .early 0 (confOf (d := 0) (v := 0) (outOf (seenOne ko))) .done) .done

/-- The channel is not read in flight; the early answer is a guess. -/
def blindRun (z : BitVec 1) : VPlan 0 0 1 1 0 1 0 1 :=
  .start 0 (.cons false .nil) (fun _ _ => .early 0 z .done) .done

/-- The definitions are non-empty, and an example that without the condition on the number of
channels read the bound does not hold. One channel (`m = 0`), `c = 1`, a constant hash, the
verdict itself never triggers, one shared mask at the start, no deliveries (`r = 0`). In the run
`spyRun` the single channel is read in flight (the condition `Incomplete` is violated), and the
early answer composed from what was seen matches Alice's string in all 8 variants of randomness
out of 8, whereas the term of the bound for one early answer is `1 / 2`. In the run `blindRun`
the channel is not read, and the early answer, a guess, matches in 4 variants out of 8 for each
of the two strings: this is `1 / 2^c`. The hash in the example is not an exactly XOR-universal
family: the example concerns the term `q / 2^c`, which does not depend on the hash. -/
theorem spy_counts :
    veilGame (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) [] (fun _ _ => false) () 1 spyRun [(some 0, some 0)] = 8 ∧
      veilGame (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) [] (fun _ _ => false) () 1 (blindRun 0) [(some 0, some 0)] = 4 ∧
      veilGame (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) [] (fun _ _ => false) () 1 (blindRun 1) [(some 0, some 0)] = 4 ∧
      (veilSize (((0 + 0) + 1) + (1 + 1)) 1 0)^1 = 8 := by
  decide

end Small

end Veil
end Retry
