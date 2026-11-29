import Veil

set_option autoImplicit false

/-!
# Secrecy of the content over the whole observed exchange (stage M26, statement T30)

`Veil.lean` bounds authenticity: the probability of a wrong publication. About content it has one
statement, and a narrow one: the shares of one attempt read in flight do not depend on the round
key. Here the buyer's question is posed for the whole game `Veil.veilX`. Can a computationally
unbounded adversary tell one stream of files from another by everything it sees and does in this
game during a session? The comparison of the game's observations with what the bench
(`pilot/link.py`) puts on the wire, and the boundary of the promise to the buyer, are not
recorded in Lean: they are in the matrix `pilot/TRANSITIONS.md` and in the hand-over
`docs/reviews/fable/2026-11-27-v5.1.md`.

## Two worlds

The profile, the number `p` of shared masks, the hashes, the adversary strategy `P` and its
bounds `e`, `r`, `q` are the same in both worlds. Only the streams differ: `codes0` and `codes1`.
The game `Veil.veilX` is played with each stream separately; neither equality of the logs nor
equality of their distributions is assumed.

The streams must have the same shape (`SameShape`): for each index a block is present either in
both or in neither; equal numbers of blocks suffice (`sameShape_of_length`). The number of blocks
in the game is open: the strategy asks the sender to seal the block with a given index, and a
record of the emitted packet appears in the log or does not. Instead of a missing packet the
strategy itself receives the packet `(0, 0)` and cannot tell it from a real packet with these
values; a test on the log can. That the same-shape condition cannot be dropped is proved for any
hashes (`shape_needed`); an example with small parameters is in `small_counts`.

The content of the blocks is arbitrary, including the block number, the end-of-record flag and
the body length: in the game they are part of the sealed text, and the receiver's answer to a
delivered packet is only the outcome of the tag check. On the bench wire the receiver also
reports the number of published records, and through it the record boundaries are visible; in
the game this number does not exist (section "What is not here"). The names of masks and pieces
and the order of steps are chosen by the strategy; they are the same in both worlds by
construction.

## What the distinguisher sees

The strategy `Veil.VPlan` receives during the game: whether the sending of an attempt took place
(the step `start` has two continuations); the key packets and tag shares from the channels read,
right after the sending; whether an attempt was in flight, whether Bob accepted it, and his
string (`land`); whether Alice issued a key on the delivered answer (`confirm`); every data
packet emitted by the sender (ciphertext and tag), and in place of a missing one the packet
`(0, 0)`; the outcome of the tag check of every packet delivered to the receiver (`deliver`). The
steps `early` (early answer) and `solo` (the adversary's own sending) report nothing to the
strategy: they have one continuation. The distinguisher is written in two ways.

* A test `T` on the game log (`seenV T`). The log contains: for each delivered attempt, whether
  Bob accepted it, his string, and whether Alice received the confirmation; each request to
  seal a block that reached the sender's step, together with the emitted packet (if there is
  no piece or its key is already spent, the record holds the packet `(0, 0)`); each packet
  delivered to the receiver and the outcome of the check. There is no record of a request in
  two cases: the stream has no block with that index; Alice seals under the piece, but by her ledger
  she has no key for the piece. The log has no round observations: `seenV` applies the test to
  the image under `strip`.
* The leaf `say N b`: the last step of the strategy announces a bit, and the test `heard N`
  reads it (`say_heard`). A tree with such leaves is an arbitrary function of what the strategy
  received, including what is absent from the log: what was read in flight, refusals to send,
  outcomes of `confirm`.

The second form is a special case of the first: `heard N` is a test on the log, and the theorems
are proved for any test on the log. The converse does not hold: the log contains Alice's
confirmation on delivery of an attempt (`Tried.ack`), which the strategy does not receive at the
step `land`; the theorems cover tests that read it as well. A leaf `say` is read by the test only
if the game reached it; the two stops of the game are described below.

## What is proved

* `veil_secrecy` — the event "the distinguisher said yes, or an early answer matched Alice's
  string" has count in the first world at most that in the second, with tolerance
  `8r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c` in fractions. Nothing is required of
  the data tag hash. The worlds can be swapped.
* `veil_stops` — the number of variants in which an early answer matched and the game stopped
  is at most the fraction `q / 2^c` in each world.
* `veil_bad_bound` — the number of variants in which the game was stopped for either of the two
  reasons, or a forgery of data occurred (the receiver accepted a packet while the sender sent
  nothing under that piece, or sent a different text), is at most the fraction
  `r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c` in each
  world. Here the data tag hash is a family with the estimate `bound`.
* `veil_secrecy_real` — a conditional statement about two families of numbers `real0`, `real1`.
  If they are sandwiched between the game counts as written in the conditions `up` and `low`,
  then `real0` is at most `real1` with tolerance
  `8r · (1 / 2^(d+v+c+2w) + share / keys.length) + 2q / 2^c`. The conditions express "some game
  coincides with `veilX` up to the first matched early answer, and after it behaves arbitrarily";
  such a game is not defined in Lean. The second stop, the accepted own sending of the
  adversary, remains in this form a stop with a verdict by the log.
* `veil_secrecy_any` — the same for both stops. The conditions express "the game coincides
  with `veilX` on the variants without a stop and without a bad outcome"; the tolerance is
  `8r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c +
  2 · (r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c)`.
* `toeplitz_secrecy`, `toeplitz_secrecy_any` — `veil_secrecy` and `veil_secrecy_any` for the
  Toeplitz profile. `pilot_secret`, `pilot_any` — arithmetic for the numbers of the profile
  `IC-PILOT-3`: the tolerances are at most `(9r + q) / 2^64`, `(9r + 2q) / 2^64` and
  `(19r + 3q) / 2^64`. These two lemmas are only arithmetic in units of `1 / 2^8448`; the passage
  from counts to fractions is done by hand, by the normalization named in `veil_secrecy`.
* `await_secrecy`, `await_stops`, `await_bad_bound` — the same statements for the game of
  `Await.lean` (no reading in flight, open tag) and tests on the log without round observations.
  For a distinguisher that is given everything received by the strategy `Await.TPlan`, including
  round observations and the open tag, there is no statement here; these theorems are steps of
  the derivation.
* `shape_needed` — the same-shape condition cannot be dropped: for any hashes, a strategy
  consisting of one request to seal a block distinguishes a nonempty stream from an empty one in
  all variants, while the tolerance of `veil_secrecy` at its bounds `e = r = q = 0` equals zero.
* `small_counts` — the definitions are not empty; in the example the following reach the
  distinguisher: the ciphertext of a data packet, the sender's empty answer, both branches of a
  sending request, and a key packet read in flight; streams of different shape are
  distinguishable in the example.

Where the estimate comes from. By the theorem `Veil.veil_exact`, the game with reading in flight
is the average of `Await` games over guesses, and this holds for any test on the log without
round observations. The `Await` game without comparisons of early answers settles into the game
`Resume.play` (`Await.settle_flyT`, `pcompile_log`), for which secrecy is proved in
`Resume.resume_secrecy`; the translated strategies for streams of the same shape differ only in
messages (`lowerT_blank`). The game with stops and the game without comparisons differ only on the
variants where an early answer matched (`Probe.flyQ_le`, `mute_le_flyQ`), and their fraction is
at most `q / 2^c` (`Probe.hit_bound`). The authenticity estimate does not enter `veil_secrecy`;
it enters `veil_bad_bound` and `veil_secrecy_any` (`Resume.resume_forgery_bound`).

## Where the game is stopped

The game `Veil.veilX` ends before a leaf of the strategy in two cases.

* An early answer matched Alice's string. Such a variant is counted as "yes" for any test, even
  for the test "always no". Hence `veil_secrecy` speaks of the event "yes or an early answer
  matched", not of "yes". What happens next, the model does not describe: Alice would issue the
  key of an attempt that Bob does not have.
* Bob accepted the adversary's own sending (step `solo`: Bob has the mask, the tag matched). The
  game ends with the verdict of the test `T` on the log at that moment; further steps of the
  strategy are not played. `veil_secrecy` holds here too, but it compares such stopped games:
  it says nothing about what the adversary would learn by continuing after an accepted
  own sending. The theorem `veil_stops` does not count these variants.

Both stops are covered from outside. `veil_bad_bound` bounds the fraction of variants with
either of them, and `veil_secrecy_any` is a conditional statement: if the counts of a game with a
continuation are related to the counts of `veilX` by the inequalities `up` and `low`, then the
difference of the two worlds exceeds the tolerance of `veil_secrecy` by at most twice the
estimate of `veil_bad_bound`. The reading of these conditions as "any continuation after a
stop" is given in the docstring of the theorem and is not proved in Lean. The theorem
`veil_secrecy_real` does the same for the first stop only and needs no condition on the data
tag hash. Nothing is claimed about the operation or recovery of the devices after a stop.

## What is not here

* The publication status. On the wire the bench receiver reports the number of published
  records, without authenticity checking; the number depends on the record boundaries. In the
  game the strategy does not receive it, and the theorems are silent about it. Two streams with
  equal numbers of blocks but different record boundaries on the bench wire are distinguishable
  by this number. For streams with identical record boundaries there is an argument without a
  theorem: as long as there is no bad outcome, the number is determined by the outcomes of the
  checks that the strategy sees, and the fraction of bad outcomes is bounded (`veil_bad_bound`).
  This argument is not carried out in Lean.
* The game after a stop. `veil_secrecy_real` and `veil_secrecy_any` are conditional statements
  about numbers sandwiched between game counts; in this module the game with a continuation is
  not defined. It is defined in `Carry.lean`, where their conditions are proved as lemmas
  (`Carry.carry_up`, `Carry.carry_low`).
* Time, frame sizes and partial assembly of an attempt from separate frames: in the game an
  attempt is delivered in one step, and there is no time.
* The exact file length, SHA-256 and bench reports: they are issued on the device side, not on
  the wire. Who has access to them is decided by the installation; whoever sees a report with the
  SHA-256 of the plain file distinguishes the files.
* Everything named in the sections "What is not here" of the modules `Veil.lean` and
  `Await.lean`: the choice of channels to read after an attempt is sent, substitution of an
  unread packet of another attempt, an answer string chosen after Bob's answer, loading of the
  shared secret, a guarantee for the bench code.

The estimates refer to the model: one preloaded session, one direction, uniform independent hash
keys, masks and attempt randomness, at most `m` channels read out of `m + 1` in each attempt.
-/

namespace Retry
namespace Conceal

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize)
open Retry.Data
open Retry.Resume (Sys Memo Slot Hold Ev APlan look step init memoFind gives holdsA aliceSends
  play sim resume_secrecy)
open Retry.Defer (DExp settle flyX flySum noFlights defer_exact flySum_exact Flights Flight
  takeA takeFly fsum fsum_congr fsum_const)
open Retry.Publish
open Retry.Fidelity (Watch Common)
open Retry.LateAck (quiet without)
open Retry.Probe
open Retry.Await (TPlan mayStart inAir awaits confTest flyT lowerT lowered game qSum settle_flyT
  good_init rare_flyT lowerT_incomplete onHist Shape shapeFind cells_affine)
open Retry.Veil

/-! ## The count of the game without comparisons is at most the count of the game with stops -/

section Stops

variable {K : Type} {g w m : Nat}

/-- A continuation whose count is at most `n` gives at most `n`. -/
theorem afterR_le (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (cont : View (g + (w + w)) m w → BitVec g → BitVec g → List (MCell w) → Nat) (n : Nat)
    (hc : ∀ v a b ps, cont v a b ps ≤ n) (rest : List (MCell w)) (v : View (g + (w + w)) m w)
    (y z : BitVec (g + (w + w))) : afterR ack cont rest v y z ≤ n :=
  hc _ _ _ _

/-- The count of the game with deferred delivery is at most the number of all variants, for any
reserve of masks and any attempts in flight. -/
theorem flyX_le_total (hash : K → BitVec (g + (w + w)) → BitVec w) :
    ∀ {e r : Nat} (D : DExp g w m e r) (k : K) (pool : List (MCell w)) (fl : Flights g w m),
      flyX hash D k pool fl ≤ (roundSize (g + (w + w)) m)^(e + r)
  | _, _, .leaf b, _, _, _ => by
    show (if b then 1 else 0) * _ ≤ _
    cases b with
    | false =>
      show 0 * _ ≤ _
      rw [Nat.zero_mul]
      exact Nat.zero_le _
    | true =>
      show 1 * _ ≤ _
      rw [Nat.one_mul]
      exact Nat.le_refl _
  | _, r, .emit (e := e) i next, k, pool, fl => by
    show Defer.tryEmit _ _ (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2 ≤ _
    cases (modifyAt takeA none i pool).1 with
    | none =>
      show roundSize _ m * flyX hash next k pool fl ≤ _
      rw [pow_emit]
      exact Nat.mul_le_mul_left _ (flyX_le_total hash next k pool fl)
    | some a =>
      show fsum _ m (fun key masks => flyX hash next k _ _) ≤ _
      rw [pow_emit, ← fsum_const]
      exact fsum_mono (fun key masks => flyX_le_total hash next k _ _)
  | e, _, .deliver (r := r) i attack ack next idle, k, pool, fl => by
    show Defer.flyStep _ _ (fl i) ≤ _
    cases fl i with
    | some f =>
      show roundSize _ m * afterR ack
        (fun v a b ps => flyX hash (next v a b) k ps (Defer.upd fl i none)) _ _ _ _ ≤ _
      rw [pow_land]
      exact Nat.mul_le_mul_left _ (afterR_le ack _ _
        (fun v a b ps => flyX_le_total hash (next v a b) k ps _) _ _ _ _)
    | none =>
      show tryRound _ _ hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 ≤ _
      cases (modifyAt takeRound (none, none) i pool).1 with
      | mk oa ob =>
        cases oa with
        | none =>
          show roundSize _ m * flyX hash idle k _ fl ≤ _
          rw [pow_land]
          exact Nat.mul_le_mul_left _ (flyX_le_total hash idle k _ fl)
        | some a =>
          show fsum _ m (fun key masks => afterR ack
            (fun v a b ps => flyX hash (next v a b) k ps fl) _ _ key _) ≤ _
          rw [pow_land, ← fsum_const]
          exact fsum_mono (fun key masks => afterR_le ack _ _
            (fun v a b ps => flyX_le_total hash (next v a b) k ps _) _ _ key _)
  | e, _, .solo (r := r) i key tg caught next, k, pool, fl => by
    show trySolo _ _ (hash k) key tg (modifyAt takeSolo none i pool).1
      (modifyAt takeSolo none i pool).2 ≤ _
    have hn : roundSize (g + (w + w)) m *
        flyX hash next k (modifyAt takeSolo none i pool).2 fl ≤
        (roundSize (g + (w + w)) m)^(e + (r+1)) := by
      rw [pow_land]
      exact Nat.mul_le_mul_left _ (flyX_le_total hash next k _ fl)
    cases (modifyAt takeSolo none i pool).1 with
    | none => exact hn
    | some b =>
      show (if tag (hash k) b key = tg then (if caught then 1 else 0) * _ else _) ≤ _
      by_cases ht : tag (hash k) b key = tg
      · rw [ite_eq_left ht]
        cases caught with
        | false =>
          show 0 * _ ≤ _
          rw [Nat.zero_mul]
          exact Nat.zero_le _
        | true =>
          show 1 * _ ≤ _
          rw [Nat.one_mul]
          exact Nat.le_refl _
      · rw [ite_eq_right ht]
        exact hn

/-- The count of the game without comparisons is at most the count of the game with stops: a
variant in which an early answer matched is counted in full by the game with stops. -/
theorem mute_le_flyQ (hash : K → BitVec (g + (w + w)) → BitVec w) :
    ∀ {e r q : Nat} (D : QExp g w m e r q) (k : K) (pool : List (MCell w))
      (fl : Flights g w m), flyX hash (mute D) k pool fl ≤ flyQ hash D k pool fl
  | _, _, _, .leaf _, _, _, _ => Nat.le_refl _
  | _, _, _, .emit i next, k, pool, fl => by
    show Defer.tryEmit
        (fun a rest key masks =>
          flyX hash (mute next) k rest (Defer.upd fl i (some ⟨a, key, masks⟩)))
        (roundSize _ m * flyX hash (mute next) k pool fl)
        (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2 ≤
      Defer.tryEmit
        (fun a rest key masks => flyQ hash next k rest (Defer.upd fl i (some ⟨a, key, masks⟩)))
        (roundSize _ m * flyQ hash next k pool fl)
        (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2
    cases (modifyAt takeA none i pool).1 with
    | none => exact Nat.mul_le_mul_left _ (mute_le_flyQ hash next k pool fl)
    | some a => exact fsum_mono (fun key masks => mute_le_flyQ hash next k _ _)
  | _, _, _, .deliver i attack ack next idle, k, pool, fl => by
    show Defer.flyStep (fun f => roundSize _ m *
          afterR ack (fun v a b ps => flyX hash (mute (next v a b)) k ps (Defer.upd fl i none))
            (modifyAt takeFly none i pool).2
            (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
            (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
        (tryRound (afterR ack (fun v a b ps => flyX hash (mute (next v a b)) k ps fl))
          (fun rest => roundSize _ m * flyX hash (mute idle) k rest fl) hash attack k
          (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
        (fl i) ≤
      Defer.flyStep (fun f => roundSize _ m *
          afterR ack (fun v a b ps => flyQ hash (next v a b) k ps (Defer.upd fl i none))
            (modifyAt takeFly none i pool).2
            (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
            (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
        (tryRound (afterR ack (fun v a b ps => flyQ hash (next v a b) k ps fl))
          (fun rest => roundSize _ m * flyQ hash idle k rest fl) hash attack k
          (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
        (fl i)
    cases fl i with
    | some f => exact Nat.mul_le_mul_left _ (mute_le_flyQ hash (next _ _ _) k _ _)
    | none =>
      cases (modifyAt takeRound (none, none) i pool).1 with
      | mk oa ob =>
        cases oa with
        | none => exact Nat.mul_le_mul_left _ (mute_le_flyQ hash idle k _ fl)
        | some a =>
          exact mass_mono _ (fun key => mass_mono _ (fun masks =>
            mute_le_flyQ hash (next _ _ _) k _ _))
  | e, r+1, _, .solo i key tg caught next, k, pool, fl => by
    show trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)))
        (fun rest => roundSize _ m * flyX hash (mute next) k rest fl) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2 ≤
      trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)))
        (fun rest => roundSize _ m * flyQ hash next k rest fl) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2
    cases (modifyAt takeSolo none i pool).1 with
    | none => exact Nat.mul_le_mul_left _ (mute_le_flyQ hash next k _ fl)
    | some b =>
      show (if tag (hash k) b key = tg then _ else _) ≤ (if tag (hash k) b key = tg then _ else _)
      by_cases ht : tag (hash k) b key = tg
      · rw [ite_eq_left ht, ite_eq_left ht]
        exact Nat.le_refl _
      · rw [ite_eq_right ht, ite_eq_right ht]
        exact Nat.mul_le_mul_left _ (mute_le_flyQ hash next k _ fl)
  | e, r, _, .probe i test next, k, pool, fl => by
    show flyX hash (mute next) k pool fl ≤
      Defer.flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
        else flyQ hash next k pool fl) (flyQ hash next k pool fl) (fl i)
    cases fl i with
    | none => exact mute_le_flyQ hash next k pool fl
    | some f =>
      show _ ≤ (if test (outOf f.key) = true then _ else _)
      by_cases ht : test (outOf f.key) = true
      · rw [ite_eq_left ht]
        exact flyX_le_total hash (mute next) k pool fl
      · rw [ite_eq_right ht]
        exact mute_le_flyQ hash next k pool fl

/-- All verdicts of the tree are "no", both in the leaves and for the case of an accepted
own sending of the adversary. -/
def Hush : {e r q : Nat} → QExp g w m e r q → Prop
  | _, _, _, .leaf b => b = false
  | _, _, _, .emit _ next => Hush next
  | _, _, _, .deliver _ _ _ next idle => (∀ v a b, Hush (next v a b)) ∧ Hush idle
  | _, _, _, .solo _ _ _ caught next => caught = false ∧ Hush next
  | _, _, _, .probe _ _ next => Hush next

/-- If all verdicts of the tree are "no", the count of the game with stops is at most the count of
the matches: a "yes" in such a game comes only from a matched comparison. -/
theorem flyQ_hush (hash : K → BitVec (g + (w + w)) → BitVec w) :
    ∀ {e r q : Nat} (D : QExp g w m e r q) (k : K) (pool : List (MCell w))
      (fl : Flights g w m), Hush D → flyQ hash D k pool fl ≤ hitQ hash D k pool fl
  | _, _, _, .leaf b, _, _, _, hu => by
    show (if b then 1 else 0) * _ ≤ 0
    rw [show b = false from hu]
    show 0 * _ ≤ 0
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | _, _, _, .emit i next, k, pool, fl, hu => by
    show Defer.tryEmit
        (fun a rest key masks => flyQ hash next k rest (Defer.upd fl i (some ⟨a, key, masks⟩)))
        (roundSize _ m * flyQ hash next k pool fl)
        (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2 ≤
      Defer.tryEmit
        (fun a rest key masks => hitQ hash next k rest (Defer.upd fl i (some ⟨a, key, masks⟩)))
        (roundSize _ m * hitQ hash next k pool fl)
        (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2
    cases (modifyAt takeA none i pool).1 with
    | none => exact Nat.mul_le_mul_left _ (flyQ_hush hash next k pool fl hu)
    | some a => exact fsum_mono (fun key masks => flyQ_hush hash next k _ _ hu)
  | _, _, _, .deliver i attack ack next idle, k, pool, fl, hu => by
    show Defer.flyStep (fun f => roundSize _ m *
          afterR ack (fun v a b ps => flyQ hash (next v a b) k ps (Defer.upd fl i none))
            (modifyAt takeFly none i pool).2
            (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
            (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
        (tryRound (afterR ack (fun v a b ps => flyQ hash (next v a b) k ps fl))
          (fun rest => roundSize _ m * flyQ hash idle k rest fl) hash attack k
          (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
        (fl i) ≤
      Defer.flyStep (fun f => roundSize _ m *
          afterR ack (fun v a b ps => hitQ hash (next v a b) k ps (Defer.upd fl i none))
            (modifyAt takeFly none i pool).2
            (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
            (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
        (tryRound (afterR ack (fun v a b ps => hitQ hash (next v a b) k ps fl))
          (fun rest => roundSize _ m * hitQ hash idle k rest fl) hash attack k
          (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
        (fl i)
    cases fl i with
    | some f =>
      exact Nat.mul_le_mul_left _ (flyQ_hush hash (next _ _ _) k _ _ (hu.1 _ _ _))
    | none =>
      cases (modifyAt takeRound (none, none) i pool).1 with
      | mk oa ob =>
        cases oa with
        | none => exact Nat.mul_le_mul_left _ (flyQ_hush hash idle k _ fl hu.2)
        | some a =>
          exact mass_mono _ (fun key => mass_mono _ (fun masks =>
            flyQ_hush hash (next _ _ _) k _ _ (hu.1 _ _ _)))
  | e, r+1, _, .solo i key tg caught next, k, pool, fl, hu => by
    show trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)))
        (fun rest => roundSize _ m * flyQ hash next k rest fl) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2 ≤
      trySolo 0 (fun rest => roundSize _ m * hitQ hash next k rest fl) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2
    cases (modifyAt takeSolo none i pool).1 with
    | none => exact Nat.mul_le_mul_left _ (flyQ_hush hash next k _ fl hu.2)
    | some b =>
      show (if tag (hash k) b key = tg then _ else _) ≤ (if tag (hash k) b key = tg then _ else _)
      by_cases ht : tag (hash k) b key = tg
      · rw [ite_eq_left ht, ite_eq_left ht, show caught = false from hu.1]
        show 0 * _ ≤ 0
        rw [Nat.zero_mul]
        exact Nat.le_refl 0
      · rw [ite_eq_right ht, ite_eq_right ht]
        exact Nat.mul_le_mul_left _ (flyQ_hush hash next k _ fl hu.2)
  | e, r, _, .probe i test next, k, pool, fl, hu => by
    show Defer.flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
        else flyQ hash next k pool fl) (flyQ hash next k pool fl) (fl i) ≤
      Defer.flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
        else 0) 0 (fl i) + hitQ hash next k pool fl
    have hn := flyQ_hush hash next k pool fl hu
    cases fl i with
    | none =>
      show flyQ hash next k pool fl ≤ 0 + hitQ hash next k pool fl
      rw [Nat.zero_add]
      exact hn
    | some f =>
      show (if test (outOf f.key) = true then _ else _) ≤
        (if test (outOf f.key) = true then _ else _) + _
      by_cases ht : test (outOf f.key) = true
      · rw [ite_eq_left ht, ite_eq_left ht]
        exact Nat.le_add_right _ _
      · rw [ite_eq_right ht, ite_eq_right ht, Nat.zero_add]
        exact hn

end Stops

/-! ## A test on the log and the game `Resume.play` -/

section Log

variable {d v w c m : Nat}

/-- The game with the receiver's private history, under a verdict that does not read the history,
is the game `Retry.Data.compile` with the same verdict. -/
theorem pcompile_log (h : BitVec d → BitVec v) (U : State d v w c m → Bool) :
    ∀ {r : Nat} (plan : Plan d v w c m r) (s : State d v w c m) (hist : List (BitVec d)),
      pcompile h (fun st _ => U st) s hist plan = compile h toBob U s plan
  | _, .done, _, _ => rfl
  | _, .send n x next, s, hist => pcompile_log h U (next _) _ hist
  | _, .deliver n p next, s, hist => pcompile_log h U (next _) _ _
  | _, .attempt i attack echo next idle, s, hist => by
    have e1 : (fun (vw : View (((d + v) + c) + (w + w)) m w) (a b : BitVec ((d + v) + c)) =>
        pcompile h (fun st _ => U st)
          (s.grow toBob i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b)) hist
          (next vw (replyOf vw b) (ackOf echo vw a b))) =
      (fun vw a b => compile h toBob U
          (s.grow toBob i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
          (next vw (replyOf vw b) (ackOf echo vw a b))) :=
      funext fun vw => funext fun a => funext fun b => pcompile_log h U (next _ _ _) _ hist
    show Exp.round i attack (fun vw a b => ackOf echo vw a b) _
        (pcompile h (fun st _ => U st) s hist idle) =
      Exp.round i attack (fun vw a b => ackOf echo vw a b) _ (compile h toBob U s idle)
    rw [e1, pcompile_log h U idle s hist]
  | _, .solo i key tg next, s, hist => by
    show Exp.solo i key tg (U ⟨s.cells, true, s.log⟩)
        (pcompile h (fun st _ => U st) s hist next) =
      Exp.solo i key tg (U ⟨s.cells, true, s.log⟩) (compile h toBob U s next)
    rw [pcompile_log h U next s hist]

/-- Two streams of the same shape: for each index a block is present either in both or in neither.
The content of the blocks is arbitrary. -/
def SameShape (codes0 codes1 : List (BitVec d)) : Prop :=
  ∀ j : Nat, (codes0[j]?).isSome = (codes1[j]?).isSome

/-- Streams with the same number of blocks have the same shape. -/
theorem sameShape_of_length : ∀ (codes0 codes1 : List (BitVec d)),
    codes0.length = codes1.length → SameShape codes0 codes1
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | _ :: _, _ :: _, _, 0 => rfl
  | _ :: l0, _ :: l1, h, j+1 => by
    show ((_ :: l0)[j+1]?).isSome = ((_ :: l1)[j+1]?).isSome
    rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
    exact sameShape_of_length l0 l1 (Nat.succ.inj h) j

/-- The translated strategies for two streams of the same shape differ only in messages. -/
theorem lowerT_blank (codes0 codes1 : List (BitVec d)) (same : SameShape codes0 codes1) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (sh : Shape) (air lost : List Nat),
      (lowerT codes0 s sh air lost P).blank = (lowerT codes1 s sh air lost P).blank
  | _, _, _, .done, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, sh, air, lost => by
    show (feed codes0[j]?
        (fun x => APlan.send n x (fun p => lowerT codes0 s sh air lost (next p)))
        (lowerT codes0 s sh air lost (next (0, 0)))).blank =
      (feed codes1[j]?
        (fun x => APlan.send n x (fun p => lowerT codes1 s sh air lost (next p)))
        (lowerT codes1 s sh air lost (next (0, 0)))).blank
    have hs := same j
    cases h0 : codes0[j]? with
    | none =>
      cases h1 : codes1[j]? with
      | none => exact lowerT_blank codes0 codes1 same (next (0, 0)) s sh air lost
      | some x1 =>
        rw [h0, h1] at hs
        exact Bool.noConfusion hs
    | some x0 =>
      cases h1 : codes1[j]? with
      | none =>
        rw [h0, h1] at hs
        exact Bool.noConfusion hs
      | some x1 =>
        show APlan.send n 0 (fun p => (lowerT codes0 s sh air lost (next p)).blank) =
          APlan.send n 0 (fun p => (lowerT codes1 s sh air lost (next p)).blank)
        rw [show (fun p => (lowerT codes0 s sh air lost (next p)).blank) =
            (fun p => (lowerT codes1 s sh air lost (next p)).blank) from
          funext fun p => lowerT_blank codes0 codes1 same (next p) s sh air lost]
  | _, _, _, .deliver n p next, s, sh, air, lost => by
    show APlan.deliver n p (fun ok => (lowerT codes0 s sh air lost (next ok)).blank) =
      APlan.deliver n p (fun ok => (lowerT codes1 s sh air lost (next ok)).blank)
    rw [show (fun ok => (lowerT codes0 s sh air lost (next ok)).blank) =
        (fun ok => (lowerT codes1 s sh air lost (next ok)).blank) from
      funext fun ok => lowerT_blank codes0 codes1 same (next ok) s sh air lost]
  | _, _, _, .start i next refused, s, sh, air, lost => by
    show (if mayStart s air i then lowerT codes0 s sh (i :: air) lost next
        else lowerT codes0 s sh air lost refused).blank =
      (if mayStart s air i then lowerT codes1 s sh (i :: air) lost next
        else lowerT codes1 s sh air lost refused).blank
    by_cases yes : mayStart s air i = true
    · rw [ite_eq_left yes, ite_eq_left yes]
      exact lowerT_blank codes0 codes1 same next s sh (i :: air) lost
    · rw [ite_eq_right yes, ite_eq_right yes]
      exact lowerT_blank codes0 codes1 same refused s sh air lost
  | _, _, _, .land i attack echo next absent, s, sh, air, lost => by
    show (if inAir s air i then
        APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => lowerT codes0 (step s (.attempt i vw.2.2))
            ((i, (quiet (lost.contains i) echo vw rp).isSome) :: sh)
            (without i air) (without i lost) (next vw rp))
          .done
        else lowerT codes0 s sh air lost absent).blank =
      (if inAir s air i then
        APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => lowerT codes1 (step s (.attempt i vw.2.2))
            ((i, (quiet (lost.contains i) echo vw rp).isSome) :: sh)
            (without i air) (without i lost) (next vw rp))
          .done
        else lowerT codes1 s sh air lost absent).blank
    by_cases yes : inAir s air i = true
    · rw [ite_eq_left yes, ite_eq_left yes]
      show APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => (lowerT codes0 (step s (.attempt i vw.2.2))
            ((i, (quiet (lost.contains i) echo vw rp).isSome) :: sh)
            (without i air) (without i lost) (next vw rp)).blank) APlan.done =
        APlan.attempt i attack (quiet (lost.contains i) echo)
          (fun vw rp => (lowerT codes1 (step s (.attempt i vw.2.2))
            ((i, (quiet (lost.contains i) echo vw rp).isSome) :: sh)
            (without i air) (without i lost) (next vw rp)).blank) APlan.done
      rw [show (fun (vw : View (((d + v) + c) + (w + w)) m w) (rp : Option (BitVec c)) =>
            (lowerT codes0 (step s (.attempt i vw.2.2))
              ((i, (quiet (lost.contains i) echo vw rp).isSome) :: sh)
              (without i air) (without i lost) (next vw rp)).blank) =
          (fun vw rp => (lowerT codes1 (step s (.attempt i vw.2.2))
              ((i, (quiet (lost.contains i) echo vw rp).isSome) :: sh)
              (without i air) (without i lost) (next vw rp)).blank) from
        funext fun vw => funext fun rp => lowerT_blank codes0 codes1 same (next vw rp) _ _ _ _]
    · rw [ite_eq_right yes, ite_eq_right yes]
      exact lowerT_blank codes0 codes1 same absent s sh air lost
  | _, _, _, .early i _ next, s, sh, air, lost => by
    show (if awaits air lost i then lowerT codes0 s sh air (i :: lost) next
        else lowerT codes0 s sh air lost next).blank =
      (if awaits air lost i then lowerT codes1 s sh air (i :: lost) next
        else lowerT codes1 s sh air lost next).blank
    by_cases aw : awaits air lost i = true
    · rw [ite_eq_left aw, ite_eq_left aw]
      exact lowerT_blank codes0 codes1 same next s sh air (i :: lost)
    · rw [ite_eq_right aw, ite_eq_right aw]
      exact lowerT_blank codes0 codes1 same next s sh air lost
  | _, _, _, .confirm i next, s, sh, air, lost => by
    show APlan.confirm i (fun b => (lowerT codes0
          (if shapeFind i sh then step s (.confirm i b) else s) sh air lost (next b)).blank) =
      APlan.confirm i (fun b => (lowerT codes1
          (if shapeFind i sh then step s (.confirm i b) else s) sh air lost (next b)).blank)
    rw [show (fun b => (lowerT codes0
            (if shapeFind i sh then step s (.confirm i b) else s) sh air lost (next b)).blank) =
        (fun b => (lowerT codes1
            (if shapeFind i sh then step s (.confirm i b) else s) sh air lost (next b)).blank) from
      funext fun b => lowerT_blank codes0 codes1 same (next b) _ sh air lost]
  | _, _, _, .restartA next, s, sh, air, _ => by
    show APlan.restartA (lowerT codes0 (step s .restartA) sh air air next).blank =
      APlan.restartA (lowerT codes1 (step s .restartA) sh air air next).blank
    rw [lowerT_blank codes0 codes1 same next (step s .restartA) sh air air]
  | _, _, _, .restartB next, s, sh, air, lost => by
    show APlan.restartB (lowerT codes0 (step s .restartB) sh air lost next).blank =
      APlan.restartB (lowerT codes1 (step s .restartB) sh air lost next).blank
    rw [lowerT_blank codes0 codes1 same next (step s .restartB) sh air lost]
  | _, _, _, .solo i key tg next, s, sh, air, lost => by
    show APlan.solo i key tg (lowerT codes0 (step s (.stray i)) sh air lost next).blank =
      APlan.solo i key tg (lowerT codes1 (step s (.stray i)) sh air lost next).blank
    rw [lowerT_blank codes0 codes1 same next (step s (.stray i)) sh air lost]

/-- A test on the log from which the round observations are removed. In the game `Veil.veilX` the
log is already of this kind, and this is a test on the whole log of the game. -/
def seenV (T : List (Event d v w c m) → Bool) : State d v w c m → List (BitVec d) → Bool :=
  fun st _ => T (strip st).log

/-- A log record without a round observation does not change under repeated removal. -/
theorem stripEv_idem (ev : Event d v w c m) : stripEv (stripEv ev) = stripEv ev := by
  cases ev with
  | inl t => rfl
  | inr o => rfl

/-- The same for the whole log. -/
theorem strip_map : ∀ l : List (Event d v w c m),
    (l.map stripEv).map stripEv = l.map stripEv
  | [] => rfl
  | ev :: l => by
    show stripEv (stripEv ev) :: (l.map stripEv).map stripEv = stripEv ev :: l.map stripEv
    rw [stripEv_idem, strip_map l]

/-- Repeated removal of round observations changes nothing. -/
theorem strip_idem (st : State d v w c m) : strip (strip st) = strip st := by
  show (⟨st.cells, st.bad, (st.log.map stripEv).map stripEv⟩ : State d v w c m) =
    ⟨st.cells, st.bad, st.log.map stripEv⟩
  rw [strip_map]

/-- The test `seenV` does not depend on the round observations in the log. -/
theorem seen_blind (T : List (Event d v w c m) → Bool) (st : State d v w c m)
    (hist : List (BitVec d)) : seenV T st hist = seenV T (strip st) hist := by
  show T (strip st).log = T (strip (strip st)).log
  rw [strip_idem]

end Log

/-! ## Secrecy in the game `Await` for tests on the log without round observations -/

section AwaitSecrecy

variable {K KD : Type} {d v w c m : Nat}

/-- In the game `Await` under the verdict "always no", all verdicts of the tree are "no". -/
theorem hush_flyT (h : BitVec d → BitVec v) (codes : List (BitVec d)) :
    ∀ {e r q : Nat} (P : TPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)),
      Hush (flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g st hist P)
  | _, _, _, .done, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist => by
    show Hush (feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g st hist (next (0, 0))
        else
          flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      (flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g st hist (next (0, 0))))
    cases codes[j]? with
    | none => exact hush_flyT h codes (next (0, 0)) s mm air lost g st hist
    | some x =>
      show Hush (if !holdsA s n && aliceSends toBob s n then
          flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g st hist (next (0, 0))
        else
          flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1))
      split
      · exact hush_flyT h codes (next (0, 0)) s mm air lost g st hist
      · exact hush_flyT h codes (next _) s mm air lost g _ hist
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist =>
    hush_flyT h codes (next _) s mm air lost g _ _
  | _, _, _, .start i next refused, s, mm, air, lost, g, st, hist => by
    show Hush (if mayStart s air i then
        QExp.emit i (flyT h codes (fun _ _ _ _ _ _ => false) s mm (i :: air) lost g st hist next)
      else flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g st hist refused)
    split
    · exact hush_flyT h codes next s mm (i :: air) lost g st hist
    · exact hush_flyT h codes refused s mm air lost g st hist
  | _, _, _, .land i attack echo next absent, s, mm, air, lost, g, st, hist => by
    show Hush (if inAir s air i then
        QExp.deliver i attack (fun vw a b => ackOf (quiet (lost.contains i) echo) vw a b)
          (fun vw a b => flyT h codes (fun _ _ _ _ _ _ => false) (step s (.attempt i vw.2.2))
            ((i, if (quiet (lost.contains i) echo vw (replyOf vw b)).isSome then
                some (ackOf (quiet (lost.contains i) echo) vw a b) else none) :: mm)
            (without i air) (without i lost) (g.tried s i vw.2.2)
            (st.grow toBob i ⟨vw, replyOf vw b, ackOf (quiet (lost.contains i) echo) vw a b⟩
              (chunkOf a) (chunkOf b)) hist (next vw (replyOf vw b)))
          (QExp.leaf false)
      else flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g st hist absent)
    split
    · exact ⟨fun vw a b => hush_flyT h codes (next _ _) _ _ _ _ _ _ hist, rfl⟩
    · exact hush_flyT h codes absent s mm air lost g st hist
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist => by
    show Hush (if awaits air lost i then
        QExp.probe i (confTest z)
          (flyT h codes (fun _ _ _ _ _ _ => false) s mm air (i :: lost) g st hist next)
      else QExp.probe i (fun _ => false)
        (flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g st hist next))
    split
    · exact hush_flyT h codes next s mm air (i :: lost) g st hist
    · exact hush_flyT h codes next s mm air lost g st hist
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist => by
    show Hush (feed (memoFind i mm)
      (fun ok => flyT h codes (fun _ _ _ _ _ _ => false) (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)))
      (flyT h codes (fun _ _ _ _ _ _ => false) s mm air lost g st hist (next false)))
    cases memoFind i mm with
    | none => exact hush_flyT h codes (next false) s mm air lost g st hist
    | some ok => exact hush_flyT h codes (next _) _ mm air lost _ st hist
  | _, _, _, .restartA next, s, mm, air, _, g, st, hist =>
    hush_flyT h codes next _ mm air air g st hist
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist =>
    hush_flyT h codes next _ mm air lost g st hist
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist =>
    ⟨rfl, hush_flyT h codes next _ mm air lost g st hist⟩

/-- The settled tree of the game without stops under a test on the log is the game `Resume.play`
with a test on the log, as in `Resume.resume_secrecy`. -/
theorem settle_seen (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (T : List (Event d v w c m) → Bool) (p : Nat) {e r q : Nat} (P : TPlan d v w c m e r q) :
    settle (mute (game h codes (seenV T) p P)) =
      compile h toBob (logV (fun log => T (log.map stripEv))) State.start
        (play toBob p (lowered codes p P)) := by
  have h2 : settle (mute (game h codes (seenV T) p P)) =
      pcompile h (seenV T) State.start [] (play toBob p (lowered codes p P)) :=
    settle_flyT h _ _ P (init p) [] [] [] Watch.start State.start [] (good_init p)
  rw [h2]
  exact pcompile_log h (logV (fun log => T (log.map stripEv))) _ State.start []

/-- Chaining three inequalities: the game with stops against the game without comparisons in the
first world, secrecy of the game without comparisons, the game without comparisons against the
game with stops in the second. -/
theorem secrecy_arith (a A Re Q0 Q1 X0 X1 E H : Nat) (hA : a * Q0 ≤ a * Re * X0 + H)
    (hC : Re * X1 ≤ Q1) (hB : A * X0 ≤ A * X1 + E) :
    a * (A * Q0) ≤ a * (A * Q1) + (a * (Re * E) + A * H) := by
  have s1 := Nat.mul_le_mul_left A hA
  have s2 := Nat.mul_le_mul_left (a * Re) hB
  have s3 := Nat.mul_le_mul_left (a * A) hC
  have e1 : A * (a * Q0) = a * (A * Q0) := by ac_rfl
  have e2 : A * (a * Re * X0 + H) = a * Re * (A * X0) + A * H := by
    rw [Nat.mul_add]
    have e2' : A * (a * Re * X0) = a * Re * (A * X0) := by ac_rfl
    rw [e2']
  have e3 : a * Re * (A * X1 + E) = a * A * (Re * X1) + a * (Re * E) := by
    rw [Nat.mul_add]
    have e3' : a * Re * (A * X1) = a * A * (Re * X1) := by ac_rfl
    have e3'' : a * Re * E = a * (Re * E) := Nat.mul_assoc _ _ _
    rw [e3', e3'']
  have e4 : a * A * Q1 = a * (A * Q1) := Nat.mul_assoc _ _ _
  rw [e1, e2] at s1
  rw [e3] at s2
  rw [e4] at s3
  omega

/-- Secrecy of the data in the game `Await` for tests on the log without round observations. One
session with a ready shared secret of `p` shared masks; the round hash is an exact
XOR-universal family; the data tag hash is arbitrary; the hash keys, the reserve of masks and
Alice's randomness are uniform and independent. Two streams of the same shape (`SameShape`), the
same strategy `P`, reading in each attempt delivery at most `m` channels out of `m + 1`. The
test `T` is given the game log without round observations and without the open tag (`seenV`);
the strategy `Await.TPlan` receives them, but the test is not given them, and there is no lemma
of the form `say_heard` for `TPlan` here. Hence for a distinguisher that is given everything the
strategy received, this theorem gives no statement: it is a step in the derivation of
`veil_secrecy`. The event "the test said yes, or an early answer matched Alice's string" has
count in the first world at most that in the second, with tolerance
`8r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c` in fractions. The inequality is
written in counts; the fraction is obtained by dividing both sides by
`2^c · (|keys| · 2^(d+v+c+2w))^r · (2^(d+v+c))^r · |dkeys| · |keys| · cellsSize ·
roundSize^(e+r)`. The worlds can be swapped. If Bob accepted the adversary's own sending, the
game ends with the verdict of the test `T` on the log at that moment. -/
theorem await_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    (dhash : KD → BitVec d → BitVec v) (xu : ExactXU keys hash share)
    (codes0 codes1 : List (BitVec d)) (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : TPlan d v w c m e r q) (inc : P.Incomplete) (T : List (Event d v w c m) → Bool) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        mass dkeys (fun kd => qSum keys hash (start p)
          (game (dhash kd) codes0 (seenV T) p P))) ≤
      2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        mass dkeys (fun kd => qSum keys hash (start p)
          (game (dhash kd) codes1 (seenV T) p P))) +
      (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
          (dkeys.length *
            (2 * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)))) +
        (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
            (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)))))) := by
  have hA : ∀ kd : KD,
      2^c * qSum keys hash (start p) (game (dhash kd) codes0 (seenV T) p P) ≤
        2^c * (roundSize (((d + v) + c) + (w + w)) m)^e *
          realSum keys hash (start p) (compile (dhash kd) toBob
            (logV (fun log => T (log.map stripEv))) State.start
            (play toBob p (lowered codes0 p P))) +
        keys.length * (cellsSize (mconc w) (start p) *
          (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))) := by
    intro kd
    unfold qSum realSum
    have each : ∀ k : K, 2^c * cellsSum (mconc w) (start p) (fun pool =>
        flyQ hash (game (dhash kd) codes0 (seenV T) p P) k pool (noFlights _ _ _)) ≤
        2^c * (roundSize (((d + v) + c) + (w + w)) m)^e *
          cellsSum (mconc w) (start p) (fun pool =>
            realX hash (compile (dhash kd) toBob (logV (fun log => T (log.map stripEv)))
              State.start (play toBob p (lowered codes0 p P))) k pool) +
        cellsSize (mconc w) (start p) *
          (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)) := by
      intro k
      refine cells_affine _ _ _ _ _ _ _ (fun pool => ?_)
      rw [Nat.mul_assoc, ← settle_seen (dhash kd) codes0 T p P]
      exact probe_bound hash c (game (dhash kd) codes0 (seenV T) p P)
        (rare_flyT (dhash kd) _ _ P _ _ _ _ _ _ _) k pool
    exact mass_affine keys _ _ _ _ _ each
  have hC : ∀ kd : KD,
      (roundSize (((d + v) + c) + (w + w)) m)^e *
          realSum keys hash (start p) (compile (dhash kd) toBob
            (logV (fun log => T (log.map stripEv))) State.start
            (play toBob p (lowered codes1 p P))) ≤
        qSum keys hash (start p) (game (dhash kd) codes1 (seenV T) p P) := by
    intro kd
    rw [← settle_seen (dhash kd) codes1 T p P, ← flySum_exact]
    unfold flySum qSum
    exact mass_mono _ (fun k => Confirm.Loss.cellsSum_mono _ _
      (fun pool => mute_le_flyQ hash _ k pool _))
  have sumA := mass_affine dkeys (2^c) (2^c * (roundSize (((d + v) + c) + (w + w)) m)^e)
    (keys.length * (cellsSize (mconc w) (start p) *
      (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))))
    (fun kd => qSum keys hash (start p) (game (dhash kd) codes0 (seenV T) p P))
    (fun kd => realSum keys hash (start p) (compile (dhash kd) toBob
      (logV (fun log => T (log.map stripEv))) State.start
      (play toBob p (lowered codes0 p P)))) hA
  have sumC : (roundSize (((d + v) + c) + (w + w)) m)^e *
      mass dkeys (fun kd => realSum keys hash (start p) (compile (dhash kd) toBob
        (logV (fun log => T (log.map stripEv))) State.start
        (play toBob p (lowered codes1 p P)))) ≤
      mass dkeys (fun kd => qSum keys hash (start p)
        (game (dhash kd) codes1 (seenV T) p P)) := by
    rw [← mass_scale_left]
    exact mass_mono _ hC
  have hB := resume_secrecy dkeys dhash xu toBob p (lowered codes0 p P) (lowered codes1 p P)
    (lowerT_incomplete _ P _ _ _ _ inc) (lowerT_incomplete _ P _ _ _ _ inc)
    (lowerT_blank codes0 codes1 same P (init p) [] [] [])
    (fun log => T (log.map stripEv))
  exact secrecy_arith _ _ _ _ _ _ _ _ _ sumA sumC hB

/-- Stops are rare in each world. In the game `Await` under the verdict "always no", the count is
the number of variants in which an early answer matched Alice's string; there are at most the
fraction `q / 2^c` of them. This holds for any hashes, hash key, reserve, texts and strategy. -/
theorem await_stops (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p : Nat) {e r q : Nat}
    (P : TPlan d v w c m e r q) :
    2^c * qSum keys hash (start p) (game h codes (fun _ _ => false) p P) ≤
      keys.length * (cellsSize (mconc w) (start p) *
        (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))) := by
  unfold qSum
  rw [← mass_scale_left, ← mass_const keys]
  refine mass_mono _ (fun k => ?_)
  rw [← Confirm.Loss.cellsSum_scale_left, ← Confirm.Loss.cellsSum_const (mconc w) (start p)]
  exact Confirm.Loss.cellsSum_mono _ _ (fun pool =>
    Nat.le_trans (Nat.mul_le_mul_left _ (flyQ_hush hash _ k pool _
      (hush_flyT h codes P _ _ _ _ _ _ _)))
      (hit_bound hash c _ (rare_flyT h _ _ P _ _ _ _ _ _ _) k pool))

end AwaitSecrecy

/-! ## Secrecy of the whole observed exchange with reading of an attempt in flight -/

section VeilSecrecy

variable {K KD : Type} {d v w c m : Nat}

/-- Secrecy of the data over the whole observed exchange, when the adversary reads attempts in
flight. One session with a ready shared secret of `p` shared masks; the attempt tag is split
across channels together with the key; the round hash is an exact XOR-universal family; the data
tag hash is arbitrary; the hash keys, the reserve of masks and the attempt randomness are uniform
and independent. Two streams of the same shape (`SameShape`; equal numbers of blocks suffice),
the same strategy `P`, reading in each sending at most `m` channels out of `m + 1`. The test `T`
is given the game log without round observations: for each delivered attempt, whether Bob
accepted it, his string, and whether Alice received the confirmation; each data packet emitted by
the sender; each packet delivered to the receiver and the outcome of its tag check. The rest of
what the strategy received, namely what was read in flight, refusals to send, outcomes of the
step `confirm`, it can announce to the test as its last step (`say`, `say_heard`). The event "the
test said yes, or an early answer matched Alice's string" has count in the first world at most
that in the second, with tolerance
`8r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c` in fractions. The inequality is
written in counts; the fraction is obtained by dividing both sides by
`2^c · (|keys| · 2^L)^r · (2^(d+v+c))^r · (2^w · roundSize)^e · roundSize^r · |dkeys| ·
|keys| · cellsSize · veilSize^e`, where `L = d+v+c+2w`. These are the left factors of the
inequality multiplied by the number of all variants `|dkeys| · |keys| · cellsSize · veilSize^e`
(`Veil.veil_total_sum` for each data tag key). The worlds can be swapped.

The game ends before a leaf of the strategy in two cases. An early answer matched Alice's string:
the variant is counted as "yes". Bob accepted the adversary's own sending (step `solo`): the
verdict is the test `T` on the log at that moment, and further steps are not played. What would
happen after a stop the game does not describe; estimates for any continuation are
`veil_secrecy_real` (first stop) and `veil_secrecy_any` (both). -/
theorem veil_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    (dhash : KD → BitVec d → BitVec v) (xu : ExactXU keys hash share)
    (codes0 codes1 : List (BitVec d)) (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) (T : List (Event d v w c m) → Bool) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r *
          mass dkeys (fun kd => veilSum keys hash (dhash kd) codes0 (seenV T) p P))) ≤
      2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r *
          mass dkeys (fun kd => veilSum keys hash (dhash kd) codes1 (seenV T) p P))) +
      ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
        (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
            (dkeys.length *
              (2 * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)))) +
          (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
            (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
              (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)))))) := by
  have key : ∀ codes : List (BitVec d),
      mass (tapes (advs (((d + v) + c) + (w + w)) w m) e) (fun αs =>
        2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          mass dkeys (fun kd => qSum keys hash (start p)
            (game (dhash kd) codes (seenV T) p (lift (fun _ => none) αs P))))) =
      2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r *
          mass dkeys (fun kd => veilSum keys hash (dhash kd) codes (seenV T) p P))) := by
    intro codes
    rw [mass_scale_left, mass_scale_left, mass_swap,
      mass_congr _ (fun kd => veil_sum_exact keys hash (dhash kd) codes (seenV T)
        (seen_blind T) p P inc), mass_scale_left]
  have summed := mass_mono (tapes (advs (((d + v) + c) + (w + w)) w m) e)
    (fun αs => await_secrecy dkeys dhash xu codes0 codes1 same p (lift (fun _ => none) αs P)
      (lift_incomplete P _ αs tabOk_none inc) T)
  rw [mass_add, key codes0, key codes1, mass_const, WC.tapes_length, advs_length] at summed
  exact summed

/-- Matched early answers are rare in each world. The count of the game with reading in flight
under the verdict "always no" is the number of variants in which an early answer matched Alice's
string and the game stopped; there are at most the fraction `q / 2^c` of them. Variants in which
Bob accepted the adversary's own sending are not included: the verdict there is "no" (they are
counted by `veil_bad_bound`). This holds for any hashes, texts and a strategy that reads at most
`m` channels in each sending. The fraction is obtained by dividing both sides by
`2^c · (2^w · roundSize)^e · roundSize^r · |keys| · cellsSize · veilSize^e`: unlike in
`veil_secrecy`, the factors `|dkeys|` and `(|keys| · 2^L)^r · (2^(d+v+c))^r` are absent. -/
theorem veil_stops (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) :
    2^c * ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
        (roundSize (((d + v) + c) + (w + w)) m)^r *
        veilSum keys hash h codes (fun _ _ => false) p P) ≤
      ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
        (keys.length * (cellsSize (mconc w) (start p) *
          (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)))) := by
  have ex := veil_sum_exact keys hash h codes (fun _ _ => false) (fun _ _ => rfl) p P inc
  have summed := mass_mono (tapes (advs (((d + v) + c) + (w + w)) w m) e)
    (fun αs => await_stops keys hash h codes p (lift (fun _ => none) αs P))
  rw [mass_scale_left, ex, mass_const, WC.tapes_length, advs_length] at summed
  exact summed

/-- Arithmetic of the corollary for any game that coincides with the stopped one up to the first
stop. -/
theorem sandwich_arith (a A C M0 M1 W0 W1 Wn Z S Hq : Nat) (up : M0 ≤ W0)
    (low : W1 ≤ M1 + Wn) (main : a * (A * (C * W0)) ≤ a * (A * (C * W1)) + Z * (S + Hq))
    (stop : a * (A * (C * Wn)) ≤ Z * Hq) :
    a * (A * (C * M0)) ≤ a * (A * (C * M1)) + Z * (S + 2 * Hq) := by
  have u := Nat.mul_le_mul_left a (Nat.mul_le_mul_left A (Nat.mul_le_mul_left C up))
  have l := Nat.mul_le_mul_left a (Nat.mul_le_mul_left A (Nat.mul_le_mul_left C low))
  have e1 : a * (A * (C * (M1 + Wn))) = a * (A * (C * M1)) + a * (A * (C * Wn)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have e2 : Z * (S + 2 * Hq) = Z * (S + Hq) + Z * Hq := by
    rw [Nat.two_mul, ← Nat.add_assoc, Nat.mul_add Z (S + Hq) Hq]
  rw [e1] at l
  rw [e2]
  omega

/-- A conditional statement of secrecy under any continuation after a matched early answer. The
conditions of `veil_secrecy`. Given two families of numbers `real0 kd`, `real1 kd` and two
inequalities: `real0` is at most the count of "yes or an early answer matched" in the first world
(`up`); the count of "yes or an early answer matched" in the second world is at most `real1` plus
the number of variants with a matched early answer (`low`). Then `real0` is at most `real1` with
tolerance `8r · (1 / 2^(d+v+c+2w) + share / keys.length) + 2q / 2^c` in fractions; the
normalization is as in `veil_secrecy`.

How to read this. The inequalities `up` and `low` hold for the counts of the event "the
distinguisher said yes" in any game that, on the variants without a matched early answer,
behaves like `Veil.veilX` with the test `T`, and on the others behaves arbitrarily. Such a game
is not defined in Lean, and that its counts satisfy `up` and `low` is not proved here: these are
conditions. The second stop of the game, Bob's acceptance of the adversary's own sending,
remains in this reading a stop with the verdict `T` on the log; it is removed by
`veil_secrecy_any`. About the devices after a matched early answer this theorem claims nothing:
Alice would issue the key of an attempt that Bob does not have. -/
theorem veil_secrecy_real {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    (dhash : KD → BitVec d → BitVec v) (xu : ExactXU keys hash share)
    (codes0 codes1 : List (BitVec d)) (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) (T : List (Event d v w c m) → Bool)
    (real0 real1 : KD → Nat)
    (up : ∀ kd, real0 kd ≤ veilSum keys hash (dhash kd) codes0 (seenV T) p P)
    (low : ∀ kd, veilSum keys hash (dhash kd) codes1 (seenV T) p P ≤
      real1 kd + veilSum keys hash (dhash kd) codes1 (fun _ _ => false) p P) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r * mass dkeys real0)) ≤
      2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r * mass dkeys real1)) +
      ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
        (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
            (dkeys.length *
              (2 * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)))) +
          2 * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
            (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
              (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))))))) := by
  have main := veil_secrecy dkeys dhash xu codes0 codes1 same p P inc T
  have sumUp : mass dkeys real0 ≤
      mass dkeys (fun kd => veilSum keys hash (dhash kd) codes0 (seenV T) p P) :=
    mass_mono _ up
  have sumLow : mass dkeys (fun kd => veilSum keys hash (dhash kd) codes1 (seenV T) p P) ≤
      mass dkeys real1 +
        mass dkeys (fun kd => veilSum keys hash (dhash kd) codes1 (fun _ _ => false) p P) := by
    rw [← mass_add]
    exact mass_mono _ low
  have stops : 2^c * ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
      (roundSize (((d + v) + c) + (w + w)) m)^r *
      mass dkeys (fun kd => veilSum keys hash (dhash kd) codes1 (fun _ _ => false) p P)) ≤
      dkeys.length * (((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
        (keys.length * (cellsSize (mconc w) (start p) *
          (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))))) := by
    rw [← mass_scale_left, ← mass_scale_left, ← mass_const dkeys]
    exact mass_mono _ (fun kd => veil_stops keys hash (dhash kd) codes1 p P inc)
  have stop' : 2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
      ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
        (roundSize (((d + v) + c) + (w + w)) m)^r *
        mass dkeys (fun kd => veilSum keys hash (dhash kd) codes1 (fun _ _ => false) p P))) ≤
      ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
        ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
            (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)))))) := by
    have s := Nat.mul_le_mul_left
      ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r) stops
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans s (Nat.le_of_eq ?_))
    · ac_rfl
    · ac_rfl
  exact sandwich_arith _ _ _ _ _ _ _ _ _ _ _ sumUp sumLow main stop'

end VeilSecrecy

/-! ## Any stop of the game: a matched early answer and an accepted own sending of the
adversary -/

section AnyStop

variable {K KD : Type} {d v w c m : Nat}

/-- The verdict "a bad outcome of the game occurred". In the game with stops it fires on every
variant where the game was stopped: an early answer matched (such a variant is counted under any
verdict), or Bob accepted the adversary's own sending (the verdict is given on the state with
the forgery mark). It also fires where a forgery of data occurred: the receiver accepted a packet
while the sender sent nothing under that piece, or sent a different text (`checkCell`). The
forgery mark is never cleared: the steps of the game only add it. -/
def badH : State d v w c m → List (BitVec d) → Bool := fun st _ => st.bad

/-- A bad outcome or a matched early answer in the game `Await`, for each data tag hash: at most
the bad outcome of the game `Resume.play` plus `q / 2^c`. There are no conditions on the
stream. -/
theorem await_bad_sum (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (p : Nat) {e r q : Nat} (P : TPlan d v w c m e r q) :
    2^c * qSum keys hash (start p) (game h codes badH p P) ≤
      2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
        realSum keys hash (start p) (compile h toBob badV State.start
          (play toBob p (lowered codes p P)))) +
        keys.length * (cellsSize (mconc w) (start p) *
          (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))) := by
  have settled : settle (mute (game h codes badH p P)) =
      compile h toBob badV State.start (play toBob p (lowered codes p P)) := by
    have h2 : settle (mute (game h codes badH p P)) =
        pcompile h badH State.start [] (play toBob p (lowered codes p P)) :=
      settle_flyT h _ _ P (init p) [] [] [] Watch.start State.start [] (good_init p)
    rw [h2]
    exact pcompile_log h badV _ State.start []
  unfold qSum realSum
  have each : ∀ k : K, 2^c * cellsSum (mconc w) (start p) (fun pool =>
      flyQ hash (game h codes badH p P) k pool (noFlights _ _ _)) ≤
      2^c * (roundSize (((d + v) + c) + (w + w)) m)^e *
        cellsSum (mconc w) (start p) (fun pool =>
          realX hash (compile h toBob badV State.start
            (play toBob p (lowered codes p P))) k pool) +
      cellsSize (mconc w) (start p) *
        (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)) := by
    intro k
    refine cells_affine _ _ _ _ _ _ _ (fun pool => ?_)
    rw [Nat.mul_assoc, ← settled]
    exact probe_bound hash c (game h codes badH p P) (rare_flyT h _ _ P _ _ _ _ _ _ _) k pool
  have all := mass_affine keys _ _ _ _ _ each
  rw [Nat.mul_assoc] at all
  exact all

/-- The estimate of the probability of a stop in the game `Await`: a bad outcome (including
Bob's acceptance of the adversary's own sending) or a matched early answer. The same quantity as
in `Await.await_bound`:
`r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c`, and the same
normalization. The stream is arbitrary. -/
theorem await_bad_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (codes : List (BitVec d)) (p : Nat) {e r q : Nat} (P : TPlan d v w c m e r q)
    (incomplete : P.Incomplete) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        mass dkeys (fun kd => qSum keys hash (start p) (game (dhash kd) codes badH p P))) ≤
      2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
        ((keys.length * 2^(((d + v) + c) + (w + w)))^r *
            (keys.length * (cellsSize (mconc w) (start p) * (r * bound * vol d v w c m r))) +
          dkeys.length *
            (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r))) +
        (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
            (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))))) := by
  have summed := mass_affine dkeys (2^c)
    (2^c * (roundSize (((d + v) + c) + (w + w)) m)^e)
    (keys.length * (cellsSize (mconc w) (start p) *
      (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))))
    (fun kd => qSum keys hash (start p) (game (dhash kd) codes badH p P))
    (fun kd => realSum keys hash (start p) (compile (dhash kd) toBob badV State.start
      (play toBob p (lowered codes p P))))
    (fun kd => by
      rw [Nat.mul_assoc]
      exact await_bad_sum keys hash (dhash kd) codes p P)
  have old := Resume.resume_forgery_bound xu axu big toBob p (lowered codes p P)
    (lowerT_incomplete _ P _ _ _ _ incomplete)
  exact Retry.Await.combine _ _ _ _ _ _ _ summed old

/-- The estimate of the probability of a stop in the game with reading in flight: a bad outcome
(including Bob's acceptance of the adversary's own sending) or a matched early answer. The same
quantity as in `Veil.veil_bound`, and the same normalization; the stream is arbitrary. -/
theorem veil_bad_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (codes : List (BitVec d)) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q)
    (incomplete : P.Incomplete) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r *
          mass dkeys (fun kd => veilSum keys hash (dhash kd) codes badH p P))) ≤
      ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
        (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
          ((keys.length * 2^(((d + v) + c) + (w + w)))^r *
              (keys.length * (cellsSize (mconc w) (start p) * (r * bound * vol d v w c m r))) +
            dkeys.length *
              (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r))) +
          (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
            (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
              (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)))))) := by
  have summed := mass_mono (tapes (advs (((d + v) + c) + (w + w)) w m) e)
    (fun αs => await_bad_bound xu axu big codes p (lift (fun _ => none) αs P)
      (lift_incomplete P _ αs tabOk_none incomplete))
  rw [mass_const, WC.tapes_length, advs_length, mass_scale_left, mass_scale_left, mass_swap,
    mass_congr _ (fun kd => veil_sum_exact keys hash (dhash kd) codes badH
      (fun _ _ => rfl) p P incomplete), mass_scale_left] at summed
  exact summed

/-- Arithmetic of the corollary for any continuation after any stop. -/
theorem any_stop_arith (a A C M0 M1 W0 W1 B0 B1 Z D : Nat) (up : M0 ≤ W0 + B0)
    (low : W1 ≤ M1 + B1) (main : a * (A * (C * W0)) ≤ a * (A * (C * W1)) + Z)
    (bad0 : a * (A * (C * B0)) ≤ D) (bad1 : a * (A * (C * B1)) ≤ D) :
    a * (A * (C * M0)) ≤ a * (A * (C * M1)) + (Z + (D + D)) := by
  have u := Nat.mul_le_mul_left a (Nat.mul_le_mul_left A (Nat.mul_le_mul_left C up))
  have l := Nat.mul_le_mul_left a (Nat.mul_le_mul_left A (Nat.mul_le_mul_left C low))
  have e0 : a * (A * (C * (W0 + B0))) = a * (A * (C * W0)) + a * (A * (C * B0)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have e1 : a * (A * (C * (M1 + B1))) = a * (A * (C * M1)) + a * (A * (C * B1)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [e0] at u
  rw [e1] at l
  omega

/-- Secrecy of the content under any continuation after any stop of the game. The conditions of
`veil_secrecy` and the conditions of the authenticity estimate (the data tag hash is a family
with the estimate `bound`, `dkeys.length ≤ bound · 2^v`). The game `Veil.veilX` is stopped in two
cases: an early answer matched Alice's string; Bob accepted the adversary's own sending. What
happens next the model does not describe. Let `real0 kd` and `real1 kd` be the counts of the event
"the distinguisher said yes" in the two worlds for an arbitrary game that, on the variants
without a stop and without a bad outcome, behaves like `veilX` with the test `T`, and on the
others behaves arbitrarily. This is written as two inequalities: `real0` is at most the count of
"yes or an early answer matched" plus the count of "a bad outcome or an early answer matched" in
the first world (`up`); the count of "yes or an early answer matched" in the second world is at
most `real1` plus the count of "a bad outcome or an early answer matched" in the second (`low`).
Then `real0` is at most `real1` with tolerance
`8r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c +
2 · (r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c)`
in fractions; the normalization is as in `veil_secrecy`.

The game with a continuation is not defined here: the statement is conditional, the conditions
are the inequalities `up` and `low`, and that the counts of some game satisfy them is not proved
in Lean. The reading of the conditions rests on three things. The counts `real0`, `real1` are
taken over the same variants as those of `veilX` (the round hash key, the reserve of masks, the
randomness of all `e` sendings), with the same weights; a continuation that draws fresh
randomness is not covered by this reading. The forgery mark is never cleared, so "without a bad
outcome" is the same as "the verdict `badH` at the end is no". Branches of `veilX` with zero
count do not occur in the game from the start (`Veil.veil_total`). -/
theorem veil_secrecy_any {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (codes0 codes1 : List (BitVec d)) (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) (T : List (Event d v w c m) → Bool)
    (real0 real1 : KD → Nat)
    (up : ∀ kd, real0 kd ≤ veilSum keys hash (dhash kd) codes0 (seenV T) p P +
      veilSum keys hash (dhash kd) codes0 badH p P)
    (low : ∀ kd, veilSum keys hash (dhash kd) codes1 (seenV T) p P ≤
      real1 kd + veilSum keys hash (dhash kd) codes1 badH p P) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r * mass dkeys real0)) ≤
      2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r * mass dkeys real1)) +
      (((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
        (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
            (dkeys.length *
              (2 * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)))) +
          (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
            (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
              (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)))))) +
        (((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
          (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
            ((keys.length * 2^(((d + v) + c) + (w + w)))^r *
                (keys.length *
                  (cellsSize (mconc w) (start p) * (r * bound * vol d v w c m r))) +
              dkeys.length *
                (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r))) +
            (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
              (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
                (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)))))) +
          ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
            (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
              ((keys.length * 2^(((d + v) + c) + (w + w)))^r *
                  (keys.length *
                    (cellsSize (mconc w) (start p) * (r * bound * vol d v w c m r))) +
                dkeys.length *
                  (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r))) +
              (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
                (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
                  (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)))))))) := by
  have main := veil_secrecy dkeys dhash xu codes0 codes1 same p P inc T
  have sumUp : mass dkeys real0 ≤
      mass dkeys (fun kd => veilSum keys hash (dhash kd) codes0 (seenV T) p P) +
        mass dkeys (fun kd => veilSum keys hash (dhash kd) codes0 badH p P) := by
    rw [← mass_add]
    exact mass_mono _ up
  have sumLow : mass dkeys (fun kd => veilSum keys hash (dhash kd) codes1 (seenV T) p P) ≤
      mass dkeys real1 +
        mass dkeys (fun kd => veilSum keys hash (dhash kd) codes1 badH p P) := by
    rw [← mass_add]
    exact mass_mono _ low
  exact any_stop_arith _ _ _ _ _ _ _ _ _ _ _ sumUp sumLow main
    (veil_bad_bound xu axu big codes0 p P inc) (veil_bad_bound xu axu big codes1 p P inc)

/-- Arithmetic of the profile `IC-PILOT-3` for secrecy under any continuation after any stop, in
units of `1 / 2^8448`: the tolerance of `veil_secrecy_any`
`8r · (1 / 2^8448 + 1 / 2^64) + q / 2^64 + 2 · (r / 2^64 + 4r · (1 / 2^8448 + 1 / 2^64) +
q / 2^64)` is at most `(19r + 3q) / 2^64`. Only arithmetic; the passage from counts to fractions
is done by the normalization named in `veil_secrecy`. -/
theorem pilot_any (r q : Nat) :
    q * 2^8384 + 8 * r * (1 + 2^8384) + 2 * (r * 2^8384 + 4 * r * (1 + 2^8384) + q * 2^8384) ≤
      (19 * r + 3 * q) * 2^8384 := by
  have units : ∀ k : Nat, 16 ≤ k →
      q * k + 8 * r * (1 + k) + 2 * (r * k + 4 * r * (1 + k) + q * k) ≤
        (19 * r + 3 * q) * k := by
    intro k hk
    have a : 8 * r * (1 + k) = 8 * r + 8 * (r * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have a4 : 4 * r * (1 + k) = 4 * r + 4 * (r * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have b : r * 16 ≤ r * k := Nat.mul_le_mul_left r hk
    have c1 : (19 * r + 3 * q) * k = 19 * (r * k) + 3 * (q * k) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have pow16 : ∀ n : Nat, 4 ≤ n → 16 ≤ 2^n := fun n hn =>
    Nat.le_trans (by decide : 16 ≤ 2^4) (Nat.pow_le_pow_right (by decide) hn)
  exact units _ (pow16 8384 (by decide))

end AnyStop

/-! ## The distinguisher in a leaf of the strategy -/

section Say

variable {K : Type} {d v w c m : Nat}

/-- The last step of a distinguisher strategy: announce a bit `b`. This is the delivery to the
receiver of the packet `(0, 0)` under the index `N` or `N + 1`, after which the strategy ends; the
index goes into the log as the last record. The step spends no counters. The index `N` can be
arbitrary: the test `heard N` reads only the last record. -/
def say {e r q : Nat} (N : Nat) (b : Bool) : VPlan d v w c m e r q :=
  .deliver (N + (if b then 1 else 0)) (0, 0) (fun _ => .done)

/-- A test on the log that reads the announced bit: the last record is a delivery under the index
`N + 1`. -/
def heard (N : Nat) : List (Event d v w c m) → Bool
  | .inr (.checked n _ _) :: _ => decide (n = N + 1)
  | _ => false

/-- The announced bit reaches the test. In any state of the game, for any reserve and attempts in
flight, the step `say N b` with the test `heard N` gives the verdict `b`. Hence any function of
everything that the strategy received during the game (packets and shares read in flight,
refusals to send, Bob's answers, data packets, outcomes of the checks at the receiver, outcomes
of the step `confirm`) is written as a strategy tree with `say` leaves, and the estimates for
tests on the log apply to all such distinguishers. Caveat: a leaf is read only if the game reached
it. A matched early answer ends the game earlier, and the variant is counted as "yes"; Bob's
acceptance of the adversary's own sending ends the game with the verdict `heard N` on the log at
that moment. The estimates for both stops are `veil_bad_bound` and `veil_secrecy_any`. -/
theorem say_heard (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (k : K) (s : Sys) (mm : Memo)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    {e r q : Nat} (N : Nat) (b : Bool) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    veilX hash h codes (onHist (seenV (heard N))) k s mm air lost g st hist
        (say N b : VPlan d v w c m e r q) pool fl =
      (if b then 1 else 0) * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  cases b with
  | false =>
    show (if decide (N + 0 = N + 1) = true then 1 else 0) * _ = (if false = true then 1 else 0) * _
    rw [decide_eq_false (by omega : ¬(N + 0 = N + 1))]
  | true =>
    show (if decide (N + 1 = N + 1) = true then 1 else 0) * _ = (if true = true then 1 else 0) * _
    rw [decide_eq_true (rfl : N + 1 = N + 1)]

end Say

/-! ## The same-shape condition cannot be dropped -/

section Shape

variable {K : Type} {d v w c m : Nat}

/-- A test on the log: the log has at least one record. -/
def anyRecord : List (Event d v w c m) → Bool
  | [] => false
  | _ :: _ => true

/-- A strategy of one step: ask the sender to seal block 0 under piece 0. It has no attempts,
deliveries or early answers: `e = r = q = 0`. -/
def askBlock : VPlan d v w c m 0 0 0 := .send 0 0 (fun _ => .done)

/-- If block 0 is present in the stream, the request leaves a record in the log for any hashes,
hash key and reserve: piece 0 does not exist yet, so the record holds the packet `(0, 0)`, but
the record is there. -/
theorem ask_present (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (x : BitVec d) (rest : List (BitVec d)) (k : K) (p : Nat)
    (pool : List (MCell w)) :
    veilGame hash h (x :: rest) (seenV anyRecord) k p
      (askBlock : VPlan d v w c m 0 0 0) pool = 1 := rfl

/-- If the stream is empty, the same request leaves no record. -/
theorem ask_absent (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (k : K) (p : Nat) (pool : List (MCell w)) :
    veilGame hash h [] (seenV anyRecord) k p (askBlock : VPlan d v w c m 0 0 0) pool = 0 := rfl

/-- The same-shape condition in `veil_secrecy` cannot be dropped. For any hashes and any number of
shared masks, the strategy `askBlock` with the test "the log has a record" says "yes" in all
variants if the stream is nonempty, and in none if it is empty. The bounds of this strategy are
`e = r = q = 0`, and the additive term on the right of `veil_secrecy` equals zero for them
(`slack … 0 = 0`; the second summand contains the factor `q`). Hence for a nonempty and an empty
stream the inequality `veil_secrecy` would mean `2^c · |dkeys| · |keys| · cellsSize ≤ 0`, which is
false for nonempty key lists. This is an example for streams of different length; for streams of
equal length the condition holds (`sameShape_of_length`). -/
theorem shape_needed (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (x : BitVec d) (rest : List (BitVec d)) (p : Nat) :
    veilSum keys hash h (x :: rest) (seenV anyRecord) p (askBlock : VPlan d v w c m 0 0 0) =
        keys.length * cellsSize (mconc w) (start p) ∧
      veilSum keys hash h [] (seenV anyRecord) p (askBlock : VPlan d v w c m 0 0 0) = 0 := by
  constructor
  · show mass keys (fun k => cellsSum (mconc w) (start p) (fun pool =>
      veilGame hash h (x :: rest) (seenV anyRecord) k p
        (askBlock : VPlan d v w c m 0 0 0) pool)) = _
    rw [mass_congr _ (fun k => Confirm.Loss.cellsSum_congr (mconc w) (start p)
      (fun pool => ask_present hash h x rest k p pool)), mass_const,
      Confirm.Loss.cellsSum_const, Nat.mul_one]
  · show mass keys (fun k => cellsSum (mconc w) (start p) (fun pool =>
      veilGame hash h [] (seenV anyRecord) k p (askBlock : VPlan d v w c m 0 0 0) pool)) = 0
    rw [mass_congr _ (fun k => Confirm.Loss.cellsSum_congr (mconc w) (start p)
      (fun pool => ask_absent hash h k p pool)), mass_const,
      Confirm.Loss.cellsSum_const, Nat.mul_zero, Nat.mul_zero]

end Shape

/-! ## Checking the definitions on small parameters -/

section Small

/-- A run without interference: the attempt is sent and delivered, an answer is received, and
block 0 is sealed under piece 0. The distinguisher says "yes" if the ciphertext of the packet
equals one. -/
def peekRun : VPlan 1 0 1 1 0 1 1 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ => .send 0 0 (fun p => say 5 (decide (p.1 = 1)))))
      .done) .done

/-- The same run, but Alice is restarted before the attempt is delivered. The distinguisher says
"yes" if the sender gave an empty answer instead of a packet. -/
def lateRun : VPlan 1 0 1 1 0 1 1 0 :=
  .start 0 (.cons false .nil) (fun _ _ => .restartA
    (.land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ => .send 0 0 (fun p => say 5 (decide (p = (0, 0))))))
      .done)) .done

/-- A sending request under the mask `i`: the distinguisher says "yes" if the sending took
place. -/
def askRun (i : Nat) : VPlan 1 0 1 1 0 1 0 0 :=
  .start i (.cons false .nil) (fun _ _ => say 5 true) (say 5 false)

/-- The same request, but the distinguisher says "yes" if the sending was refused. -/
def refuseRun (i : Nat) : VPlan 1 0 1 1 0 1 0 0 :=
  .start i (.cons false .nil) (fun _ _ => say 5 false) (say 5 true)

/-- The first packet seen out of two. -/
def seenTwo {L : Nat} : Tape (Option (BitVec L)) 2 → BitVec L
  | .cons (some x) _ => x
  | .cons none _ => 0

/-- Two channels, the first read in flight. The distinguisher says "yes" if the key packet read
is odd. -/
def spyBit : VPlan 1 0 1 1 1 1 0 0 :=
  .start 0 (.cons true (.cons false .nil))
    (fun ko _ => say 5 (decide ((seenTwo ko).getLsbD 0 = true))) (say 5 false)

/-- The count of the game with one shared mask under a constant round hash: one channel. -/
def count0 {e r q : Nat} (codes : List (BitVec 1)) (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  veilGame (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) codes (seenV (heard 5)) () 1 P [(some 0, some 0)]

/-- The same for two channels. -/
def count1 {e r q : Nat} (codes : List (BitVec 1)) (P : VPlan 1 0 1 1 1 e r q) : Nat :=
  veilGame (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) codes (seenV (heard 5)) () 1 P [(some 0, some 0)]

set_option maxRecDepth 100000 in
/-- The definitions are not empty: an example of game counts on small parameters. The block and
the confirmation string are one bit each, the round hash is constant, and there is one shared
mask. The theorems of the module do not apply to this example: a constant hash is not an exact
XOR-universal family. The example checks the definitions, not the estimates.

* Two different nonempty streams of the same shape, `[0]` and `[1]`, the run without interference
  `peekRun`: the distinguisher on the ciphertext of the data packet says "yes" in 8 of 16
  variants in both worlds.
* A stream of a different shape, `[]`: in the same run there is no block, no packet, and "yes"
  occurs in 0 of 16 variants. In this example streams of different shape are distinguishable;
  that the condition `SameShape` cannot be dropped from the theorems is not proved by the
  example (the theorems do not apply to it).
* The run with a restart before delivery (`lateRun`): the sender seals nothing, and the empty
  answer is visible in all 16 variants in both worlds.
* The outcome of a sending request reaches the distinguisher on both branches: under an existing
  mask the sending took place in all 16 variants (`askRun 0`) and there is no refusal in any
  (`refuseRun 0`); under a missing mask there is a refusal in all 16 variants (`refuseRun 1`)
  and no sending in any (`askRun 1`).
* What was read in flight reaches the distinguisher: with two channels, one of them read, the
  key packet is odd in 256 of 512 variants.

This example does not check that the following reach the distinguisher: the tag shares read in
flight, Bob's answer and string, the outcome of the step `confirm`, and the outcome of the check
at the receiver. This is visible from the definition of `Veil.veilX`, where the continuations of
the steps receive these values. -/
theorem small_counts :
    count0 [0] peekRun = 8 ∧ count0 [1] peekRun = 8 ∧ count0 [] peekRun = 0 ∧
      count0 [0] lateRun = 16 ∧ count0 [1] lateRun = 16 ∧
      count0 [0] (askRun 0) = 16 ∧ count0 [0] (askRun 1) = 0 ∧
      count0 [0] (refuseRun 1) = 16 ∧ count0 [0] (refuseRun 0) = 0 ∧
      count1 [0] spyBit = 256 ∧
      (veilSize (((1 + 0) + 1) + (1 + 1)) 1 0)^1 = 16 ∧
      (veilSize (((1 + 0) + 1) + (1 + 1)) 1 1)^1 = 512 := by
  decide

end Small

/-! ## The Toeplitz profile -/

section Profile

variable {s v w c m : Nat}

/-- Secrecy of the data over the whole observed exchange for the Toeplitz profile. A block of
`s + 1` bytes, a data tag of `v` bits, a round tag of `w + 1` bits, a confirmation string of `c`
bits; both hashes are Toeplitz, the keys are uniform and unknown to the adversary; at the start
there are `p` shared masks; the attempt tag is split across channels together with the key. For
any two streams of the same shape, any strategy `P` that reads at most `m` channels out of
`m + 1` in each sending, and any test `T` on the game log, the event "the test said yes, or an
early answer matched" has count in the first world at most that in the second, with tolerance
`8r · (1 / 2^(8(s+1)+v+c+2(w+1)) + 1 / 2^(w+1)) + q / 2^c` in fractions. With the parameters of
the profile `IC-PILOT-3` (`s + 1 = 1024`, `v = c = w + 1 = 64`) this is
`8r / 2^64 + 8r / 2^8448 + q / 2^64`, at most `(9r + q) / 2^64` (`pilot_secret`). The
normalization is as in `veil_secrecy`. This is an estimate for the model, not for the bench
code. -/
theorem toeplitz_secrecy (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) v (w+1) c m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) v (w+1) c m) → Bool) :
    2^c * (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^((8 * (s+1) + v) + c))^r *
        ((2^(w+1) * roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
          (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^r *
          mass (pubDataKeys s v) (fun kd => veilSum (pubKeys s v w c) (Toeplitz.hash (w+1))
            (Toeplitz.hash v kd) codes0 (seenV T) p P))) ≤
      2^c * (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^((8 * (s+1) + v) + c))^r *
        ((2^(w+1) * roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
          (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^r *
          mass (pubDataKeys s v) (fun kd => veilSum (pubKeys s v w c) (Toeplitz.hash (w+1))
            (Toeplitz.hash v kd) codes1 (seenV T) p P))) +
      ((2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^(m+1) * (2^(w+1))^(m+1))^e *
        (2^c * ((roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
            ((pubDataKeys s v).length *
              (2 * (cellsSize (mconc (w+1)) (start p) *
                slack (pubKeys s v w c) (2^(pubBits s v w c)) ((8 * (s+1) + v) + c) (w+1) m
                  r)))) +
          ((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
            (2^((8 * (s+1) + v) + c))^r *
            ((pubDataKeys s v).length * ((pubKeys s v w c).length *
              (cellsSize (mconc (w+1)) (start p) *
                (q * (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^(e + r)))))) :=
  veil_secrecy (pubDataKeys s v) (Toeplitz.hash v)
    (Toeplitz.exact_xu (w+1) (pubBits s v w c)) codes0 codes1 same p P inc T

/-- Secrecy of the content under any continuation after any stop of the game, Toeplitz
profile. The conditions of `toeplitz_secrecy`; the numbers `real0`, `real1` and the inequalities
`up`, `low` are as in `veil_secrecy_any`. Then `real0` is at most `real1` with tolerance
`8r · (1 / 2^(8(s+1)+v+c+2(w+1)) + 1 / 2^(w+1)) + q / 2^c +
2 · (r / 2^v + 4r · (1 / 2^(8(s+1)+v+c+2(w+1)) + 1 / 2^(w+1)) + q / 2^c)` in fractions. With the
parameters of the profile `IC-PILOT-3` (`s + 1 = 1024`, `v = c = w + 1 = 64`) this is at most
`(19r + 3q) / 2^64` (`pilot_any`). The normalization is as in `veil_secrecy`. The statement is
conditional: the game with a continuation is not defined. This is an estimate for the model, not
for the bench code. -/
theorem toeplitz_secrecy_any (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) v (w+1) c m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) v (w+1) c m) → Bool) (real0 real1 : List Bool → Nat)
    (up : ∀ kd, real0 kd ≤
      veilSum (pubKeys s v w c) (Toeplitz.hash (w+1)) (Toeplitz.hash v kd) codes0 (seenV T) p P +
        veilSum (pubKeys s v w c) (Toeplitz.hash (w+1)) (Toeplitz.hash v kd) codes0 badH p P)
    (low : ∀ kd,
      veilSum (pubKeys s v w c) (Toeplitz.hash (w+1)) (Toeplitz.hash v kd) codes1 (seenV T) p P ≤
        real1 kd +
          veilSum (pubKeys s v w c) (Toeplitz.hash (w+1)) (Toeplitz.hash v kd) codes1 badH p P) :
    2^c * (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^((8 * (s+1) + v) + c))^r *
        ((2^(w+1) * roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
          (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^r *
          mass (pubDataKeys s v) real0)) ≤
      2^c * (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^((8 * (s+1) + v) + c))^r *
        ((2^(w+1) * roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
          (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^r *
          mass (pubDataKeys s v) real1)) +
      (((2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^(m+1) * (2^(w+1))^(m+1))^e *
        (2^c * ((roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
            ((pubDataKeys s v).length *
              (2 * (cellsSize (mconc (w+1)) (start p) *
                slack (pubKeys s v w c) (2^(pubBits s v w c)) ((8 * (s+1) + v) + c) (w+1) m
                  r)))) +
          ((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
            (2^((8 * (s+1) + v) + c))^r *
            ((pubDataKeys s v).length * ((pubKeys s v w c).length *
              (cellsSize (mconc (w+1)) (start p) *
                (q * (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^(e + r)))))) +
        (((2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^(m+1) * (2^(w+1))^(m+1))^e *
          (2^c * ((roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
            (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
                ((pubKeys s v w c).length * (cellsSize (mconc (w+1)) (start p) *
                  (r * 2^(8 * s + 7) * vol (8 * (s+1)) v (w+1) c m r))) +
              (pubDataKeys s v).length * (cellsSize (mconc (w+1)) (start p) *
                slack (pubKeys s v w c) (2^(pubBits s v w c)) ((8 * (s+1) + v) + c) (w+1) m
                  r))) +
            ((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
              (2^((8 * (s+1) + v) + c))^r *
              ((pubDataKeys s v).length * ((pubKeys s v w c).length *
                (cellsSize (mconc (w+1)) (start p) *
                  (q * (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^(e + r)))))) +
          ((2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^(m+1) * (2^(w+1))^(m+1))^e *
            (2^c * ((roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
              (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
                  ((pubKeys s v w c).length * (cellsSize (mconc (w+1)) (start p) *
                    (r * 2^(8 * s + 7) * vol (8 * (s+1)) v (w+1) c m r))) +
                (pubDataKeys s v).length * (cellsSize (mconc (w+1)) (start p) *
                  slack (pubKeys s v w c) (2^(pubBits s v w c)) ((8 * (s+1) + v) + c) (w+1) m
                    r))) +
              ((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
                (2^((8 * (s+1) + v) + c))^r *
                ((pubDataKeys s v).length * ((pubKeys s v w c).length *
                  (cellsSize (mconc (w+1)) (start p) *
                    (q * (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^(e + r)))))))) :=
  veil_secrecy_any (Toeplitz.exact_xu (w+1) (pubBits s v w c)) (Toeplitz.axu v (8 * s + 7))
    (by rw [Toeplitz.lists_length, Nat.pow_add]; exact Nat.le_refl _)
    codes0 codes1 same p P inc T real0 real1 up low

/-- Arithmetic of the profile `IC-PILOT-3` for secrecy, in units of `1 / 2^8448`: the tolerance
`8r · (1 / 2^8448 + 1 / 2^64) + q / 2^64` is at most `(9r + q) / 2^64`, and with the doubled
summand of early answers (`veil_secrecy_real`) at most `(9r + 2q) / 2^64`. Only arithmetic: that
the tolerances in fractions are obtained from the count of `toeplitz_secrecy` by dividing by the
denominator named in `veil_secrecy` is not proved here; this conversion is done by hand. -/
theorem pilot_secret (r q : Nat) :
    q * 2^8384 + 8 * r * (1 + 2^8384) ≤ (9 * r + q) * 2^8384 ∧
      2 * (q * 2^8384) + 8 * r * (1 + 2^8384) ≤ (9 * r + 2 * q) * 2^8384 := by
  have units : ∀ k : Nat, 8 ≤ k →
      q * k + 8 * r * (1 + k) ≤ (9 * r + q) * k ∧
        2 * (q * k) + 8 * r * (1 + k) ≤ (9 * r + 2 * q) * k := by
    intro k hk
    have a : 8 * r * (1 + k) = 8 * r + 8 * (r * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have b : r * 8 ≤ r * k := Nat.mul_le_mul_left r hk
    have c1 : (9 * r + q) * k = 9 * (r * k) + q * k := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have c2 : (9 * r + 2 * q) * k = 9 * (r * k) + 2 * (q * k) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have pow8 : ∀ n : Nat, 3 ≤ n → 8 ≤ 2^n := fun n hn =>
    Nat.le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hn)
  exact units _ (pow8 8384 (by decide))

end Profile

end Conceal
end Retry
