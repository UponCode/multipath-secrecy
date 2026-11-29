import Handout

set_option autoImplicit false

/-!
# An adversary that remembers what it read in flight

In the theorems on a chain of sessions (`Rollover.lean`, `ChainBad.lean`, `Compose.lean`,
`Handout.lean`) the stream, the strategy, the check and the guesses of the next session are
functions of the log of that session and of the receipt value, and the verdict of the last
session is a function of its log. What the strategy read in flight (the key packets and the tag
shares from the tapped channels) is not in the log: the delivery step of an attempt does not
write the observations into the log (`Veil.vGrow`). A real adversary remembers what it read.
Before this module the answer was an argument: "the strategy can write what it read into the
log itself". Here it is lemmas.

## What is proved

* `record N P` is the strategy `P` that, after every sending that took place, puts a delivery
  step of the zero packet under the index `N + 2 + obsCode ko to`, where `ko`, `to` are exactly
  what the game passed to its continuation: the key packets and the tag shares from the tapped
  channels (`record_start`). The code is injective (`obsCode_inj`).
* The record uses no indices and leaves the strategy admissible. The indices `e`, `r`, `q` are
  the type of the strategy, and it is the same. The strategy reads no more channels
  (`record_incomplete`), requests no new blocks (`record_skipsFrom`), and occupies no reserved
  indices (`record_reserved`). The theorems on the chain have no other conditions on the
  strategy.
* The record step changes only the log. Therefore everything that does not read the records
  runs as with the strategy `P`: if the payoffs do not read the records of deliveries under
  indices from `N + 2` (below, simply "the records"), the count of the game with the strategy
  `record N P` equals the count with the strategy `P`. This is proved for the game on a stream
  `Carry.veilG` (`record_free`) and for the game of the device `Adaptive.veilT`
  (`record_freeT`); in the second one the block selection rule must additionally not read the
  records (`QuietText`): this holds for the ticket of the device and for the blocks that the
  device composes itself (`quiet_deviceText`, `quiet_madeText`). For the games from the
  secret: the last session (`last_free`), a session with a rollover on a stream (`chain_free`),
  with the ticket of the device (`device_free`), with the blocks of the device (`made_free`).
  The record and the marks `Transfer.annotate` commute (`annotate_record`).
* The bounds for an adversary with memory are the same chain theorems, applied to a strategy
  with the record; the next stage receives the list of codes of what was read (`heard`), and
  the numbers are the same: the last session is `recall_last` (the verdict receives the
  codes), `recall_bad_last`, and the same steps for the chains of the device
  (`recall_made_last`, `recall_made_bad_last`, `recall_spare_last`); a session with a rollover
  on a stream is `recall_roll`, `recall_bad`; a session with a rollover in which the device
  composes the blocks is `recall_made` (two worlds), `recall_made_bad` (bad outcome),
  `recall_spare` (comparison of the supplied keys with random strings).

How this fits together. An adversary that acts by the strategy `P` and remembers what it read
in flight is represented by the strategy `record N P`. Two facts justify that the
representation is faithful: exactly what the continuation of the strategy received is
recorded (`record_start`), and the record changes only the log, so everything that does not
read the records runs as with `P` (`record_free`, `record_freeT`). The bounds themselves do not
rely on these two lemmas: they are chain theorems for the admissible strategy `record N P`.

## How to read this for a chain

The record is placed in every session of the chain, with the reserved index of that session:
in a session with a rollover it is `record R P0`, in the last one `record N P` with `N` not
less than the delivery bound `r`. The steps of the last session have no condition on `N`, and
the bound holds for every `N`; but for `N < r` the record may land under the index of an
existing piece, and then `record N P` is no longer "`P` with memory" but a different strategy
(`note_inside`). The chain of the following sessions (`next`) is given for every log, so the
whole rest of the chain may depend on the records of the session, not only the next session.

The steps build chains of the same types as the constructors: the last session is
`recall_last` (`Rollover.Sessions`), `recall_bad_last` (`ChainBad.BadChain`),
`recall_made_last` (`Compose.MadeSessions`), `recall_made_bad_last` (`Compose.MadeChain`),
`recall_spare_last` (`Handout.MadeSpare`); a session with a rollover in which the device
composes the blocks is `recall_made`, `recall_made_bad`, `recall_spare`. Therefore the
theorems on a chain of any number of sessions (`Rollover.sessions_tilt`, `ChainBad.chain_bad`,
`Compose.made_sessions`, `Compose.made_chain_bad`, `Handout.made_spare_chain`) apply to them
as they are. The constructors `Sessions.roll` and `BadChain.roll` accept `record R P0` in the
same way: the conditions are given by three lemmas on admissibility; `recall_roll` and
`recall_bad` are the same step written out for one session with a rollover. The constructors
of the chains with the ticket of the device (`Adaptive.DeviceSessions.device`,
`Adaptive.DeviceChain.device`) and of the chains with spare blocks on a stream
(`Spare.SpareChain.roll`) accept `record R P0` in the same way: their conditions on the
strategy are the same; there are no separate `recall_…` steps for these three chains. The
profile theorems are special cases of the same steps with the same conditions on the strategy.

## Assumptions

* The reserved index is not less than the number of pieces that can appear in the game: in
  `record_free` and `record_freeT` this is the condition `st.cells.length + r ≤ N`, in the
  lemmas on the games from the secret it is `r ≤ R` (`r ≤ N`). Then the indices of the records
  lie beyond the pieces, and the record step changes only the log. Under the index of an
  existing piece such a step consumes the copy of the receiver (`note_inside`).
* In the lemmas on equality of counts the payoffs do not read the records (`QuietLeaf`); the
  payoffs at the stop points additionally do not read the rest of the strategy (`Quiet`); in
  `last_free` the verdict does not read the records. For payoffs that do read the records,
  equality is not claimed: the record changes the log. In the steps `recall_…` the payoffs
  read the log with the records, and the bound for them is given by the chain theorem itself.
  There are no lemmas here saying that the payoffs `Rollover.rollLeaf`, `Chain.badLeaf` with
  the given functions of the log do not read the records: in `chain_free`, `device_free`,
  `made_free` this is a condition.
* The list `heard N ℓ` is the list of codes of what was read if `P` itself does not bring
  packets under indices from `N + 2`. Such steps change nothing but the log for `P` as well; a
  strategy with them is covered by the chain theorems as it is, but its own records in `heard`
  are indistinguishable from the records of `record`.
* Everything else is as in the theorems on which the module relies.

## What is not here

* A game in which what was read is stored separately from the log. The memory of the
  adversary here is the records of deliveries in the log, made by its own strategy.
* What was read at a sending that is refused: the continuation of the strategy in this branch
  receives nothing, and there is nothing to record.
* A record of what the strategy learns from the game besides what it read in flight. The game
  writes to the log itself: the packet of every sending of a block that took place, the answer
  to every delivery of a packet, the answer and the string of the receiver at every delivery
  of an attempt. Four outcomes are not written to the log: a block is not sent (the
  continuation receives the zero packet), the sending of an attempt is refused, there is no
  attempt in flight, the answer of the confirm step (in a session with a rollover the answer
  "yes" leaves the mark `Transfer.annotate`). They are determined by the ledger of the sides, and
  the ledger by the events of the log and the strategy; that the next stage can compute them from
  the log is a reading of the definition of the game, and there is no lemma about it.
* Statements about the program of the bench.
-/
namespace Retry
namespace Recall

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

/-! ## The code of what was read in flight -/

section Code

/-- The code of one share: `0` if the channel is not read, otherwise the number of the share
plus one. -/
def optNat {L : Nat} : Option (BitVec L) → Nat
  | none => 0
  | some x => x.toNat + 1

theorem optNat_lt {L : Nat} (o : Option (BitVec L)) : optNat o < 2^L + 1 := by
  cases o with
  | none => exact Nat.succ_pos _
  | some x => exact Nat.succ_lt_succ x.isLt

theorem optNat_inj {L : Nat} (a b : Option (BitVec L)) (h : optNat a = optNat b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact absurd h (Nat.succ_ne_zero _).symm
  | some x =>
    cases b with
    | none => exact absurd h (Nat.succ_ne_zero _)
    | some y => rw [BitVec.eq_of_toNat_eq (Nat.succ.inj h)]

/-- The code of the set of shares from the channels of one attempt: a representation in base
`2^L + 1`. -/
def tapeNat {L : Nat} : {n : Nat} → Tape (Option (BitVec L)) n → Nat
  | _, .nil => 0
  | _, .cons o t => optNat o + (2^L + 1) * tapeNat t

theorem tapeNat_lt {L : Nat} : ∀ {n : Nat} (t : Tape (Option (BitVec L)) n),
    tapeNat t < (2^L + 1)^n
  | _, .nil => Nat.one_pos
  | _, .cons o t => by
    have ho := optNat_lt o
    have ht := tapeNat_lt t
    have step : optNat o + (2^L + 1) * tapeNat t < (2^L + 1) * (tapeNat t + 1) := by
      rw [Nat.mul_succ]
      omega
    have le : (2^L + 1) * (tapeNat t + 1) ≤ (2^L + 1) * (2^L + 1)^_ :=
      Nat.mul_le_mul_left _ ht
    show optNat o + (2^L + 1) * tapeNat t < (2^L + 1)^(_ + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((2^L + 1)^_) (2^L + 1)]
    exact Nat.lt_of_lt_of_le step le

/-- The base representation is unique: the summand is less than the base, and the summand and
the multiplier are recovered from the sum. -/
theorem base_inj (B a a' k k' : Nat) (ha : a < B) (ha' : a' < B)
    (h : a + B * k = a' + B * k') : a = a' ∧ k = k' := by
  have hm := congrArg (· % B) h
  simp only [Nat.add_mul_mod_self_left] at hm
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at hm
  refine ⟨hm, ?_⟩
  rw [hm] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_le_of_lt (Nat.zero_le _) ha')
    (Nat.add_left_cancel h)

theorem tapeNat_inj {L : Nat} : ∀ {n : Nat} (a b : Tape (Option (BitVec L)) n),
    tapeNat a = tapeNat b → a = b
  | _, .nil, .nil, _ => rfl
  | _, .cons o1 t1, .cons o2 t2, h => by
    have both := base_inj (2^L + 1) (optNat o1) (optNat o2) (tapeNat t1) (tapeNat t2)
      (optNat_lt o1) (optNat_lt o2) h
    rw [optNat_inj o1 o2 both.1, tapeNat_inj t1 t2 both.2]

/-- The code of what the strategy read in flight at one sending: the key packets from the
tapped channels and the tag shares from the same channels. -/
def obsCode {L w n : Nat} (ko : Tape (Option (BitVec L)) n) (to : Tape (Option (BitVec w)) n) :
    Nat :=
  tapeNat ko + (2^L + 1)^n * tapeNat to

/-- The code is injective: it recovers everything that was read at this sending. -/
theorem obsCode_inj {L w n : Nat} (ko ko' : Tape (Option (BitVec L)) n)
    (to to' : Tape (Option (BitVec w)) n) (h : obsCode ko to = obsCode ko' to') :
    ko = ko' ∧ to = to' := by
  have both := base_inj ((2^L + 1)^n) (tapeNat ko) (tapeNat ko') (tapeNat to) (tapeNat to')
    (tapeNat_lt ko) (tapeNat_lt ko') h
  exact ⟨tapeNat_inj ko ko' both.1, tapeNat_inj to to' both.2⟩

end Code

/-! ## A strategy that records what it read into the log -/

section Record

variable {d v w c m : Nat}

/-- The strategy `P` that, after every sending that took place, writes into the log what it
read in flight. The record is a `deliver` step under the index `N + 2 + obsCode ko to` with the
zero packet: `ko` and `to` are exactly the key packets and the tag shares that the game passed
to the continuation of the strategy at this step. If there are no pieces with such indices,
the step changes only the log (`Transfer.check_beyond`). The other steps and the indices of the
strategy do not change. The indices `N` and `N + 1` are occupied by the marks
`Transfer.annotate`. -/
def record (N : Nat) :
    {e r q : Nat} → VPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, .done => .done
  | _, _, _, .send n j next => .send n j (fun p => record N (next p))
  | _, _, _, .deliver n p next => .deliver n p (fun ok => record N (next ok))
  | _, _, _, .start i taps next refused =>
    .start i taps
      (fun ko to => .deliver (N + 2 + obsCode ko to) (0, 0) (fun _ => record N (next ko to)))
      (record N refused)
  | _, _, _, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo (fun acc rp => record N (next acc rp)) (record N absent)
  | _, _, _, .early i z next => .early i z (record N next)
  | _, _, _, .confirm i next => .confirm i (fun b => record N (next b))
  | _, _, _, .restartA next => .restartA (record N next)
  | _, _, _, .restartB next => .restartB (record N next)
  | _, _, _, .solo i key tg next => .solo i key tg (record N next)

/-- What exactly is recorded: after a sending comes a step under the index with the code of
what the continuation received. This is the definition of `record` written out for the
sending step. -/
theorem record_start (N : Nat) {e r q : Nat} (i : Nat) (taps : Tape Bool (m+1))
    (next : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1) →
      Tape (Option (BitVec w)) (m+1) → VPlan d v w c m e r q)
    (refused : VPlan d v w c m (e+1) r q) :
    record N (.start i taps next refused) =
      .start i taps
        (fun ko to => .deliver (N + 2 + obsCode ko to) (0, 0) (fun _ => record N (next ko to)))
        (record N refused) := rfl

/-- The record does not change how many channels the strategy reads in each sending. -/
theorem record_incomplete (N : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), P.Incomplete → (record N P).Incomplete
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => record_incomplete N (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => record_incomplete N (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨h.1, fun ko to _ => record_incomplete N (next ko to) (h.2.1 ko to),
      record_incomplete N refused h.2.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => record_incomplete N (next acc rp) (h.1 acc rp),
      record_incomplete N absent h.2⟩
  | _, _, _, .early _ _ next, h => record_incomplete N next h
  | _, _, _, .confirm _ next, h => fun b => record_incomplete N (next b) (h b)
  | _, _, _, .restartA next, h => record_incomplete N next h
  | _, _, _, .restartB next, h => record_incomplete N next h
  | _, _, _, .solo _ _ _ next, h => record_incomplete N next h

/-- The record adds no requests for blocks. -/
theorem record_skips (N j : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Skips j P → Skips j (record N P)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => ⟨h.1, fun p => record_skips N j (next p) (h.2 p)⟩
  | _, _, _, .deliver _ _ next, h => fun ok => record_skips N j (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to _ => record_skips N j (next ko to) (h.1 ko to), record_skips N j refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => record_skips N j (next acc rp) (h.1 acc rp), record_skips N j absent h.2⟩
  | _, _, _, .early _ _ next, h => record_skips N j next h
  | _, _, _, .confirm _ next, h => fun b => record_skips N j (next b) (h b)
  | _, _, _, .restartA next, h => record_skips N j next h
  | _, _, _, .restartB next, h => record_skips N j next h
  | _, _, _, .solo _ _ _ next, h => record_skips N j next h

theorem record_skipsFrom (N j : Nat) {e r q : Nat} (P : VPlan d v w c m e r q)
    (h : SkipsFrom j P) : SkipsFrom j (record N P) :=
  fun i hi => record_skips N i P (h i hi)

/-- The record does not occupy the reserved indices `N` and `N + 1`. -/
theorem record_reserved (N : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Reserved N P → Reserved N (record N P)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => record_reserved N (next p) (h p)
  | _, _, _, .deliver _ _ next, h => ⟨h.1, fun ok => record_reserved N (next ok) (h.2 ok)⟩
  | _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => ⟨⟨by omega, by omega⟩, fun _ => record_reserved N (next ko to) (h.1 ko to)⟩,
      record_reserved N refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => record_reserved N (next acc rp) (h.1 acc rp), record_reserved N absent h.2⟩
  | _, _, _, .early _ _ next, h => record_reserved N next h
  | _, _, _, .confirm _ next, h => fun b => record_reserved N (next b) (h b)
  | _, _, _, .restartA next, h => record_reserved N next h
  | _, _, _, .restartB next, h => record_reserved N next h
  | _, _, _, .solo _ _ _ next, h => record_reserved N next h

end Record

/-! ## The record changes nothing in the game -/

section Free

variable {K : Type} {d v w c m : Nat}

/-- The log without the records of deliveries of packets under indices from `N + 2`. The
records of sent packets remain under any index. -/
def unmark (N : Nat) : List (Event d v w c m) → List (Event d v w c m)
  | [] => []
  | .inl t :: log => .inl t :: unmark N log
  | .inr (.sent n p) :: log => .inr (.sent n p) :: unmark N log
  | .inr (.checked n p ok) :: log =>
    if N + 2 ≤ n then unmark N log else .inr (.checked n p ok) :: unmark N log

/-- The codes from the records of deliveries under indices from `N + 2`, from newest to
oldest. In the log of the game of the strategy `record N P`, in which `P` itself brings no
packets under such indices, these are the codes of what was read in flight at every sending
that took place. -/
def heard (N : Nat) : List (Event d v w c m) → List Nat
  | [] => []
  | .inl _ :: log => heard N log
  | .inr (.sent _ _) :: log => heard N log
  | .inr (.checked n _ _) :: log =>
    if N + 2 ≤ n then (n - (N + 2)) :: heard N log else heard N log

theorem unmark_note (N code : Nat) (p : Packet d v) (ok : Bool)
    (log : List (Event d v w c m)) :
    unmark N (.inr (.checked (N + 2 + code) p ok) :: log) = unmark N log := by
  show (if N + 2 ≤ N + 2 + code then _ else _) = _
  split
  · rfl
  · omega

theorem heard_note (N code : Nat) (p : Packet d v) (ok : Bool)
    (log : List (Event d v w c m)) :
    heard N (.inr (.checked (N + 2 + code) p ok) :: log) = code :: heard N log := by
  show (if N + 2 ≤ N + 2 + code then _ else _) = _
  split
  · rw [Nat.add_sub_cancel_left]
  · omega

/-- Two states of the game with data differ only in the records of deliveries under indices
from `N + 2`: the pieces and the forgery mark are the same, the logs without such records
coincide. -/
def Same (N : Nat) (st st' : State d v w c m) : Prop :=
  st.cells = st'.cells ∧ st.bad = st'.bad ∧ unmark N st.log = unmark N st'.log

theorem same_send (N : Nat) (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d)
    (st st' : State d v w c m) (hS : Same N st st') :
    (stepSend h n x st).1 = (stepSend h n x st').1 ∧
      Same N (stepSend h n x st).2 (stepSend h n x st').2 := by
  obtain ⟨hc, hb, hl⟩ := hS
  unfold stepSend
  rw [hc]
  exact ⟨rfl, rfl, hb, congrArg (fun l => (.inr (.sent n _) : Event d v w c m) :: l) hl⟩

theorem same_check (N : Nat) (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v)
    (st st' : State d v w c m) (hS : Same N st st') :
    (stepCheck h n p st).1 = (stepCheck h n p st').1 ∧
      opened h n p st = opened h n p st' ∧
      Same N (stepCheck h n p st).2 (stepCheck h n p st').2 := by
  obtain ⟨hc, hb, hl⟩ := hS
  unfold stepCheck opened
  rw [hc, hb]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  show (if N + 2 ≤ n then _ else _) = (if N + 2 ≤ n then _ else _)
  rw [hl]

theorem same_grow (N : Nat) (st st' : State d v w c m) (ack acc : Bool)
    (ca cb : BitVec (d + v)) (rp : Option (BitVec c)) (hS : Same N st st') :
    Same N (vGrow st ack acc ca cb rp) (vGrow st' ack acc ca cb rp) := by
  obtain ⟨hc, hb, hl⟩ := hS
  unfold vGrow
  rw [hc]
  exact ⟨rfl, hb, congrArg (fun l => (.inl _ : Event d v w c m) :: l) hl⟩

theorem feed_eq {α : Type} (o : Option α) (f g : α → Nat) (a b : Nat)
    (hf : ∀ x, f x = g x) (ha : a = b) : feed o f a = feed o g b := by
  cases o with
  | none => exact ha
  | some x => exact hf x

theorem trySolo_eq {g w : Nat} (a b : Nat) (f f1 : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : a = b)
    (hc : ∀ rs, f rs = f1 rs) :
    trySolo a f hf key tg ob rest = trySolo b f1 hf key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some bb =>
    show (if tag hf bb key = tg then a else f rest) = (if tag hf bb key = tg then b else f1 rest)
    rw [ha, hc rest]

/-- Recording what was read changes nothing in the game on a stream. Let the payoffs of the
leaves `Lf` and the payoffs at the stop points `Cf` not read the records of deliveries under
indices from `N + 2`: on states that differ only in such records they are equal (`hL`, `hC`);
`Cf` additionally does not read the rest of the strategy. Then the count of the game with the
strategy `record N P` equals the count of the game with the strategy `P`. The statement is
wider: the games start from two states `st`, `st'` that differ only in such records (`Same`).

The last condition, `st.cells.length + r ≤ N`: there will be no more than `N` pieces in the
game. A delivery of an attempt adds one piece and consumes one unit of the index `r`; an adversary's
own sending consumes one unit of `r` and adds no pieces; the other steps do not change the number of
pieces. At the start of the game there are no pieces, so `r ≤ N` suffices there. -/
theorem record_free (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (N : Nat)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hL : ∀ e s air lost g (st st' : State d v w c m) hist, Same N st st' →
      Lf e s air lost g st hist = Lf e s air lost g st' hist)
    (hC : ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g
        (st st' : State d v w c m) hist (next next' : VPlan d v w c m e r q) pool fl,
      Same N st st' →
      Cf e stop k s mm air lost g st hist next pool fl =
        Cf e stop k s mm air lost g st' hist next' pool fl)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st st' : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      Same N st st' → st.cells.length + r ≤ N →
      veilG hash h codes Lf Cf k s mm air lost g st hist (record N P) pool fl =
        veilG hash h codes Lf Cf k s mm air lost g st' hist P pool fl
  | _, _, _, .done, s, _, air, lost, g, st, st', hist, _, _, hS, _ =>
    hL _ s air lost g st st' hist hS
  | _, _, _, .send n j next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, veilG]
    refine feed_eq _ _ _ _ _ (fun x => ?_)
      (record_free hash h codes N Lf Cf hL hC k (next (0, 0)) s mm air lost g st st' hist pool
        fl hS hc)
    have ss := same_send N h n x st st' hS
    have ln : (stepSend h n x st).2.cells.length = st.cells.length := modifyAt_length _ _ _ _
    split
    · exact record_free hash h codes N Lf Cf hL hC k (next (0, 0)) s mm air lost g st st' hist
        pool fl hS hc
    · rw [ss.1]
      exact record_free hash h codes N Lf Cf hL hC k _ s mm air lost g _ _ hist pool fl ss.2
        (by rw [ln]; exact hc)
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, veilG]
    have ss := same_check N h n p st st' hS
    have ln : (stepCheck h n p st).2.cells.length = st.cells.length := modifyAt_length _ _ _ _
    rw [ss.1, ss.2.1]
    exact record_free hash h codes N Lf Cf hL hC k _ s mm air lost g _ _ _ pool fl ss.2.2
      (by rw [ln]; exact hc)
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, st', hist, pool, fl, hS,
      hc => by
    simp only [record, veilG]
    split
    · refine feed_eq _ _ _ _ _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      have nb := check_beyond h
        (N + 2 + obsCode (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
        (0, 0) st (by omega)
      rw [nb.2.1, nb.2.2]
      exact record_free hash h codes N Lf Cf hL hC k _ s mm (i :: air) lost g _ st' hist _ _
        ⟨hS.1, hS.2.1, (unmark_note N _ _ _ _).trans hS.2.2⟩ hc
    · exact record_free hash h codes N Lf Cf hL hC k refused s mm air lost g st st' hist pool
        fl hS hc
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, st', hist, pool,
      fl, hS, hc => by
    simp only [record, veilG]
    split
    · refine feed_eq _ _ _ _ _ (fun f => ?_) rfl
      exact record_free hash h codes N Lf Cf hL hC k _ _ _ _ _ _ _ _ hist _ _
        (same_grow N st st' _ _ _ _ _ hS)
        (by
          show (st.cells ++ [_]).length + _ ≤ N
          rw [List.length_append, List.length_singleton]
          omega)
    · exact record_free hash h codes N Lf Cf hL hC k absent s mm air lost g st st' hist pool fl
        hS hc
  | _, _, _, .early i z next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, veilG]
    split
    · refine feed_eq _ _ _ _ _ (fun f => ?_)
        (record_free hash h codes N Lf Cf hL hC k next s mm air (i :: lost) g st st' hist pool
          fl hS hc)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st st' hist _ next pool fl hS
      · exact record_free hash h codes N Lf Cf hL hC k next s mm air (i :: lost) g st st' hist
          pool fl hS hc
    · exact record_free hash h codes N Lf Cf hL hC k next s mm air lost g st st' hist pool fl
        hS hc
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, veilG]
    rw [hS.1]
    exact feed_eq _ _ _ _ _
      (fun ok => record_free hash h codes N Lf Cf hL hC k _ _ mm air lost _ st st' hist pool fl
        hS hc)
      (record_free hash h codes N Lf Cf hL hC k (next false) s mm air lost g st st' hist pool
        fl hS hc)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, veilG]
    exact record_free hash h codes N Lf Cf hL hC k next _ mm air air g st st' hist pool fl hS
      hc
  | _, _, _, .restartB next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, veilG]
    exact record_free hash h codes N Lf Cf hL hC k next _ mm air lost g st st' hist pool fl hS
      hc
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, veilG]
    exact trySolo_eq _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st st' hist _ next pool fl hS)
      (fun rest => record_free hash h codes N Lf Cf hL hC k next _ mm air lost g st st' hist
        rest fl hS (by omega))

end Free

/-! ## The game of a session with a rollover: the record and the name marks -/

section Chain

variable {K : Type} {d v w c m : Nat}

/-- The record of what was read and the marks `Transfer.annotate` can be placed in either
order: the resulting strategy is the same. -/
theorem annotate_record (N : Nat) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q),
      annotate N tk (record N P) = record N (annotate N tk P)
  | _, _, _, .done => rfl
  | _, _, _, .send n j next => by
    have ih : (fun p => annotate N tk (record N (next p))) =
        (fun p => record N (annotate N tk (next p))) :=
      funext (fun p => annotate_record N tk (next p))
    simp only [record, annotate]
    cases tk j
    · simp only [record]
      rw [ih]
    · simp only [record]
      rw [ih]
  | _, _, _, .deliver n p next => by
    have ih : (fun ok => annotate N tk (record N (next ok))) =
        (fun ok => record N (annotate N tk (next ok))) :=
      funext (fun ok => annotate_record N tk (next ok))
    simp only [record, annotate]
    rw [ih]
  | _, _, _, .start i taps next refused => by
    have ih : (fun ko to => annotate N tk (record N (next ko to))) =
        (fun ko to => record N (annotate N tk (next ko to))) :=
      funext (fun ko => funext (fun to => annotate_record N tk (next ko to)))
    simp only [record, annotate]
    rw [annotate_record N tk refused]
    congr 1
    funext ko to
    rw [congrFun (congrFun ih ko) to]
  | _, _, _, .land i edits tagEdits echo next absent => by
    have ih : (fun acc rp => annotate N tk (record N (next acc rp))) =
        (fun acc rp => record N (annotate N tk (next acc rp))) :=
      funext (fun acc => funext (fun rp => annotate_record N tk (next acc rp)))
    simp only [record, annotate]
    rw [annotate_record N tk absent]
    congr 1
    funext acc rp
    rw [congrFun (congrFun ih acc) rp]
  | _, _, _, .early i z next => by
    simp only [record, annotate]
    rw [annotate_record N tk next]
  | _, _, _, .confirm i next => by
    simp only [record, annotate]
    congr 1
    funext b
    cases b
    · exact annotate_record N tk (next false)
    · simp only [record]
      rw [annotate_record N tk (next true)]
  | _, _, _, .restartA next => by
    simp only [record, annotate]
    rw [annotate_record N tk next]
  | _, _, _, .restartB next => by
    simp only [record, annotate]
    rw [annotate_record N tk next]
  | _, _, _, .solo i key tg next => by
    simp only [record, annotate]
    rw [annotate_record N tk next]

/-- The payoff of a leaf does not read the records of deliveries under indices from `N + 2`. -/
def QuietLeaf (N : Nat) (Lf : LeafPay d v w c m) : Prop :=
  ∀ e s air lost g (st st' : State d v w c m) hist, Same N st st' →
    Lf e s air lost g st hist = Lf e s air lost g st' hist

/-- The payoff at a stop point reads neither the records of deliveries under indices from
`N + 2` nor the rest of the strategy. -/
def Quiet (N : Nat) (Cf : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g (st st' : State d v w c m) hist
    (next next' : VPlan d v w c m e r q) pool fl, Same N st st' →
    Cf e stop k s mm air lost g st hist next pool fl =
      Cf e stop k s mm air lost g st' hist next' pool fl

theorem quiet_noCont (N : Nat) : Quiet N (noCont (K := K) (d := d) (v := v) (w := w) (c := c)
    (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem quiet_allCont (N : Nat) : Quiet N (allCont (K := K) (d := d) (v := v) (w := w)
    (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem quiet_afterMark (N : Nat) (Cf : Cont K d v w c m) (hq : Quiet N Cf) :
    Quiet N (afterMark Cf) :=
  fun e r q stop k s mm air lost g st st' hist next next' pool fl hS =>
    hq e r q stop k s mm air lost g st st' hist (thenMark next) (thenMark next') pool fl hS

theorem quiet_after (N n j : Nat) (Cf : Cont K d v w c m) (hq : Quiet N Cf) :
    Quiet N (after n j Cf) :=
  fun e r q stop k s mm air lost g st st' hist next next' pool fl hS =>
    hq e r q stop k s mm air lost g st st' hist (thenSend n j next) (thenSend n j next') pool
      fl hS

theorem quiet_afters (N : Nat) (Cf : Cont K d v w c m) (hq : Quiet N Cf) :
    ∀ (ns : List Nat) (j : Nat), Quiet N (afters ns j Cf)
  | [], _ => hq
  | n :: ns, j => quiet_after N n j _ (quiet_afters N Cf hq ns (j + 1))

theorem quiet_sumCont {X : Type} (N : Nat) (xs : List X) (C : X → Cont K d v w c m)
    (hq : ∀ x, Quiet N (C x)) : Quiet N (sumCont xs C) :=
  fun e r q stop k s mm air lost g st st' hist next next' pool fl hS =>
    mass_congr xs (fun x => hq x e r q stop k s mm air lost g st st' hist next next' pool fl hS)

end Chain

section Rolls

variable {s w m : Nat}

/-- Recording what was read changes nothing in the game of a session with a rollover. If the
payoffs of the leaves and the continuations after a stop do not read the records under indices
from `R + 2` (and the continuations also do not read the rest of the strategy), then the count
of the game `Rollover.chainGame` with the strategy that records what it read in flight equals,
for every secret, the count of the game with the original strategy. The condition `hr`: the
delivery bound of the strategy is not greater than the reserved index `R`. -/
theorem chain_free (codes : List (BitVec (8 * (s+1)))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (p R : Nat)
    (tk : Nat → Bool) {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (hL : ∀ kd, QuietLeaf R (L kd)) (hC : ∀ kd i, Quiet R (C kd i)) :
    chainGame codes NS L N C p (annotate R tk (record R P0)) =
      chainGame codes NS L N C p (annotate R tk P0) := by
  funext kd k pool
  unfold chainGame
  rw [annotate_record]
  exact record_free (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes R (L kd) _ (hL kd)
    (quiet_afterMark R _ (quiet_afters R _ (quiet_sumCont R _ _ (hC kd)) NS _)) k
    (annotate R tk P0) (init p) [] [] [] Watch.start State.start State.start [] pool
    (fun _ => none) ⟨rfl, rfl, rfl⟩ (by
      show ([] : List (Cell (8 * (s+1)) (w+1))).length + r ≤ R
      rw [List.length_nil, Nat.zero_add]
      exact hr)

/-- A chain step for an adversary that remembers what it read in flight. The strategy of the
first session is `record R P0`: `P0` with a record into the log of the code of everything read
at every sending that took place. The next stage `Γ0`, `Γ1` receives, besides the log and the
receipt value, the list of these codes (`heard R`): its stream, strategy, check and
continuations may depend on it. The bound is the same as in `Rollover.roll_next`, with the same
`r` and `q`, the bounds of the strategy `P0`: the record does not consume them.

The conditions are as in `roll_next` for the strategy `P0`. The other functions of the log
(`F`, `gs`, `H0`, `H1`, `Rf`) read the same log with the records and may also depend on what
was read. Reading `heard R ℓ` as the list of codes of what was read is correct if `P0` itself
brings no packets under indices from `R + 2`. -/
theorem recall_roll (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ0 Γ1 : Log s w m → List Nat → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ o z, SecTilt s w p2 (Γ0 ℓ o z) (Γ1 ℓ o z) N β)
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
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    SecTilt s w p
      (chainGame codes0 (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F (fun ℓ z => Γ0 ℓ (heard R ℓ) z)) Rf))) N C0 p
        (annotate R tk (record R P0)))
      (chainGame codes1 (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F (fun ℓ z => Γ1 ℓ (heard R ℓ) z)) Rf))) N C1 p
        (annotate R tk (record R P0)))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) :=
  roll_next codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr (record R P0)
    (record_incomplete R P0 inc) (record_skipsFrom R codes1.length P0 sk)
    (record_reserved R P0 res) p2 rest κ fit F hF gs a γ len hγ
    (fun ℓ z => Γ0 ℓ (heard R ℓ) z) (fun ℓ z => Γ1 ℓ (heard R ℓ) z) N β
    (fun ℓ z => hΓ ℓ (heard R ℓ) z) H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

/-- The same for the bad outcome: the bound `ChainBad.roll_bad` holds when the bad outcome of
the next stage is counted for an adversary that remembers what it read in flight. -/
theorem recall_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes.length P0) (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Nat → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ o z, SecBound s w p2 (Γ ℓ o z) N β) :
    SecBound s w p
      (badRoll codes R t p tk ctl p2 rest F gs (fun ℓ z => Γ ℓ (heard R ℓ) z) N (record R P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) :=
  roll_bad codes R t ht p hw tk ctl link tkIn hr (record R P0) (record_incomplete R P0 inc)
    (record_skipsFrom R codes.length P0 sk) (record_reserved R P0 res) p2 rest κ fit F hF gs a
    γ len hγ (fun ℓ z => Γ ℓ (heard R ℓ) z) N β (fun ℓ z => hΓ ℓ (heard R ℓ) z)

end Rolls

/-! ## Games of the device: the record changes nothing -/

section Device

variable {K : Type} {d v w c m : Nat}

theorem dropA_len : ∀ (n : Nat) (l : List (Bool × Bool)), (dropA n l).length = l.length
  | 0, [] => rfl
  | _+1, [] => rfl
  | 0, _ :: _ => rfl
  | n+1, _ :: fs => congrArg Nat.succ (dropA_len n fs)

theorem dropB_len : ∀ (n : Nat) (l : List (Bool × Bool)), (dropB n l).length = l.length
  | 0, [] => rfl
  | _+1, [] => rfl
  | 0, _ :: _ => rfl
  | n+1, _ :: fs => congrArg Nat.succ (dropB_len n fs)

/-- The number of pieces by the log does not depend on the records of deliveries of packets. -/
theorem flags_len_unmark (N : Nat) : ∀ (log : List (Event d v w c m)),
    (flags (unmark N log)).length = (flags log).length
  | [] => rfl
  | .inl t :: log => by
    show (flags (unmark N log) ++ [(t.ack, t.view.2.2)]).length =
      (flags log ++ [(t.ack, t.view.2.2)]).length
    rw [List.length_append, List.length_append, flags_len_unmark N log]
  | .inr (.sent n p) :: log => by
    show (dropA n (flags (unmark N log))).length = (dropA n (flags log)).length
    rw [dropA_len, dropA_len, flags_len_unmark N log]
  | .inr (.checked n p ok) :: log => by
    show (flags (if N + 2 ≤ n then unmark N log
      else .inr (.checked n p ok) :: unmark N log)).length = (dropB n (flags log)).length
    rw [dropB_len]
    split
    · exact flags_len_unmark N log
    · show (dropB n (flags (unmark N log))).length = (flags log).length
      rw [dropB_len, flags_len_unmark N log]

/-- The list of pieces with which the device sealed blocks (`Compose.sealed`) does not depend
on the records of deliveries under indices from `N + 2`. The records of deliveries affect it
only through the length of the list `Chain.flags`, and they do not change that
(`flags_len_unmark`). -/
theorem sealed_unmark (N : Nat) : ∀ (log : List (Event d v w c m)),
    Compose.sealed (unmark N log) = Compose.sealed log
  | [] => rfl
  | .inl _ :: log => sealed_unmark N log
  | .inr (.sent n p) :: log => by
    show (if n < (flags (unmark N log)).length then n :: Compose.sealed (unmark N log)
      else Compose.sealed (unmark N log)) =
      (if n < (flags log).length then n :: Compose.sealed log else Compose.sealed log)
    rw [flags_len_unmark, sealed_unmark N log]
  | .inr (.checked n p ok) :: log => by
    show Compose.sealed (if N + 2 ≤ n then unmark N log
      else .inr (.checked n p ok) :: unmark N log) = Compose.sealed log
    split
    · exact sealed_unmark N log
    · exact sealed_unmark N log

/-- The rule by which the device selects a block at the sending step does not read the records
of deliveries under indices from `N + 2`. -/
def QuietText (N : Nat) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) : Prop :=
  ∀ j s (st st' : State d v w c m), Same N st st' → txt j s st = txt j s st'

/-- The text of the ticket of the device (`Adaptive.deviceText`) reads only the ledger and the
pieces. -/
theorem quiet_deviceText (N : Nat) (codes : List (BitVec d)) (p : Nat)
    (T : List Nat → List Nat → BitVec d) :
    QuietText (v := v) (w := w) (c := c) (m := m) N (Adaptive.deviceText codes p T) := by
  intro j s st st' hS
  unfold Adaptive.deviceText deviceList heldKey
  rw [hS.1]

/-- The block that the device composes itself (`Compose.madeText`) reads the ledger, the pieces
and the list of pieces with which it sealed blocks; it does not read the records of deliveries
under indices from `N + 2`. -/
theorem quiet_madeText (N : Nat) (codes : List (BitVec d)) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) :
    QuietText (v := v) (w := w) (c := c) (m := m) N (Compose.madeText codes p T) := by
  intro j s st st' hS
  have hs : Compose.sealed st.log = Compose.sealed st'.log := by
    rw [← sealed_unmark N st.log, ← sealed_unmark N st'.log, hS.2.2]
  unfold Compose.madeText deviceList heldKey
  rw [hS.1, hs]

/-- Recording what was read changes nothing in the game of the device `Adaptive.veilT`. The
conditions are as in `record_free`, plus one: the block selection rule `txt` does not read the
records under indices from `N + 2` (`hT`). -/
theorem record_freeT (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (N : Nat) (hT : QuietText N txt)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hL : ∀ e s air lost g (st st' : State d v w c m) hist, Same N st st' →
      Lf e s air lost g st hist = Lf e s air lost g st' hist)
    (hC : ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g
        (st st' : State d v w c m) hist (next next' : VPlan d v w c m e r q) pool fl,
      Same N st st' →
      Cf e stop k s mm air lost g st hist next pool fl =
        Cf e stop k s mm air lost g st' hist next' pool fl)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st st' : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      Same N st st' → st.cells.length + r ≤ N →
      Adaptive.veilT hash h txt Lf Cf k s mm air lost g st hist (record N P) pool fl =
        Adaptive.veilT hash h txt Lf Cf k s mm air lost g st' hist P pool fl
  | _, _, _, .done, s, _, air, lost, g, st, st', hist, _, _, hS, _ =>
    hL _ s air lost g st st' hist hS
  | _, _, _, .send n j next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, Adaptive.veilT]
    rw [hT j s st st' hS]
    refine feed_eq _ _ _ _ _ (fun x => ?_)
      (record_freeT hash h txt N hT Lf Cf hL hC k (next (0, 0)) s mm air lost g st st' hist pool
        fl hS hc)
    have ss := same_send N h n x st st' hS
    have ln : (stepSend h n x st).2.cells.length = st.cells.length := modifyAt_length _ _ _ _
    split
    · exact record_freeT hash h txt N hT Lf Cf hL hC k (next (0, 0)) s mm air lost g st st' hist
        pool fl hS hc
    · rw [ss.1]
      exact record_freeT hash h txt N hT Lf Cf hL hC k _ s mm air lost g _ _ hist pool fl ss.2
        (by rw [ln]; exact hc)
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, Adaptive.veilT]
    have ss := same_check N h n p st st' hS
    have ln : (stepCheck h n p st).2.cells.length = st.cells.length := modifyAt_length _ _ _ _
    rw [ss.1, ss.2.1]
    exact record_freeT hash h txt N hT Lf Cf hL hC k _ s mm air lost g _ _ _ pool fl ss.2.2
      (by rw [ln]; exact hc)
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, st', hist, pool, fl, hS,
      hc => by
    simp only [record, Adaptive.veilT]
    split
    · refine feed_eq _ _ _ _ _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      have nb := check_beyond h
        (N + 2 + obsCode (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
        (0, 0) st (by omega)
      rw [nb.2.1, nb.2.2]
      exact record_freeT hash h txt N hT Lf Cf hL hC k _ s mm (i :: air) lost g _ st' hist _ _
        ⟨hS.1, hS.2.1, (unmark_note N _ _ _ _).trans hS.2.2⟩ hc
    · exact record_freeT hash h txt N hT Lf Cf hL hC k refused s mm air lost g st st' hist pool
        fl hS hc
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, st', hist, pool,
      fl, hS, hc => by
    simp only [record, Adaptive.veilT]
    split
    · refine feed_eq _ _ _ _ _ (fun f => ?_) rfl
      exact record_freeT hash h txt N hT Lf Cf hL hC k _ _ _ _ _ _ _ _ hist _ _
        (same_grow N st st' _ _ _ _ _ hS)
        (by
          show (st.cells ++ [_]).length + _ ≤ N
          rw [List.length_append, List.length_singleton]
          omega)
    · exact record_freeT hash h txt N hT Lf Cf hL hC k absent s mm air lost g st st' hist pool
        fl hS hc
  | _, _, _, .early i z next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, Adaptive.veilT]
    split
    · refine feed_eq _ _ _ _ _ (fun f => ?_)
        (record_freeT hash h txt N hT Lf Cf hL hC k next s mm air (i :: lost) g st st' hist pool
          fl hS hc)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st st' hist _ next pool fl hS
      · exact record_freeT hash h txt N hT Lf Cf hL hC k next s mm air (i :: lost) g st st' hist
          pool fl hS hc
    · exact record_freeT hash h txt N hT Lf Cf hL hC k next s mm air lost g st st' hist pool fl
        hS hc
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, Adaptive.veilT]
    rw [hS.1]
    exact feed_eq _ _ _ _ _
      (fun ok => record_freeT hash h txt N hT Lf Cf hL hC k _ _ mm air lost _ st st' hist pool
        fl hS hc)
      (record_freeT hash h txt N hT Lf Cf hL hC k (next false) s mm air lost g st st' hist pool
        fl hS hc)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, Adaptive.veilT]
    exact record_freeT hash h txt N hT Lf Cf hL hC k next _ mm air air g st st' hist pool fl hS
      hc
  | _, _, _, .restartB next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, Adaptive.veilT]
    exact record_freeT hash h txt N hT Lf Cf hL hC k next _ mm air lost g st st' hist pool fl hS
      hc
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, st', hist, pool, fl, hS, hc => by
    simp only [record, Adaptive.veilT]
    exact trySolo_eq _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st st' hist _ next pool fl hS)
      (fun rest => record_freeT hash h txt N hT Lf Cf hL hC k next _ mm air lost g st st' hist
        rest fl hS (by omega))

end Device

section DeviceGames

variable {s w m : Nat}

/-- Recording what was read changes nothing in the game of the device for a session with a
rollover (`Adaptive.deviceGame`): the ticket seals the device. The conditions are as in
`chain_free`. -/
theorem device_free (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (R : Nat)
    (tk : Nat → Bool) {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (hL : ∀ kd, QuietLeaf R (L kd)) (hC : ∀ kd i, Quiet R (C kd i)) :
    Adaptive.deviceGame codes p T NS L N C (annotate R tk (record R P0)) =
      Adaptive.deviceGame codes p T NS L N C (annotate R tk P0) := by
  funext kd k pool
  unfold Adaptive.deviceGame
  rw [annotate_record]
  exact record_freeT (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) _ R
    (quiet_deviceText R codes p T) (L kd) _ (hL kd)
    (quiet_afterMark R _ (quiet_afters R _ (quiet_sumCont R _ _ (hC kd)) NS _)) k
    (annotate R tk P0) (init p) [] [] [] Watch.start State.start State.start [] pool
    (fun _ => none) ⟨rfl, rfl, rfl⟩ (by
      show ([] : List (Cell (8 * (s+1)) (w+1))).length + r ≤ R
      rw [List.length_nil, Nat.zero_add]
      exact hr)

/-- The same for the game of the device that composes the blocks itself (`Compose.madeGame`). -/
theorem made_free (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (R : Nat)
    (tk : Nat → Bool) {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (hL : ∀ kd, QuietLeaf R (L kd)) (hC : ∀ kd i, Quiet R (C kd i)) :
    Compose.madeGame codes p T NS L N C (annotate R tk (record R P0)) =
      Compose.madeGame codes p T NS L N C (annotate R tk P0) := by
  funext kd k pool
  unfold Compose.madeGame
  rw [annotate_record]
  exact record_freeT (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) _ R
    (quiet_madeText R codes p T) (L kd) _ (hL kd)
    (quiet_afterMark R _ (quiet_afters R _ (quiet_sumCont R _ _ (hC kd)) NS _)) k
    (annotate R tk P0) (init p) [] [] [] Watch.start State.start State.start [] pool
    (fun _ => none) ⟨rfl, rfl, rfl⟩ (by
      show ([] : List (Cell (8 * (s+1)) (w+1))).length + r ≤ R
      rw [List.length_nil, Nat.zero_add]
      exact hr)

/-- Recording what was read changes nothing in the game of the last session
(`Carry.carryGame`) if the verdict `T` does not read the records under indices from `N + 2`
and the continuations after a stop read neither them nor the rest of the strategy. The
condition `hr`: the delivery bound of the strategy is not greater than `N`. -/
theorem last_free (codes : List (BitVec (8 * (s+1)))) (M N : Nat)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool)
    (hT : ∀ (st st' : State (8 * (s+1)) (w+1) (w+1) (w+1) m), Same N st st' →
      T (strip st).log = T (strip st').log)
    (Cf : Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (hC : Quiet N Cf)
    (kd k : List Bool) (p : Nat) {e r q : Nat} (hr : r ≤ N)
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (pool : List (MCell (w+1))) :
    carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes M T Cf k p (record N P)
        pool =
      carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes M T Cf k p P pool := by
  unfold carryGame
  exact record_free (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes N _ Cf
    (fun e sy air lost g st st' hist hS => by
      show leafX M (onHist (seenV T)) e sy air lost g st hist =
        leafX M (onHist (seenV T)) e sy air lost g st' hist
      unfold leafX onHist seenV
      rw [hT st st' hS])
    hC k P (init p) [] [] [] Watch.start State.start State.start [] pool (fun _ => none)
    ⟨rfl, rfl, rfl⟩ (by
      show ([] : List (Cell (8 * (s+1)) (w+1))).length + r ≤ N
      rw [List.length_nil, Nat.zero_add]
      exact hr)

/-- The last session of a chain for an adversary that remembers what it read in flight. The
strategy is `record N P`; the verdict `T` receives, besides the log, the list of codes of what
was read (`heard N`). This is a session of the chain `Rollover.Sessions` with the same bound
`19r + 3q`, where `r` and `q` are the bounds of the strategy `P`.

The statement has no condition on `N`: the bound holds for every `N`. One can read `record N P`
as "`P` with memory" when `r ≤ N`: then the record step changes only the log (`last_free`).
For smaller `N` the record may land under the index of an existing piece. Reading `heard N ℓ`
as the list of codes of what was read is correct if `P` itself brings no packets under indices
from `N + 2`. -/
theorem recall_last (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p N : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → List Nat → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    Sessions s w 1 m p
      (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes0 M
        (fun ℓ => T ℓ (heard N ℓ)) (C0 kd) k p (record N P) pool)
      (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes1 M
        (fun ℓ => T ℓ (heard N ℓ)) (C1 kd) k p (record N P) pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q) :=
  .last codes0 codes1 same p (record N P) (record_incomplete N P inc)
    (fun ℓ => T ℓ (heard N ℓ)) M C0 C1 b0 b1

/-- The last session of a chain for the bad outcome: the strategy with the record is a session
of the chain `ChainBad.BadChain` with the same bound `11r + 2q`. The bad outcome does not read
the log. The statement has no condition on `N`; one can read `record N P` as "`P` with memory"
when `r ≤ N`, as in `recall_last`. -/
theorem recall_bad_last (codes : List (BitVec (8 * (s+1)))) (p N : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) :
    BadChain s w 1 m p (badLast codes p (record N P))
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q) :=
  .last codes p (record N P) (record_incomplete N P inc)

/-- The last session of a chain in which the device composes the blocks (`Compose.MadeSessions`),
for an adversary that remembers what it read in flight: as `recall_last`, with the same remark
about `N`. -/
theorem recall_made_last (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p N : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (V : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → List Nat → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    Compose.MadeSessions s w 1 m p
      (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes0 M
        (fun ℓ => V ℓ (heard N ℓ)) (C0 kd) k p (record N P) pool)
      (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes1 M
        (fun ℓ => V ℓ (heard N ℓ)) (C1 kd) k p (record N P) pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q) :=
  .last codes0 codes1 same p (record N P) (record_incomplete N P inc)
    (fun ℓ => V ℓ (heard N ℓ)) M C0 C1 b0 b1

/-- The last session of the chain `Compose.MadeChain` for the bad outcome: as `recall_bad_last`,
with the same remark about `N`. -/
theorem recall_made_bad_last (codes : List (BitVec (8 * (s+1)))) (p N : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) :
    Compose.MadeChain s w 1 m p (badLast codes p (record N P))
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q) :=
  .last codes p (record N P) (record_incomplete N P inc)

/-- The last session of the chain `Handout.MadeSpare` (comparison of the supplied keys with
random strings) for an adversary that remembers what it read in flight: the strategy is
`record N P`, the verdict receives the list of codes of what was read. The bound is `19r + 3q`;
the remark about `N` is as in `recall_last`. -/
theorem recall_spare_last (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (t : Nat) (p N : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → List Nat → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    Handout.MadeSpare s w 1 m p
      (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (codes0 ++ Carry.zeros (8 * (s+1)) t) M (fun ℓ => T ℓ (heard N ℓ)) (C0 kd) k p
        (record N P) pool)
      (fun xss kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (codes1 ++ xss.headD []) M (fun ℓ => T ℓ (heard N ℓ)) (C1 kd) k p (record N P) pool)
      (fun xss => (xss.headD []).length = t)
      (fun xss => (xss.headD []).length = t)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q) :=
  .last codes0 codes1 hlen t p (record N P) (record_incomplete N P inc)
    (fun ℓ => T ℓ (heard N ℓ)) M C0 C1 b0 b1

/-- A step of a chain in which the device composes the blocks, for an adversary that remembers
what it read in flight. The strategy of the session is `record R P0`; the chain of the next
sessions `next` receives, besides the log and the receipt value, the list of codes of what was
read (`heard R`). This is a session of the chain `Compose.MadeSessions` with the same bound as
the constructor `device`, and with the same `r` and `q`, the bounds of the strategy `P0`. The
conditions are as in the constructor `device` for the strategy `P0`. -/
theorem recall_made {m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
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
    (Γ0 Γ1 : Log s w m → List Nat → List Bool → FromSecret w) (N β : Nat)
    (next : ∀ ℓ o z, Compose.MadeSessions s w n m' p2 (Γ0 ℓ o z) (Γ1 ℓ o z) N β)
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
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    Compose.MadeSessions s w (n+1) m p
      (Compose.madeGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F (fun ℓ z => Γ0 ℓ (heard R ℓ) z)) Rf))) N C0
        (annotate R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) (record R P0)))
      (Compose.madeGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F (fun ℓ z => Γ1 ℓ (heard R ℓ) z)) Rf))) N C1
        (annotate R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) (record R P0)))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) :=
  .device codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1 tkIn hr (record R P0)
    (record_incomplete R P0 inc) (record_skipsFrom R _ P0 sk) (record_reserved R P0 res)
    p2 rest κ fit F hF gs a γ len hγ (fun ℓ z => Γ0 ℓ (heard R ℓ) z)
    (fun ℓ z => Γ1 ℓ (heard R ℓ) z) N β (fun ℓ z => next ℓ (heard R ℓ) z) H0 H1 h0 h1 Rf hR
    A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

/-- The same for the bad outcome: the strategy with the record is a session of the chain
`Compose.MadeChain` with the bound of the constructor `device`; the chain of the next sessions
receives the list of codes of what was read. -/
theorem recall_made_bad {m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (R t : Nat)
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
    (Γ : Log s w m → List Nat → List Bool → FromSecret w) (N β : Nat)
    (next : ∀ ℓ o z, Compose.MadeChain s w n m' p2 (Γ ℓ o z) N β) :
    Compose.MadeChain s w (n+1) m p
      (Compose.badMade codes R t p (Compose.tkMade codes.length (8 * (s+1)) kind tk0) ctl T p2
        rest F gs (fun ℓ z => Γ ℓ (heard R ℓ) z) N (record R P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) :=
  .device codes R t ht p hw tk0 ctl kind T hT link tkIn hr (record R P0)
    (record_incomplete R P0 inc) (record_skipsFrom R _ P0 sk) (record_reserved R P0 res)
    p2 rest κ fit F hF gs a γ len hγ (fun ℓ z => Γ ℓ (heard R ℓ) z) N β
    (fun ℓ z => next ℓ (heard R ℓ) z)

/-- The same for the comparison of the supplied keys with random strings: the strategy with
the record is a session of the chain `Handout.MadeSpare` with the bound of the constructor
`device`; the chain of the next sessions in both worlds receives the list of codes of what was
read. The conditions on the sets of values of the spare blocks are the same. -/
theorem recall_spare {m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (t : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (hz : ctl 0 = false) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes1.length + t + 2^(8 * (s+1))) P0)
    (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ0 : Log s w m → List Nat → List Bool → FromSecret w)
    (Γ1 : Spare.Spares s → Log s w m → List Nat → List Bool → FromSecret w)
    (Vn Sn : Spare.Spares s → Prop) (N β : Nat)
    (next : ∀ ℓ o z,
      Handout.MadeSpare s w n m' p2 (Γ0 ℓ o z) (fun xss => Γ1 xss ℓ o z) Vn Sn N β)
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
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    Handout.MadeSpare s w (n+1) m p
      (Compose.madeGame (codes0 ++ Carry.zeros (8 * (s+1)) t) p T (List.range R)
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p tr
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
            (nextPay p2 (benchBits s w p2 rest) F (fun ℓ z => Γ0 ℓ (heard R ℓ) z)) Rf))) N C0
        (annotate R (Compose.tkMade (codes1.length + t) (8 * (s+1)) kind tk0) (record R P0)))
      (fun xss => Compose.madeGame (codes1 ++ xss.headD []) p T (List.range R)
        (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
          (rollLeaf ctl (List.range R) p tr
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
            (nextPay p2 (benchBits s w p2 rest) F
              (fun ℓ z => Γ1 xss.tail ℓ (heard R ℓ) z)) Rf))) N C1
        (annotate R (Compose.tkMade (codes1.length + t) (8 * (s+1)) kind tk0) (record R P0)))
      (fun xss => (xss.headD []).length = t ∧ (∀ y, y ∈ xss.headD [] → ctl y = false) ∧
        Vn xss.tail)
      (fun xss => (xss.headD []).length = t ∧ Sn xss.tail)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) :=
  .device codes0 codes1 hlen t R tr ht p hw tk0 ctl hz kind T hT link0 link1 tkIn hr
    (record R P0) (record_incomplete R P0 inc) (record_skipsFrom R _ P0 sk)
    (record_reserved R P0 res) p2 rest κ fit F hF gs a γ len hγ
    (fun ℓ z => Γ0 ℓ (heard R ℓ) z) (fun xss ℓ z => Γ1 xss ℓ (heard R ℓ) z) Vn Sn N β
    (fun ℓ z => next ℓ (heard R ℓ) z) H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

end DeviceGames

/-! ## Sanity check of the definitions on small parameters -/

section Small

/-- The code of what was read: two channels, shares of one bit, the first channel is tapped.
On it the key packet is `1` and the tag share is `0`; the second channel is not tapped. The
code of the key packets is 2, the code of the tag shares is 1, the combined code is
`2 + 3² · 1 = 11`. In the game the set of tapped channels is the same for the key packets and
for the tag shares, so the example also reads the same channel for both. -/
theorem code_counts :
    tapeNat (L := 1) (.cons (some 1#1) (.cons none .nil)) = 2 ∧
      tapeNat (L := 1) (.cons (some 0#1) (.cons none .nil)) = 1 ∧
      obsCode (L := 1) (w := 1) (.cons (some 1#1) (.cons none .nil))
        (.cons (some 0#1) (.cons none .nil)) = 11 := by
  decide

/-- A record in the log: the reserved index is 5, the records start from index 7. The log
consists of a record under index 9, a sent packet and a name mark under index 5. The code in
the record is `9 − 7 = 2`; without the records the log keeps the sent packet and the mark. -/
theorem heard_counts :
    heard 5 ([.inr (.checked 9 (0, 0) false), .inr (.sent 0 (0, 0)),
        .inr (.checked 5 (1, 0) false)] : List (Event 1 1 1 1 0)) = [2] ∧
      (unmark 5 ([.inr (.checked 9 (0, 0) false), .inr (.sent 0 (0, 0)),
        .inr (.checked 5 (1, 0) false)] : List (Event 1 1 1 1 0))).length = 2 :=
  ⟨rfl, rfl⟩

/-- An example on the boundary of the condition "no more than `N` pieces". A delivery step
under the index of an existing piece consumes the copy of the receiver: before the step it is
there, after it is not. Therefore the records are placed under indices that are not among the
pieces. -/
theorem note_inside :
    ((⟨[⟨none, some 0, none⟩], false, []⟩ : State 1 1 1 1 0).cells.map present) =
        [(false, true)] ∧
      ((stepCheck (fun _ => 0) 0 (0, 0)
        (⟨[⟨none, some 0, none⟩], false, []⟩ : State 1 1 1 1 0)).2.cells.map present) =
        [(false, false)] :=
  ⟨rfl, rfl⟩

/-- An example on the boundary of the condition `QuietText`: a block selection rule that reads
the length of the log sees the records. Two states differ in one record under index 7 with
reserved index 5, and such a rule gives a different block. -/
theorem loud_text :
    ¬ QuietText (d := 1) (v := 1) (w := 1) (c := 1) (m := 0) 5
      (fun _ _ st => if st.log.length = 0 then none else some 0) := by
  intro h
  have e := h 0 (init 0) ⟨[], false, [.inr (.checked 7 (0, 0) false)]⟩ ⟨[], false, []⟩
    ⟨rfl, rfl, rfl⟩
  exact absurd e (by decide)

end Small

end Recall
end Retry
