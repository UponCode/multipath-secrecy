import Adaptive

set_option autoImplicit false

/-!
# Blocks that the device composes itself: ticket, grant, slicing

`Adaptive.lean` proved for a ticket that a text depending on the course of the game gives the
adversary nothing. On the bench the text of the grant for issuing keys also depends on the
course: it contains the names of data keys that Alice's device slices on request. Requests
differ: each has its own number of keys. Here the same is proved for a device that composes
blocks of two kinds in one game and remembers under which pieces a sending step has passed.

Two kinds of blocks. In the model `ctl` is the mark of a ticket: the receiver "opened a ticket"
when it accepted a block for which `ctl` holds. On the bench a grant is also a control block
(purpose 7), but in the model `ctl` is false on it, and for the game it is a data block.
Otherwise a leaf would count an accepted grant as an opened ticket.

## The device's game

`Adaptive.veilT` with the text `madeText codes p T`:

* a number below the stream length is a stream block, as before;
* any of the `2^d` numbers right after the stream is a query slot. The number of this slot from
  the start of the query slots, `x`, is named by the strategy; the device composes the block
  `T x` from its three lists at that moment: the pieces whose keys it holds unspent
  (`Rule.deviceList`: by the ledger and by the state of its copies of the pieces, in the order
  of bench names), the places of the masks of its attempts, and the pieces under which a
  sending step has passed (`sealed`, from newest to oldest);
* beyond that there are no blocks.

From outside, the text of the block depends only on the query `x`, a number below `2^d` that is
read by a function `T` fixed in advance; constant fields and the session label are part of `T`.
The block is a control block (a ticket) exactly when `kind x` (`hT`); the other composed blocks
are data blocks. When, under which piece and with which query the device seals a block is
decided by the strategy: at any moment, any number of times, under any piece, including the one
named in the block itself, and also when the bench rule would not have issued the block; after
the block the session continues. This gives the adversary more than the bench does.

## Slicing and the memory of issuing

Slicing a key for another cipher is, in the model, sealing the zero block under this piece:
the packet shows the adversary the pad part of the piece, that is, everything from which the
issued keys are sliced (the reading of `Supply.lean`). The device composes the zero block on
request like any other, or it stands in the stream. Whatever the device seals, it remembers:
`sealed` is the list of pieces under which a sending step has passed, read from its own
records. A step that sealed nothing, because Alice's copy under this piece no longer existed,
also enters the memory. From this memory the device may compose a grant, if `T` is so arranged:
on the bench the grant contains the names of the sliced keys.

Alice has no key of a piece from the memory: this is a theorem, not a reading. The statements
below hold for any function `T`:

* `sealed_gone`, `sealed_not_device`: Alice has no key of such a piece, and it is not in the list
  of pieces with unspent keys. Therefore a function `T` that takes piece names only from this
  list (like the ticket in `cut_counts`) will not name such a piece; for an arbitrary `T` this is
  not claimed. A grant, on the contrary, names pieces from the memory; this is a property of a
  particular `T`, shown by the example `cut_counts`;
* `sealed_not_rule`: the rule of the next session `Ticket.heldRule` does not name it;
* `made_unspent`, `madeGame_unspent`: in the device's game there is no leaf in which the rule of
  the next session names such a piece: zeroing such leaves does not change the count for any
  strategy, any continuation and any function `T`.

The strategy reads the memory from its own log record (`sealed_blur`), so a text that depends on
the memory is available to it just as to the device.

## What is proved about the game

`compose_eq`: the count of the device's game with the strategy `annotate N tkD P` equals the
count of the game `Carry.veilG` on the stream `codes ++ blocks d` with the strategy
`annotate N tkM (choose … P)`. The leaf payoffs, the continuation after a stop, the state and
the randomness are the same.

* `blocks d`: all blocks, one each: the block with number `i` stands at place `i`. The list is
  finite, its length is `2^d`.
* `choose`: the strategy `P` in which each sending step with a number at a query slot names the
  place of the block that the device would have composed itself. It computes the text from its
  own log record, as `Adaptive.pick` does: the packets shown to it, the receiver's answers,
  Bob's answer and his string at the delivery of an attempt, the marks `Transfer.annotate`.
  Beyond this it reads only the public parameters.
* `choose` has the same bounds `e`, `r`, `q` as `P` (this is its type). If `P` reads at most `m`
  channels in each sending, brings no packets under reserved numbers and requests no blocks
  beyond the query slots, then the same holds for `choose` (`choose_incomplete`,
  `choose_reserved`, `choose_skipsFrom`).
* The marks of control places differ in the two games (`tkD`, `tkM`), and `compose_eq` requires
  them to be consistent (`htk`). In the corollaries the marks are fixed: in the device's game a
  query slot is marked by the kind of the query (`tkMade … kind tk0`), in the stream with all
  blocks a place is marked by the block itself (`tkAll … ctl tk0`). Consistency follows from
  `hT`: the block for query `x` is a control block exactly when `kind x` (`tk_spot`).

Corollaries with the earlier bounds:

* `compose_roll`, `compose_bad`: a chain step for the comparison of two worlds and for the bad
  outcome
  (`Rollover.roll_next`, `ChainBad.roll_bad`);
* `made_sessions`, `made_chain_bad`: a chain of any number of sessions;
* `compose_two`, `compose_two_bad`: two sessions in explicit form;
* `pilot3_compose`, `pilot3_compose_bad`, `pilot5_compose`, `pilot5_compose_bad`: bench profiles:
  `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64` for the comparison of two worlds
  and `(60r + 10q + 11r₂ + 2q₂ + 1) / 2^64` for the bad outcome; with `2^128` for `IC-PILOT-5`.

A packet accepted by the receiver under a piece under which Alice did not seal such a packet
is part of the bad outcome, whether it carries a ticket or a grant: this is the earlier mark
`bad` of the state of the game.

## How this relates to `Adaptive.lean`

The proof is the same: the log record `Adaptive.blur`, the property `Adaptive.Seen`, the
equalities `bench_blur`, `slots_blur`, `skip_eq`, the monotonicity `veilT_mono`. Differences:

* the text also depends on the query and on the device's memory; the number of a place inside
  the query slots matters to the text, and there is no analogue of `Adaptive.veilT_level`;
* the stream is extended by all blocks, not only the control blocks; there is no block `t0`;
* the marks of the two games differ; the condition on the kind is "the kind of the block is set
  by the query" instead of "every value is a control block";
* the condition on the continuation for the equality is `Calm`; the sufficient `Deaf` is
  stronger than
  `Adaptive.Blind`.

The theorems of `Adaptive.lean` are not changed and remain separate statements: there the
stream is extended only by control blocks.

## Assumptions

* The text of a composed block is a function of the query and of the three lists of Alice's
  device and nothing else: no keys, no randomness, no time, nor what Bob received.
* In `compose_eq`: the marks of the two games are consistent (`htk`); there are no pieces with
  reserved numbers (`hNR`). In the corollaries the marks are fixed and `htk` follows from `hT`:
  `ctl (T x l tr sl) = kind x`. Without consistent marks the equality is false
  (`compose_counts`).
* The strategy brings no packets under the reserved numbers `N` and `N + 1` (`Rule.Reserved`);
  the places of the masks fit into the first part of the packet (`hw`): conditions of
  `Rule.lean`.
* Only for the equality `compose_eq`: the continuation after a stop gives one and the same
  count on the rest of the strategy in the two games (`Calm`). It suffices that it does not read
  the rest of the strategy (`Deaf`). In the corollaries the continuations are any bounded ones:
  the count of the device's game is squeezed between the count with the zero continuation and
  with the continuation that counts the stop as a whole.
* Statements about pieces from the memory require only the consistency of the state with the
  log (`Chain.Inv`), which the steps of the game preserve and which holds at the start.
* Everything else is as for the theorems on which the module relies: in each sending the
  strategy reads at most `m` channels out of `m + 1`; the hash keys and the shared masks are
  uniform and unknown to the adversary; the data channel is read and changed by the adversary
  as a whole.

## What is not here

* Choice of the piece by the device. Which piece to slice and under which piece to seal the
  grant is decided on the bench by the device: the smallest whole unspent keys. In the model
  the strategy names the piece; this gives the adversary more.
* Indivisibility of issuing. On the bench slicing the named keys and sealing the grant are one
  step. In the model they are separate steps, and the order is set by the strategy: it may
  slice without asking for a grant, ask for a grant without slicing, insert other steps between
  them. What is proved does not depend on the order: a piece under which the device sealed a
  block does not go into the next session.
* Closing of issuing by the rollover. On the bench after the ticket Alice does not slice keys
  and Bob does not check grants; in the model the strategy may slice and send grants after the
  ticket as well. This gives the adversary more.
* A requirement that the grant name only pieces from the memory. The function `T` is arbitrary;
  that the bench grant names exactly the sliced keys is a property of its rule, shown by the
  example (`cut_counts`) and by the scenario of the kit, not a condition of the theorems.
* Parts of a key. The bench cuts a data key into 32 keys and issues them in portions; in the
  model slicing shows the whole pad part of the piece.
* The receiver's actions on a grant. The receiver of the model only appends the plaintext of a
  data block to its history; neither the rollover rule nor the bad outcome reads this text, and
  no keys are sliced by it. What the bench does on a genuine grant, namely which keys it hands
  out and under which identifiers, is the bench's rule.
* Statements about the bench program. That the program writes into the ticket and the grant
  exactly the text of its rule is checked by tests and by the exchange with a second program,
  for the ticket also by Lean vectors; this is not a theorem.
* A comparison of the world in which keys issued to another cipher are shown to the
  adversary with the average over the values in their place. For the device's game, whose
  stream is extended by spare blocks, it is proved in `Handout.lean`
  (`Handout.made_spare_chain`); it is not here.
* A link between the ticket text and the keys of the next session and the repeated sealing of a
  recorded block: as in `Adaptive.lean`.
* Observations of rounds in the arguments of the next session, sessions with data in both
  directions: the same bounds as in `Rollover.lean`.
-/
namespace Retry
namespace Compose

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
open Retry.Adaptive

/-! ## The stream with all blocks -/

section Stream

variable {d : Nat}

/-- All blocks: the block with number `i` stands at place `i`. The list has length `2^d`. -/
def blocks (d : Nat) : List (BitVec d) := (List.range (2^d)).map (BitVec.ofNat d)

theorem blocks_length (d : Nat) : (blocks d).length = 2^d := by
  unfold blocks
  rw [List.length_map, List.length_range]

theorem blocks_at (x : BitVec d) : (blocks d)[x.toNat]? = some x := by
  unfold blocks
  rw [List.getElem?_map, List.getElem?_range x.isLt]
  show some (BitVec.ofNat d x.toNat) = some x
  rw [ofNat_toNat_self]

/-- At place `j` of the list of all blocks stands the block with number `j`. -/
theorem blocks_get (j : Nat) (x : BitVec d) (h : (blocks d)[j]? = some x) :
    x = BitVec.ofNat d j := by
  have lt : j < 2^d := by
    have hl := (List.getElem?_eq_some_iff.mp h).1
    rw [blocks_length] at hl
    exact hl
  unfold blocks at h
  rw [List.getElem?_map, List.getElem?_range lt] at h
  exact (Option.some.inj h).symm

/-- The marks of control places in the device's game: in the stream as in `tk0`; at the query slot
with number `x` (from the start of the query slots) `kind x`; beyond that there are no marks. -/
def tkMade (base d : Nat) (kind : Nat → Bool) (tk0 : Nat → Bool) : Nat → Bool :=
  fun j => if j < base then tk0 j else decide (j < base + 2^d) && kind (j - base)

/-- The marks of control places of the stream with all blocks: in the original stream as in
`tk0`; at the place of the block with number `y`, whether this is a control block; beyond that
there are no marks. -/
def tkAll (base : Nat) (ctl : BitVec d → Bool) (tk0 : Nat → Bool) : Nat → Bool :=
  fun j => if j < base then tk0 j
    else decide (j < base + 2^d) && ctl (BitVec.ofNat d (j - base))

/-- A block of the stream with all blocks is a control block exactly at the places `tkAll`. -/
theorem link_all (codes : List (BitVec d)) (ctl : BitVec d → Bool) (tk0 : Nat → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j) :
    ∀ j x, (codes ++ blocks d)[j]? = some x → ctl x = tkAll codes.length ctl tk0 j := by
  intro j x hx
  unfold tkAll
  by_cases lt : j < codes.length
  · rw [ite_eq_left lt]
    rw [List.getElem?_append_left lt] at hx
    exact link j x hx
  · rw [ite_eq_right lt]
    rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at hx
    have hl := (List.getElem?_eq_some_iff.mp hx).1
    rw [blocks_length] at hl
    have hj : j < codes.length + 2^d := by omega
    rw [blocks_get _ x hx, decide_eq_true hj]
    rfl

theorem tkIn_all (codes : List (BitVec d)) (ctl : BitVec d → Bool) (tk0 : Nat → Bool)
    (tkIn : ∀ j, tk0 j = true → j < codes.length) :
    ∀ j, tkAll codes.length ctl tk0 j = true → j < (codes ++ blocks d).length := by
  intro j hj
  rw [List.length_append, blocks_length]
  unfold tkAll at hj
  split at hj
  · exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
  · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hj).1

end Stream

/-! ## The device's memory of sealed blocks -/

section Memory

variable {d v w c m : Nat}

/-- The memory of Alice's device: the piece numbers from the log records of sendings, from newest
to oldest. A record counts if a piece with that number already existed at that moment (the number
is below the number of pieces). There is a record for every sending step that the game did not
skip, including the case when Alice's copy under this piece no longer exists or did not exist:
then the packet is zero and nothing is sealed. A step skipped by the game (there is no block, or
the key of the piece has not been issued to Alice) leaves no record. Repetitions are not removed.
The function does not read observations of rounds or the receiver's answers. -/
def sealed : List (Event d v w c m) → List Nat
  | [] => []
  | .inl _ :: log => sealed log
  | .inr (.sent n _) :: log => if n < (flags log).length then n :: sealed log else sealed log
  | .inr (.checked _ _ _) :: log => sealed log

/-- A piece from the device's memory exists. -/
theorem sealed_lt : ∀ (log : List (Event d v w c m)) (n : Nat),
    n ∈ sealed log → n < (flags log).length
  | [], _, h => nomatch h
  | .inl t :: log, n, h => by
    show n < (flags log ++ [(t.ack, t.view.2.2)]).length
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le (sealed_lt log n h) (Nat.le_add_right _ _)
  | .inr (.sent k _) :: log, n, h => by
    show n < (dropA k (flags log)).length
    rw [dropA_length]
    have h' : n ∈ (if k < (flags log).length then k :: sealed log else sealed log) := h
    split at h'
    · rename_i lt
      cases h' with
      | head => exact lt
      | tail _ hm => exact sealed_lt log n hm
    · exact sealed_lt log n h'
  | .inr (.checked k _ _) :: log, n, h => by
    show n < (dropB k (flags log)).length
    rw [dropB_length]
    exact sealed_lt log n h

/-- For a piece from the device's memory Alice's copy according to the log does not exist: it has
been spent, and no later record brings it back. -/
theorem sealed_flag : ∀ (log : List (Event d v w c m)) (n : Nat),
    n ∈ sealed log → (look (false, false) n (flags log)).1 = false
  | [], _, h => nomatch h
  | .inl t :: log, n, h => by
    show (look (false, false) n (flags log ++ [(t.ack, t.view.2.2)])).1 = false
    rw [look_append _ n _ _ (sealed_lt log n h)]
    exact sealed_flag log n h
  | .inr (.sent k _) :: log, n, h => by
    show (look (false, false) n (dropA k (flags log))).1 = false
    rw [look_dropA]
    have h' : n ∈ (if k < (flags log).length then k :: sealed log else sealed log) := h
    by_cases e : n = k
    · rw [ite_eq_left e]
    · rw [ite_eq_right e]
      split at h'
      · cases h' with
        | head => exact absurd rfl e
        | tail _ hm => exact sealed_flag log n hm
      · exact sealed_flag log n h'
  | .inr (.checked k _ _) :: log, n, h => by
    show (look (false, false) n (dropB k (flags log))).1 = false
    rw [look_dropB]
    exact sealed_flag log n h

/-- The strategy reads the device's memory from its own log record: it sees the records of
sendings in full, and the number of pieces does not depend on its guess about confirmations. -/
theorem sealed_blur : ∀ log : List (Event d v w c m), sealed (log.map blur) = sealed log
  | [] => rfl
  | .inl _ :: log => sealed_blur log
  | .inr (.sent k _) :: log => by
    show (if k < (flags (log.map blur)).length then k :: sealed (log.map blur)
      else sealed (log.map blur)) =
      if k < (flags log).length then k :: sealed log else sealed log
    rw [flags_blur_length, sealed_blur log]
  | .inr (.checked _ _ _) :: log => sealed_blur log

/-- Alice no longer has the key of a piece from the device's memory. The condition is the
consistency of the state with the log (`Chain.Inv`), which the steps of the game preserve. -/
theorem sealed_gone (st : State d v w c m) (hI : Inv st) (n : Nat) (hn : n ∈ sealed st.log) :
    (heldKey n st).isSome = false := by
  have e : st.cells.map present = flags st.log := hI
  rw [← look_map_snd n st, e]
  exact sealed_flag st.log n hn

/-- A piece from the device's memory is not in the list of pieces whose keys the device holds
unspent. -/
theorem sealed_not_device (p : Nat) (s : Sys) (st : State d v w c m) (hI : Inv st) (n : Nat)
    (hn : n ∈ sealed st.log) : n ∉ deviceList p s st := fun hd => by
  have hk := (benchOrder_mem _ _ _ n hd).2
  have h1 := ((Bool.and_eq_true _ _).mp hk).1
  rw [sealed_gone st hI n hn] at h1
  exact Bool.noConfusion h1

/-- A piece from the device's memory is not named by the rule of the next session
`Ticket.heldRule`. -/
theorem sealed_not_rule (p t : Nat) (s : Sys) (st : State d v w c m) (hI : Inv st) (n : Nat)
    (hn : n ∈ sealed st.log) : n ∉ heldRule p t s st := fun hr => by
  unfold heldRule at hr
  split at hr
  · exact sealed_not_device p s st hI n hn (List.mem_of_mem_take hr)
  · exact nomatch hr

end Memory

/-! ## The device composes a block; the strategy names its place -/

section Pick

variable {d v w c m : Nat}

/-- The block that the device seals at the sending step with number `j`. Below `codes.length` it
is a stream block. At the query slots (`2^d` numbers after the stream) it is a block that the
device composes itself: the text `T x` of the three lists of Alice's device, namely the pieces
whose keys it holds unspent (`Rule.deviceList`), the places of the masks of the attempts of her
ledger, and the pieces under which a sending step has passed (`sealed`), where `x` is the query
number: the number of the place from the start of the query slots. Beyond that there are no
blocks. -/
def madeText (codes : List (BitVec d)) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d)
    (j : Nat) (s : Sys) (st : State d v w c m) : Option (BitVec d) :=
  if j < codes.length then codes[j]?
  else if j < codes.length + 2^d then
    some (T (j - codes.length) (deviceList p s st) s.tries (sealed st.log))
  else none

/-- The block number that the strategy names at the sending step with number `j`. A number
outside the query slots is unchanged. At the query slot with number `x` the strategy names the
place of the block that the device would have composed itself: `T x` of the three lists of the
device, which the strategy reads from its own log record. -/
def spot (N base p : Nat) (T : Nat → List Nat → List Nat → List Nat → BitVec d)
    (ℓ : List (Event d v w c m)) (j : Nat) : Nat :=
  if base ≤ j ∧ j < base + 2^d then
    base + (T (j - base) (benchList p N ℓ) (slotList ℓ) (sealed ℓ)).toNat
  else j

/-- The strategy `P` in which each sending step with a number at the query slots (from `base` to
`base + 2^d`) names the place of the block that the device would have composed itself. The log
record `ℓ` is maintained by the strategy as in `Adaptive.pick`: data packets and the answers to
them, Bob's answer and his string at the delivery of an attempt, the marks `Transfer.annotate`
by `tk`. Whether Alice received a confirmation it does not see, and writes "yes". The other
steps and indices of the strategy are unchanged. -/
def choose (N base p : Nat) (tk : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) :
    {e r q : Nat} → List (Event d v w c m) → VPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, _, .done => .done
  | _, _, _, ℓ, .send n j next =>
    .send n (spot N base p T (marked N tk j n ℓ) j)
      (fun pk => choose N base p tk T (sentLog N base (marked N tk j n ℓ) n j pk) (next pk))
  | _, _, _, ℓ, .deliver n pk next =>
    .deliver n pk (fun ok => choose N base p tk T (.inr (.checked n pk ok) :: ℓ) (next ok))
  | _, _, _, ℓ, .start i taps next refused =>
    .start i taps (fun ko to => choose N base p tk T ℓ (next ko to))
      (choose N base p tk T ℓ refused)
  | _, _, _, ℓ, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo
      (fun acc rp => choose N base p tk T
        (.inr (.checked N (slotWord i, 0) false) ::
          .inl ⟨(noObs _ (m+1), 0, acc), rp, true⟩ :: ℓ) (next acc rp))
      (choose N base p tk T ℓ absent)
  | _, _, _, ℓ, .early i z next => .early i z (choose N base p tk T ℓ next)
  | _, _, _, ℓ, .confirm i next =>
    .confirm i (fun b =>
      match b with
      | true => choose N base p tk T (.inr (.checked N (slotWord i, 0) false) :: ℓ) (next true)
      | false => choose N base p tk T ℓ (next false))
  | _, _, _, ℓ, .restartA next => .restartA (choose N base p tk T ℓ next)
  | _, _, _, ℓ, .restartB next => .restartB (choose N base p tk T ℓ next)
  | _, _, _, ℓ, .solo i key tg next => .solo i key tg (choose N base p tk T ℓ next)

/-- The place that the strategy names is marked in the stream with all blocks in the same way as
the query slot in the device's game: the block composed for query `x` is a control block exactly
when
`kind x` (`hT`). -/
theorem tk_spot (N base p : Nat) (kind : Nat → Bool) (ctl : BitVec d → Bool) (tk0 : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d)
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (ℓ : List (Event d v w c m)) (j : Nat) :
    tkAll base ctl tk0 (spot N base p T ℓ j) = tkMade base d kind tk0 j := by
  unfold spot
  by_cases hj : base ≤ j ∧ j < base + 2^d
  · rw [ite_eq_left hj]
    have lt := (T (j - base) (benchList p N ℓ) (slotList ℓ) (sealed ℓ)).isLt
    have n1 : ¬ base + (T (j - base) (benchList p N ℓ) (slotList ℓ) (sealed ℓ)).toNat < base :=
      Nat.not_lt.mpr (Nat.le_add_right _ _)
    have n2 : ¬ j < base := Nat.not_lt.mpr hj.1
    unfold tkAll tkMade
    rw [ite_eq_right n1, ite_eq_right n2, Nat.add_sub_cancel_left, ofNat_toNat_self, hT,
      decide_eq_true (Nat.add_lt_add_left lt base), decide_eq_true hj.2]
  · rw [ite_eq_right hj]
    unfold tkAll tkMade
    by_cases lt : j < base
    · rw [ite_eq_left lt, ite_eq_left lt]
    · rw [ite_eq_right lt, ite_eq_right lt]
      have nj : ¬ j < base + 2^d := fun h2 => hj ⟨Nat.le_of_not_lt lt, h2⟩
      rw [decide_eq_false nj]
      rfl

end Pick

/-! ## The device's game is a game of the model on the stream with all blocks -/

section Main

variable {K : Type} {d v w c m : Nat}

/-- The continuation after a stop gives one and the same count on the rest of the strategy with
the marks `tkD` and on the same rest in which the sending steps name the places of composed
blocks for any log record `ℓ`, with the marks set by `tkM`. This is how a continuation that does
not read the rest of the strategy is built (`deaf_calm`). -/
def Calm (N base p : Nat) (tkD tkM : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d)
    (Cf : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (Q : VPlan d v w c m e r q)
    (ℓ : List (Event d v w c m)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m),
    Cf e stop k s mm air lost g st hist (annotate N tkD Q) pool fl =
      Cf e stop k s mm air lost g st hist (annotate N tkM (choose N base p tkD T ℓ Q)) pool fl

/-- The continuation after a stop does not read the rest of the strategy: its count does not
depend on the rest. On the state of the game it depends arbitrarily. -/
def Deaf (Cf : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (Q Q' : VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m),
    Cf e stop k s mm air lost g st hist Q pool fl =
      Cf e stop k s mm air lost g st hist Q' pool fl

theorem deaf_calm (N base p : Nat) (tkD tkM : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) (Cf : Cont K d v w c m) (h : Deaf Cf) :
    Calm N base p tkD tkM T Cf :=
  fun e r q stop k s mm air lost g st hist _ _ pool fl =>
    h e r q stop k s mm air lost g st hist _ _ pool fl

theorem deaf_afterMark (Cf : Cont K d v w c m) (h : Deaf Cf) : Deaf (afterMark Cf) :=
  fun e r q stop k s mm air lost g st hist Q Q' pool fl =>
    h e r q stop k s mm air lost g st hist (thenMark Q) (thenMark Q') pool fl

theorem deaf_after (n j : Nat) (Cf : Cont K d v w c m) (h : Deaf Cf) : Deaf (after n j Cf) :=
  fun e r q stop k s mm air lost g st hist Q Q' pool fl =>
    h e r q stop k s mm air lost g st hist (thenSend n j Q) (thenSend n j Q') pool fl

theorem deaf_afters (Cf : Cont K d v w c m) (h : Deaf Cf) :
    ∀ (ns : List Nat) (j : Nat), Deaf (afters ns j Cf)
  | [], _ => h
  | n :: ns, j => deaf_after n j _ (deaf_afters Cf h ns (j + 1))

theorem deaf_sumCont {X : Type} (xs : List X) (C : X → Cont K d v w c m)
    (h : ∀ x, Deaf (C x)) : Deaf (sumCont xs C) :=
  fun e r q stop k s mm air lost g st hist Q Q' pool fl =>
    mass_congr xs (fun x => h x e r q stop k s mm air lost g st hist Q Q' pool fl)

theorem deaf_allCont :
    Deaf (allCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem deaf_noCont :
    Deaf (noCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- The sending step in the two games: the device seals the block it composed itself, and the
strategy on the stream with all blocks names its place. -/
theorem send_made (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) (p N R : Nat) (tkD tkM : Nat → Bool)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K)
    {e r q : Nat} (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (n j : Nat)
    (next : Packet d v → VPlan d v w c m e r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (ℓ : List (Event d v w c m))
    (hℓ : ℓ = st.log.map blur) (S : Seen p N R r s mm st)
    (ih : ∀ (pk : Packet d v) (st' : State d v w c m) (ℓ' : List (Event d v w c m)),
      ℓ' = st'.log.map blur → Seen p N R r s mm st' →
      veilT hash h (madeText codes p T) Lf Cf k s mm air lost g st' hist
          (annotate N tkD (next pk)) pool fl =
        veilG hash h (codes ++ blocks d) Lf Cf k s mm air lost g st' hist
          (annotate N tkM (choose N codes.length p tkD T ℓ' (next pk))) pool fl) :
    veilT hash h (madeText codes p T) Lf Cf k s mm air lost g st hist
        (.send n j (fun pk => annotate N tkD (next pk))) pool fl =
      veilG hash h (codes ++ blocks d) Lf Cf k s mm air lost g st hist
        (.send n (spot N codes.length p T ℓ j)
          (fun pk => annotate N tkM
            (choose N codes.length p tkD T (sentLog N codes.length ℓ n j pk) (next pk))))
        pool fl := by
  subst hℓ
  have hskip := skip_eq p N R r s mm st S n
  rw [veilT_send, veilG_send]
  have inner : ∀ x : BitVec d, j < codes.length + 2^d →
      (if (!holdsA s n && aliceSends toBob s n) = true then
          veilT hash h (madeText codes p T) Lf Cf k s mm air lost g st hist
            (annotate N tkD (next (0, 0))) pool fl
        else
          veilT hash h (madeText codes p T) Lf Cf k s mm air lost g (stepSend h n x st).2
            hist (annotate N tkD (next (stepSend h n x st).1)) pool fl) =
      (if (!holdsA s n && aliceSends toBob s n) = true then
          veilG hash h (codes ++ blocks d) Lf Cf k s mm air lost g st hist
            (annotate N tkM (choose N codes.length p tkD T
              (sentLog N codes.length (st.log.map blur) n j (0, 0)) (next (0, 0)))) pool fl
        else
          veilG hash h (codes ++ blocks d) Lf Cf k s mm air lost g
            (stepSend h n x st).2 hist
            (annotate N tkM (choose N codes.length p tkD T
              (sentLog N codes.length (st.log.map blur) n j (stepSend h n x st).1)
              (next (stepSend h n x st).1))) pool fl) := by
    intro x hj
    by_cases hc : (!holdsA s n && aliceSends toBob s n) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      have es : sentLog N codes.length (st.log.map blur) n j (0, 0) = st.log.map blur :=
        ite_eq_right (fun hh => by
          rw [hskip, hc] at hh
          exact Bool.noConfusion hh.2)
      rw [es]
      exact ih (0, 0) st _ rfl S
    · rw [ite_eq_right hc, ite_eq_right hc]
      have hf : skipSh N (st.log.map blur) n = false := by
        rw [hskip]
        exact Bool.eq_false_iff.mpr hc
      have es : sentLog N codes.length (st.log.map blur) n j (stepSend h n x st).1 =
          .inr (.sent n (stepSend h n x st).1) :: st.log.map blur := ite_eq_left ⟨hj, hf⟩
      rw [es]
      exact ih _ (stepSend h n x st).2 _ rfl (seen_send p N R r h n x s mm st S)
  by_cases h1 : j < codes.length
  · have hx : codes[j]? = some codes[j] := List.getElem?_eq_getElem h1
    have ea : spot N codes.length p T (st.log.map blur) j = j :=
      ite_eq_right (fun hh => Nat.not_le_of_lt h1 hh.1)
    have e1 : madeText codes p T j s st = some codes[j] := by
      unfold madeText
      rw [ite_eq_left h1]
      exact hx
    have e2 : (codes ++ blocks d)[j]? = some codes[j] := by
      rw [List.getElem?_append_left h1]
      exact hx
    rw [ea, e1, e2]
    exact inner codes[j] (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
  · by_cases h2 : j < codes.length + 2^d
    · have e1 : madeText codes p T j s st =
          some (T (j - codes.length) (deviceList p s st) s.tries (sealed st.log)) := by
        unfold madeText
        rw [ite_eq_right h1, ite_eq_left h2]
      have ea : spot N codes.length p T (st.log.map blur) j =
          codes.length +
            (T (j - codes.length) (deviceList p s st) s.tries (sealed st.log)).toNat := by
        unfold spot
        rw [ite_eq_left ⟨Nat.le_of_not_lt h1, h2⟩, bench_blur p N R r s mm st S,
          slots_blur p N R r s mm st S, sealed_blur]
      have e2 : (codes ++ blocks d)[codes.length +
          (T (j - codes.length) (deviceList p s st) s.tries (sealed st.log)).toNat]? =
          some (T (j - codes.length) (deviceList p s st) s.tries (sealed st.log)) := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact blocks_at _
      rw [ea, e1, e2]
      exact inner _ h2
    · have e1 : madeText codes p T j s st = none := by
        unfold madeText
        rw [ite_eq_right h1, ite_eq_right h2]
      have ea : spot N codes.length p T (st.log.map blur) j = j :=
        ite_eq_right (fun hh => h2 hh.2)
      have e2 : (codes ++ blocks d)[j]? = none :=
        List.getElem?_eq_none (by
          rw [List.length_append, blocks_length]
          exact Nat.le_of_not_lt h2)
      rw [ea, e1, e2]
      have es : sentLog N codes.length (st.log.map blur) n j (0, 0) = st.log.map blur :=
        ite_eq_right (fun hh => h2 hh.1)
      show veilT hash h (madeText codes p T) Lf Cf k s mm air lost g st hist
          (annotate N tkD (next (0, 0))) pool fl =
        veilG hash h (codes ++ blocks d) Lf Cf k s mm air lost g st hist
          (annotate N tkM (choose N codes.length p tkD T
            (sentLog N codes.length (st.log.map blur) n j (0, 0)) (next (0, 0)))) pool fl
      rw [es]
      exact ih (0, 0) st _ rfl S

/-- The game in which the device composes blocks itself is a game of the model on the stream with
all blocks.

On the left is the game `Adaptive.veilT`: at a sending step with a number at the query slot `x`
Alice's device seals a block that it composes itself, the text `T x` of the three lists of the
device: the pieces whose keys it holds unspent, the places of the masks of the attempts of its
ledger, and the pieces from the device's memory (`sealed`) (`madeText`). The query number `x` is
named by the strategy. On the right is the game `Carry.veilG` on the stream `codes ++ blocks d`
with the strategy `choose … P`, which at such a step names the place of this very block,
computing it from its own log record. The counts are equal from any state with the property
`Adaptive.Seen`; the strategy's record up to that moment is `ℓ`.

Conditions. The marks of control places on the left (`tkD`) and on the right (`tkM`) are
consistent: the place named by the strategy `choose` is marked in `tkM` in the same way as the
original place in `tkD` (`htk`). The strategy brings no packets under the reserved numbers `N`
and `N + 1` (`Rule.Reserved`); the places of the masks fit into the first part of the packet
(`hw`), and there are no pieces with reserved numbers (`hNR`); the continuation after a stop
gives one and the same count on the rest of the strategy on the left and on the right (`Calm`;
for continuations that do not read the rest, see `deaf_calm`). The strategy with its indices
`e`, `r`, `q`, the leaf payoffs and the function `T` are arbitrary. -/
theorem compose_eq (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) (p N R : Nat) (hw : p + 2 * R ≤ 2^d)
    (hNR : R ≤ N) (tkD tkM : Nat → Bool)
    (htk : ∀ (ℓ : List (Event d v w c m)) (j : Nat),
      tkM (spot N codes.length p T ℓ j) = tkD j)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hC : Calm N codes.length p tkD tkM T Cf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Reserved N P → ∀ (s : Sys) (mm : Memo)
      (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
      (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m)
      (ℓ : List (Event d v w c m)), ℓ = st.log.map blur → Seen p N R r s mm st →
      veilT hash h (madeText codes p T) Lf Cf k s mm air lost g st hist (annotate N tkD P)
          pool fl =
        veilG hash h (codes ++ blocks d) Lf Cf k s mm air lost g st hist
          (annotate N tkM (choose N codes.length p tkD T ℓ P)) pool fl
  | _, _, _, .done, _, s, _, air, lost, g, st, hist, _, _, _, _, _ => by
    simp only [annotate, choose, veilT, veilG]
  | _, _, _, .send n j next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    have fit := hS.good.fits
    have hfit : st.cells.length ≤ N + 1 := by omega
    have ht := htk (marked N tkD j n ℓ) j
    cases hb : tkD j with
    | true =>
      rw [hb] at ht
      have em : marked N tkD j n ℓ = .inr (.checked (N+1) (slotWord n, 0) false) :: ℓ :=
        ite_eq_left hb
      simp only [annotate, choose, hb, ht]
      rw [veilT_deliver, veilG_deliver]
      exact send_made hash h codes T p N R tkD tkM Lf Cf k s mm air lost g _ _ n j next pool
        fl (marked N tkD j n ℓ)
        (by rw [em, mark_blur h (N+1) _ st hfit, hℓ])
        (seen_check p N R _ h (N+1) (slotWord n, 0) (Nat.succ_ne_self N) s mm st hS)
        (fun pk st' ℓ' hℓ' hS' =>
          compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k (next pk) (res pk)
            s mm air lost g st' _ pool fl ℓ' hℓ' hS')
    | false =>
      rw [hb] at ht
      have em : marked N tkD j n ℓ = ℓ := ite_eq_right (fun hh => by
        rw [hb] at hh
        exact Bool.noConfusion hh)
      simp only [annotate, choose, hb, ht]
      exact send_made hash h codes T p N R tkD tkM Lf Cf k s mm air lost g st hist n j next
        pool fl (marked N tkD j n ℓ) (by rw [em, hℓ]) hS
        (fun pk st' ℓ' hℓ' hS' =>
          compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k (next pk) (res pk)
            s mm air lost g st' hist pool fl ℓ' hℓ' hS')
  | _, _, _, .deliver n pk next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, choose, veilT, veilG]
    exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k _ (res.2 _) s mm
      air lost g _ _ pool fl _ (by rw [hℓ]; rfl)
      (seen_check p N R _ h n pk res.1.1 s mm st hS)
  | _, _, _, .start i taps next refused, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ,
      hS => by
    simp only [annotate, choose, veilT, veilG]
    split
    · refine feed_eq _ _ _ _ _ (fun a _ => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k _ (res.1 _ _) s
        mm (i :: air) lost g st hist _ _ ℓ hℓ hS
    · exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k refused res.2 s
        mm air lost g st hist pool fl ℓ hℓ hS
  | _, _, _, .land i edits tagEdits echo next absent, res, s, mm, air, lost, g, st, hist, pool,
      fl, ℓ, hℓ, hS => by
    have fit := hS.good.fits
    simp only [annotate, choose, veilT, veilG]
    split
    · rename_i hair
      have sp : look Slot.off i s.alice.masks = .spare :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hair).2
      refine feed_eq _ _ _ _ _ (fun f _ => ?_) rfl
      exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k _ (res.1 _ _) _ _
        _ _ _ _ _ _ _ _
        (by
          rw [mark_blur h N _ _ (by
            show (st.cells ++ [_]).length ≤ N
            rw [List.length_append]
            show st.cells.length + 1 ≤ N
            omega), hℓ]
          rfl)
        (seen_land p N R _ hw h i _ _ _ _ _ _ s mm st hS sp _ (memo_ack _ _))
    · exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k absent res.2 s
        mm air lost g st hist pool fl ℓ hℓ hS
  | _, _, _, .early i z next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, choose, veilT, veilG]
    split
    · refine feed_eq _ _ _ _ _ (fun f _ => ?_)
        (compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k next res s mm air
          (i :: lost) g st hist pool fl ℓ hℓ hS)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next ℓ pool fl
      · exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k next res s mm
          air (i :: lost) g st hist pool fl ℓ hℓ hS
    · exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k next res s mm
        air lost g st hist pool fl ℓ hℓ hS
  | _, _, _, .confirm i next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    have fit := hS.good.fits
    simp only [annotate, choose, veilT, veilG]
    refine feed_eq _ _ _ _ _ (fun ok hm => ?_)
      (compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k (next false)
        (res false) s mm air lost g st hist pool fl ℓ hℓ hS)
    cases hg : gives s i ok with
    | true =>
      simp only [veilT, veilG]
      exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k (next true)
        (res true) _ mm air lost _ _ _ pool fl _
        (by rw [mark_blur h N _ st (by omega), hℓ])
        (seen_conf p N R _ hw h i ok s mm st hS hm hg)
    | false =>
      exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k (next false)
        (res false) _ mm air lost _ st hist pool fl ℓ hℓ
        (seen_noconf p N R _ i ok s mm st hS hg)
  | _, _, _, .restartA next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, choose, veilT, veilG]
    exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k next res _ mm air
      air g st hist pool fl ℓ hℓ (seen_restartA p N R _ s mm st hS)
  | _, _, _, .restartB next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, choose, veilT, veilG]
    exact compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k next res _ mm air
      lost g st hist pool fl ℓ hℓ (seen_restartB hS)
  | _, _, _, .solo i key tg next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, choose, veilT, veilG]
    exact trySolo_eq _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next ℓ pool fl)
      (fun rest => compose_eq hash h codes T p N R hw hNR tkD tkM htk Lf Cf hC k next res
        _ mm air lost g st hist rest fl ℓ hℓ (seen_stray p N R _ i s mm st hS))

end Main

/-! ## The strategy remains admissible -/

section Admit

variable {d v w c m : Nat}

/-- A strategy that names the places of composed blocks reads in each sending the same channels
as the original: if the original reads at most `m` channels out of `m + 1`, so does it. -/
theorem choose_incomplete (N base p : Nat) (tk : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (ℓ : List (Event d v w c m)),
      P.Incomplete → (choose N base p tk T ℓ P).Incomplete
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ _ next, _, h => fun pk => choose_incomplete N base p tk T (next pk) _ (h pk)
  | _, _, _, .deliver _ _ next, _, h => fun ok =>
    choose_incomplete N base p tk T (next ok) _ (h ok)
  | _, _, _, .start _ _ next refused, ℓ, h =>
    ⟨h.1, fun ko to => choose_incomplete N base p tk T (next ko to) ℓ (h.2.1 ko to),
      choose_incomplete N base p tk T refused ℓ h.2.2⟩
  | _, _, _, .land _ _ _ _ next absent, ℓ, h =>
    ⟨fun acc rp => choose_incomplete N base p tk T (next acc rp) _ (h.1 acc rp),
      choose_incomplete N base p tk T absent ℓ h.2⟩
  | _, _, _, .early _ _ next, ℓ, h => choose_incomplete N base p tk T next ℓ h
  | _, _, _, .confirm _ next, ℓ, h => fun b =>
    match b with
    | true => choose_incomplete N base p tk T (next true) _ (h true)
    | false => choose_incomplete N base p tk T (next false) ℓ (h false)
  | _, _, _, .restartA next, ℓ, h => choose_incomplete N base p tk T next ℓ h
  | _, _, _, .restartB next, ℓ, h => choose_incomplete N base p tk T next ℓ h
  | _, _, _, .solo _ _ _ next, ℓ, h => choose_incomplete N base p tk T next ℓ h

/-- A strategy that names the places of composed blocks brings no packets under the reserved
numbers `M` and `M + 1` if the original brings none. -/
theorem choose_reserved (N base p : Nat) (tk : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) (M : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (ℓ : List (Event d v w c m)),
      Reserved M P → Reserved M (choose N base p tk T ℓ P)
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ _ next, _, h => fun pk => choose_reserved N base p tk T M (next pk) _ (h pk)
  | _, _, _, .deliver _ _ next, _, h =>
    ⟨h.1, fun ok => choose_reserved N base p tk T M (next ok) _ (h.2 ok)⟩
  | _, _, _, .start _ _ next refused, ℓ, h =>
    ⟨fun ko to => choose_reserved N base p tk T M (next ko to) ℓ (h.1 ko to),
      choose_reserved N base p tk T M refused ℓ h.2⟩
  | _, _, _, .land _ _ _ _ next absent, ℓ, h =>
    ⟨fun acc rp => choose_reserved N base p tk T M (next acc rp) _ (h.1 acc rp),
      choose_reserved N base p tk T M absent ℓ h.2⟩
  | _, _, _, .early _ _ next, ℓ, h => choose_reserved N base p tk T M next ℓ h
  | _, _, _, .confirm _ next, ℓ, h => fun b =>
    match b with
    | true => choose_reserved N base p tk T M (next true) _ (h true)
    | false => choose_reserved N base p tk T M (next false) ℓ (h false)
  | _, _, _, .restartA next, ℓ, h => choose_reserved N base p tk T M next ℓ h
  | _, _, _, .restartB next, ℓ, h => choose_reserved N base p tk T M next ℓ h
  | _, _, _, .solo _ _ _ next, ℓ, h => choose_reserved N base p tk T M next ℓ h

theorem spot_ne (N base p : Nat) (T : Nat → List Nat → List Nat → List Nat → BitVec d)
    (ℓ : List (Event d v w c m)) (j i : Nat) (hi : base + 2^d ≤ i) (hj : j ≠ i) :
    spot N base p T ℓ j ≠ i := by
  unfold spot
  split
  · intro e
    have lt := (T (j - base) (benchList p N ℓ) (slotList ℓ) (sealed ℓ)).isLt
    omega
  · exact hj

/-- A strategy that names the places of composed blocks does not request a block with number `i`
beyond the stream with all blocks if the original does not request it. -/
theorem choose_skips (N base p : Nat) (tk : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d)
    (i : Nat) (hi : base + 2^d ≤ i) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (ℓ : List (Event d v w c m)),
      Skips i P → Skips i (choose N base p tk T ℓ P)
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ j next, _, h =>
    ⟨spot_ne N base p T _ j i hi h.1,
      fun pk => choose_skips N base p tk T i hi (next pk) _ (h.2 pk)⟩
  | _, _, _, .deliver _ _ next, _, h => fun ok =>
    choose_skips N base p tk T i hi (next ok) _ (h ok)
  | _, _, _, .start _ _ next refused, ℓ, h =>
    ⟨fun ko to => choose_skips N base p tk T i hi (next ko to) ℓ (h.1 ko to),
      choose_skips N base p tk T i hi refused ℓ h.2⟩
  | _, _, _, .land _ _ _ _ next absent, ℓ, h =>
    ⟨fun acc rp => choose_skips N base p tk T i hi (next acc rp) _ (h.1 acc rp),
      choose_skips N base p tk T i hi absent ℓ h.2⟩
  | _, _, _, .early _ _ next, ℓ, h => choose_skips N base p tk T i hi next ℓ h
  | _, _, _, .confirm _ next, ℓ, h => fun b =>
    match b with
    | true => choose_skips N base p tk T i hi (next true) _ (h true)
    | false => choose_skips N base p tk T i hi (next false) ℓ (h false)
  | _, _, _, .restartA next, ℓ, h => choose_skips N base p tk T i hi next ℓ h
  | _, _, _, .restartB next, ℓ, h => choose_skips N base p tk T i hi next ℓ h
  | _, _, _, .solo _ _ _ next, ℓ, h => choose_skips N base p tk T i hi next ℓ h

theorem choose_skipsFrom (N base p : Nat) (tk : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) {e r q : Nat} (P : VPlan d v w c m e r q)
    (ℓ : List (Event d v w c m)) (h : SkipsFrom (base + 2^d) P) :
    SkipsFrom (base + 2^d) (choose N base p tk T ℓ P) :=
  fun i hi => choose_skips N base p tk T i hi P ℓ (h i hi)

end Admit

/-! ## The device's game in a rolling session -/

section Roll

variable {s w m : Nat}

/-- The game of a device that composes blocks itself, for a rolling session from its secret. As
`Rollover.chainGame`, but at a sending step with a number at the query slot (`2^(8 · (s + 1))`
numbers right after the stream) the block is composed by the device: the text `T x` of the three
lists of Alice's device at that moment, where `x` is the query number (`madeText`). The blocks of
the issue after a stop have numbers beyond the query slots. -/
def madeGame (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => veilT (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (madeText codes p T)
    (L kd) (afterMark (afters NS (codes.length + 2^(8 * (s+1)))
      (sumCont (List.range N) (C kd)))) k (init p) [] [] [] Watch.start State.start [] P pool
    (fun _ => none)

/-- The game of a device that composes blocks itself is the game `Rollover.chainGame` on the
stream with all blocks with the strategy `choose … [] P0`. The session secret, the leaf payoffs
and the continuations are the same. Conditions: the marks of the two games are consistent
(`htk`); the places of the masks fit into the first part of the packet (`hw`); the reserved
number is `R`, and the strategy's bound on deliveries is at most it (`hr`); the strategy brings
no packets under reserved numbers (`res`); the continuations after a stop do not read the rest
of the strategy (`Deaf`). The number `base` is the length of the stream. -/
theorem madeGame_eq (codes : List (BitVec (8 * (s+1)))) (base : Nat)
    (hb : codes.length = base) (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (p R : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tkD tkM : Nat → Bool)
    (htk : ∀ (ℓ : Log s w m) (j : Nat), tkM (spot R base p T ℓ j) = tkD j) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd i, Deaf (C kd i)) {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (res : Reserved R P0) :
    madeGame codes p T NS L N C (annotate R tkD P0) =
      chainGame (codes ++ blocks (8 * (s+1))) NS L N C p
        (annotate R tkM (choose R base p tkD T [] P0)) := by
  subst hb
  funext kd k pool
  simp only [madeGame, chainGame, List.length_append, blocks_length]
  exact compose_eq (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes T p R R hw
    (Nat.le_refl R) tkD tkM htk (L kd) _
    (deaf_calm R codes.length p tkD tkM T _
      (deaf_afterMark _ (deaf_afters _ (deaf_sumCont _ _ (hD kd)) NS _)))
    k P0 res (init p) [] [] [] Watch.start State.start [] pool (fun _ => none) [] rfl
    (seen_start p R R r hr)

/-- A chain step for the game of a device that composes blocks itself, with continuations after a
stop that do not read the rest of the strategy (`dd0`, `dd1`). A technical form: the general
case is
`compose_roll`.

Proof: `madeGame_eq` in each world gives one and the same strategy `choose`, and to it
`Rollover.roll_next` is applied on the streams with all blocks. -/
theorem compose_roll_deaf (codes0 codes1 : List (BitVec (8 * (s+1))))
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
    (dd0 : ∀ kd i, Deaf (C0 kd i)) (dd1 : ∀ kd i, Deaf (C1 kd i)) :
    SecTilt s w p
      (madeGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0
        (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (madeGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1
        (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have htk : ∀ (ℓ : Log s w m) (j : Nat),
      tkAll codes1.length ctl tk0 (spot R codes1.length p T ℓ j) =
        tkMade codes1.length (8 * (s+1)) kind tk0 j :=
    fun ℓ j => tk_spot R codes1.length p kind ctl tk0 T hT ℓ j
  have e0 := madeGame_eq codes0 codes1.length hlen T p R hw _ _ htk (List.range R)
    (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd) (rollLeaf ctl (List.range R) p t
      (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
      (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 dd0 hr P0 res
  have e1 := madeGame_eq codes1 codes1.length rfl T p R hw _ _ htk (List.range R)
    (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd) (rollLeaf ctl (List.range R) p t
      (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
      (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 dd1 hr P0 res
  rw [e0, e1]
  have l0 : ∀ j x, (codes0 ++ blocks (8 * (s+1)))[j]? = some x →
      ctl x = tkAll codes1.length ctl tk0 j := by
    rw [← hlen]
    exact link_all codes0 ctl tk0 link0
  have sk' : SkipsFrom (codes1 ++ blocks (8 * (s+1))).length
      (choose R codes1.length p (tkMade codes1.length (8 * (s+1)) kind tk0) T [] P0) := by
    rw [List.length_append, blocks_length]
    exact choose_skipsFrom R codes1.length p _ T P0 [] sk
  exact roll_next (codes0 ++ blocks (8 * (s+1))) (codes1 ++ blocks (8 * (s+1)))
    (by rw [List.length_append, List.length_append, hlen]) R t ht p hw
    (tkAll codes1.length ctl tk0) ctl l0
    (link_all codes1 ctl tk0 link1) (tkIn_all codes1 ctl tk0 tkIn) hr
    (choose R codes1.length p (tkMade codes1.length (8 * (s+1)) kind tk0) T [] P0)
    (choose_incomplete R codes1.length p _ T P0 [] inc) sk'
    (choose_reserved R codes1.length p _ T R P0 [] res)
    p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1
    C0 C1 b0 b1

/-- The count of the device's game does not decrease when the continuations after a stop grow. -/
theorem madeGame_mono (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C C' : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (h : ∀ kd i, ContLe (C kd i) (C' kd i)) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (kd k : List Bool)
    (pool : List (MCell (w+1))) :
    madeGame codes p T NS L N C P kd k pool ≤ madeGame codes p T NS L N C' P kd k pool :=
  veilT_mono _ _ _ _ _ _
    (le_afterMark _ _ (le_afters _ _ (le_sumCont _ _ _ (h kd)) NS _)) k P (init p) [] [] []
    Watch.start State.start [] pool (fun _ => none)

/-- A chain step for the game of a device that composes blocks itself. A rolling session by
ticket and receipt. At a sending step with a number at the query slot `x`, Alice's device seals
a block that it composes itself: the text `T x` of its three lists. The block is a control block
(a ticket) exactly when `kind x` (`hT`); the other composed blocks are data blocks, like the
grant for issuing keys. The streams of the two worlds `codes0`, `codes1` contain no such blocks;
the control blocks named before the game stand in them at the places `tk0`. When, under which
piece and with which query number the device seals a block is decided by the strategy `P0`.

The bound is the same as that of `Rollover.roll_next`: `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) +
2 · (6r + q)` with the same `r` and `q`, the bounds of the strategy `P0`. The conditions are as
for `roll_next`, where `tk0` stands in the place of `tk` in `link0`, `link1`, `tkIn`, and the
marks of `annotate` are set by `tkMade … kind tk0`. The condition `sk` is weaker: `P0` does not
request blocks beyond the query slots. Added are `kind`, `T` and `hT`. The leaf payoffs and the
continuations after a stop are any bounded ones, separate in each world, as for `roll_next`.

Proof: the count of the first world is at most the count with the continuation that counts the
stop as a whole, and the count of the second is at least the count with the zero continuation
(`madeGame_mono`); for this pair of continuations `compose_roll_deaf` holds. -/
theorem compose_roll (codes0 codes1 : List (BitVec (8 * (s+1))))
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
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    SecTilt s w p
      (madeGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0
        (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (madeGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1
        (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have core := compose_roll_deaf codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1
    tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1
    B0 B1 a0 a1 bb0 bb1 (fun _ _ => allCont) (fun _ _ => noCont) (fun _ _ => allCont_bounded)
    (fun _ _ => noCont_bounded 1) (fun _ _ => deaf_allCont) (fun _ _ => deaf_noCont)
  have top := compose_roll_deaf codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1
    tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1
    B0 B1 a0 a1 bb0 bb1 (fun _ _ => noCont) (fun _ _ => allCont) (fun _ _ => noCont_bounded 1)
    (fun _ _ => allCont_bounded) (fun _ _ => deaf_noCont) (fun _ _ => deaf_allCont)
  have m0 := fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
    madeGame_mono codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
        (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 (fun _ _ => allCont)
      (fun kd i => le_allCont _ (b0 kd i))
      (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0) kd k pool
  have m1 := fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
    madeGame_mono codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
        (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 (fun _ _ => allCont)
      (fun kd i => le_allCont _ (b1 kd i))
      (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0) kd k pool
  have n1 := fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
    madeGame_mono codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
        (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N (fun _ _ => noCont) C1
      (fun kd i => noCont_le _)
      (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0) kd k pool
  refine ⟨fun kd k pool => Nat.le_trans (m0 kd k pool) (core.le0 kd k pool),
    fun kd k pool => Nat.le_trans (m1 kd k pool) (top.le1 kd k pool), ?_⟩
  have up := secSum_mono (s := s) p _ _ m0
  have dn := secSum_mono (s := s) p _ _ n1
  exact Nat.le_trans (Nat.mul_le_mul_left _ up)
    (Nat.le_trans core.tilt (Nat.add_le_add_right (Nat.mul_le_mul_left _ dn) _))

/-- The "bad outcome" game of a rolling session in which the device composes blocks itself, and
of everything after it: `ChainBad.badRoll` with the game `madeGame` in place of
`Rollover.chainGame`. The payoffs are the same. A stop, a leaf with a forgery of data and a
leaf with diverged copies are counted as a whole. If Alice's device holds the required number of
unspent pieces and the adversary named the receipt before it was issued, the leaf is counted as
a whole. If it holds them, the receipt is not named, the receiver opened a control block and its
copies of the named pieces are in place, the bad variants of the next stage are counted. The
rest is not counted. -/
def badMade (codes : List (BitVec (8 * (s+1)))) (R t p : Nat) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (p2 rest : Nat) (F : Log s w m → List Bool → List Bool)
    (gs : Log s w m → List (List Bool)) (Γ : Log s w m → List Bool → FromSecret w) (N : Nat)
    {e r q : Nat} (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  madeGame codes p T (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
    N (fun _ _ => allCont) (annotate R tk P0)

/-- The bad outcome of a rolling session in which the device composes blocks itself, and of
everything after it. If the bad outcome of the next stage is bounded by the number `β` for each
log and each value of the receipt (`hΓ`), then the bad outcome of the device's game is bounded
by the number `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`, that is,
`60r + 10q + γ + β`: the bound of `ChainBad.roll_bad` with the same `r` and `q`. A packet
accepted by the receiver under a piece under which Alice did not seal such a packet is part of
the bad outcome, whether it carries a ticket or a grant.

The conditions are as for `roll_bad`, where `tk0` stands in the place of `tk` in `link` and
`tkIn`, and the marks of `annotate` are set by `tkMade … kind tk0`. The condition `sk` is
weaker: `P0` does not request blocks beyond the query slots. Added are `kind`, `T` and `hT`: the
block composed for query `x` is a control block exactly when `kind x`. -/
theorem compose_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (kind : Nat → Bool)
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
    (hΓ : ∀ ℓ z, SecBound s w p2 (Γ ℓ z) N β) :
    SecBound s w p
      (badMade codes R t p (tkMade codes.length (8 * (s+1)) kind tk0) ctl T p2 rest F gs Γ N P0)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have htk : ∀ (ℓ : Log s w m) (j : Nat),
      tkAll codes.length ctl tk0 (spot R codes.length p T ℓ j) =
        tkMade codes.length (8 * (s+1)) kind tk0 j :=
    fun ℓ j => tk_spot R codes.length p kind ctl tk0 T hT ℓ j
  have eq : badMade codes R t p (tkMade codes.length (8 * (s+1)) kind tk0) ctl T p2 rest F gs
      Γ N P0 =
      badRoll (codes ++ blocks (8 * (s+1))) R t p (tkAll codes.length ctl tk0) ctl p2 rest F
        gs Γ N (choose R codes.length p (tkMade codes.length (8 * (s+1)) kind tk0) T [] P0) :=
    madeGame_eq codes codes.length rfl T p R hw _ _ htk (List.range R) _ N
      (fun _ _ => allCont) (fun _ _ => deaf_allCont) hr P0 res
  rw [eq]
  have sk' : SkipsFrom (codes ++ blocks (8 * (s+1))).length
      (choose R codes.length p (tkMade codes.length (8 * (s+1)) kind tk0) T [] P0) := by
    rw [List.length_append, blocks_length]
    exact choose_skipsFrom R codes.length p _ T P0 [] sk
  exact roll_bad (codes ++ blocks (8 * (s+1))) R t ht p hw (tkAll codes.length ctl tk0) ctl
    (link_all codes ctl tk0 link) (tkIn_all codes ctl tk0 tkIn) hr
    (choose R codes.length p (tkMade codes.length (8 * (s+1)) kind tk0) T [] P0)
    (choose_incomplete R codes.length p _ T P0 [] inc) sk'
    (choose_reserved R codes.length p _ T R P0 [] res)
    p2 rest κ fit F hF gs a γ len hγ Γ N β hΓ

end Roll

/-! ## A closed piece does not go into the next session -/

section Spent

variable {K : Type} {d v w c m : Nat}

/-- Leaf payoffs that are equal in all leaves whose state has the property `I` give equal counts
of the game `Adaptive.veilT`, if the steps of the game preserve `I` and it holds in the initial
state. The same as `Chain.veilG_inv`, for a game with any text function. -/
theorem veilT_inv (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (I : State d v w c m → Prop)
    (hS : ∀ n x st, I st → I (stepSend h n x st).2)
    (hK : ∀ n p st, I st → I (stepCheck h n p st).2)
    (hG : ∀ st ack acc ca cb rp, I st → I (vGrow st ack acc ca cb rp))
    (La Lb : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist, I st →
      La e s air lost g st hist = Lb e s air lost g st hist) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m), I st →
      veilT hash h txt La Cf k s mm air lost g st hist P pool fl =
        veilT hash h txt Lb Cf k s mm air lost g st hist P pool fl
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _, hI => by
    simp only [veilT]
    exact hL _ s air lost g st hist hI
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    rw [veilT_send, veilT_send]
    refine feed_eq _ _ _ _ _ (fun x _ => ?_)
      (veilT_inv hash h txt I hS hK hG La Lb Cf hL k (next (0, 0)) s mm air lost g st hist pool
        fl hI)
    split
    · exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k (next (0, 0)) s mm air lost g st hist
        pool fl hI
    · exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k _ s mm air lost g _ hist pool fl
        (hS n x st hI)
  | _, _, _, .deliver n pk next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    rw [veilT_deliver, veilT_deliver]
    exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k _ s mm air lost g _ _ pool fl
      (hK n pk st hI)
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilT]
    split
    · refine feed_eq _ _ _ _ _ (fun a _ => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k _ s mm (i :: air) lost g st hist _ _
        hI
    · exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k refused s mm air lost g st hist pool
        fl hI
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, hI => by
    simp only [veilT]
    split
    · refine feed_eq _ _ _ _ _ (fun f _ => ?_) rfl
      exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k _ _ _ _ _ _ _ _ _ _
        (hG st _ _ _ _ _ hI)
    · exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k absent s mm air lost g st hist pool
        fl hI
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilT]
    split
    · refine feed_eq _ _ _ _ _ (fun f _ => ?_)
        (veilT_inv hash h txt I hS hK hG La Lb Cf hL k next s mm air (i :: lost) g st hist pool
          fl hI)
      split
      · rfl
      · exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k next s mm air (i :: lost) g st hist
          pool fl hI
    · exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k next s mm air lost g st hist pool fl
        hI
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilT]
    refine feed_eq _ _ _ _ _ (fun ok _ => ?_)
      (veilT_inv hash h txt I hS hK hG La Lb Cf hL k (next false) s mm air lost g st hist pool
        fl hI)
    exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k (next (gives s i ok)) _ mm air lost _
      st hist pool fl hI
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilT]
    exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k next _ mm air air g st hist pool fl hI
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilT]
    exact veilT_inv hash h txt I hS hK hG La Lb Cf hL k next _ mm air lost g st hist pool fl hI
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilT]
    exact trySolo_eq _ _ _ _ _ _ _ _ _ rfl
      (fun rest => veilT_inv hash h txt I hS hK hG La Lb Cf hL k next _ mm air lost g st hist
        rest fl hI)

/-- A leaf payoff zeroed in the leaves where the rule of the next session `Ticket.heldRule` names
a piece from the device's memory (`sealed`). -/
def unspent (p t : Nat) (Lf : LeafPay d v w c m) : LeafPay d v w c m :=
  fun e s air lost g st hist =>
    if (sealed st.log).any (fun n => decide (n ∈ heldRule p t s st)) = true then 0
    else Lf e s air lost g st hist

/-- In a state consistent with the log there is nothing to zero: the rule of the next session
does not name pieces from the device's memory. -/
theorem unspent_eq (p t : Nat) (Lf : LeafPay d v w c m) (e : Nat) (s : Sys)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    (hI : Inv st) : unspent p t Lf e s air lost g st hist = Lf e s air lost g st hist := by
  have no : ¬ ((sealed st.log).any (fun n => decide (n ∈ heldRule p t s st)) = true) :=
    fun ha => by
      obtain ⟨n, hn, hd⟩ := List.any_eq_true.mp ha
      exact sealed_not_rule p t s st hI n hn (of_decide_eq_true hd)
  exact ite_eq_right no

/-- In the device's game there is no leaf in which the rule `Ticket.heldRule p t` names a piece
from the device's memory: zeroing such leaves does not change the count. True for any strategy,
any continuation after a stop and any function `T`, from any state consistent with the log. In
particular, if the rule of the next session is `Ticket.heldRule p t` with the same `p` and `t`
(as in `Rollover.rollLeaf` in `compose_roll` and `badMade`), then the piece under which a slicing
step has passed (sealing of the zero block; the piece existed, the step is not skipped) and the
piece that carried off the grant do not go into the next session. -/
theorem made_unspent (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p t : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) (Lf : LeafPay d v w c m)
    (Cf : Cont K d v w c m) (k : K) {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys)
    (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (hI : Inv st) :
    veilT hash h (madeText codes p T) (unspent p t Lf) Cf k s mm air lost g st hist P pool fl =
      veilT hash h (madeText codes p T) Lf Cf k s mm air lost g st hist P pool fl :=
  veilT_inv hash h (madeText codes p T) Inv (fun n x st => inv_send h n x st)
    (fun n pk st => inv_check h n pk st) (fun st ack acc ca cb rp => inv_grow st ack acc ca cb rp)
    (unspent p t Lf) Lf Cf (fun e s air lost g st hist hi => unspent_eq p t Lf e s air lost g st
      hist hi) k P s mm air lost g st hist pool fl hI

end Spent

section SpentGame

variable {s w m : Nat}

/-- The same for the game of a rolling session from its secret: zeroing the leaves where the rule
of the next session names a piece from the device's memory does not change the count of
`madeGame`. -/
theorem madeGame_unspent (codes : List (BitVec (8 * (s+1)))) (p t : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) :
    madeGame codes p T NS (fun kd => unspent p t (L kd)) N C P =
      madeGame codes p T NS L N C P := by
  funext kd k pool
  exact made_unspent (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes p t T (L kd) _ k P
    (init p) [] [] [] Watch.start State.start [] pool (fun _ => none) inv_start

end SpentGame

/-! ## Two sessions in explicit form; bench profiles -/

section Two

variable {s w m m2 : Nat}

/-- Two rolling sessions by ticket and receipt, the device composes the blocks itself (tickets
and data blocks, like the grant for issuing keys): a comparison of two worlds. The first session
is the device's game (`madeGame`) on the stream `codes0` or `codes1`; the second is
`Carry.carryGame` on the stream `codesB0` or `codesB1` of one form, and its strategy, check and
continuations are functions of the log of the first session and of the value of the receipt
(`Rollover.carryNext`). The count of the first world is at most the count of the second plus
`2 · (19r + 3q) + ((19r₂ + 3q₂) + γ) + 2 · (5r + q) + 2 · (6r + q)`, that is,
`(60r + 10q + 19r₂ + 3q₂ + γ) / 2^(w+1)` in fractions: the bound of `Rollover.toeplitz_rollover`
with the same strategy bounds. The conditions are as for `compose_roll`; for the second session
as for `Rollover.carry_sec`. The number of sendings of the second session `e2` and the bounds of
its strategy `r2`, `q2` are the same for all logs and values of the receipt: this is set by the
type `P2`. -/
theorem compose_two (codes0 codes1 : List (BitVec (8 * (s+1))))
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
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (V : Log s w m → List Bool → Log s w m2 → Bool)
    (D0 D1 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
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
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    SecTilt s w p
      (madeGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F (carryNext codesB0 M V D0 p2 P2)) Rf)))
        (secondSize s w m2 M e2) C0 (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (madeGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F (carryNext codesB1 M V D1 p2 P2)) Rf)))
        (secondSize s w m2 M e2) C1 (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) :=
  compose_roll codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1 tkIn hr P0 inc sk
    res p2 rest κ fit F hF gs a γ len hγ (carryNext codesB0 M V D0 p2 P2)
    (carryNext codesB1 M V D1 p2 P2) (secondSize s w m2 M e2) (19 * r2 + 3 * q2)
    (fun ℓ z => carry_sec codesB0 codesB1 same p2 (P2 ℓ z) (inc2 ℓ z) (V ℓ z) M (D0 ℓ z)
      (D1 ℓ z) (d0 ℓ z) (d1 ℓ z))
    H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

/-- The bad outcome in two sessions, the device composes the blocks itself. The first session is
the device's game (`badMade`), the second is `ChainBad.badLast` on the stream `codes2 ℓ z` with
the strategy `P2 ℓ z`, which depend on the log of the first session and on the value of the
receipt. The fraction of variants with a bad outcome in the first or in the second session is at
most
`(60r + 10q + γ + 11r₂ + 2q₂) / 2^(w+1)`: the bound of `ChainBad.two_bad`. The number of
sendings of the second session `e2` and the bounds of its strategy `r2`, `q2` are the same for
all logs and values of the receipt: this is set by the type `P2`. The conditions of the first
session are as for `compose_bad`. -/
theorem compose_two_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (kind : Nat → Bool)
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
    (codes2 : Log s w m → List Bool → List (BitVec (8 * (s+1)))) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    SecBound s w p
      (badMade codes R t p (tkMade codes.length (8 * (s+1)) kind tk0) ctl T p2 rest F gs
        (fun ℓ z => badLast (codes2 ℓ z) p2 (P2 ℓ z))
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2) P0)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + γ) + 2 * (5 * r + q) +
        2 * (6 * r + q)) :=
  compose_bad codes R t ht p hw tk0 ctl kind T hT link tkIn hr P0 inc sk res p2 rest κ fit F
    hF gs a γ len hγ _ _ (11 * r2 + 2 * q2)
    (fun ℓ z => last_bad (codes2 ℓ z) p2 (P2 ℓ z) (inc2 ℓ z))

end Two

section Profiles

variable {m m2 : Nat}

/-- Two sessions of `IC-PILOT-3` (and `IC-PILOT-4`: the number of routes `m + 1` is arbitrary),
the device composes the blocks itself: a block of 1024 bytes, tags of 64 bits, three named
pieces, eight masks of the second session, a receipt of 192 bits, eight adversary guesses. The
fraction of "yes" in the first world is at most the fraction in the second plus
`(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64`, the same bound as in `Rollover.pilot3_rollover`. A
special case of `compose_two`. -/
theorem pilot3_compose (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes1.length + 2^(8 * (1023+1))) P0)
    (res : Reserved R P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (V : Log 1023 63 m → List Bool → Log 1023 63 m2 → Bool)
    (D0 D1 : Log 1023 63 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → List Bool → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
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
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * secSum 1023 63 p
        (madeGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p 3
            (fun ℓ => maskedRho (benchBits 1023 63 8 7104) (F ℓ)) gs H0
            (nextPay 8 (benchBits 1023 63 8 7104) F (carryNext codesB0 M V D0 8 P2)) Rf)))
          (secondSize 1023 63 m2 M e2) C0
          (annotate R (tkMade codes1.length (8 * (1023+1)) kind tk0) P0)) ≤
      2^64 * secSum 1023 63 p
          (madeGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p 3
              (fun ℓ => maskedRho (benchBits 1023 63 8 7104) (F ℓ)) gs H1
              (nextPay 8 (benchBits 1023 63 8 7104) F (carryNext codesB1 M V D1 8 P2)) Rf)))
            (secondSize 1023 63 m2 M e2) C1
            (annotate R (tkMade codes1.length (8 * (1023+1)) kind tk0) P0)) +
        (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) *
          (secondSize 1023 63 m2 M e2 *
              (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
            secCount 1023 63 p) := by
  have h := (compose_two (s := 1023) (w := 63) codes0 codes1 hlen R 3 hR3 p hw tk0 ctl kind
    T hT link0 link1 tkIn hr P0 inc sk res 8 7104 192 pilot3_roll_fit F hF gs 8 1 len
    (gamma_one 63 192 (by decide)) codesB0 codesB1 same M V D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf
    hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1).tilt
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The bad outcome in two sessions of `IC-PILOT-3` (and `IC-PILOT-4`), the device composes the
blocks itself. The fraction of variants in which, in the first or in the second session, the
receiver accepted an adversary injection or data packet (including a ticket or a grant), an
early answer matched, or the copies of a piece diverged, or in the first session the adversary
named the receipt before it was issued, is at most
`(60r + 10q + 11r₂ + 2q₂ + 1) / 2^64`, the same bound as in `ChainBad.pilot3_chain_bad`.
A special case of `compose_two_bad`. -/
theorem pilot3_compose_bad (codes : List (BitVec (8 * (1023+1)))) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + 2^(8 * (1023+1))) P0)
    (res : Reserved R P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codes2 : Log 1023 63 m → List Bool → List (BitVec (8 * (1023+1)))) {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → List Bool → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    2^64 * secSum 1023 63 p
        (badMade codes R 3 p (tkMade codes.length (8 * (1023+1)) kind tk0) ctl T 8 7104 F gs
          (fun ℓ z => badLast (codes2 ℓ z) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2)
          P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
          secCount 1023 63 p) := by
  have h := (compose_two_bad (s := 1023) (w := 63) codes R 3 hR3 p hw tk0 ctl kind T hT link
    tkIn hr P0 inc sk res 8 7104 192 pilot3_roll_fit F hF gs 8 1 len
    (gamma_one 63 192 (by decide)) codes2 P2 inc2).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The same as `pilot3_compose`, for `IC-PILOT-5`: tags, masks and confirmation strings of
128 bits, a receipt of 512 bits. The fraction of "yes" in the first world is at most the
fraction in the second plus
`(60r + 10q + 19r₂ + 3q₂ + 1) / 2^128`. -/
theorem pilot5_compose (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes1.length + 2^(8 * (1023+1))) P0)
    (res : Reserved R P0)
    (F : Log 1023 127 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 512)
    (gs : Log 1023 127 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (V : Log 1023 127 m → List Bool → Log 1023 127 m2 → Bool)
    (D0 D1 : Log 1023 127 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 127 m → List Bool →
      VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
    (H0 H1 : Log 1023 127 m → List (BitVec (8 * (1023+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize 1023 127 m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize 1023 127 m2 M e2)
    (Rf : Log 1023 127 m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 127 m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^128 * secSum 1023 127 p
        (madeGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p 3
            (fun ℓ => maskedRho (benchBits 1023 127 8 5888) (F ℓ)) gs H0
            (nextPay 8 (benchBits 1023 127 8 5888) F (carryNext codesB0 M V D0 8 P2)) Rf)))
          (secondSize 1023 127 m2 M e2) C0
          (annotate R (tkMade codes1.length (8 * (1023+1)) kind tk0) P0)) ≤
      2^128 * secSum 1023 127 p
          (madeGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p 3
              (fun ℓ => maskedRho (benchBits 1023 127 8 5888) (F ℓ)) gs H1
              (nextPay 8 (benchBits 1023 127 8 5888) F (carryNext codesB1 M V D1 8 P2)) Rf)))
            (secondSize 1023 127 m2 M e2) C1
            (annotate R (tkMade codes1.length (8 * (1023+1)) kind tk0) P0)) +
        (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) *
          (secondSize 1023 127 m2 M e2 *
              (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1)
                m)^e *
            secCount 1023 127 p) := by
  have h := (compose_two (s := 1023) (w := 127) codes0 codes1 hlen R 3 hR3 p hw tk0 ctl kind
    T hT link0 link1 tkIn hr P0 inc sk res 8 5888 512 pilot5_roll_fit F hF gs 8 1 len
    (gamma_one 127 512 (by decide)) codesB0 codesB1 same M V D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf
    hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1).tilt
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The same as `pilot3_compose_bad`, for `IC-PILOT-5`: the fraction of variants with a bad
outcome in the first or in the second session is at most `(60r + 10q + 11r₂ + 2q₂ + 1) / 2^128`. -/
theorem pilot5_compose_bad (codes : List (BitVec (8 * (1023+1)))) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + 2^(8 * (1023+1))) P0)
    (res : Reserved R P0)
    (F : Log 1023 127 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 512)
    (gs : Log 1023 127 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codes2 : Log 1023 127 m → List Bool → List (BitVec (8 * (1023+1)))) {e2 r2 q2 : Nat}
    (P2 : Log 1023 127 m → List Bool →
      VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    2^128 * secSum 1023 127 p
        (badMade codes R 3 p (tkMade codes.length (8 * (1023+1)) kind tk0) ctl T 8 5888 F gs
          (fun ℓ z => badLast (codes2 ℓ z) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
            (127+1) m2)^e2) P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m)^e *
          secCount 1023 127 p) := by
  have h := (compose_two_bad (s := 1023) (w := 127) codes R 3 hR3 p hw tk0 ctl kind T hT
    link tkIn hr P0 inc sk res 8 5888 512 pilot5_roll_fit F hF gs 8 1 len
    (gamma_one 127 512 (by decide)) codes2 P2 inc2).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 := by omega
  rw [eq] at h
  exact h

end Profiles

/-! ## A chain of any number of sessions -/

section Chain

variable {s w : Nat}

/-- A chain of sessions of the Toeplitz profile for the bad outcome, in each rolling session of
which the device composes the blocks itself: a game from the secret of the first session, the
number of sessions `n`, the number of variants `N` and the bound `β`.

* `last`: the last session: the game `ChainBad.badLast`; bound `11r + 2q`.
* `device`: a rolling session, the game `badMade`: the text of a composed block is a function `T`
  of the query and of the three lists of Alice's device; after it comes a chain of `n` sessions,
  for each log of this session and each value of the receipt its own (`next`), with its own
  stream, strategy, kind of queries and function `T`. All these chains have in common: the
  number of sessions `n`, the number of routes of the first of them `m'`, the number of initial
  masks `p2`, the number of variants `N` and the bound `β`; the block and the tag (`s`, `w`) are
  the same for the whole chain. The conditions are as for `compose_bad`. The bound is
  `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`.

Control blocks named before the game may also stand in the stream of a session (places `tk0`). -/
inductive MadeChain (s w : Nat) : Nat → Nat → Nat → FromSecret w → Nat → Nat → Prop
  | last {m : Nat} (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
      (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) :
      MadeChain s w 1 m p (badLast codes p P)
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (11 * r + 2 * q)
  | device {m m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R)
      (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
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
      (next : ∀ ℓ z, MadeChain s w n m' p2 (Γ ℓ z) N β) :
      MadeChain s w (n+1) m p
        (badMade codes R t p (tkMade codes.length (8 * (s+1)) kind tk0) ctl T p2 rest F gs Γ N
          P0)
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q))

/-- The bad outcome in a whole chain of sessions in which the device composes the blocks. For
every chain `MadeChain`, the fraction of variants in which a bad outcome happens anywhere is at
most `β / 2^(w+1)`, where `β` is the sum over the sessions: `11r + 2q` for the last one and
`60r + 10q + γ` for each rolling session. This is the bound of `ChainBad.chain_bad`: the bad
outcome, the leaves in which the next session is counted, the model and the assumptions are the
same; in addition, the conditions of `compose_bad` in each rolling session. -/
theorem made_chain_bad : ∀ {n m p : Nat} {Γ : FromSecret w} {N β : Nat},
    MadeChain s w n m p Γ N β → SecBound s w p Γ N β
  | _, _, _, _, _, _, .last codes p P inc => last_bad codes p P inc
  | _, _, _, _, _, _, .device codes R t ht p hw tk0 ctl kind T hT link tkIn hr P0 inc sk res
      p2 rest κ fit F hF gs a γ len hγ Γ N β next =>
    compose_bad codes R t ht p hw tk0 ctl kind T hT link tkIn hr P0 inc sk res p2 rest κ fit
      F hF gs a γ len hγ Γ N β (fun ℓ z => made_chain_bad (next ℓ z))

/-- A chain of sessions of the Toeplitz profile for the comparison of two worlds, in each rolling
session of which the device composes the blocks itself: a pair of games from the secret, one per
world, the number of sessions `n`, the number of variants `N` and the bound `β`.

* `last`: the last session: the game `Carry.carryGame` on the stream `codes0` or `codes1` of one
  form; bound `19r + 3q`.
* `device`: a rolling session, the device's game in each world (`madeGame`); after it comes a
  chain of `n` sessions, for each log of this session and each value of the receipt its own
  (`next`). All these chains have in common: the number of sessions `n`, the number of routes of
  the first of them `m'`, the number of initial masks `p2`, the number of variants `N` and the
  bound `β`. The conditions are as for `compose_roll`. The bound is
  `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`. -/
inductive MadeSessions (s w : Nat) :
    Nat → Nat → Nat → FromSecret w → FromSecret w → Nat → Nat → Prop
  | last {m : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
      (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
      (V : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
      (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
      MadeSessions s w 1 m p
        (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes0 M V
          (C0 kd) k p P pool)
        (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes1 M V
          (C1 kd) k p P pool)
        (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (19 * r + 3 * q)
  | device {m m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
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
      (next : ∀ ℓ z, MadeSessions s w n m' p2 (Γ0 ℓ z) (Γ1 ℓ z) N β)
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
      MadeSessions s w (n+1) m p
        (madeGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
            (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0
          (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0))
        (madeGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
            (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1
          (annotate R (tkMade codes1.length (8 * (s+1)) kind tk0) P0))
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q))

/-- A chain of any number of sessions in which the device composes the blocks: a comparison of
two worlds. For every chain `MadeSessions`, the fraction of "yes" in the first world is at most
the fraction in the second plus `β / 2^(w+1)`, where `β` is the sum over the sessions: `19r + 3q`
for the last one and `60r + 10q + γ` for each rolling session. This is the bound of
`Rollover.sessions_tilt`; in addition to its conditions, the conditions of `compose_roll` in each
rolling session. The inequality is one-sided. -/
theorem made_sessions : ∀ {n m p : Nat} {Γ0 Γ1 : FromSecret w} {N β : Nat},
    MadeSessions s w n m p Γ0 Γ1 N β → SecTilt s w p Γ0 Γ1 N β
  | _, _, _, _, _, _, _, .last codes0 codes1 same p P inc V M C0 C1 b0 b1 =>
    carry_sec codes0 codes1 same p P inc V M C0 C1 b0 b1
  | _, _, _, _, _, _, _, .device codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1
      tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β next H0 H1 h0 h1 Rf hR
      A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 =>
    compose_roll codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1 tkIn hr P0 inc sk
      res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β (fun ℓ z => made_sessions (next ℓ z))
      H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

end Chain

/-! ## Checking the definitions on small parameters -/

section Small

/-- The kind of query of the example: query 0 is a ticket, the other queries are data blocks. -/
def kind3 : Nat → Bool := fun x => decide (x = 0)

/-- The block text of the example. For query 0 it is a ticket: four plus the number of pieces
whose keys the device holds unspent, modulo four; this is a control block. For a query `x > 0`
it is a data block, like the grant for issuing keys: `x` plus the same number, modulo four. -/
def made3 : Nat → List Nat → List Nat → List Nat → BitVec 3 := fun x l _ _ =>
  if x = 0 then BitVec.ofNat 3 (4 + l.length % 4) else BitVec.ofNat 3 ((x + l.length) % 4)

/-- A text whose kind does not match the kind of the query: a control block for any query. The
condition `hT` for it and `kind3` is violated. -/
def wrong3 : Nat → List Nat → List Nat → List Nat → BitVec 3 := fun _ l _ _ =>
  BitVec.ofNat 3 (4 + l.length % 4)

/-- Two honest attempts under masks 0 and 1 without reading in flight. Then, on query 2, the
device composes a data block and seals it with piece 1, and this packet is brought to the
receiver; then, on query 0, it composes a ticket and seals it with piece 0, and that one is
brought to the receiver too. -/
def grantThenTicket : VPlan 3 0 0 1 0 2 2 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((3 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .start 1 (.cons false .nil) (fun _ _ =>
          .land 1 (untouched (((3 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
            (fun _ _ => .confirm 1 (fun _ =>
              .send 1 2 (fun p1 => .deliver 1 p1 (fun _ =>
                .send 0 0 (fun p2 => .deliver 0 p2 (fun _ => .done)))))) .done) .done))
      .done) .done

/-- The leaf payoff of the example: the number of marks before the control blocks in the log
(packets under the reserved number 3). -/
def markCount : LeafPay 3 0 0 1 0 :=
  fun _ _ _ _ _ st _ => (st.log.filter (fun ev =>
    match ev with
    | .inr (.checked n _ _) => n == 3
    | _ => false)).length

/-- The count of the device's game on the small parameters `Adaptive.dev3`: a block of three
bits, the stream is empty, the reserved number is 2; the blocks are composed by the device by
`T`, the kind of queries is `kind3`. -/
def cdev3 {e r q : Nat}
    (T : Nat → List Nat → List Nat → List Nat → BitVec 3) (Lf : LeafPay 3 0 0 1 0)
    (P : VPlan 3 0 0 1 0 e r q) : Nat :=
  cellsSum (mconc 0) (start 1) (fun pool =>
    veilT (fun (_ : Unit) (_ : BitVec (((3 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
      (fun _ => (0 : BitVec 0)) (madeText [] 1 T) Lf noCont () (init 1) [] [] []
      Watch.start State.start [] (annotate 2 (tkMade 0 3 kind3 (fun _ => false)) P) pool
      (fun _ => none))

/-- The count of the model's game on the same parameters on the stream with all blocks. -/
def cmod3 {e r q : Nat} (Lf : LeafPay 3 0 0 1 0) (P : VPlan 3 0 0 1 0 e r q) : Nat :=
  cellsSum (mconc 0) (start 1) (fun pool =>
    veilG (fun (_ : Unit) (_ : BitVec (((3 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
      (fun _ => (0 : BitVec 0)) ([] ++ blocks 3) Lf noCont () (init 1) [] [] []
      Watch.start State.start [] (annotate 2 (tkAll 0 ctl3 (fun _ => false)) P) pool
      (fun _ => none))

set_option maxRecDepth 100000 in
/-- The definitions are non-empty; the condition `hT` is essential. The small parameters are as
in `Adaptive.device_counts`: a block of three bits, two attempts, 256 variants; the control
blocks are those with the high bit 1.

* All blocks: at place `i` stands the block with number `i`.
* The device's block with an empty ledger: for query 0 the ticket 4, for query 2 the data block
  2; beyond the query slots there are no blocks; for a stream of one block 7 it stands at
  place 0.
* The marks of control places. In the device's game query 0 is marked and query 2 is not; in the
  stream with all blocks the place of block 5 is marked and the place of block 0 is not; beyond
  the query slots (place 8) there are no marks in either.
* In one run (`grantThenTicket`) the device composes a data block and a ticket. The data block
  for query 2 is composed when the device holds two unspent keys: its text is 0. The ticket is
  composed when there is one key: its text is 5. The receiver opens the texts 0 and 5 in all 256
  variants of the device's game.
* The game of the model on the stream with all blocks with the strategy `choose` gives the same
  count 256.
* The same game of the model with the original strategy, which names the places 2 and 0, makes
  no such run: the count for "0 and 5" is zero.
* The condition `hT`. If, for a query of the kind "data block", the device composes a control
  block (`wrong3`), the strategy of the device's game puts one mark per variant, while in the
  game of the model there are two: the count of marks is 256 against 512. The equality
  `compose_eq` without consistent marks is false.

Only the values are proved; the explanations are a reading. -/
theorem compose_counts :
    blocks 3 = [0#3, 1#3, 2#3, 3#3, 4#3, 5#3, 6#3, 7#3] ∧
      madeText (v := 0) (w := 0) (c := 1) (m := 0) [] 1 made3 0 (init 1) State.start =
        some 4#3 ∧
      madeText (v := 0) (w := 0) (c := 1) (m := 0) [] 1 made3 2 (init 1) State.start =
        some 2#3 ∧
      madeText (v := 0) (w := 0) (c := 1) (m := 0) [] 1 made3 8 (init 1) State.start =
        none ∧
      madeText (v := 0) (w := 0) (c := 1) (m := 0) [7#3] 1 made3 0 (init 1) State.start =
        some 7#3 ∧
      [0, 2, 8].map (tkMade 0 3 kind3 (fun _ => false)) = [true, false, false] ∧
      [0, 5, 8].map (tkAll 0 ctl3 (fun _ => false)) = [false, true, false] ∧
      cdev3 made3 (histIs [0#3, 5#3]) grantThenTicket = 256 ∧
      cmod3 (histIs [0#3, 5#3])
        (choose 2 0 1 (tkMade 0 3 kind3 (fun _ => false)) made3 [] grantThenTicket) = 256 ∧
      cmod3 (histIs [0#3, 5#3]) grantThenTicket = 0 ∧
      cdev3 wrong3 markCount grantThenTicket = 256 ∧
      cmod3 markCount
        (choose 2 0 1 (tkMade 0 3 kind3 (fun _ => false)) wrong3 [] grantThenTicket) = 512 := by
  decide +kernel

/-- The block text of the example with slicing. For query 0 it is a ticket: four plus the number
of the first piece whose key the device holds unspent, modulo four (three if there are no such
pieces). For query 1 it is slicing: the zero block, whose packet under a piece shows the pad
part of the piece. For the other queries it is a grant: the number of the last piece from the
device's memory modulo four (three if the memory is empty). -/
def cut3 : Nat → List Nat → List Nat → List Nat → BitVec 3 := fun x l _ sl =>
  if x = 0 then BitVec.ofNat 3 (4 + l.headD 3 % 4)
  else if x = 1 then 0
  else BitVec.ofNat 3 (sl.headD 3 % 4)

/-- Two honest attempts; then slicing under piece `a` (query 1), then the block for query `x`
under piece `b`, which is brought to the receiver. -/
def cutThen (a b x : Nat) : VPlan 3 0 0 1 0 2 2 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((3 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .start 1 (.cons false .nil) (fun _ _ =>
          .land 1 (untouched (((3 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
            (fun _ _ => .confirm 1 (fun _ =>
              .send a 1 (fun _ => .send b x (fun p2 => .deliver b p2 (fun _ => .done)))))
            .done) .done)) .done) .done

/-- The same two attempts and the block for query `x` under piece `b` without slicing. -/
def plainThen (b x : Nat) : VPlan 3 0 0 1 0 2 2 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((3 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .start 1 (.cons false .nil) (fun _ _ =>
          .land 1 (untouched (((3 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
            (fun _ _ => .confirm 1 (fun _ =>
              .send b x (fun p2 => .deliver b p2 (fun _ => .done))))
            .done) .done)) .done) .done

set_option maxRecDepth 100000 in
/-- The device's memory and slicing on the small parameters of `compose_counts`.

* The memory by the log `Ticket.logSent`, in which Alice sealed a block with piece 1, is the
  list `[1]`. A sending under number 5, which is not among the pieces, does not enter the
  memory; a sending under piece 0 does.
* Slicing and a grant (`cutThen 0 1 2`). The device seals the zero block with piece 0, then, on
  query 2, composes a grant, the number of the piece under which it sealed a block last, and
  seals it with piece 1. The receiver opens the text 0 in all 256 variants of the device's
  game; the game of the model with the strategy `choose` gives the same count.
* Slicing and a ticket (`cutThen 0 1 0`). After the slicing of piece 0 the ticket names piece 1:
  the text 5. Without slicing (`plainThen 1 0`) the ticket names piece 0: the text 4. The sliced
  piece has dropped out of the device's list.

Only the values are proved; the explanations are a reading. -/
theorem cut_counts :
    sealed logSent = [1] ∧ sealed (sentT 5 :: logSent) = [1] ∧
      sealed (sentT 0 :: logSent) = [0, 1] ∧
      cdev3 cut3 (histIs [0#3]) (cutThen 0 1 2) = 256 ∧
      cmod3 (histIs [0#3])
        (choose 2 0 1 (tkMade 0 3 kind3 (fun _ => false)) cut3 [] (cutThen 0 1 2)) = 256 ∧
      cdev3 cut3 (histIs [5#3]) (cutThen 0 1 0) = 256 ∧
      cdev3 cut3 (histIs [4#3]) (plainThen 1 0) = 256 := by
  decide +kernel

/-- A number beyond the query slots is not equal to zero. -/
theorem past_made (a n i : Nat) (hi : a + 2^n ≤ i) : 0 ≠ i := past_tickets a n i hi

/-- The conditions of `compose_two_bad` are satisfiable for a strategy in which the device
composes a block. The parameters of `IC-PILOT-3` on three routes: three named pieces, eight
masks of the second session, a receipt mask of 192 bits; the stream is empty, all blocks are
control blocks, all queries are tickets, the text is constant; the first session is one sending
step with a number at the query slot, the second has no steps, there are no guesses. Both kinds
of blocks at once are shown on small parameters in `compose_counts`. The example shows only that
the conditions are compatible and that the bound can be read: its numerator here equals one,
which is `γ` for the receipt. -/
theorem compose_nonempty :
    SecBound 1023 63 8
      (badMade (m := 2) [] 3 3 8
        (tkMade ([] : List (BitVec (8 * (1023+1)))).length (8 * (1023+1)) (fun _ => true)
          (fun _ => false))
        (fun _ => true) (fun _ _ _ _ => 0) 8 7104 (fun _ _ => List.replicate 192 false)
        (fun _ => [])
        (fun _ _ => badLast (m := 2) [] 8
          (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0))
        ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) 2)^0)
        (.send 0 0 (fun _ => .done) : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0))
      ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) 2)^0 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) 2)^0)
      (2 * (19 * 0 + 3 * 0) + ((11 * 0 + 2 * 0) + 1) + 2 * (5 * 0 + 0) + 2 * (6 * 0 + 0)) := by
  have inc : (VPlan.send 0 0 (fun _ => VPlan.done) :
      VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0).Incomplete := by
    simp [VPlan.Incomplete]
  have sk : SkipsFrom (([] : List (BitVec (8 * (1023+1)))).length + 2^(8 * (1023+1)))
      (VPlan.send 0 0 (fun _ => VPlan.done) :
        VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) := by
    intro i hi
    exact And.intro (past_made ([] : List (BitVec (8 * (1023+1)))).length (8 * (1023+1)) i
      hi) (fun _ => trivial)
  have res : Reserved 3 (VPlan.send 0 0 (fun _ => VPlan.done) :
      VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) := by
    simp [Reserved]
  exact compose_two_bad (s := 1023) (w := 63) (m := 2) (m2 := 2) (e := 0) (r := 0) (q := 0)
    (e2 := 0) (r2 := 0) (q2 := 0) [] 3 3 (Nat.le_refl 3) 8 (pow_room 1023)
    (fun _ => false) (fun _ => true) (fun _ => true) (fun _ _ _ _ => 0) (fun _ _ _ _ => rfl)
    (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
    (.send 0 0 (fun _ => .done)) inc sk res 8 7104 192 pilot3_roll_fit
    (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate) (fun _ => []) 8 1
    (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) (fun _ _ => [])
    (fun _ _ => .done) (fun _ _ => trivial)

/-- The definition `MadeChain` is non-empty: the conditions of its constructors are satisfiable
for three sessions with the parameters of `IC-PILOT-3` on three routes: three named pieces, eight
masks of the next session, a receipt mask of 192 bits, at most eight guesses. The streams are
empty, all blocks are control blocks, all queries are tickets, the text is constant, the
strategies have no steps, so no rollover takes place in the example: it shows only that the
definition has elements and that the bounds add up. The numerator of the bound here is 2: one
`γ` for each of the two rolling sessions. -/
theorem made_chain_three :
    ∃ (Γ : FromSecret 63) (N β : Nat), MadeChain 1023 63 3 2 8 Γ N β ∧ β = 2 := by
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    MadeChain.last (s := 1023) (w := 63) (m := 2) [] 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    MadeChain.device (s := 1023) (w := 63) (m := 2) [] 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => true) (fun _ => true) (fun _ _ _ _ => 0) (fun _ _ _ _ => rfl)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ lastS
  exact ⟨_, _, _,
    MadeChain.device (s := 1023) (w := 63) (m := 2) [] 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => true) (fun _ => true) (fun _ _ _ _ => 0) (fun _ _ _ _ => rfl)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ midS,
    rfl⟩

/-- The definition `MadeSessions` is non-empty: the same for the comparison of two worlds. The
streams of the two worlds are empty, the payoffs and continuations are zero, the strategies have
no steps. The numerator of the bound here is 2. -/
theorem made_sessions_three : ∃ (Γ0 Γ1 : FromSecret 63) (N β : Nat),
    MadeSessions 1023 63 3 2 8 Γ0 Γ1 N β ∧ β = 2 := by
  have nb : ∀ M : Nat, Bounded M
      (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1) (c := 63+1)
        (m := 2)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    MadeSessions.last (s := 1023) (w := 63) (m := 2) [] [] (fun _ => rfl) 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial (fun _ => true) 1
      (fun _ => noCont) (fun _ => noCont) (fun _ => nb 1) (fun _ => nb 1)
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    MadeSessions.device (s := 1023) (w := 63) (m := 2) [] [] rfl 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => true) (fun _ => true) (fun _ _ _ _ => 0) (fun _ _ _ _ => rfl)
      (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ _ lastS
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1)
  exact ⟨_, _, _, _,
    MadeSessions.device (s := 1023) (w := 63) (m := 2) [] [] rfl 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => true) (fun _ => true) (fun _ _ _ _ => 0) (fun _ _ _ _ => rfl)
      (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ _ midS
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1), rfl⟩

end Small

end Compose
end Retry
