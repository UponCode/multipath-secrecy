import ChainBad

set_option autoImplicit false

/-!
# A ticket whose text depends on the course of play

In the game `Carry.veilG` the texts are named before the game: the stream `codes` is a
parameter. On the bench the text of a ticket is not known before the game: it contains the
names of keys that Alice's device names from its ledger at the moment of issue. Before this
module the bench's course of play was read as follows: all possible ticket blocks are written
into the stream, and the strategy at a `send` step asks to seal the one that corresponds to
the course of play. This reading was not a theorem. Here it is proved.

## The device game

`veilT` is the same game, but the block at a sending step is given not by a stream but by a
function of the block number, the ledger and the state of the game with data. With the
function `deviceText codes p T`:

* a number below the stream length — a block of the stream, as before;
* any of the `2^d` numbers right after the stream (a ticket place) — the device's ticket: the
  text `T` of two lists of Alice's device at that moment: the pieces whose keys it holds
  unused (`Rule.deviceList`: by the ledger and by the state of her copies of the pieces, in
  the order of the bench's names), and the places of the masks of her attempts;
* beyond that there are no blocks.

The device seals a ticket on a strategy step: a sending step whose number is at a ticket
place. This gives the adversary more than the bench does: a ticket is sealed at any moment,
any number of times, under any piece — including one named in the ticket itself — and also
when the bench's rule would not have issued a ticket; after a ticket the session continues.
Which number among the ticket places is named does not matter for the text (`deviceText`), and
does not matter for the count of the game either, if this holds for the continuation after a
stop (`veilT_level`).

## What is proved

`device_eq`: the count of the device game with the strategy `annotate N tk P` equals the count
of the game `Carry.veilG` on the stream `codes ++ tickets ctl t0` with the strategy
`annotate N tk (pick … P)`. The leaf payoffs, the continuation after a stop, the state and
the randomness are the same.

* `tickets ctl t0` — all control blocks: the control block with the number `i` stands at
  place `i`, and at the other places stands the block `t0` (in the corollaries it is a control
  block, `ht0`). The list is finite, its length is `2^d`.
* `pick` — the strategy `P` in which every sending step whose number is at a ticket place
  names the place of the block that the device itself would seal. It computes the text from
  its own log record: the packets shown to it, the receiver's answers to packets, Bob's answer
  and his string on delivery of an attempt, the marks of `Transfer.annotate`. Besides what the
  strategy receives in the game, `pick` reads only public parameters: the reserved number, the
  stream length, the number of initial masks, the places of the control blocks and the
  function `T`.
* `pick` has the same bounds `e`, `r`, `q` as `P` (this is its type). If `P` in every sending
  reads at most `m` channels, brings no packets under reserved numbers and requests no blocks
  beyond the ticket places, then the same holds for `pick` (`pick_incomplete`,
  `pick_reserved`, `pick_skipsFrom`).

Hence the theorems on rollovers carry over to the device game with the same bounds:

* `device_roll` — a step of the chain for the comparison of two worlds
  (`Rollover.roll_next`);
* `device_bad` — a step of the chain for the bad outcome (`ChainBad.roll_bad`);
* `device_sessions`, `device_chain_bad` — a chain of any number of sessions, in each rolling
  session of which the device seals the ticket;
* `adaptive_two`, `adaptive_two_bad` — two sessions in explicit form;
* `pilot3_adaptive`, `pilot3_adaptive_bad`, `pilot5_adaptive`, `pilot5_adaptive_bad` — the
  bench profiles: `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64` for the comparison of two worlds and
  `(60r + 10q + 11r₂ + 2q₂ + 1) / 2^64` for the bad outcome; with `2^128` for `IC-PILOT-5`.

## How it is proved

The strategy does not see whether Alice received the confirmation of an attempt: on delivery
it is told only Bob's answer and his string. But the ledger issues a piece's key only for an
answer that matched, and the strategy learns this at the `confirm` step. Therefore a log
record in which the place "did Alice receive the confirmation" always holds "yes" (`blur`)
gives the same list of pieces with issued and unused keys as the real log (`bench_blur`), and
the same list of mask places (`slots_blur`). The property `Seen` is what is preserved during
the game: to `Rule.Good` is added "if the key of a piece is issued or promised by the memo,
the mark of Alice's copy by the strategy's record and by the real log is the same".

The equality `device_eq` requires a condition on the continuation after a stop (`Steady`;
`Blind` suffices). In the corollaries this condition is not needed. The count of the device
game grows with the continuation (`veilT_mono`), every bounded continuation lies between the
zero one and the one that counts the stop entirely, and for these two the condition holds.
This is how `device_roll` is obtained from `device_roll_blind` for any bounded continuations,
as for `Rollover.roll_next`.

## Assumptions

* The ticket text is a function of two lists of Alice's device (`Rule.deviceList` and the mask
  places) and nothing else: no keys, no randomness, no time, and not what Bob received. On the
  bench the ticket contains key names, session labels and constant fields; the label of a new
  session is a public function of the names.
* Every value of `T` is a control block (`hT`). Without this the equality is false
  (`device_counts`).
* All ticket places are marked as control places (`htk`; in the corollaries, `tkExt`).
* The strategy brings no packets under the reserved numbers `N` and `N + 1`
  (`Rule.Reserved`); the mask places fit into the first part of a packet (`hw`) — conditions
  of `Rule.lean`.
* Only for the equality `device_eq`: the continuation after a stop gives the same count on
  the rest of the strategy and on the rest in which the device's tickets are named (`Steady`).
  `Blind` suffices: the count of the continuation does not change if the numbers of ticket
  places in the rest are replaced by one. `Blind` holds for `allCont`, `noCont` and
  `gameCont`; a continuation whose count changes under such a replacement is excluded by it
  (`peek3` in `device_counts`).
* Everything else is as in the theorems on which the module relies: in every sending the
  strategy reads at most `m` channels out of `m + 1`; the hash keys and the shared masks are
  uniform and unknown to the adversary; the adversary reads and changes the data channel
  entirely.

## What is not here

* Statements about the bench program. That the program seals a ticket with exactly the text
  `T` of its rule is checked by Lean tests and vectors, not by a theorem.
* Re-sealing of a recorded ticket. When the bench seals a ticket again, it takes the same
  block; the device game computes the text anew at every sealing. On the bench the texts
  coincide, because after the ticket is issued Alice's session is closed and her list does
  not change, and the carrier key is not among the named ones; for strategies to which the
  bench does not respond this is not a theorem.
* A link between the ticket text and the keys of the next session. In the leaf the next
  session is still given by the rule `Ticket.heldRule` from Alice's ledger at the end of the
  session, and the receiver "opened the ticket" when it accepted any control block: the
  model's receiver does not read the ticket text. That the keys named in the ticket are the
  same as in the leaf remains a reading (`docs/BOUNDARIES.md`, section 46).
* Grants for key issue. Their text also depends on the course of play, but in the game it is
  a data block, not a control block; the same is proved for it separately, in `Compose.lean`.
* Round observations in the arguments of the next session, a session with data in both
  directions: the same bounds as in `Rollover.lean`.
-/

namespace Retry
namespace Adaptive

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

/-! ## The log as the strategy records it -/

section Blur

variable {d v w c m : Nat}

/-- A log record as the strategy can write it. About delivery of an attempt the strategy knows
Bob's answer and his string, but does not know whether Alice received the confirmation: at
that place "yes" is written. About data packets and the answers to them the strategy knows
everything. -/
def blur : Event d v w c m → Event d v w c m
  | .inl t => .inl ⟨t.view, t.reply, true⟩
  | .inr o => .inr o

theorem slotList_blur : ∀ log : List (Event d v w c m),
    slotList (log.map blur) = slotList log
  | [] => rfl
  | .inl t :: log => by
    show slotList (log.map blur) ++ [0] = slotList log ++ [0]
    rw [slotList_blur log]
  | .inr (.sent _ _) :: log => slotList_blur log
  | .inr (.checked _ _ _) :: [] => rfl
  | .inr (.checked _ pk _) :: .inl t :: log => by
    show slotList (log.map blur) ++ [pk.1.toNat] = slotList log ++ [pk.1.toNat]
    rw [slotList_blur log]
  | .inr (.checked _ _ _) :: .inr o :: log => slotList_blur (.inr o :: log)

theorem confList_blur (N : Nat) : ∀ log : List (Event d v w c m),
    confList N (log.map blur) = confList N log
  | [] => rfl
  | .inl t :: log => confList_blur N log
  | .inr (.sent _ _) :: log => confList_blur N log
  | .inr (.checked n pk _) :: [] => rfl
  | .inr (.checked _ _ _) :: .inl t :: log => confList_blur N log
  | .inr (.checked n pk _) :: .inr o :: log => by
    show (if n = N then pk.1.toNat :: confList N ((.inr o :: log).map blur)
      else confList N ((.inr o :: log).map blur)) =
      if n = N then pk.1.toNat :: confList N (.inr o :: log) else confList N (.inr o :: log)
    rw [confList_blur N (.inr o :: log)]

theorem dropA_length : ∀ (n : Nat) (fl : List (Bool × Bool)), (dropA n fl).length = fl.length
  | 0, [] => rfl
  | _+1, [] => rfl
  | 0, _ :: _ => rfl
  | n+1, _ :: fs => congrArg (· + 1) (dropA_length n fs)

theorem dropB_length : ∀ (n : Nat) (fl : List (Bool × Bool)), (dropB n fl).length = fl.length
  | 0, [] => rfl
  | _+1, [] => rfl
  | 0, _ :: _ => rfl
  | n+1, _ :: fs => congrArg (· + 1) (dropB_length n fs)

theorem flags_blur_length : ∀ log : List (Event d v w c m),
    (flags (log.map blur)).length = (flags log).length
  | [] => rfl
  | .inl t :: log => by
    show (flags (log.map blur) ++ [(true, t.view.2.2)]).length =
      (flags log ++ [(t.ack, t.view.2.2)]).length
    rw [List.length_append, List.length_append, flags_blur_length log]
    rfl
  | .inr (.sent n _) :: log => by
    show (dropA n (flags (log.map blur))).length = (dropA n (flags log)).length
    rw [dropA_length, dropA_length, flags_blur_length log]
  | .inr (.checked n _ _) :: log => by
    show (dropB n (flags (log.map blur))).length = (dropB n (flags log)).length
    rw [dropB_length, dropB_length, flags_blur_length log]

/-- The mark of the sender's copy after the copy numbered `n` is spent. -/
theorem look_dropA : ∀ (n k : Nat) (fl : List (Bool × Bool)),
    (look (false, false) k (dropA n fl)).1 =
      if k = n then false else (look (false, false) k fl).1
  | 0, k, [] => by
    show false = if k = 0 then false else false
    split <;> rfl
  | n+1, k, [] => by
    show false = if k = n + 1 then false else false
    split <;> rfl
  | 0, 0, _ :: _ => rfl
  | 0, k+1, _ :: _ => rfl
  | n+1, 0, _ :: _ => rfl
  | n+1, k+1, _ :: fs => by
    show (look (false, false) k (dropA n fs)).1 = _
    rw [look_dropA n k fs]
    by_cases e : k = n
    · rw [ite_eq_left e, ite_eq_left (congrArg (· + 1) e)]
    · rw [ite_eq_right e, ite_eq_right (fun h => e (Nat.succ.inj h))]
      rfl

/-- Spending the receiver's copy does not change the mark of the sender's copy. -/
theorem look_dropB : ∀ (n k : Nat) (fl : List (Bool × Bool)),
    (look (false, false) k (dropB n fl)).1 = (look (false, false) k fl).1
  | 0, _, [] => rfl
  | _+1, _, [] => rfl
  | 0, 0, _ :: _ => rfl
  | 0, _+1, _ :: _ => rfl
  | _+1, 0, _ :: _ => rfl
  | n+1, k+1, _ :: fs => look_dropB n k fs

/-- By the log recorded by the strategy and by the real log, the sender's copy of piece `k` is
in place at the same time. -/
def Agree (log : List (Event d v w c m)) (k : Nat) : Prop :=
  (look (false, false) k (flags (log.map blur))).1 = (look (false, false) k (flags log)).1

theorem agree_sent (n : Nat) (pk : Packet d v) (log : List (Event d v w c m)) (k : Nat)
    (h : Agree log k) : Agree (.inr (.sent n pk) :: log) k := by
  show (look (false, false) k (dropA n (flags (log.map blur)))).1 =
    (look (false, false) k (dropA n (flags log))).1
  rw [look_dropA, look_dropA]
  split
  · rfl
  · exact h

theorem agree_checked (n : Nat) (pk : Packet d v) (b : Bool) (log : List (Event d v w c m))
    (k : Nat) (h : Agree log k) : Agree (.inr (.checked n pk b) :: log) k := by
  show (look (false, false) k (dropB n (flags (log.map blur)))).1 =
    (look (false, false) k (dropB n (flags log))).1
  rw [look_dropB, look_dropB]
  exact h

theorem agree_grow_lt (t : Tried d v w c m) (log : List (Event d v w c m)) (k : Nat)
    (lt : k < (flags log).length) (h : Agree log k) : Agree (.inl t :: log) k := by
  show (look (false, false) k (flags (log.map blur) ++ [(true, t.view.2.2)])).1 =
    (look (false, false) k (flags log ++ [(t.ack, t.view.2.2)])).1
  rw [look_append _ k _ _ lt, look_append _ k _ _ (by rw [flags_blur_length]; exact lt)]
  exact h

theorem agree_grow_new (t : Tried d v w c m) (log : List (Event d v w c m))
    (ht : t.ack = true) : Agree (.inl t :: log) (flags log).length := by
  show (look (false, false) (flags log).length
      (flags (log.map blur) ++ [(true, t.view.2.2)])).1 =
    (look (false, false) (flags log).length (flags log ++ [(t.ack, t.view.2.2)])).1
  rw [Fidelity.look_snoc _ _ _ _ rfl,
    Fidelity.look_snoc _ _ _ _ (flags_blur_length log).symm, ht]

end Blur

/-! ## What the strategy knows about the device's keys -/

section Seen

variable {d v w c m : Nat}

/-- A property of the state of the game with the strategy `annotate N tk P` that links Alice's
ledger with what the strategy sees. To `Rule.Good` one item is added: if the key of a piece is
issued by the ledger (`held`) or the memo promises that the answer to an attempt will match
(`memo`), then the mark of Alice's copy of this piece by the strategy's record and by the real
log is the same (`Agree`). As long as nothing is sealed with the piece, this means that Alice
received the confirmation and the strategy's record "yes" at this place is correct; after
sealing both marks are cleared. Therefore the list of pieces whose keys the device holds
unused is read by the strategy from its log record in the same way as from the real one
(`bench_blur`). -/
structure Seen (p N R r : Nat) (s : Sys) (mm : Memo) (st : State d v w c m) : Prop where
  good : Good p N R r s st
  memo : ∀ i k, memoFind i mm = some true → getAt k s.tries = some i → Agree st.log k
  held : ∀ k, Held s k → Agree st.log k

/-- At the start of the game the property holds. -/
theorem seen_start (p N R r : Nat) (hr : r ≤ R) :
    Seen p N R r (init p) [] (State.start : State d v w c m) :=
  ⟨good_start p N R r hr,
    (fun _ _ h _ => nomatch (h : (none : Option Bool) = some true)),
    fun _ h => Hold.noConfusion (h : Hold.off = Hold.held)⟩

/-- Sealing a block with piece `n` preserves the property. -/
theorem seen_send (p N R r : Nat) (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d)
    (s : Sys) (mm : Memo) (st : State d v w c m) (S : Seen p N R r s mm st) :
    Seen p N R r s mm (stepSend h n x st).2 :=
  ⟨good_send p N R r h n x s st S.good,
    fun i k hm hk => agree_sent n _ st.log k (S.memo i k hm hk),
    fun k hk => agree_sent n _ st.log k (S.held k hk)⟩

/-- A packet brought to the receiver under a number other than the reserved `N` preserves the
property. -/
theorem seen_check (p N R r : Nat) (h : BitVec d → BitVec v) (n : Nat) (pk : Packet d v)
    (hn : n ≠ N) (s : Sys) (mm : Memo) (st : State d v w c m) (S : Seen p N R r s mm st) :
    Seen p N R r s mm (stepCheck h n pk st).2 :=
  ⟨good_check p N R r h n pk hn s st S.good,
    fun i k hm hk => agree_checked n pk _ st.log k (S.memo i k hm hk),
    fun k hk => agree_checked n pk _ st.log k (S.held k hk)⟩

/-- There are as many pieces as marks by the log. -/
theorem flags_cells (p N R r : Nat) (s : Sys) (st : State d v w c m) (G : Good p N R r s st) :
    (flags st.log).length = s.tries.length := by
  have e : (st.cells.map present).length = (flags st.log).length := congrArg List.length G.inv
  rw [List.length_map] at e
  rw [← e]
  exact G.cells

/-- Delivery of an attempt under a spare mask at place `i`, a memo entry and a place entry. If
the memo promises a match (`a = some true`), Alice received the confirmation (`ack`). -/
theorem seen_land (p N R r : Nat) (hw : p + 2 * R ≤ 2^d) (h : BitVec d → BitVec v) (i : Nat)
    (acc ack acc2 : Bool) (ca cb : BitVec (d + v)) (rp : Option (BitVec c)) (s : Sys)
    (mm : Memo) (st : State d v w c m) (S : Seen p N R (r+1) s mm st)
    (sp : look Slot.off i s.alice.masks = .spare) (a : Option Bool)
    (ha : a = some true → ack = true) :
    Seen p N R r (step s (.attempt i acc)) ((i, a) :: mm)
      (stepCheck h N (slotWord i, 0) (vGrow st ack acc2 ca cb rp)).2 := by
  have G := S.good
  have hu : useA s (.attempt i acc) = some i := ite_eq_left sp
  have ht : (step s (.attempt i acc)).tries = s.tries ++ [i] := by
    rw [tries_step, hu]
  have ni : i ∉ s.tries := fun hi => by
    have hused := G.kept.used i hi
    rw [sp] at hused
    exact Slot.noConfusion hused
  have len := flags_cells p N R (r+1) s st G
  have old : ∀ k, k < s.tries.length → Agree st.log k →
      Agree (stepCheck h N (slotWord i, 0) (vGrow st ack acc2 ca cb rp)).2.log k :=
    fun k lt hk => agree_checked N _ _ _ k
      (agree_grow_lt ⟨(noObs _ (m+1), 0, acc2), rp, ack⟩ st.log k (by rw [len]; exact lt) hk)
  refine ⟨good_land p N R r hw h i acc ack acc2 ca cb rp s st G sp, fun j k hm hk => ?_,
    fun k hk => ?_⟩
  · rw [ht] at hk
    by_cases e : i = j
    · have hm' : a = some true := by
        have e2 : memoFind j ((i, a) :: mm) = a := ite_eq_left e
        rw [e2] at hm
        exact hm
      rcases getAt_snoc k s.tries i j hk with h1 | ⟨h1, _⟩
      · exact absurd (e ▸ Rule.getAt_mem k s.tries j h1) ni
      · rw [h1, ← len]
        exact agree_checked N _ _ _ _
          (agree_grow_new ⟨(noObs _ (m+1), 0, acc2), rp, ack⟩ st.log (ha hm'))
    · have hm' : memoFind j mm = some true := by
        have e2 : memoFind j ((i, a) :: mm) = memoFind j mm := ite_eq_right e
        rw [e2] at hm
        exact hm
      rcases getAt_snoc k s.tries i j hk with h1 | ⟨_, h2⟩
      · exact old k (getAt_lt k s.tries j h1) (S.memo j k hm' h1)
      · exact absurd h2.symm e
  · have hk' : Held s k := (held_attempt s i acc k).mp hk
    obtain ⟨j, h1, _⟩ := (G.held k).mp hk'
    exact old k (getAt_lt k s.tries j h1) (S.held k hk')

/-- An answer by which the ledger issued a key: the memo spoke of a match. -/
theorem seen_conf (p N R r : Nat) (hw : p + 2 * R ≤ 2^d) (h : BitVec d → BitVec v) (i : Nat)
    (ok : Bool) (s : Sys) (mm : Memo) (st : State d v w c m) (S : Seen p N R r s mm st)
    (hm : memoFind i mm = some ok) (hg : gives s i ok = true) :
    Seen p N R r (step s (.confirm i ok)) mm (stepCheck h N (slotWord i, 0) st).2 := by
  have ht := tries_confirm s i ok
  have hok : ok = true := ((gives_iff s i ok).mp hg).1
  refine ⟨good_conf p N R r hw h i ok s st S.good hg, fun j k hj hk => ?_, fun k hk => ?_⟩
  · rw [ht] at hk
    exact agree_checked N _ _ st.log k (S.memo j k hj hk)
  · rcases (held_confirm p s S.good.kept i ok k).mp hk with h0 | ⟨_, h1⟩
    · exact agree_checked N _ _ st.log k (S.held k h0)
    · rw [hok] at hm
      exact agree_checked N _ _ st.log k (S.memo i k hm h1)

/-- An answer by which the ledger did not issue a key. -/
theorem seen_noconf (p N R r : Nat) (i : Nat) (ok : Bool) (s : Sys) (mm : Memo)
    (st : State d v w c m) (S : Seen p N R r s mm st) (hg : gives s i ok = false) :
    Seen p N R r (step s (.confirm i ok)) mm st := by
  have ht := tries_confirm s i ok
  refine ⟨good_noconf p N R r i ok s st S.good hg, fun j k hj hk => ?_, fun k hk => ?_⟩
  · rw [ht] at hk
    exact S.memo j k hj hk
  · rcases (held_confirm p s S.good.kept i ok k).mp hk with h0 | ⟨h1, _⟩
    · exact S.held k h0
    · rw [hg] at h1
      exact Bool.noConfusion h1

theorem tries_restartA (s : Sys) : (step s .restartA).tries = s.tries := rfl

theorem seen_restartA (p N R r : Nat) (s : Sys) (mm : Memo) (st : State d v w c m)
    (S : Seen p N R r s mm st) : Seen p N R r (step s .restartA) mm st :=
  ⟨good_restartA p N R r s st S.good, fun i k hm hk => S.memo i k hm hk,
    fun k hk => S.held k ((held_restartA s k).mp hk)⟩

theorem seen_restartB {p N R r : Nat} {s : Sys} {mm : Memo} {st : State d v w c m}
    (S : Seen p N R r s mm st) : Seen p N R r (step s .restartB) mm st := S

theorem seen_stray (p N R r : Nat) (i : Nat) (s : Sys) (mm : Memo) (st : State d v w c m)
    (S : Seen p N R (r+1) s mm st) : Seen p N R r (step s (.stray i)) mm st :=
  ⟨good_stray p N R r i s st S.good, S.memo, S.held⟩

/-- The list of pieces whose keys Alice's device holds unused, by the log recorded by the
strategy, is the device's list by the ledger. -/
theorem bench_blur (p N R r : Nat) (s : Sys) (mm : Memo) (st : State d v w c m)
    (S : Seen p N R r s mm st) : benchList p N (st.log.map blur) = deviceList p s st := by
  have G := S.good
  have e1 : slotList (st.log.map blur) = s.tries := (slotList_blur st.log).trans G.slots
  have e2 : confList N (st.log.map blur) = confList N st.log := confList_blur N st.log
  have len : (flags (st.log.map blur)).length = st.cells.length := by
    rw [flags_blur_length, flags_cells p N R r s st G, G.cells]
  unfold benchList deviceList benchOrder
  rw [e1, e2, len]
  congr 1
  refine List.filter_congr (fun k hk => ?_)
  have lt : k < s.tries.length := by
    rw [← G.cells]
    exact List.mem_range.mp hk
  unfold heldAt
  rw [getD_look]
  cases hc : (confList N st.log).contains (s.tries.getD k 0) with
  | true =>
    have hH : Held s k := (G.held k).mpr
      ⟨s.tries.getD k 0, getAt_getD k s.tries lt, List.contains_iff_mem.mp hc⟩
    have ag : (look (false, false) k (flags (st.log.map blur))).1 =
        (look (false, false) k (flags st.log)).1 := S.held k hH
    rw [(holdsA_iff s k).mpr hH, Bool.and_true, Bool.and_true, ag, ← G.inv]
    exact look_map_snd k st
  | false =>
    have nH : holdsA s k = false := by
      cases hh : holdsA s k with
      | false => rfl
      | true =>
        obtain ⟨i, h1, h2⟩ := (G.held k).mp ((holdsA_iff s k).mp hh)
        have e : s.tries.getD k 0 = i :=
          Option.some.inj ((getAt_getD k s.tries lt).symm.trans h1)
        rw [e, List.contains_iff_mem.mpr h2] at hc
        exact Bool.noConfusion hc
    rw [nH, Bool.and_false, Bool.and_false]

theorem slots_blur (p N R r : Nat) (s : Sys) (mm : Memo) (st : State d v w c m)
    (S : Seen p N R r s mm st) : slotList (st.log.map blur) = s.tries :=
  (slotList_blur st.log).trans S.good.slots

/-- By the strategy's record: sending under piece `n` is skipped because its key is not issued
by the ledger. -/
def skipSh (N : Nat) (ℓ : List (Event d v w c m)) (n : Nat) : Bool :=
  match getAt n (slotList ℓ) with
  | some i => !(confList N ℓ).contains i
  | none => false

/-- The strategy knows whether the device will skip a sending under piece `n`. -/
theorem skip_eq (p N R r : Nat) (s : Sys) (mm : Memo) (st : State d v w c m)
    (S : Seen p N R r s mm st) (n : Nat) :
    skipSh N (st.log.map blur) n = (!holdsA s n && aliceSends toBob s n) := by
  have G := S.good
  unfold skipSh aliceSends
  rw [slots_blur p N R r s mm st S, confList_blur]
  cases hg : getAt n s.tries with
  | none => exact (Bool.and_false _).symm
  | some i =>
    show (!(confList N st.log).contains i) = (!holdsA s n && true)
    rw [Bool.and_true]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [holdsA_iff, G.held n]
    constructor
    · intro hc
      exact ⟨i, hg, List.contains_iff_mem.mp hc⟩
    · rintro ⟨j, h1, h2⟩
      have e : i = j := Option.some.inj (hg.symm.trans h1)
      rw [e]
      exact List.contains_iff_mem.mpr h2

end Seen

/-! ## The stream with all tickets -/

section Stream

variable {d : Nat}

theorem ofNat_toNat_self (x : BitVec d) : BitVec.ofNat d x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

/-- All control blocks: at the place numbered `i` stands the block with the number `i` if it
is a control block, and the block `t0` otherwise. The list length is `2^d`. A ticket with any
text `x` stands in it at place `x.toNat` (`tickets_at`); there are no non-control blocks in
the list (`tickets_ctl`). -/
def tickets (ctl : BitVec d → Bool) (t0 : BitVec d) : List (BitVec d) :=
  (List.range (2^d)).map
    (fun i => if ctl (BitVec.ofNat d i) = true then BitVec.ofNat d i else t0)

theorem tickets_length (ctl : BitVec d → Bool) (t0 : BitVec d) :
    (tickets ctl t0).length = 2^d := by
  unfold tickets
  rw [List.length_map, List.length_range]

theorem tickets_at (ctl : BitVec d → Bool) (t0 x : BitVec d) (hx : ctl x = true) :
    (tickets ctl t0)[x.toNat]? = some x := by
  unfold tickets
  rw [List.getElem?_map, List.getElem?_range x.isLt]
  show some (if ctl (BitVec.ofNat d x.toNat) = true then BitVec.ofNat d x.toNat else t0) = _
  rw [ofNat_toNat_self, ite_eq_left hx]

theorem tickets_ctl (ctl : BitVec d → Bool) (t0 : BitVec d) (h0 : ctl t0 = true) :
    ∀ x, x ∈ tickets ctl t0 → ctl x = true := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  split
  · assumption
  · exact h0

/-- Which block numbers of the stream with all tickets are control ones: in the original
stream, as in `tk0`; at the ticket places, all of them. -/
def tkExt (base width : Nat) (tk0 : Nat → Bool) : Nat → Bool :=
  fun j => if j < base then tk0 j else decide (j < base + width)

/-- A block of the stream with all tickets is a control block exactly at the places `tkExt`. -/
theorem link_ext (codes : List (BitVec d)) (ctl : BitVec d → Bool) (t0 : BitVec d)
    (h0 : ctl t0 = true) (tk0 : Nat → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j) :
    ∀ j x, (codes ++ tickets ctl t0)[j]? = some x →
      ctl x = tkExt codes.length (2^d) tk0 j := by
  intro j x hx
  unfold tkExt
  by_cases lt : j < codes.length
  · rw [ite_eq_left lt]
    rw [List.getElem?_append_left lt] at hx
    exact link j x hx
  · rw [ite_eq_right lt]
    rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at hx
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hx
    rw [tickets_length] at hlt
    rw [tickets_ctl ctl t0 h0 x (List.mem_of_getElem? hx)]
    exact (decide_eq_true (by omega)).symm

theorem tkIn_ext (codes : List (BitVec d)) (ctl : BitVec d → Bool) (t0 : BitVec d)
    (tk0 : Nat → Bool) (tkIn : ∀ j, tk0 j = true → j < codes.length) :
    ∀ j, tkExt codes.length (2^d) tk0 j = true → j < (codes ++ tickets ctl t0).length := by
  intro j hj
  rw [List.length_append, tickets_length]
  unfold tkExt at hj
  split at hj
  · exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
  · exact of_decide_eq_true hj

end Stream

/-! ## The strategy that names the device's ticket -/

section Pick

variable {d v w c m : Nat}

/-- The strategy's record after the mark that `Transfer.annotate` puts before a control block:
a packet under the reserved number `N + 1`, whose answer is a refusal. -/
def marked (N : Nat) (tk : Nat → Bool) (j n : Nat) (ℓ : List (Event d v w c m)) :
    List (Event d v w c m) :=
  if tk j = true then .inr (.checked (N+1) (slotWord n, 0) false) :: ℓ else ℓ

/-- The block number that the strategy names at the sending step numbered `j`. A number outside
the ticket places is unchanged. At a ticket place the strategy names the place of the block
that the device will seal itself: the text `T` of the list of pieces whose keys the device
holds unused and of the list of mask places of the attempts — both lists the strategy reads
from its log record. -/
def aim (N base p : Nat) (T : List Nat → List Nat → BitVec d) (ℓ : List (Event d v w c m))
    (j : Nat) : Nat :=
  if base ≤ j ∧ j < base + 2^d then base + (T (benchList p N ℓ) (slotList ℓ)).toNat else j

/-- The strategy's record after a sending step under piece `n` of the block numbered `j`: if
the block exists and the sending is not skipped, a packet is recorded. -/
def sentLog (N base : Nat) (ℓ : List (Event d v w c m)) (n j : Nat) (pk : Packet d v) :
    List (Event d v w c m) :=
  if j < base + 2^d ∧ skipSh N ℓ n = false then .inr (.sent n pk) :: ℓ else ℓ

/-- The strategy `P` in which every sending step whose number is at the ticket places (from
`base` to `base + 2^d`) names the place of the block that the device would seal itself. The
strategy keeps a log record `ℓ` of what it sees: data packets and the answers to them, Bob's
answer and his string on delivery of an attempt, the marks of `Transfer.annotate`. Whether
Alice received the confirmation it does not see and writes "yes". The other steps and indices
of the strategy are unchanged. -/
def pick (N base p : Nat) (tk : Nat → Bool) (T : List Nat → List Nat → BitVec d) :
    {e r q : Nat} → List (Event d v w c m) → VPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, _, .done => .done
  | _, _, _, ℓ, .send n j next =>
    .send n (aim N base p T (marked N tk j n ℓ) j)
      (fun pk => pick N base p tk T (sentLog N base (marked N tk j n ℓ) n j pk) (next pk))
  | _, _, _, ℓ, .deliver n pk next =>
    .deliver n pk (fun ok => pick N base p tk T (.inr (.checked n pk ok) :: ℓ) (next ok))
  | _, _, _, ℓ, .start i taps next refused =>
    .start i taps (fun ko to => pick N base p tk T ℓ (next ko to))
      (pick N base p tk T ℓ refused)
  | _, _, _, ℓ, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo
      (fun acc rp => pick N base p tk T
        (.inr (.checked N (slotWord i, 0) false) ::
          .inl ⟨(noObs _ (m+1), 0, acc), rp, true⟩ :: ℓ) (next acc rp))
      (pick N base p tk T ℓ absent)
  | _, _, _, ℓ, .early i z next => .early i z (pick N base p tk T ℓ next)
  | _, _, _, ℓ, .confirm i next =>
    .confirm i (fun b =>
      match b with
      | true => pick N base p tk T (.inr (.checked N (slotWord i, 0) false) :: ℓ) (next true)
      | false => pick N base p tk T ℓ (next false))
  | _, _, _, ℓ, .restartA next => .restartA (pick N base p tk T ℓ next)
  | _, _, _, ℓ, .restartB next => .restartB (pick N base p tk T ℓ next)
  | _, _, _, ℓ, .solo i key tg next => .solo i key tg (pick N base p tk T ℓ next)

/-- The block that the device seals at the sending step numbered `j`. Below `codes.length`, a
block of the stream. At the ticket places (the `2^d` numbers beyond the stream), a ticket: the
text `T` of the list of pieces whose keys Alice's device holds unused (`Rule.deviceList`) and
of the list of the mask places of the attempts of her ledger. Which number among the ticket
places is named does not matter to the device. Beyond that there are no blocks. -/
def deviceText (codes : List (BitVec d)) (p : Nat) (T : List Nat → List Nat → BitVec d)
    (j : Nat) (s : Sys) (st : State d v w c m) : Option (BitVec d) :=
  if j < codes.length then codes[j]?
  else if j < codes.length + 2^d then some (T (deviceList p s st) s.tries) else none

/-- The game `Carry.veilG` in which the block at a sending step is given not by a stream but by
a function `txt` of the block number, the ledger and the state of the game with data. The
other steps are the same. With `txt = deviceText codes p T` this is the device game: the text
of the ticket is chosen by the device from its ledger at the moment of sending. -/
def veilT {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Nat
  | e, _, _, s, _, air, lost, g, st, hist, .done, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl =>
    feed (txt j s st)
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          veilT hash h txt Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl
        else
          veilT hash h txt Lf Cf k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl)
      (veilT hash h txt Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl =>
    veilT hash h txt Lf Cf k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            veilT hash h txt Lf Cf k s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)))
        0
    else veilT hash h txt Lf Cf k s mm air lost g st hist refused pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl =>
    if inAir s air i then
      feed (fl i) (fun f =>
        veilT hash h txt Lf Cf k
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
    else veilT hash h txt Lf Cf k s mm air lost g st hist absent pool fl
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist next pool fl
          else veilT hash h txt Lf Cf k s mm air (i :: lost) g st hist next pool fl)
        (veilT hash h txt Lf Cf k s mm air (i :: lost) g st hist next pool fl)
    else veilT hash h txt Lf Cf k s mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl =>
    feed (memoFind i mm)
      (fun ok => veilT hash h txt Lf Cf k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl)
      (veilT hash h txt Lf Cf k s mm air lost g st hist (next false) pool fl)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl =>
    veilT hash h txt Lf Cf k (step s .restartA) mm air air g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl =>
    veilT hash h txt Lf Cf k (step s .restartB) mm air lost g st hist next pool fl
  | e, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest =>
        veilT hash h txt Lf Cf k (step s (.stray i)) mm air lost g st hist next rest fl)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

end Pick

/-! ## The device game and the game on the stream with all tickets -/

section Main

variable {K : Type} {d v w c m : Nat}

theorem feed_eq {α β : Type} (o : Option α) (f f' : α → β) (g g' : β)
    (hf : ∀ x, o = some x → f x = f' x) (hg : g = g') : feed o f g = feed o f' g' := by
  cases o with
  | none => exact hg
  | some x => exact hf x rfl

theorem trySolo_eq {g w : Nat} (a a' : Nat) (f f' : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : a = a')
    (hc : ∀ rs, f rs = f' rs) :
    trySolo a f hf key tg ob rest = trySolo a' f' hf key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some b =>
    show (if tag hf b key = tg then a else f rest) = (if tag hf b key = tg then a' else f' rest)
    rw [ha, hc rest]

/-- If the memo promises a match, the string matched. -/
theorem memo_ack (b x : Bool) (h : (if b = true then some x else none) = some true) :
    x = true := by
  cases b with
  | false => exact nomatch h
  | true => exact Option.some.inj h

/-- The strategy's record after a mark under a number without a piece: the answer is a
refusal. -/
theorem mark_blur (h : BitVec d → BitVec v) (N : Nat) (pk : Packet d v)
    (st : State d v w c m) (hN : st.cells.length ≤ N) :
    (stepCheck h N pk st).2.log.map blur = .inr (.checked N pk false) :: st.log.map blur := by
  rw [(check_beyond h N pk st hN).2.1]
  rfl

theorem veilT_send (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) {e r q : Nat} (s : Sys)
    (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (n j : Nat) (next : Packet d v → VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    veilT hash h txt Lf Cf k s mm air lost g st hist (.send n j next) pool fl =
      feed (txt j s st)
        (fun x =>
          if !holdsA s n && aliceSends toBob s n then
            veilT hash h txt Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl
          else
            veilT hash h txt Lf Cf k s mm air lost g (stepSend h n x st).2 hist
              (next (stepSend h n x st).1) pool fl)
        (veilT hash h txt Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl) := by
  simp only [veilT]

theorem veilG_send (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) {e r q : Nat} (s : Sys)
    (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (n j : Nat) (next : Packet d v → VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    veilG hash h codes Lf Cf k s mm air lost g st hist (.send n j next) pool fl =
      feed codes[j]?
        (fun x =>
          if !holdsA s n && aliceSends toBob s n then
            veilG hash h codes Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl
          else
            veilG hash h codes Lf Cf k s mm air lost g (stepSend h n x st).2 hist
              (next (stepSend h n x st).1) pool fl)
        (veilG hash h codes Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl) := by
  simp only [veilG]

theorem veilT_deliver (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) {e r q : Nat} (s : Sys)
    (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (n : Nat) (pk : Packet d v) (next : Bool → VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    veilT hash h txt Lf Cf k s mm air lost g st hist (.deliver n pk next) pool fl =
      veilT hash h txt Lf Cf k s mm air lost g (stepCheck h n pk st).2
        (note hist (opened h n pk st)) (next (stepCheck h n pk st).1) pool fl := by
  simp only [veilT]

theorem veilG_deliver (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) {e r q : Nat} (s : Sys)
    (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (n : Nat) (pk : Packet d v) (next : Bool → VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    veilG hash h codes Lf Cf k s mm air lost g st hist (.deliver n pk next) pool fl =
      veilG hash h codes Lf Cf k s mm air lost g (stepCheck h n pk st).2
        (note hist (opened h n pk st)) (next (stepCheck h n pk st).1) pool fl := by
  simp only [veilG]

/-- A continuation after a stop gives the same count on the rest of the strategy and on the
same rest in which the sending steps name the device's tickets. This is how a continuation
with the property `Blind` behaves if the ticket places are marked as control places
(`blind_steady`). -/
def Steady (N base p : Nat) (tk : Nat → Bool) (T : List Nat → List Nat → BitVec d)
    (Cf : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (Q : VPlan d v w c m e r q)
    (ℓ : List (Event d v w c m)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m),
    Cf e stop k s mm air lost g st hist (annotate N tk Q) pool fl =
      Cf e stop k s mm air lost g st hist (annotate N tk (pick N base p tk T ℓ Q)) pool fl

/-- The place that the strategy names is a control one exactly when the original place was a
control one. -/
theorem tk_aim (N base p : Nat) (tk : Nat → Bool) (T : List Nat → List Nat → BitVec d)
    (htk : ∀ j, base ≤ j → j < base + 2^d → tk j = true) (ℓ : List (Event d v w c m))
    (j : Nat) : tk (aim N base p T ℓ j) = tk j := by
  unfold aim
  split
  · rename_i hh
    rw [htk _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (BitVec.isLt _) _), htk j hh.1 hh.2]
  · rfl

/-- A sending step in the two games: the device seals its ticket, and the strategy on the
stream with all tickets names its place. -/
theorem send_eq (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (ctl : BitVec d → Bool)
    (t0 : BitVec d) (T : List Nat → List Nat → BitVec d) (hT : ∀ l tr, ctl (T l tr) = true)
    (p N R : Nat) (tk : Nat → Bool) (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K)
    {e r q : Nat} (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (n j : Nat)
    (next : Packet d v → VPlan d v w c m e r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (ℓ : List (Event d v w c m))
    (hℓ : ℓ = st.log.map blur) (S : Seen p N R r s mm st)
    (ih : ∀ (pk : Packet d v) (st' : State d v w c m) (ℓ' : List (Event d v w c m)),
      ℓ' = st'.log.map blur → Seen p N R r s mm st' →
      veilT hash h (deviceText codes p T) Lf Cf k s mm air lost g st' hist
          (annotate N tk (next pk)) pool fl =
        veilG hash h (codes ++ tickets ctl t0) Lf Cf k s mm air lost g st' hist
          (annotate N tk (pick N codes.length p tk T ℓ' (next pk))) pool fl) :
    veilT hash h (deviceText codes p T) Lf Cf k s mm air lost g st hist
        (.send n j (fun pk => annotate N tk (next pk))) pool fl =
      veilG hash h (codes ++ tickets ctl t0) Lf Cf k s mm air lost g st hist
        (.send n (aim N codes.length p T ℓ j)
          (fun pk => annotate N tk
            (pick N codes.length p tk T (sentLog N codes.length ℓ n j pk) (next pk))))
        pool fl := by
  subst hℓ
  have hskip := skip_eq p N R r s mm st S n
  rw [veilT_send, veilG_send]
  have inner : ∀ x : BitVec d, j < codes.length + 2^d →
      (if (!holdsA s n && aliceSends toBob s n) = true then
          veilT hash h (deviceText codes p T) Lf Cf k s mm air lost g st hist
            (annotate N tk (next (0, 0))) pool fl
        else
          veilT hash h (deviceText codes p T) Lf Cf k s mm air lost g (stepSend h n x st).2
            hist (annotate N tk (next (stepSend h n x st).1)) pool fl) =
      (if (!holdsA s n && aliceSends toBob s n) = true then
          veilG hash h (codes ++ tickets ctl t0) Lf Cf k s mm air lost g st hist
            (annotate N tk (pick N codes.length p tk T
              (sentLog N codes.length (st.log.map blur) n j (0, 0)) (next (0, 0)))) pool fl
        else
          veilG hash h (codes ++ tickets ctl t0) Lf Cf k s mm air lost g
            (stepSend h n x st).2 hist
            (annotate N tk (pick N codes.length p tk T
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
    have ea : aim N codes.length p T (st.log.map blur) j = j :=
      ite_eq_right (fun hh => Nat.not_le_of_lt h1 hh.1)
    have e1 : deviceText codes p T j s st = some codes[j] := by
      unfold deviceText
      rw [ite_eq_left h1]
      exact hx
    have e2 : (codes ++ tickets ctl t0)[j]? = some codes[j] := by
      rw [List.getElem?_append_left h1]
      exact hx
    rw [ea, e1, e2]
    exact inner codes[j] (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
  · by_cases h2 : j < codes.length + 2^d
    · have e1 : deviceText codes p T j s st = some (T (deviceList p s st) s.tries) := by
        unfold deviceText
        rw [ite_eq_right h1, ite_eq_left h2]
      have ea : aim N codes.length p T (st.log.map blur) j =
          codes.length + (T (deviceList p s st) s.tries).toNat := by
        unfold aim
        rw [ite_eq_left ⟨Nat.le_of_not_lt h1, h2⟩, bench_blur p N R r s mm st S,
          slots_blur p N R r s mm st S]
      have e2 : (codes ++ tickets ctl t0)[codes.length +
          (T (deviceList p s st) s.tries).toNat]? = some (T (deviceList p s st) s.tries) := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact tickets_at ctl t0 _ (hT _ _)
      rw [ea, e1, e2]
      exact inner _ h2
    · have e1 : deviceText codes p T j s st = none := by
        unfold deviceText
        rw [ite_eq_right h1, ite_eq_right h2]
      have ea : aim N codes.length p T (st.log.map blur) j = j :=
        ite_eq_right (fun hh => h2 hh.2)
      have e2 : (codes ++ tickets ctl t0)[j]? = none :=
        List.getElem?_eq_none (by
          rw [List.length_append, tickets_length]
          exact Nat.le_of_not_lt h2)
      rw [ea, e1, e2]
      have es : sentLog N codes.length (st.log.map blur) n j (0, 0) = st.log.map blur :=
        ite_eq_right (fun hh => h2 hh.1)
      show veilT hash h (deviceText codes p T) Lf Cf k s mm air lost g st hist
          (annotate N tk (next (0, 0))) pool fl =
        veilG hash h (codes ++ tickets ctl t0) Lf Cf k s mm air lost g st hist
          (annotate N tk (pick N codes.length p tk T
            (sentLog N codes.length (st.log.map blur) n j (0, 0)) (next (0, 0)))) pool fl
      rw [es]
      exact ih (0, 0) st _ rfl S

end Main

section Device

variable {K : Type} {d v w c m : Nat}

/-- The device game is the model's game on the stream with all tickets.

On the left is the game in which, at a sending step whose number is at the ticket places,
Alice's device seals the ticket itself: the text `T` of the list of pieces whose keys it holds
unused and of the list of mask places of the attempts of its ledger (`deviceText`). On the
right is the game `Carry.veilG` on the stream `codes ++ tickets ctl t0` with the strategy
`pick … P`, which at such a step names the place of exactly this block, computing it from its
log record. The counts are equal from any state with the property `Seen`; the strategy's
record up to this moment is `ℓ`.

Conditions. A ticket with any text is a control block (`hT`); the ticket places are marked as
control places (`htk`); the strategy brings no packets under the reserved numbers `N` and
`N + 1` (`Rule.Reserved`); the mask places fit into the first part of a packet (`hw`), and
there are no pieces with reserved numbers (`hNR`); the continuation after a stop gives the
same count on the rest of the strategy and on the same rest in which the sending steps name
the device's tickets (`Steady`; it follows from `Blind`, see `blind_steady`). The strategy with
its indices `e`, `r`, `q`, the leaf payoffs and the block `t0` are arbitrary. -/
theorem device_eq (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (ctl : BitVec d → Bool)
    (t0 : BitVec d) (T : List Nat → List Nat → BitVec d) (hT : ∀ l tr, ctl (T l tr) = true)
    (p N R : Nat) (hw : p + 2 * R ≤ 2^d) (hNR : R ≤ N) (tk : Nat → Bool)
    (htk : ∀ j, codes.length ≤ j → j < codes.length + 2^d → tk j = true)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hC : Steady N codes.length p tk T Cf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Reserved N P → ∀ (s : Sys) (mm : Memo)
      (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
      (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m)
      (ℓ : List (Event d v w c m)), ℓ = st.log.map blur → Seen p N R r s mm st →
      veilT hash h (deviceText codes p T) Lf Cf k s mm air lost g st hist (annotate N tk P)
          pool fl =
        veilG hash h (codes ++ tickets ctl t0) Lf Cf k s mm air lost g st hist
          (annotate N tk (pick N codes.length p tk T ℓ P)) pool fl
  | _, _, _, .done, _, s, _, air, lost, g, st, hist, _, _, _, _, _ => by
    simp only [annotate, pick, veilT, veilG]
  | _, _, _, .send n j next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    have fit := hS.good.fits
    have hfit : st.cells.length ≤ N + 1 := by omega
    have ht := tk_aim N codes.length p tk T htk (marked N tk j n ℓ) j
    cases hb : tk j with
    | true =>
      rw [hb] at ht
      have em : marked N tk j n ℓ = .inr (.checked (N+1) (slotWord n, 0) false) :: ℓ :=
        ite_eq_left hb
      simp only [annotate, pick, hb, ht]
      rw [veilT_deliver, veilG_deliver]
      exact send_eq hash h codes ctl t0 T hT p N R tk Lf Cf k s mm air lost g _ _ n j next pool
        fl (marked N tk j n ℓ)
        (by rw [em, mark_blur h (N+1) _ st hfit, hℓ])
        (seen_check p N R _ h (N+1) (slotWord n, 0) (Nat.succ_ne_self N) s mm st hS)
        (fun pk st' ℓ' hℓ' hS' =>
          device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k (next pk) (res pk)
            s mm air lost g st' _ pool fl ℓ' hℓ' hS')
    | false =>
      rw [hb] at ht
      have em : marked N tk j n ℓ = ℓ := ite_eq_right (fun hh => by
        rw [hb] at hh
        exact Bool.noConfusion hh)
      simp only [annotate, pick, hb, ht]
      exact send_eq hash h codes ctl t0 T hT p N R tk Lf Cf k s mm air lost g st hist n j next
        pool fl (marked N tk j n ℓ) (by rw [em, hℓ]) hS
        (fun pk st' ℓ' hℓ' hS' =>
          device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k (next pk) (res pk)
            s mm air lost g st' hist pool fl ℓ' hℓ' hS')
  | _, _, _, .deliver n pk next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, pick, veilT, veilG]
    exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k _ (res.2 _) s mm
      air lost g _ _ pool fl _ (by rw [hℓ]; rfl)
      (seen_check p N R _ h n pk res.1.1 s mm st hS)
  | _, _, _, .start i taps next refused, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ,
      hS => by
    simp only [annotate, pick, veilT, veilG]
    split
    · refine feed_eq _ _ _ _ _ (fun a _ => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k _ (res.1 _ _) s
        mm (i :: air) lost g st hist _ _ ℓ hℓ hS
    · exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k refused res.2 s
        mm air lost g st hist pool fl ℓ hℓ hS
  | _, _, _, .land i edits tagEdits echo next absent, res, s, mm, air, lost, g, st, hist, pool,
      fl, ℓ, hℓ, hS => by
    have fit := hS.good.fits
    simp only [annotate, pick, veilT, veilG]
    split
    · rename_i hair
      have sp : look Slot.off i s.alice.masks = .spare :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hair).2
      refine feed_eq _ _ _ _ _ (fun f _ => ?_) rfl
      exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k _ (res.1 _ _) _ _
        _ _ _ _ _ _ _ _
        (by
          rw [mark_blur h N _ _ (by
            show (st.cells ++ [_]).length ≤ N
            rw [List.length_append]
            show st.cells.length + 1 ≤ N
            omega), hℓ]
          rfl)
        (seen_land p N R _ hw h i _ _ _ _ _ _ s mm st hS sp _ (memo_ack _ _))
    · exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k absent res.2 s
        mm air lost g st hist pool fl ℓ hℓ hS
  | _, _, _, .early i z next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, pick, veilT, veilG]
    split
    · refine feed_eq _ _ _ _ _ (fun f _ => ?_)
        (device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k next res s mm air
          (i :: lost) g st hist pool fl ℓ hℓ hS)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next ℓ pool fl
      · exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k next res s mm
          air (i :: lost) g st hist pool fl ℓ hℓ hS
    · exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k next res s mm
        air lost g st hist pool fl ℓ hℓ hS
  | _, _, _, .confirm i next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    have fit := hS.good.fits
    simp only [annotate, pick, veilT, veilG]
    refine feed_eq _ _ _ _ _ (fun ok hm => ?_)
      (device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k (next false)
        (res false) s mm air lost g st hist pool fl ℓ hℓ hS)
    cases hg : gives s i ok with
    | true =>
      simp only [veilT, veilG]
      exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k (next true)
        (res true) _ mm air lost _ _ _ pool fl _
        (by rw [mark_blur h N _ st (by omega), hℓ])
        (seen_conf p N R _ hw h i ok s mm st hS hm hg)
    | false =>
      exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k (next false)
        (res false) _ mm air lost _ st hist pool fl ℓ hℓ
        (seen_noconf p N R _ i ok s mm st hS hg)
  | _, _, _, .restartA next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, pick, veilT, veilG]
    exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k next res _ mm air
      air g st hist pool fl ℓ hℓ (seen_restartA p N R _ s mm st hS)
  | _, _, _, .restartB next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, pick, veilT, veilG]
    exact device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k next res _ mm air
      lost g st hist pool fl ℓ hℓ (seen_restartB hS)
  | _, _, _, .solo i key tg next, res, s, mm, air, lost, g, st, hist, pool, fl, ℓ, hℓ, hS => by
    simp only [annotate, pick, veilT, veilG]
    exact trySolo_eq _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next ℓ pool fl)
      (fun rest => device_eq hash h codes ctl t0 T hT p N R hw hNR tk htk Lf Cf hC k next res
        _ mm air lost g st hist rest fl ℓ hℓ (seen_stray p N R _ i s mm st hS))

end Device

/-! ## The strategy remains admissible -/

section Admit

variable {d v w c m : Nat}

/-- The strategy that names tickets reads in every sending the same channels as the original:
if the original reads at most `m` channels out of `m + 1`, so does it. -/
theorem pick_incomplete (N base p : Nat) (tk : Nat → Bool)
    (T : List Nat → List Nat → BitVec d) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (ℓ : List (Event d v w c m)),
      P.Incomplete → (pick N base p tk T ℓ P).Incomplete
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ _ next, _, h => fun pk => pick_incomplete N base p tk T (next pk) _ (h pk)
  | _, _, _, .deliver _ _ next, _, h => fun ok =>
    pick_incomplete N base p tk T (next ok) _ (h ok)
  | _, _, _, .start _ _ next refused, ℓ, h =>
    ⟨h.1, fun ko to => pick_incomplete N base p tk T (next ko to) ℓ (h.2.1 ko to),
      pick_incomplete N base p tk T refused ℓ h.2.2⟩
  | _, _, _, .land _ _ _ _ next absent, ℓ, h =>
    ⟨fun acc rp => pick_incomplete N base p tk T (next acc rp) _ (h.1 acc rp),
      pick_incomplete N base p tk T absent ℓ h.2⟩
  | _, _, _, .early _ _ next, ℓ, h => pick_incomplete N base p tk T next ℓ h
  | _, _, _, .confirm _ next, ℓ, h => fun b =>
    match b with
    | true => pick_incomplete N base p tk T (next true) _ (h true)
    | false => pick_incomplete N base p tk T (next false) ℓ (h false)
  | _, _, _, .restartA next, ℓ, h => pick_incomplete N base p tk T next ℓ h
  | _, _, _, .restartB next, ℓ, h => pick_incomplete N base p tk T next ℓ h
  | _, _, _, .solo _ _ _ next, ℓ, h => pick_incomplete N base p tk T next ℓ h

/-- The strategy that names tickets brings no packets under the reserved numbers `M` and
`M + 1` if the original brings none. -/
theorem pick_reserved (N base p : Nat) (tk : Nat → Bool)
    (T : List Nat → List Nat → BitVec d) (M : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (ℓ : List (Event d v w c m)),
      Reserved M P → Reserved M (pick N base p tk T ℓ P)
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ _ next, _, h => fun pk => pick_reserved N base p tk T M (next pk) _ (h pk)
  | _, _, _, .deliver _ _ next, _, h =>
    ⟨h.1, fun ok => pick_reserved N base p tk T M (next ok) _ (h.2 ok)⟩
  | _, _, _, .start _ _ next refused, ℓ, h =>
    ⟨fun ko to => pick_reserved N base p tk T M (next ko to) ℓ (h.1 ko to),
      pick_reserved N base p tk T M refused ℓ h.2⟩
  | _, _, _, .land _ _ _ _ next absent, ℓ, h =>
    ⟨fun acc rp => pick_reserved N base p tk T M (next acc rp) _ (h.1 acc rp),
      pick_reserved N base p tk T M absent ℓ h.2⟩
  | _, _, _, .early _ _ next, ℓ, h => pick_reserved N base p tk T M next ℓ h
  | _, _, _, .confirm _ next, ℓ, h => fun b =>
    match b with
    | true => pick_reserved N base p tk T M (next true) _ (h true)
    | false => pick_reserved N base p tk T M (next false) ℓ (h false)
  | _, _, _, .restartA next, ℓ, h => pick_reserved N base p tk T M next ℓ h
  | _, _, _, .restartB next, ℓ, h => pick_reserved N base p tk T M next ℓ h
  | _, _, _, .solo _ _ _ next, ℓ, h => pick_reserved N base p tk T M next ℓ h

theorem aim_ne (N base p : Nat) (T : List Nat → List Nat → BitVec d)
    (ℓ : List (Event d v w c m)) (j i : Nat) (hi : base + 2^d ≤ i) (hj : j ≠ i) :
    aim N base p T ℓ j ≠ i := by
  unfold aim
  split
  · intro e
    have lt := (T (benchList p N ℓ) (slotList ℓ)).isLt
    omega
  · exact hj

/-- The strategy that names tickets does not request a block numbered `i` beyond the stream
with all tickets if the original does not request it. -/
theorem pick_skips (N base p : Nat) (tk : Nat → Bool) (T : List Nat → List Nat → BitVec d)
    (i : Nat) (hi : base + 2^d ≤ i) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (ℓ : List (Event d v w c m)),
      Skips i P → Skips i (pick N base p tk T ℓ P)
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ j next, _, h =>
    ⟨aim_ne N base p T _ j i hi h.1,
      fun pk => pick_skips N base p tk T i hi (next pk) _ (h.2 pk)⟩
  | _, _, _, .deliver _ _ next, _, h => fun ok =>
    pick_skips N base p tk T i hi (next ok) _ (h ok)
  | _, _, _, .start _ _ next refused, ℓ, h =>
    ⟨fun ko to => pick_skips N base p tk T i hi (next ko to) ℓ (h.1 ko to),
      pick_skips N base p tk T i hi refused ℓ h.2⟩
  | _, _, _, .land _ _ _ _ next absent, ℓ, h =>
    ⟨fun acc rp => pick_skips N base p tk T i hi (next acc rp) _ (h.1 acc rp),
      pick_skips N base p tk T i hi absent ℓ h.2⟩
  | _, _, _, .early _ _ next, ℓ, h => pick_skips N base p tk T i hi next ℓ h
  | _, _, _, .confirm _ next, ℓ, h => fun b =>
    match b with
    | true => pick_skips N base p tk T i hi (next true) _ (h true)
    | false => pick_skips N base p tk T i hi (next false) ℓ (h false)
  | _, _, _, .restartA next, ℓ, h => pick_skips N base p tk T i hi next ℓ h
  | _, _, _, .restartB next, ℓ, h => pick_skips N base p tk T i hi next ℓ h
  | _, _, _, .solo _ _ _ next, ℓ, h => pick_skips N base p tk T i hi next ℓ h

theorem pick_skipsFrom (N base p : Nat) (tk : Nat → Bool)
    (T : List Nat → List Nat → BitVec d) {e r q : Nat} (P : VPlan d v w c m e r q)
    (ℓ : List (Event d v w c m)) (h : SkipsFrom (base + 2^d) P) :
    SkipsFrom (base + 2^d) (pick N base p tk T ℓ P) :=
  fun i hi => pick_skips N base p tk T i hi P ℓ (h i hi)

end Admit

/-! ## A continuation that does not read ticket numbers -/

section Blind

variable {K : Type} {d v w c m : Nat}

/-- A block number in which all the ticket places count as one place `base`. -/
def lv (base d j : Nat) : Nat := if base ≤ j ∧ j < base + 2^d then base else j

theorem lv_lv (base d j : Nat) : lv base d (lv base d j) = lv base d j := by
  unfold lv
  by_cases h : base ≤ j ∧ j < base + 2^d
  · rw [ite_eq_left h]
    split <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- The strategy in which all sending steps whose numbers are at the ticket places name one
place `base`: what remains of the strategy if the ticket numbers are not read. -/
def level (base : Nat) : {e r q : Nat} → VPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, .done => .done
  | _, _, _, .send n j next => .send n (lv base d j) (fun pk => level base (next pk))
  | _, _, _, .deliver n pk next => .deliver n pk (fun ok => level base (next ok))
  | _, _, _, .start i taps next refused =>
    .start i taps (fun ko to => level base (next ko to)) (level base refused)
  | _, _, _, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo (fun acc rp => level base (next acc rp)) (level base absent)
  | _, _, _, .early i z next => .early i z (level base next)
  | _, _, _, .confirm i next => .confirm i (fun b => level base (next b))
  | _, _, _, .restartA next => .restartA (level base next)
  | _, _, _, .restartB next => .restartB (level base next)
  | _, _, _, .solo i key tg next => .solo i key tg (level base next)

theorem level_level (base : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), level base (level base P) = level base P
  | _, _, _, .done => rfl
  | _, _, _, .send n j next => by
    simp only [level]
    rw [lv_lv, funext (fun pk => level_level base (next pk))]
  | _, _, _, .deliver n pk next => by
    simp only [level]
    rw [funext (fun ok => level_level base (next ok))]
  | _, _, _, .start i taps next refused => by
    simp only [level]
    rw [funext (fun ko => funext (fun to => level_level base (next ko to))),
      level_level base refused]
  | _, _, _, .land i edits tagEdits echo next absent => by
    simp only [level]
    rw [funext (fun acc => funext (fun rp => level_level base (next acc rp))),
      level_level base absent]
  | _, _, _, .early i z next => by
    simp only [level]
    rw [level_level base next]
  | _, _, _, .confirm i next => by
    simp only [level]
    rw [funext (fun b => level_level base (next b))]
  | _, _, _, .restartA next => by
    simp only [level]
    rw [level_level base next]
  | _, _, _, .restartB next => by
    simp only [level]
    rw [level_level base next]
  | _, _, _, .solo i key tg next => by
    simp only [level]
    rw [level_level base next]

theorem level_thenMark (base : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q),
      level base (thenMark P) = thenMark (level base P)
  | _, _, _, .done => rfl
  | _, _, _, .send n j next => by
    simp only [level, thenMark]
    rw [funext (fun pk => level_thenMark base (next pk))]
  | _, _, _, .deliver n pk next => by
    simp only [level, thenMark]
    rw [funext (fun ok => level_thenMark base (next ok))]
  | _, _, _, .start i taps next refused => by
    simp only [level, thenMark]
    rw [funext (fun ko => funext (fun to => level_thenMark base (next ko to))),
      level_thenMark base refused]
  | _, _, _, .land i edits tagEdits echo next absent => by
    simp only [level, thenMark]
    rw [funext (fun acc => funext (fun rp => level_thenMark base (next acc rp))),
      level_thenMark base absent]
  | _, _, _, .early i z next => by
    simp only [level, thenMark]
    rw [level_thenMark base next]
  | _, _, _, .confirm i next => by
    simp only [level, thenMark]
    rw [funext (fun b => level_thenMark base (next b))]
  | _, _, _, .restartA next => by
    simp only [level, thenMark]
    rw [level_thenMark base next]
  | _, _, _, .restartB next => by
    simp only [level, thenMark]
    rw [level_thenMark base next]
  | _, _, _, .solo i key tg next => by
    simp only [level, thenMark]
    rw [level_thenMark base next]

theorem level_thenSend (base n j : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q),
      level base (thenSend n j P) = thenSend n (lv base d j) (level base P)
  | _, _, _, .done => rfl
  | _, _, _, .send n' j' next => by
    simp only [level, thenSend]
    rw [funext (fun pk => level_thenSend base n j (next pk))]
  | _, _, _, .deliver n' pk next => by
    simp only [level, thenSend]
    rw [funext (fun ok => level_thenSend base n j (next ok))]
  | _, _, _, .start i taps next refused => by
    simp only [level, thenSend]
    rw [funext (fun ko => funext (fun to => level_thenSend base n j (next ko to))),
      level_thenSend base n j refused]
  | _, _, _, .land i edits tagEdits echo next absent => by
    simp only [level, thenSend]
    rw [funext (fun acc => funext (fun rp => level_thenSend base n j (next acc rp))),
      level_thenSend base n j absent]
  | _, _, _, .early i z next => by
    simp only [level, thenSend]
    rw [level_thenSend base n j next]
  | _, _, _, .confirm i next => by
    simp only [level, thenSend]
    rw [funext (fun b => level_thenSend base n j (next b))]
  | _, _, _, .restartA next => by
    simp only [level, thenSend]
    rw [level_thenSend base n j next]
  | _, _, _, .restartB next => by
    simp only [level, thenSend]
    rw [level_thenSend base n j next]
  | _, _, _, .solo i key tg next => by
    simp only [level, thenSend]
    rw [level_thenSend base n j next]

theorem lv_aim (N base p : Nat) (T : List Nat → List Nat → BitVec d)
    (ℓ : List (Event d v w c m)) (j : Nat) : lv base d (aim N base p T ℓ j) = lv base d j := by
  unfold aim
  by_cases h : base ≤ j ∧ j < base + 2^d
  · rw [ite_eq_left h]
    unfold lv
    rw [ite_eq_left h, ite_eq_left ⟨Nat.le_add_right _ _,
      Nat.add_lt_add_left (BitVec.isLt _) _⟩]
  · rw [ite_eq_right h]

/-- If the ticket numbers are not read, the strategy that names tickets is indistinguishable
from the original. -/
theorem level_pick (N base p : Nat) (tk : Nat → Bool) (T : List Nat → List Nat → BitVec d)
    (htk : ∀ j, base ≤ j → j < base + 2^d → tk j = true) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (ℓ : List (Event d v w c m)),
      level base (annotate N tk (pick N base p tk T ℓ P)) = level base (annotate N tk P)
  | _, _, _, .done, _ => rfl
  | _, _, _, .send n j next, ℓ => by
    have ht := tk_aim N base p tk T htk (marked N tk j n ℓ) j
    have el := lv_aim N base p T (marked N tk j n ℓ) j
    have ih := funext (fun pk => level_pick N base p tk T htk (next pk)
      (sentLog N base (marked N tk j n ℓ) n j pk))
    cases hb : tk j with
    | true =>
      rw [hb] at ht
      simp only [annotate, pick, hb, ht, level]
      rw [el, ih]
    | false =>
      rw [hb] at ht
      simp only [annotate, pick, hb, ht, level]
      rw [el, ih]
  | _, _, _, .deliver n pk next, ℓ => by
    simp only [annotate, pick, level]
    rw [funext (fun ok => level_pick N base p tk T htk (next ok) (.inr (.checked n pk ok) :: ℓ))]
  | _, _, _, .start i taps next refused, ℓ => by
    simp only [annotate, pick, level]
    rw [funext (fun ko => funext (fun to => level_pick N base p tk T htk (next ko to) ℓ)),
      level_pick N base p tk T htk refused ℓ]
  | _, _, _, .land i edits tagEdits echo next absent, ℓ => by
    simp only [annotate, pick, level]
    rw [level_pick N base p tk T htk absent ℓ]
    congr 1
    funext acc rp
    congr 1
    funext _
    exact level_pick N base p tk T htk (next acc rp)
      (.inr (.checked N (slotWord i, 0) false) ::
        .inl ⟨(noObs _ (m+1), 0, acc), rp, true⟩ :: ℓ)
  | _, _, _, .early i z next, ℓ => by
    simp only [annotate, pick, level]
    rw [level_pick N base p tk T htk next ℓ]
  | _, _, _, .confirm i next, ℓ => by
    simp only [annotate, pick, level]
    congr 1
    funext b
    cases b with
    | true =>
      simp only [level]
      rw [level_pick N base p tk T htk (next true) (.inr (.checked N (slotWord i, 0) false) :: ℓ)]
    | false => exact level_pick N base p tk T htk (next false) ℓ
  | _, _, _, .restartA next, ℓ => by
    simp only [annotate, pick, level]
    rw [level_pick N base p tk T htk next ℓ]
  | _, _, _, .restartB next, ℓ => by
    simp only [annotate, pick, level]
    rw [level_pick N base p tk T htk next ℓ]
  | _, _, _, .solo i key tg next, ℓ => by
    simp only [annotate, pick, level]
    rw [level_pick N base p tk T htk next ℓ]

/-- The count of a continuation after a stop does not change if in the rest of the strategy
all block numbers at the ticket places are replaced by one. The condition holds for
`ChainBad.allCont`, `Chain.noCont` and `gameCont` and is preserved by `afterMark`, `after`,
`afters`, `sumCont`. On everything else — the state of the game and the rest of the strategy —
the continuation may depend arbitrarily. -/
def Blind (base : Nat) (Cf : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (Q : VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m),
    Cf e stop k s mm air lost g st hist Q pool fl =
      Cf e stop k s mm air lost g st hist (level base Q) pool fl

theorem blind_steady (N base p : Nat) (tk : Nat → Bool) (T : List Nat → List Nat → BitVec d)
    (htk : ∀ j, base ≤ j → j < base + 2^d → tk j = true) (Cf : Cont K d v w c m)
    (hB : Blind base Cf) : Steady N base p tk T Cf := by
  intro e r q stop k s mm air lost g st hist Q ℓ pool fl
  rw [hB e r q stop k s mm air lost g st hist (annotate N tk (pick N base p tk T ℓ Q)) pool fl,
    level_pick N base p tk T htk Q ℓ]
  exact hB e r q stop k s mm air lost g st hist (annotate N tk Q) pool fl

theorem blind_afterMark (base : Nat) (Cf : Cont K d v w c m) (hB : Blind base Cf) :
    Blind base (afterMark Cf) := by
  intro e r q stop k s mm air lost g st hist Q pool fl
  show Cf e stop k s mm air lost g st hist (thenMark Q) pool fl =
    Cf e stop k s mm air lost g st hist (thenMark (level base Q)) pool fl
  rw [hB e r q stop k s mm air lost g st hist (thenMark Q) pool fl,
    hB e r q stop k s mm air lost g st hist (thenMark (level base Q)) pool fl,
    level_thenMark, level_thenMark, level_level]

theorem blind_after (base n j : Nat) (Cf : Cont K d v w c m) (hB : Blind base Cf) :
    Blind base (after n j Cf) := by
  intro e r q stop k s mm air lost g st hist Q pool fl
  show Cf e stop k s mm air lost g st hist (thenSend n j Q) pool fl =
    Cf e stop k s mm air lost g st hist (thenSend n j (level base Q)) pool fl
  rw [hB e r q stop k s mm air lost g st hist (thenSend n j Q) pool fl,
    hB e r q stop k s mm air lost g st hist (thenSend n j (level base Q)) pool fl,
    level_thenSend, level_thenSend, level_level]

theorem blind_afters (base : Nat) (Cf : Cont K d v w c m) (hB : Blind base Cf) :
    ∀ (ns : List Nat) (j : Nat), Blind base (afters ns j Cf)
  | [], _ => hB
  | n :: ns, j => blind_after base n j _ (blind_afters base Cf hB ns (j + 1))

theorem blind_sumCont {X : Type} (base : Nat) (xs : List X) (C : X → Cont K d v w c m)
    (hB : ∀ x, Blind base (C x)) : Blind base (sumCont xs C) := by
  intro e r q stop k s mm air lost g st hist Q pool fl
  exact mass_congr xs (fun x => hB x e r q stop k s mm air lost g st hist Q pool fl)

/-- The continuation of the game of two sessions does not read ticket numbers if none of its
summands reads them. -/
theorem blind_chain (base : Nat) (NS : List Nat) (L N : Nat) (C : Nat → Cont K d v w c m)
    (hB : ∀ i, Blind base (C i)) :
    Blind base (afterMark (afters NS L (sumCont (List.range N) C))) :=
  blind_afterMark base _ (blind_afters base _ (blind_sumCont base _ C hB) NS L)

theorem blind_allCont (base : Nat) :
    Blind base (allCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem blind_noCont (base : Nat) :
    Blind base (noCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

end Blind

/-! ## The number of a ticket place in the device game means nothing -/

section Places

variable {K : Type} {d v w c m : Nat}

theorem deviceText_lv (codes : List (BitVec d)) (p : Nat) (T : List Nat → List Nat → BitVec d)
    (j : Nat) (s : Sys) (st : State d v w c m) :
    deviceText codes p T (lv codes.length d j) s st = deviceText codes p T j s st := by
  unfold lv
  by_cases hj : codes.length ≤ j ∧ j < codes.length + 2^d
  · rw [ite_eq_left hj]
    unfold deviceText
    have n1 : ¬ codes.length < codes.length := Nat.lt_irrefl _
    have n2 : ¬ j < codes.length := Nat.not_lt.mpr hj.1
    have p1 : codes.length < codes.length + 2^d := Nat.lt_add_of_pos_right (Nat.two_pow_pos d)
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left p1, ite_eq_left hj.2]
  · rw [ite_eq_right hj]

/-- In the device game it does not matter which number among the ticket places is named at a
sending step: the count does not change if all such numbers are replaced by one. The condition
is the same property of the continuation after a stop (`Blind`). -/
theorem veilT_level (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p : Nat)
    (T : List Nat → List Nat → BitVec d) (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hB : Blind codes.length Cf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilT hash h (deviceText codes p T) Lf Cf k s mm air lost g st hist
          (level codes.length P) pool fl =
        veilT hash h (deviceText codes p T) Lf Cf k s mm air lost g st hist P pool fl
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _ => by
    simp only [level, veilT]
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [level]
    rw [veilT_send, veilT_send, deviceText_lv]
    refine feed_eq _ _ _ _ _ (fun x _ => ?_)
      (veilT_level hash h codes p T Lf Cf hB k (next (0, 0)) s mm air lost g st hist pool fl)
    split
    · exact veilT_level hash h codes p T Lf Cf hB k (next (0, 0)) s mm air lost g st hist pool
        fl
    · exact veilT_level hash h codes p T Lf Cf hB k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n pk next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [level]
    rw [veilT_deliver, veilT_deliver]
    exact veilT_level hash h codes p T Lf Cf hB k _ s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [level, veilT]
    split
    · refine feed_eq _ _ _ _ _ (fun a _ => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact veilT_level hash h codes p T Lf Cf hB k _ s mm (i :: air) lost g st hist _ _
    · exact veilT_level hash h codes p T Lf Cf hB k refused s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [level, veilT]
    split
    · refine feed_eq _ _ _ _ _ (fun f _ => ?_) rfl
      exact veilT_level hash h codes p T Lf Cf hB k _ _ _ _ _ _ _ _ _ _
    · exact veilT_level hash h codes p T Lf Cf hB k absent s mm air lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [level, veilT]
    split
    · refine feed_eq _ _ _ _ _ (fun f _ => ?_)
        (veilT_level hash h codes p T Lf Cf hB k next s mm air (i :: lost) g st hist pool fl)
      split
      · exact (hB _ _ _ (.early i z) k s mm air lost g st hist next pool fl).symm
      · exact veilT_level hash h codes p T Lf Cf hB k next s mm air (i :: lost) g st hist pool
          fl
    · exact veilT_level hash h codes p T Lf Cf hB k next s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [level, veilT]
    refine feed_eq _ _ _ _ _ (fun ok _ => ?_)
      (veilT_level hash h codes p T Lf Cf hB k (next false) s mm air lost g st hist pool fl)
    exact veilT_level hash h codes p T Lf Cf hB k (next (gives s i ok)) _ mm air lost _ st hist
      pool fl
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [level, veilT]
    exact veilT_level hash h codes p T Lf Cf hB k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [level, veilT]
    exact veilT_level hash h codes p T Lf Cf hB k next _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [level, veilT]
    exact trySolo_eq _ _ _ _ _ _ _ _ _
      (hB _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl).symm
      (fun rest => veilT_level hash h codes p T Lf Cf hB k next _ mm air lost g st hist rest fl)

/-- A continuation after a stop that plays the device game on the rest of the strategy: the
leaf payoff `Lf`, the continuation of the following stops `Cf`. It reads neither the
stop step nor the number of remaining sendings: the game continues from the state before
the stop step, without its action. -/
def gameCont (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (p : Nat) (T : List Nat → List Nat → BitVec d)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) : Cont K d v w c m :=
  fun _ _ _ _ k s mm air lost g st hist next pool fl =>
    veilT hash h (deviceText codes p T) Lf Cf k s mm air lost g st hist next pool fl

/-- The condition `Blind` holds for the continuation `gameCont` if it holds for the
continuation of the following stops. Together with `blind_allCont` and `blind_noCont` these
are examples of continuations that the condition admits; an example of a continuation that
violates it is `peek3` in `device_counts`. -/
theorem blind_game (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p : Nat)
    (T : List Nat → List Nat → BitVec d) (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hB : Blind codes.length Cf) : Blind codes.length (gameCont hash h codes p T Lf Cf) :=
  fun _ _ _ _ k s mm air lost g st hist Q pool fl =>
    (veilT_level hash h codes p T Lf Cf hB k Q s mm air lost g st hist pool fl).symm

end Places

/-! ## The device game grows with the payoff after a stop -/

section Mono

variable {K : Type} {d v w c m : Nat}

/-- One continuation after a stop is at every point at most another. -/
def ContLe (Ca Cb : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (next : VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m),
    Ca e stop k s mm air lost g st hist next pool fl ≤
      Cb e stop k s mm air lost g st hist next pool fl

theorem feed_mono {α : Type} (o : Option α) (f f' : α → Nat) (g g' : Nat)
    (hf : ∀ x, f x ≤ f' x) (hg : g ≤ g') : feed o f g ≤ feed o f' g' := by
  cases o with
  | none => exact hg
  | some x => exact hf x

theorem trySolo_mono {g w : Nat} (a a' : Nat) (f f' : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : a ≤ a')
    (hc : ∀ rs, f rs ≤ f' rs) :
    trySolo a f hf key tg ob rest ≤ trySolo a' f' hf key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some b =>
    show (if tag hf b key = tg then a else f rest) ≤ (if tag hf b key = tg then a' else f' rest)
    split
    · exact ha
    · exact hc rest

/-- The count of the game `veilT` does not decrease when the continuation after a stop
grows. The text of the blocks, the leaf payoff, the strategy and the state are the same. -/
theorem veilT_mono (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Ca Cb : Cont K d v w c m) (hC : ContLe Ca Cb) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilT hash h txt Lf Ca k s mm air lost g st hist P pool fl ≤
        veilT hash h txt Lf Cb k s mm air lost g st hist P pool fl
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _ => by
    simp only [veilT]
    exact Nat.le_refl _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    rw [veilT_send, veilT_send]
    refine feed_mono _ _ _ _ _ (fun x => ?_)
      (veilT_mono hash h txt Lf Ca Cb hC k (next (0, 0)) s mm air lost g st hist pool fl)
    split
    · exact veilT_mono hash h txt Lf Ca Cb hC k (next (0, 0)) s mm air lost g st hist pool fl
    · exact veilT_mono hash h txt Lf Ca Cb hC k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n pk next, s, mm, air, lost, g, st, hist, pool, fl => by
    rw [veilT_deliver, veilT_deliver]
    exact veilT_mono hash h txt Lf Ca Cb hC k _ s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    split
    · refine feed_mono _ _ _ _ _ (fun a => ?_) (Nat.le_refl 0)
      refine mass_mono _ (fun P => ?_)
      refine mass_mono _ (fun sm => ?_)
      exact veilT_mono hash h txt Lf Ca Cb hC k _ s mm (i :: air) lost g st hist _ _
    · exact veilT_mono hash h txt Lf Ca Cb hC k refused s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilT]
    split
    · refine feed_mono _ _ _ _ _ (fun f => ?_) (Nat.le_refl 0)
      exact veilT_mono hash h txt Lf Ca Cb hC k _ _ _ _ _ _ _ _ _ _
    · exact veilT_mono hash h txt Lf Ca Cb hC k absent s mm air lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    split
    · refine feed_mono _ _ _ _ _ (fun f => ?_)
        (veilT_mono hash h txt Lf Ca Cb hC k next s mm air (i :: lost) g st hist pool fl)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilT_mono hash h txt Lf Ca Cb hC k next s mm air (i :: lost) g st hist pool fl
    · exact veilT_mono hash h txt Lf Ca Cb hC k next s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    refine feed_mono _ _ _ _ _ (fun ok => ?_)
      (veilT_mono hash h txt Lf Ca Cb hC k (next false) s mm air lost g st hist pool fl)
    exact veilT_mono hash h txt Lf Ca Cb hC k (next (gives s i ok)) _ mm air lost _ st hist pool
      fl
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    exact veilT_mono hash h txt Lf Ca Cb hC k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    exact veilT_mono hash h txt Lf Ca Cb hC k next _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    exact trySolo_mono _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest => veilT_mono hash h txt Lf Ca Cb hC k next _ mm air lost g st hist rest fl)

theorem le_afterMark (Ca Cb : Cont K d v w c m) (h : ContLe Ca Cb) :
    ContLe (afterMark Ca) (afterMark Cb) :=
  fun e r q stop k s mm air lost g st hist next pool fl =>
    h e r q stop k s mm air lost g st hist (thenMark next) pool fl

theorem le_after (n j : Nat) (Ca Cb : Cont K d v w c m) (h : ContLe Ca Cb) :
    ContLe (after n j Ca) (after n j Cb) :=
  fun e r q stop k s mm air lost g st hist next pool fl =>
    h e r q stop k s mm air lost g st hist (thenSend n j next) pool fl

theorem le_afters (Ca Cb : Cont K d v w c m) (h : ContLe Ca Cb) :
    ∀ (ns : List Nat) (j : Nat), ContLe (afters ns j Ca) (afters ns j Cb)
  | [], _ => h
  | n :: ns, j => le_after n j _ _ (le_afters Ca Cb h ns (j + 1))

theorem le_sumCont {X : Type} (xs : List X) (Ca Cb : X → Cont K d v w c m)
    (h : ∀ x, ContLe (Ca x) (Cb x)) : ContLe (sumCont xs Ca) (sumCont xs Cb) :=
  fun e r q stop k s mm air lost g st hist next pool fl =>
    mass_mono xs (fun x => h x e r q stop k s mm air lost g st hist next pool fl)

/-- A continuation bounded by one per variant is at most the continuation that counts the
stop entirely. -/
theorem le_allCont (C : Cont K d v w c m) (hb : Bounded 1 C) : ContLe C allCont :=
  fun e r q stop k s mm air lost g st hist next pool fl =>
    Nat.le_trans (hb e r q stop k s mm air lost g st hist next pool fl)
      (Nat.le_of_eq (Nat.one_mul _))

theorem noCont_le (C : Cont K d v w c m) : ContLe noCont C :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _

end Mono

/-! ## The device game in a session with a rollover -/

section Roll

variable {s w m : Nat}

theorem tkExt_range (base width : Nat) (tk0 : Nat → Bool) (j : Nat) (h1 : base ≤ j)
    (h2 : j < base + width) : tkExt base width tk0 j = true := by
  unfold tkExt
  rw [ite_eq_right (Nat.not_lt.mpr h1)]
  exact decide_eq_true h2

/-- The device game for a session with a rollover from its secret. Like `Rollover.chainGame`,
but the ticket is sealed by the device: at a sending step whose number is at the ticket places
(`2^(8 · (s + 1))` numbers right after the stream) the block is the text `T` of the lists of
the ledger of Alice's device at that moment (`deviceText`). The stream `codes` contains no
device tickets: their text is not named before the game. The blocks of the issue after a
stop have numbers beyond the ticket places. -/
def deviceGame (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => veilT (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (deviceText codes p T)
    (L kd) (afterMark (afters NS (codes.length + 2^(8 * (s+1)))
      (sumCont (List.range N) (C kd)))) k (init p) [] [] [] Watch.start State.start [] P pool
    (fun _ => none)

/-- The device game for a session with a rollover is the game `Rollover.chainGame` on the
stream with all tickets with the strategy `pick … [] P0`, which itself names the device's
ticket. The session secret, the leaf payoffs and the continuations are the same. The
conditions are as for `device_eq`; the continuations after a stop do not read block numbers
at the ticket places (`Blind`). The number `base` is the stream length. -/
theorem deviceGame_eq (codes : List (BitVec (8 * (s+1)))) (base : Nat)
    (hb : codes.length = base) (ctl : BitVec (8 * (s+1)) → Bool) (t0 : BitVec (8 * (s+1)))
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (hT : ∀ l tr, ctl (T l tr) = true)
    (p R : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool)
    (htk : ∀ j, base ≤ j → j < base + 2^(8 * (s+1)) → tk j = true) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hB : ∀ kd i, Blind base (C kd i)) {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (res : Reserved R P0) :
    deviceGame codes p T NS L N C (annotate R tk P0) =
      chainGame (codes ++ tickets ctl t0) NS L N C p
        (annotate R tk (pick R base p tk T [] P0)) := by
  subst hb
  funext kd k pool
  simp only [deviceGame, chainGame, List.length_append, tickets_length]
  exact device_eq (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes ctl t0 T hT p R R hw
    (Nat.le_refl R) tk htk (L kd) _
    (blind_steady R codes.length p tk T htk _
      (blind_chain codes.length NS _ N (C kd) (hB kd)))
    k P0 res (init p) [] [] [] Watch.start State.start [] pool (fun _ => none) [] rfl
    (seen_start p R R r hr)

/-- A step of the chain for the device game with continuations after a stop that have the
property `Blind` (`bl0`, `bl1`). Auxiliary form: the general case is `device_roll`.

The conditions are as for `Rollover.roll_next`, where `tk0` stands at the place `tk` in
`link0`, `link1`, `tkIn`, and the `annotate` marks are set by `tkExt … tk0`. The condition `sk`
is weaker: `P0` does not request blocks beyond the ticket places. Added: the ticket text `T`
with values that are control blocks (`hT`), a block `t0` with `ctl t0 = true` (`ht0`), and
`bl0`, `bl1`.

Proof: `deviceGame_eq` in each world gives the same strategy `pick`, and `roll_next` is applied
to it on the streams with all tickets. -/
theorem device_roll_blind (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (t0 : BitVec (8 * (s+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
    (bl0 : ∀ kd i, Blind codes1.length (C0 kd i))
    (bl1 : ∀ kd i, Blind codes1.length (C1 kd i)) :
    SecTilt s w p
      (deviceGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0
        (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0))
      (deviceGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1
        (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have htk : ∀ j, codes1.length ≤ j → j < codes1.length + 2^(8 * (s+1)) →
      tkExt codes1.length (2^(8 * (s+1))) tk0 j = true :=
    fun j h1 h2 => tkExt_range _ _ tk0 j h1 h2
  have e0 := deviceGame_eq codes0 codes1.length hlen ctl t0 T hT p R hw _ htk (List.range R)
    (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd) (rollLeaf ctl (List.range R) p t
      (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
      (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 bl0 hr P0 res
  have e1 := deviceGame_eq codes1 codes1.length rfl ctl t0 T hT p R hw _ htk (List.range R)
    (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd) (rollLeaf ctl (List.range R) p t
      (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
      (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 bl1 hr P0 res
  rw [e0, e1]
  have l0 : ∀ j x, (codes0 ++ tickets ctl t0)[j]? = some x →
      ctl x = tkExt codes1.length (2^(8 * (s+1))) tk0 j := by
    rw [← hlen]
    exact link_ext codes0 ctl t0 ht0 tk0 link0
  have sk' : SkipsFrom (codes1 ++ tickets ctl t0).length
      (pick R codes1.length p (tkExt codes1.length (2^(8 * (s+1))) tk0) T [] P0) := by
    rw [List.length_append, tickets_length]
    exact pick_skipsFrom R codes1.length p _ T P0 [] sk
  exact roll_next (codes0 ++ tickets ctl t0) (codes1 ++ tickets ctl t0)
    (by rw [List.length_append, List.length_append, hlen]) R t ht p hw
    (tkExt codes1.length (2^(8 * (s+1))) tk0) ctl l0
    (link_ext codes1 ctl t0 ht0 tk0 link1) (tkIn_ext codes1 ctl t0 tk0 tkIn) hr
    (pick R codes1.length p (tkExt codes1.length (2^(8 * (s+1))) tk0) T [] P0)
    (pick_incomplete R codes1.length p _ T P0 [] inc) sk'
    (pick_reserved R codes1.length p _ T R P0 [] res)
    p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1
    C0 C1 b0 b1

theorem secSum_mono (p : Nat) (Γ Γ' : FromSecret w)
    (h : ∀ kd k pool, Γ kd k pool ≤ Γ' kd k pool) : secSum s w p Γ ≤ secSum s w p Γ' := by
  unfold secSum
  exact mass_mono _ (fun kd => mass_mono _ (fun k =>
    Confirm.Loss.cellsSum_mono _ _ (fun pool => h kd k pool)))

/-- The count of the device game does not decrease when the continuations after a stop
grow. -/
theorem deviceGame_mono (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C C' : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (h : ∀ kd i, ContLe (C kd i) (C' kd i)) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (kd k : List Bool)
    (pool : List (MCell (w+1))) :
    deviceGame codes p T NS L N C P kd k pool ≤ deviceGame codes p T NS L N C' P kd k pool :=
  veilT_mono _ _ _ _ _ _
    (le_afterMark _ _ (le_afters _ _ (le_sumCont _ _ _ (h kd)) NS _)) k P (init p) [] [] []
    Watch.start State.start [] pool (fun _ => none)

/-- A step of the chain for the device game. A session with a rollover by ticket and receipt,
in which the ticket is sealed by Alice's device: its text is any function `T` of the lists of
her ledger, all of whose values are control blocks (`hT`). The streams of the two worlds
`codes0`, `codes1` contain no device tickets; control blocks named before the game stand in
them at the places `tk0`. The strategy `P0` decides when and under which piece the device
seals the ticket: this is a sending step with any number among the ticket places.

The bound is the same as for `Rollover.roll_next`: `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) +
2 · (6r + q)` with the same `r` and `q`, the bounds of the strategy `P0`. The conditions are
as for `roll_next`, and in addition: `ctl t0 = true` for some block `t0`; `P0` does not
request blocks beyond the ticket places (`sk`). The leaf payoffs and the continuations after a
stop are any bounded ones, separate in each world, as for `roll_next`.

Proof: the count of the first world is at most the count with the continuation that counts the
stop entirely, and the count of the second is at least the count with the zero continuation
(`deviceGame_mono`); for this pair of continuations `device_roll_blind` holds. -/
theorem device_roll (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (t0 : BitVec (8 * (s+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
      (deviceGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0
        (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0))
      (deviceGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1
        (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have core := device_roll_blind codes0 codes1 hlen R t ht p hw tk0 ctl t0 ht0 T hT link0 link1
    tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1
    B0 B1 a0 a1 bb0 bb1 (fun _ _ => allCont) (fun _ _ => noCont) (fun _ _ => allCont_bounded)
    (fun _ _ => noCont_bounded 1) (fun _ _ => blind_allCont _) (fun _ _ => blind_noCont _)
  have top := device_roll_blind codes0 codes1 hlen R t ht p hw tk0 ctl t0 ht0 T hT link0 link1
    tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1
    B0 B1 a0 a1 bb0 bb1 (fun _ _ => noCont) (fun _ _ => allCont) (fun _ _ => noCont_bounded 1)
    (fun _ _ => allCont_bounded) (fun _ _ => blind_noCont _) (fun _ _ => blind_allCont _)
  have m0 := fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
    deviceGame_mono codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
        (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 (fun _ _ => allCont)
      (fun kd i => le_allCont _ (b0 kd i))
      (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0) kd k pool
  have m1 := fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
    deviceGame_mono codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
        (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 (fun _ _ => allCont)
      (fun kd i => le_allCont _ (b1 kd i))
      (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0) kd k pool
  have n1 := fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
    deviceGame_mono codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
        (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N (fun _ _ => noCont) C1
      (fun kd i => noCont_le _)
      (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0) kd k pool
  refine ⟨fun kd k pool => Nat.le_trans (m0 kd k pool) (core.le0 kd k pool),
    fun kd k pool => Nat.le_trans (m1 kd k pool) (top.le1 kd k pool), ?_⟩
  have up := secSum_mono (s := s) p _ _ m0
  have dn := secSum_mono (s := s) p _ _ n1
  exact Nat.le_trans (Nat.mul_le_mul_left _ up)
    (Nat.le_trans core.tilt (Nat.add_le_add_right (Nat.mul_le_mul_left _ dn) _))

/-- The "bad outcome" game of a session with a rollover in which the ticket is sealed by the
device, and of everything after it: `ChainBad.badRoll` with the device game in place of
`Rollover.chainGame`. The payoffs are the same. A stop, a leaf with forged data and a leaf
with diverged copies are counted entirely. If Alice's device holds the required number of
unused pieces and the adversary named the receipt before it was issued, the leaf is counted
entirely. If it holds them, the receipt is not named, the receiver opened a control block and
its copies of the named pieces are in place, the bad variants of the next stage are counted.
The rest is not counted. -/
def badDevice (codes : List (BitVec (8 * (s+1)))) (R t p : Nat) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (T : List Nat → List Nat → BitVec (8 * (s+1)))
    (p2 rest : Nat) (F : Log s w m → List Bool → List Bool)
    (gs : Log s w m → List (List Bool)) (Γ : Log s w m → List Bool → FromSecret w) (N : Nat)
    {e r q : Nat} (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  deviceGame codes p T (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
    N (fun _ _ => allCont) (annotate R tk P0)

/-- The bad outcome of a session with a rollover in which the ticket is sealed by the device,
and of everything after it. If the bad outcome of the next stage is bounded by the number `β`
for every log and every receipt value (`hΓ`), then the bad outcome of the device game is
bounded by
`2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`, that is `60r + 10q + γ + β`:
the bound of `ChainBad.roll_bad` with the same `r` and `q`. A forged ticket — a packet under a
piece under which Alice did not seal such a block — is part of the bad outcome.

The conditions are as for `roll_bad`, where `tk0` stands at the place `tk` in `link` and
`tkIn`, and the `annotate` marks are set by `tkExt … tk0`. The condition `sk` is weaker: `P0`
does not request blocks beyond the ticket places. Added: the ticket text `T` with values that
are control blocks (`hT`) and a block `t0` with `ctl t0 = true` (`ht0`). -/
theorem device_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (t0 : BitVec (8 * (s+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
      (badDevice codes R t p (tkExt codes.length (2^(8 * (s+1))) tk0) ctl T p2 rest F gs Γ N P0)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have htk : ∀ j, codes.length ≤ j → j < codes.length + 2^(8 * (s+1)) →
      tkExt codes.length (2^(8 * (s+1))) tk0 j = true :=
    fun j h1 h2 => tkExt_range _ _ tk0 j h1 h2
  have eq : badDevice codes R t p (tkExt codes.length (2^(8 * (s+1))) tk0) ctl T p2 rest F gs
      Γ N P0 =
      badRoll (codes ++ tickets ctl t0) R t p (tkExt codes.length (2^(8 * (s+1))) tk0) ctl p2
        rest F gs Γ N (pick R codes.length p (tkExt codes.length (2^(8 * (s+1))) tk0) T [] P0) :=
    deviceGame_eq codes codes.length rfl ctl t0 T hT p R hw _ htk (List.range R) _ N
      (fun _ _ => allCont) (fun _ _ => blind_allCont codes.length) hr P0 res
  rw [eq]
  have sk' : SkipsFrom (codes ++ tickets ctl t0).length
      (pick R codes.length p (tkExt codes.length (2^(8 * (s+1))) tk0) T [] P0) := by
    rw [List.length_append, tickets_length]
    exact pick_skipsFrom R codes.length p _ T P0 [] sk
  exact roll_bad (codes ++ tickets ctl t0) R t ht p hw (tkExt codes.length (2^(8 * (s+1))) tk0)
    ctl (link_ext codes ctl t0 ht0 tk0 link) (tkIn_ext codes ctl t0 tk0 tkIn) hr
    (pick R codes.length p (tkExt codes.length (2^(8 * (s+1))) tk0) T [] P0)
    (pick_incomplete R codes.length p _ T P0 [] inc) sk'
    (pick_reserved R codes.length p _ T R P0 [] res)
    p2 rest κ fit F hF gs a γ len hγ Γ N β hΓ

end Roll

/-! ## Two sessions in explicit form; bench profiles -/

section Two

variable {s w m m2 : Nat}

/-- Two sessions with a rollover by ticket and receipt, the ticket sealed by the device:
comparison of two worlds. The first session is the device game on the stream `codes0` or
`codes1`; the second is `Carry.carryGame` on the stream `codesB0` or `codesB1` of the same
form, its strategy, check and continuations being functions of the first session's log and the
receipt value (`Rollover.carryNext`). The count of the first world is at most the count of the
second plus
`2 · (19r + 3q) + ((19r₂ + 3q₂) + γ) + 2 · (5r + q) + 2 · (6r + q)`, that is
`(60r + 10q + 19r₂ + 3q₂ + γ) / 2^(w+1)` in fractions: the bound of
`Rollover.toeplitz_rollover` with the same strategy bounds. The conditions are as for
`device_roll`; for the second session, as for `Rollover.carry_sec`. The number of sendings of
the second session `e2` and the bounds `r2`, `q2` of its strategy are the same for all logs
and receipt values: this is fixed by the type `P2`. -/
theorem adaptive_two (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (t0 : BitVec (8 * (s+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
      (deviceGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F (carryNext codesB0 M V D0 p2 P2)) Rf)))
        (secondSize s w m2 M e2) C0 (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0))
      (deviceGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F (carryNext codesB1 M V D1 p2 P2)) Rf)))
        (secondSize s w m2 M e2) C1 (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0))
      (secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) :=
  device_roll codes0 codes1 hlen R t ht p hw tk0 ctl t0 ht0 T hT link0 link1 tkIn hr P0 inc sk
    res p2 rest κ fit F hF gs a γ len hγ (carryNext codesB0 M V D0 p2 P2)
    (carryNext codesB1 M V D1 p2 P2) (secondSize s w m2 M e2) (19 * r2 + 3 * q2)
    (fun ℓ z => carry_sec codesB0 codesB1 same p2 (P2 ℓ z) (inc2 ℓ z) (V ℓ z) M (D0 ℓ z)
      (D1 ℓ z) (d0 ℓ z) (d1 ℓ z))
    H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

/-- The bad outcome in two sessions, the ticket sealed by the device. The first session is the
device game (`badDevice`), the second is `ChainBad.badLast` on the stream `codes2 ℓ z` with the
strategy `P2 ℓ z`, which depend on the first session's log and on the receipt value. The
fraction of variants with a bad outcome in the first or the second session is at most
`(60r + 10q + γ + 11r₂ + 2q₂) / 2^(w+1)`: the bound of `ChainBad.two_bad`. The number of
sendings of the second session `e2` and the bounds `r2`, `q2` of its strategy are the same for
all logs and receipt values: this is fixed by the type `P2`. The conditions of the first
session are as for `device_bad`. -/
theorem adaptive_two_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (t0 : BitVec (8 * (s+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
      (badDevice codes R t p (tkExt codes.length (2^(8 * (s+1))) tk0) ctl T p2 rest F gs
        (fun ℓ z => badLast (codes2 ℓ z) p2 (P2 ℓ z))
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2) P0)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + γ) + 2 * (5 * r + q) +
        2 * (6 * r + q)) :=
  device_bad codes R t ht p hw tk0 ctl t0 ht0 T hT link tkIn hr P0 inc sk res p2 rest κ fit F
    hF gs a γ len hγ _ _ (11 * r2 + 2 * q2)
    (fun ℓ z => last_bad (codes2 ℓ z) p2 (P2 ℓ z) (inc2 ℓ z))

end Two

section Profiles

variable {m m2 : Nat}

/-- Two sessions of `IC-PILOT-3` (and `IC-PILOT-4`: the number of routes `m + 1` is
arbitrary), the ticket sealed by the device: a block of 1024 bytes, tags of 64 bits, three
named pieces, eight masks of the second session, a receipt of 192 bits, eight adversary
guesses. The fraction of "yes" in the first world is at most the fraction in the second plus
`(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64` — the same bound as in `Rollover.pilot3_rollover`. A
special case of `adaptive_two`. -/
theorem pilot3_adaptive (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (t0 : BitVec (8 * (1023+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (1023+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
        (deviceGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p 3
            (fun ℓ => maskedRho (benchBits 1023 63 8 7104) (F ℓ)) gs H0
            (nextPay 8 (benchBits 1023 63 8 7104) F (carryNext codesB0 M V D0 8 P2)) Rf)))
          (secondSize 1023 63 m2 M e2) C0
          (annotate R (tkExt codes1.length (2^(8 * (1023+1))) tk0) P0)) ≤
      2^64 * secSum 1023 63 p
          (deviceGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p 3
              (fun ℓ => maskedRho (benchBits 1023 63 8 7104) (F ℓ)) gs H1
              (nextPay 8 (benchBits 1023 63 8 7104) F (carryNext codesB1 M V D1 8 P2)) Rf)))
            (secondSize 1023 63 m2 M e2) C1
            (annotate R (tkExt codes1.length (2^(8 * (1023+1))) tk0) P0)) +
        (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) *
          (secondSize 1023 63 m2 M e2 *
              (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
            secCount 1023 63 p) := by
  have h := (adaptive_two (s := 1023) (w := 63) codes0 codes1 hlen R 3 hR3 p hw tk0 ctl t0 ht0
    T hT link0 link1 tkIn hr P0 inc sk res 8 7104 192 pilot3_roll_fit F hF gs 8 1 len
    (gamma_one 63 192 (by decide)) codesB0 codesB1 same M V D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf
    hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1).tilt
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The bad outcome in two sessions of `IC-PILOT-3` (and `IC-PILOT-4`), the ticket sealed by
the device. The fraction of variants in which, in the first or the second session, the
receiver accepted an adversary's own sending or data packet (including a ticket), an early answer
matched, or the copies of a piece diverged, or in the first session the adversary named the
receipt before it was issued, is at most `(60r + 10q + 11r₂ + 2q₂ + 1) / 2^64` — the same
bound as in `ChainBad.pilot3_chain_bad`. A special case of `adaptive_two_bad`. -/
theorem pilot3_adaptive_bad (codes : List (BitVec (8 * (1023+1)))) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (t0 : BitVec (8 * (1023+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (1023+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
        (badDevice codes R 3 p (tkExt codes.length (2^(8 * (1023+1))) tk0) ctl T 8 7104 F gs
          (fun ℓ z => badLast (codes2 ℓ z) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2)
          P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
          secCount 1023 63 p) := by
  have h := (adaptive_two_bad (s := 1023) (w := 63) codes R 3 hR3 p hw tk0 ctl t0 ht0 T hT link
    tkIn hr P0 inc sk res 8 7104 192 pilot3_roll_fit F hF gs 8 1 len
    (gamma_one 63 192 (by decide)) codes2 P2 inc2).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The same as `pilot3_adaptive`, for `IC-PILOT-5`: tags, masks and confirmation strings of
128 bits, a receipt of 512 bits. The fraction of "yes" in the first world is at most the
fraction in the second plus `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^128`. -/
theorem pilot5_adaptive (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (t0 : BitVec (8 * (1023+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (1023+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
        (deviceGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p 3
            (fun ℓ => maskedRho (benchBits 1023 127 8 5888) (F ℓ)) gs H0
            (nextPay 8 (benchBits 1023 127 8 5888) F (carryNext codesB0 M V D0 8 P2)) Rf)))
          (secondSize 1023 127 m2 M e2) C0
          (annotate R (tkExt codes1.length (2^(8 * (1023+1))) tk0) P0)) ≤
      2^128 * secSum 1023 127 p
          (deviceGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p 3
              (fun ℓ => maskedRho (benchBits 1023 127 8 5888) (F ℓ)) gs H1
              (nextPay 8 (benchBits 1023 127 8 5888) F (carryNext codesB1 M V D1 8 P2)) Rf)))
            (secondSize 1023 127 m2 M e2) C1
            (annotate R (tkExt codes1.length (2^(8 * (1023+1))) tk0) P0)) +
        (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) *
          (secondSize 1023 127 m2 M e2 *
              (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1)
                m)^e *
            secCount 1023 127 p) := by
  have h := (adaptive_two (s := 1023) (w := 127) codes0 codes1 hlen R 3 hR3 p hw tk0 ctl t0
    ht0 T hT link0 link1 tkIn hr P0 inc sk res 8 5888 512 pilot5_roll_fit F hF gs 8 1 len
    (gamma_one 127 512 (by decide)) codesB0 codesB1 same M V D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf
    hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1).tilt
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The same as `pilot3_adaptive_bad`, for `IC-PILOT-5`: the fraction of variants with a bad
outcome in the first or the second session is at most
`(60r + 10q + 11r₂ + 2q₂ + 1) / 2^128`. -/
theorem pilot5_adaptive_bad (codes : List (BitVec (8 * (1023+1)))) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (t0 : BitVec (8 * (1023+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (1023+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
        (badDevice codes R 3 p (tkExt codes.length (2^(8 * (1023+1))) tk0) ctl T 8 5888 F gs
          (fun ℓ z => badLast (codes2 ℓ z) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
            (127+1) m2)^e2) P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m)^e *
          secCount 1023 127 p) := by
  have h := (adaptive_two_bad (s := 1023) (w := 127) codes R 3 hR3 p hw tk0 ctl t0 ht0 T hT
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
which the ticket is sealed by the device: a game from the secret of the first session, the
number of sessions `n`, the number of variants `N` and the bound `β`.

* `last` — the last session: the game `ChainBad.badLast`; the bound is `11r + 2q`.
* `device` — a session with a rollover, the game `badDevice`: the ticket text is a function
  `T` of the lists of Alice's ledger; it is followed by a chain of `n` sessions, for each log
  of this session and each receipt value a separate one (`next`), with its own stream,
  strategy and its own function `T`. All these chains have the same: the number of sessions
  `n`, the number of routes of the first of them `m'`, the number of initial masks `p2`, the
  number of variants `N` and the bound `β`; the block and the tag (`s`, `w`) are the same for
  the whole chain. The conditions are as for `device_bad`. The bound is
  `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`.

Control blocks named before the game may also stand in the stream of a session (places
`tk0`). -/
inductive DeviceChain (s w : Nat) : Nat → Nat → Nat → FromSecret w → Nat → Nat → Prop
  | last {m : Nat} (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
      (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) :
      DeviceChain s w 1 m p (badLast codes p P)
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (11 * r + 2 * q)
  | device {m m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R)
      (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
      (ctl : BitVec (8 * (s+1)) → Bool) (t0 : BitVec (8 * (s+1))) (ht0 : ctl t0 = true)
      (T : List Nat → List Nat → BitVec (8 * (s+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
      (next : ∀ ℓ z, DeviceChain s w n m' p2 (Γ ℓ z) N β) :
      DeviceChain s w (n+1) m p
        (badDevice codes R t p (tkExt codes.length (2^(8 * (s+1))) tk0) ctl T p2 rest F gs Γ N
          P0)
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q))

/-- The bad outcome in the whole chain of sessions in which the tickets are sealed by the
device. For every chain `DeviceChain`, the fraction of variants in which a bad outcome
occurred anywhere is at most `β / 2^(w+1)`, where `β` is the sum over the sessions: `11r + 2q`
for the last one and `60r + 10q + γ` for each session with a rollover. This is the bound of
`ChainBad.chain_bad`: the bad outcome, the leaves in which the next session is counted, the
model and the assumptions are the same; in addition, the conditions of `device_bad` in each
session with a rollover. -/
theorem device_chain_bad : ∀ {n m p : Nat} {Γ : FromSecret w} {N β : Nat},
    DeviceChain s w n m p Γ N β → SecBound s w p Γ N β
  | _, _, _, _, _, _, .last codes p P inc => last_bad codes p P inc
  | _, _, _, _, _, _, .device codes R t ht p hw tk0 ctl t0 ht0 T hT link tkIn hr P0 inc sk res
      p2 rest κ fit F hF gs a γ len hγ Γ N β next =>
    device_bad codes R t ht p hw tk0 ctl t0 ht0 T hT link tkIn hr P0 inc sk res p2 rest κ fit
      F hF gs a γ len hγ Γ N β (fun ℓ z => device_chain_bad (next ℓ z))

/-- A chain of sessions of the Toeplitz profile for the comparison of two worlds, in each
rolling session of which the ticket is sealed by the device: a pair of games from the secret,
one per world, the number of sessions `n`, the number of variants `N` and the bound `β`.

* `last` — the last session: the game `Carry.carryGame` on the stream `codes0` or `codes1` of
  the same form; the bound is `19r + 3q`.
* `device` — a session with a rollover, the device game in each world (`deviceGame`); it is
  followed by a chain of `n` sessions, for each log of this session and each receipt value a
  separate one (`next`). All these chains have the same: the number of sessions `n`, the
  number of routes of the first of them `m'`, the number of initial masks `p2`, the number of
  variants `N` and the bound `β`. The conditions are as for `device_roll`. The bound is
  `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`. -/
inductive DeviceSessions (s w : Nat) :
    Nat → Nat → Nat → FromSecret w → FromSecret w → Nat → Nat → Prop
  | last {m : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
      (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
      (V : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
      (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
      DeviceSessions s w 1 m p
        (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes0 M V
          (C0 kd) k p P pool)
        (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes1 M V
          (C1 kd) k p P pool)
        (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (19 * r + 3 * q)
  | device {m m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
      (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
      (t0 : BitVec (8 * (s+1))) (ht0 : ctl t0 = true)
      (T : List Nat → List Nat → BitVec (8 * (s+1))) (hT : ∀ l tr, ctl (T l tr) = true)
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
      (next : ∀ ℓ z, DeviceSessions s w n m' p2 (Γ0 ℓ z) (Γ1 ℓ z) N β)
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
      DeviceSessions s w (n+1) m p
        (deviceGame codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
            (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0
          (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0))
        (deviceGame codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
            (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1
          (annotate R (tkExt codes1.length (2^(8 * (s+1))) tk0) P0))
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q))

/-- A chain of any number of sessions in which the tickets are sealed by the device:
comparison of two worlds. For every chain `DeviceSessions`, the fraction of "yes" in the first
world is at most the fraction in the second plus `β / 2^(w+1)`, where `β` is the sum over the
sessions: `19r + 3q` for the last one and `60r + 10q + γ` for each session with a rollover.
This is the bound of `Rollover.sessions_tilt`; in addition to its conditions, the conditions
of `device_roll` in each session with a rollover. The inequality is one-sided. -/
theorem device_sessions : ∀ {n m p : Nat} {Γ0 Γ1 : FromSecret w} {N β : Nat},
    DeviceSessions s w n m p Γ0 Γ1 N β → SecTilt s w p Γ0 Γ1 N β
  | _, _, _, _, _, _, _, .last codes0 codes1 same p P inc V M C0 C1 b0 b1 =>
    carry_sec codes0 codes1 same p P inc V M C0 C1 b0 b1
  | _, _, _, _, _, _, _, .device codes0 codes1 hlen R t ht p hw tk0 ctl t0 ht0 T hT link0 link1
      tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β next H0 H1 h0 h1 Rf hR
      A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 =>
    device_roll codes0 codes1 hlen R t ht p hw tk0 ctl t0 ht0 T hT link0 link1 tkIn hr P0 inc sk
      res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β (fun ℓ z => device_sessions (next ℓ z))
      H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

end Chain

/-! ## Checking the definitions on small parameters -/

section Small

/-- The control blocks of the example: blocks of three bits with the high bit 1. -/
def ctl3 : BitVec 3 → Bool := fun x => x.getMsbD 0

/-- The ticket text of the example: four plus the number of pieces whose keys the device holds
unused, modulo four. Every value is a control block. -/
def text3 : List Nat → List Nat → BitVec 3 := fun l _ => BitVec.ofNat 3 (4 + l.length % 4)

/-- The ticket places of the example: eight numbers, the stream is empty. -/
def tk3 : Nat → Bool := fun j => decide (j < 8)

/-- Two honest attempts under masks 0 and 1 without reading in flight; then the device seals a
ticket with piece 1, this packet is brought to the receiver, the device seals a ticket with
piece 0, and that one is brought to the receiver as well. Both sending steps name place 0. -/
def twoTickets : VPlan 3 0 0 1 0 2 2 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((3 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .start 1 (.cons false .nil) (fun _ _ =>
          .land 1 (untouched (((3 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
            (fun _ _ => .confirm 1 (fun _ =>
              .send 1 0 (fun p1 => .deliver 1 p1 (fun _ =>
                .send 0 0 (fun p2 => .deliver 0 p2 (fun _ => .done)))))) .done) .done))
      .done) .done

/-- The leaf payoff of the example: one if the receiver's history is exactly `xs`, from the old
to the new. -/
def histIs (xs : List (BitVec 3)) : LeafPay 3 0 0 1 0 :=
  fun _ _ _ _ _ _ hist => if hist = xs then 1 else 0

/-- The count of the device game on small parameters: a block of three bits, a confirmation
string of one bit, tags and masks of length zero, constant hashes, one channel, one shared
mask, an empty stream, reserved number 2; the ticket text is `T`. -/
def dev3 {e r q : Nat} (T : List Nat → List Nat → BitVec 3) (Lf : LeafPay 3 0 0 1 0)
    (P : VPlan 3 0 0 1 0 e r q) : Nat :=
  cellsSum (mconc 0) (start 1) (fun pool =>
    veilT (fun (_ : Unit) (_ : BitVec (((3 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
      (fun _ => (0 : BitVec 0)) (deviceText [] 1 T) Lf noCont () (init 1) [] [] []
      Watch.start State.start [] (annotate 2 tk3 P) pool (fun _ => none))

/-- The count of the model game on the same parameters on the stream with all tickets. -/
def mod3 {e r q : Nat} (Lf : LeafPay 3 0 0 1 0) (P : VPlan 3 0 0 1 0 e r q) : Nat :=
  cellsSum (mconc 0) (start 1) (fun pool =>
    veilG (fun (_ : Unit) (_ : BitVec (((3 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
      (fun _ => (0 : BitVec 0)) ([] ++ tickets ctl3 4#3) Lf noCont () (init 1) [] [] []
      Watch.start State.start [] (annotate 2 tk3 P) pool (fun _ => none))

/-- A text that is not a control block: the number of pieces modulo four. The condition `hT`
is violated for it. -/
def plain3 : List Nat → List Nat → BitVec 3 := fun l _ => BitVec.ofNat 3 (l.length % 4)

/-- A continuation that reads the block number of the first sending step in the rest of the
strategy. The condition `Blind` is violated for it. -/
def peek3 : Cont Unit 3 0 0 1 0 := fun _ _ _ _ _ _ _ _ _ _ _ _ next _ _ =>
  match next with
  | .send _ j _ => j
  | _ => 0

set_option maxRecDepth 100000 in
/-- The definitions are non-empty; the condition `hT` is essential; the condition `Blind` is
non-vacuous. Small parameters: a block of three bits, a confirmation string of one bit, tags
and masks of length zero, constant hashes, one channel, two attempts; 256 variants in all. The
conditions of `device_eq` on the stream, the ticket places, the reserved number and the number
of masks hold here (`1 + 2 · 2 ≤ 2^3`).

* All tickets: at the places of the control blocks 4–7 they stand themselves, at the others
  stands block 4.
* The device's block: at a ticket place with an empty ledger — ticket 4; beyond the ticket
  places there are no blocks; for a stream of one block 7, it stands at place 0.
* The ticket text depends on the course of play (`twoTickets`). The first ticket is sealed
  when the device holds two unused keys, the second when it holds one: the receiver opens the
  texts 6 and 5 in all 256 variants of the device game.
* The model game on the stream with all tickets with the strategy `pick` gives the same count
  256.
* The same model game with the original strategy, which names place 0 both times, does not
  make such a move: the receiver opens the texts 4 and 4, and the count for "6 and 5" is zero.
  The strategy has to compute the ticket.
* The condition `hT`. If the text is not a control block (`plain3`), the device game shows the
  receiver the texts 2 and 1, and in the stream with all tickets there are no such blocks: the
  count of the model game is zero. The equality `device_eq` without `hT` is false.
* The condition `Blind`. The continuation `peek3` on a rest whose sending step names place 5
  gives 5, and on the same rest with the ticket places reduced to one it gives zero.

Only the values are proved; the explanations are a reading. -/
theorem device_counts :
    tickets ctl3 4#3 = [4#3, 4#3, 4#3, 4#3, 4#3, 5#3, 6#3, 7#3] ∧
      deviceText (v := 0) (w := 0) (c := 1) (m := 0) [] 1 text3 0 (init 1) State.start =
        some 4#3 ∧
      deviceText (v := 0) (w := 0) (c := 1) (m := 0) [] 1 text3 8 (init 1) State.start =
        none ∧
      deviceText (v := 0) (w := 0) (c := 1) (m := 0) [7#3] 1 text3 0 (init 1) State.start =
        some 7#3 ∧
      dev3 text3 (fun _ _ _ _ _ _ _ => 1) twoTickets = 256 ∧
      dev3 text3 (histIs [6#3, 5#3]) twoTickets = 256 ∧
      mod3 (histIs [6#3, 5#3]) (pick 2 0 1 tk3 text3 [] twoTickets) = 256 ∧
      mod3 (histIs [6#3, 5#3]) twoTickets = 0 ∧
      mod3 (histIs [4#3, 4#3]) twoTickets = 256 ∧
      dev3 plain3 (histIs [2#3, 1#3]) twoTickets = 256 ∧
      mod3 (histIs [2#3, 1#3]) (pick 2 0 1 tk3 plain3 [] twoTickets) = 0 ∧
      peek3 0 (.early 0 0) () (init 1) [] [] [] Watch.start State.start []
        (.send 0 5 (fun _ => .done) : VPlan 3 0 0 1 0 0 0 0) [] (fun _ => none) = 5 ∧
      peek3 0 (.early 0 0) () (init 1) [] [] [] Watch.start State.start []
        (level 0 (.send 0 5 (fun _ => .done) : VPlan 3 0 0 1 0 0 0 0)) [] (fun _ => none) =
        0 := by
  decide +kernel

/-- A number beyond the ticket places is not equal to zero. -/
theorem past_tickets (a n i : Nat) (hi : a + 2^n ≤ i) : 0 ≠ i := fun e0 => by
  have pos : 0 < 2^n := Nat.two_pow_pos n
  have hi' : 2^n ≤ i := Nat.le_trans (Nat.le_add_left _ _) hi
  rw [← e0] at hi'
  exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le pos hi')

/-- The conditions of `adaptive_two_bad` are satisfiable for a strategy in which the device
seals the ticket. The parameters of `IC-PILOT-3` on three routes: three named pieces, eight
masks of the second session, a receipt mask of 192 bits; the stream is empty, all blocks are
control blocks, the ticket text is constant; the first session is one sending step with a
number at a ticket place, the second has no steps, no guesses. The example shows only that the
conditions are jointly satisfiable and that the bound can be read: its numerator here is one —
this is `γ` for the receipt. -/
theorem adaptive_nonempty :
    SecBound 1023 63 8
      (badDevice (m := 2) [] 3 3 8
        (tkExt ([] : List (BitVec (8 * (1023+1)))).length (2^(8 * (1023+1))) (fun _ => false))
        (fun _ => true) (fun _ _ => 0) 8 7104 (fun _ _ => List.replicate 192 false)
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
    exact And.intro (past_tickets ([] : List (BitVec (8 * (1023+1)))).length (8 * (1023+1)) i
      hi) (fun _ => trivial)
  have res : Reserved 3 (VPlan.send 0 0 (fun _ => VPlan.done) :
      VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) := by
    simp [Reserved]
  exact adaptive_two_bad (s := 1023) (w := 63) (m := 2) (m2 := 2) (e := 0) (r := 0) (q := 0)
    (e2 := 0) (r2 := 0) (q2 := 0) [] 3 3 (Nat.le_refl 3) 8 (pow_room 1023)
    (fun _ => false) (fun _ => true) 0 rfl (fun _ _ => 0) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
    (.send 0 0 (fun _ => .done)) inc sk res 8 7104 192 pilot3_roll_fit
    (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate) (fun _ => []) 8 1
    (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) (fun _ _ => [])
    (fun _ _ => .done) (fun _ _ => trivial)

/-- The definition `DeviceChain` is non-empty: the conditions of its constructors are
satisfiable for three sessions with the parameters of `IC-PILOT-3` on three routes — three
named pieces, eight masks of the next session, a receipt mask of 192 bits, at most eight
guesses. The streams are empty, all blocks are control blocks, the ticket text is constant,
the strategies have no steps, so no rollover occurs in the example: it shows only that the
definition has elements and that the bounds add up. The numerator of the bound here is 2: one
for `γ` for each of the two sessions with a rollover. -/
theorem device_chain_three :
    ∃ (Γ : FromSecret 63) (N β : Nat), DeviceChain 1023 63 3 2 8 Γ N β ∧ β = 2 := by
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    DeviceChain.last (s := 1023) (w := 63) (m := 2) [] 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    DeviceChain.device (s := 1023) (w := 63) (m := 2) [] 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => true) 0 rfl (fun _ _ => 0) (fun _ _ => rfl)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ lastS
  exact ⟨_, _, _,
    DeviceChain.device (s := 1023) (w := 63) (m := 2) [] 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => true) 0 rfl (fun _ _ => 0) (fun _ _ => rfl)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ midS,
    rfl⟩

/-- The definition `DeviceSessions` is non-empty: the same for the comparison of two worlds.
The streams of the two worlds are empty, the payoffs and continuations are zero, the
strategies have no steps. The numerator of the bound here is 2. -/
theorem device_sessions_three : ∃ (Γ0 Γ1 : FromSecret 63) (N β : Nat),
    DeviceSessions 1023 63 3 2 8 Γ0 Γ1 N β ∧ β = 2 := by
  have nb : ∀ M : Nat, Bounded M
      (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1) (c := 63+1)
        (m := 2)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    DeviceSessions.last (s := 1023) (w := 63) (m := 2) [] [] (fun _ => rfl) 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial (fun _ => true) 1
      (fun _ => noCont) (fun _ => noCont) (fun _ => nb 1) (fun _ => nb 1)
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    DeviceSessions.device (s := 1023) (w := 63) (m := 2) [] [] rfl 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => true) 0 rfl (fun _ _ => 0) (fun _ _ => rfl)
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
    DeviceSessions.device (s := 1023) (w := 63) (m := 2) [] [] rfl 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => true) 0 rfl (fun _ _ => 0) (fun _ _ => rfl)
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

end Adaptive
end Retry
