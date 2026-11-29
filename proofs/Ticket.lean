import Rule

set_option autoImplicit false

/-!
# Rollover by ticket in the two-session theorem (stage M42)

`Rule.lean` proves a two-session theorem in which the second session starts at a leaf of the
strategy if both sides have keys. How the sides learn of this is not stated there. The bench does
it as follows: Alice seals a ticket, which is a control block, under one of her data keys, like
any data block, and stops working in the old session; Bob, having opened the ticket, closes the
old session and sets up the storage of the new one. This module writes such a transition in the
game and proves the theorem for it.

## What is new in the model

Nothing in the rules of the game: a frame of data under a piece is already a step of the game
(`send`, `deliver`), and its forgery is already recorded in the state (`checkCell`). What is new
is the payoff at a leaf (`ticketLeaf`): the second session starts if the receiver opened a
control block. A leaf is the moment at which Bob accepted the ticket; everything delivered to Bob
between the issue of the ticket and its acceptance consists of steps of the first session up to
the leaf. Therefore two sealings at different moments and a repeated issue of the ticket under a
different piece are ordinary moves of the strategy.

The pieces of the second session are named by Alice's device according to its ledger
(`heldRule`), as in `Rule.lean`, at the leaf. On the bench Alice is closed after issuing the
ticket, and her list at the leaf is the same as at the moment of issue: these are the keys named
in the ticket. Strategies in which Alice goes on working after the ticket are covered by the
theorem too, but they do not correspond to the bench.

The content of the ticket on the bench (the names of the keys and the label of the next session)
depends on the course of the session, while the stream in the game is named before the game. The
course of the bench is recorded by streams into which all possible blocks of the ticket are
written at the same places, and by a strategy that asks for the right one to be sealed: which
block to seal, the strategy chooses at the step `send`. More in the header of `Rollover.lean`.

A ticket opened not by the rollover command. In the game the receiver "opened a ticket" when it
accepted a packet with a ticket block, by whatever path it arrived. On the bench, a ticket frame
submitted to data reception consumes the carrier key but does not execute the rollover: the
receiver stays in the old session. This move corresponds to a leaf at which the second session
makes no step at all; the theorem holds for any strategy of the second session, including the
empty one.

Forgery. If the receiver accepted a packet that Alice did not seal under this piece, the payoff of
the leaf is arbitrary: the theorem promises nothing about such variants, and their fraction enters
the bound (`toeplitz_bad`: at most `(6r + q) / 2^(w+1)` together with the other bad outcomes).
Thus the bound on the forgery of a ticket lies inside the theorem.

## What is proved

* `ticketCells`, `acceptedAt`, `ticketSeen`, `Tk0`, `tk0_check`, `tk0_send`, `tk0_grow`: what
  Alice sealed and what Bob opened: the pieces marked in the log as pieces of a control block are
  exactly those under which a control block is sealed; as long as there was no forgery, the
  receiver's history consists of the texts sealed by Alice under the pieces whose packets he
  accepted.
* `Forbidden`, `Stale`, `All`, `annot_tk`, `annot_tk_inv`: the leaves of the game with a strategy
  with marks at which these properties are violated contribute nothing to the count.
* `selTicket`, `heldRule`, `ticketLeaf`, `badLeaf`, `seen_eq`, `leaf_eq_tk`,
  `chainCount_ticket`: the rule that reads the log and the payoff as the devices see it give the
  same count.
* `verdict_gap`, `veil_bad_fraction`, `frac6`, `toeplitz_bad`: the fraction of the bad outcome,
  including forgery of data, for the Toeplitz profile: at most `(6r + q) / 2^(w+1)`.
* `toeplitz_ticket`, `pilot3_ticket`, `pilot5_ticket`: the two-session theorem with a rollover by
  ticket: the fraction of "yes" in one world is at most the fraction in the other plus
  `(60r + 10q + 19r₂ + 3q₂) / 2^(w+1)`.
* `maskedRho`, `masked_count`, `masked_balanced`, `hitG`, `hit_uniform`, `chainCount_zero`,
  `receipt_guess`: a receipt whose mask is taken from key bits that enter nothing else cannot be
  named in advance: the fraction is at most `2 · (19r + 3q) / 2^(w+1) + a / 2^k`.
* `ticket_counts`: the definitions are non-empty.

## What is not here

* Receipts in the payoff of the leaf, an adversary that sees the receipt, and the bound on a
  guessed receipt at leaves where the receiver's copy is used up: this is done in `Rollover.lean`
  (`rollLeaf`, `nextPay`, `held_core`). What is proved here is only that the receipt cannot be
  guessed before its release at the leaves where both copies of the named pieces are in place
  (`receipt_guess`).
* Three or more sessions: `Rollover.sessions_tilt`.
* Comparison of two secrets by a receipt. In the game the secret of the second session is one for
  both sides; a divergence of the copies is a proviso of the theorem (`splitLeaf`), and the fact
  that a receipt catches it follows from `Toeplitz.exact_xu` and is not part of the theorem.
* Cancellation of a rollover with a return to the old session. A sequential game cannot express
  simultaneous work of Alice in the old session and of Bob in the new one; the bench at V5.13
  does no such cancellation.
* A session in which data flow in both directions.
* Statements about the program of the bench: it is checked by tests and by vectors computed by
  Lean.
* Everything that is named as absent in `Rule.lean`, `Transfer.lean` and `Chain.lean`.

The bounds refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Ticket

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr)
open Retry.Data
open Retry.Resume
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

/-! ## The ticket in the log and in the state -/

section Read

variable {d v w c m : Nat}

/-- The piece under number `n`; past the end of the list it is empty. -/
def cellAt (n : Nat) (st : State d v w c m) : Cell d v :=
  look (⟨none, none, none⟩ : Cell d v) n st.cells

/-- Under the record there is a mark of a control block for piece `n`, and Alice's copy of this
piece was in place before sending. The mark is a packet under the service number `N + 1` with the
number `n` in the first part; it is written by the strategy `annotate N tk P` before sending the
block with number `j` of the stream for which `tk j`. -/
def ticketAt (N n : Nat) : List (Event d v w c m) → Bool
  | .inr (.checked k q _) :: log =>
    decide (k = N + 1) && decide (q.1.toNat = n) && (look (false, false) n (flags log)).1
  | _ => false

/-- The pieces under which Alice sealed a control block, by the log. -/
def ticketCells (N : Nat) : List (Event d v w c m) → List Nat
  | .inr (.sent n _) :: log =>
    if ticketAt N n log = true then n :: ticketCells N log else ticketCells N log
  | _ :: log => ticketCells N log
  | [] => []

/-- The receiver accepted some packet under piece `n`, by the log. -/
def acceptedAt (n : Nat) : List (Event d v w c m) → Bool
  | .inr (.checked k _ b) :: log => (b && decide (k = n)) || acceptedAt n log
  | _ :: log => acceptedAt n log
  | [] => false

/-- By the log: the receiver accepted a packet under a piece under which Alice sealed a control
block. -/
def ticketSeen (N : Nat) (log : List (Event d v w c m)) : Bool :=
  (ticketCells N log).any (fun n => acceptedAt n log)

theorem look_modifyAt {α β : Type} (f : α → β × α) (dflt : β) (z : α) (hz : (f z).2 = z) :
    ∀ (n k : Nat) (l : List α),
      look z k (modifyAt f dflt n l).2 = if k = n then (f (look z k l)).2 else look z k l
  | n, k, [] => by
    have e : (modifyAt f dflt n ([] : List α)).2 = [] := by cases n <;> rfl
    rw [e]
    have e2 : look z k ([] : List α) = z := by cases k <;> rfl
    rw [e2]
    split
    · exact hz.symm
    · rfl
  | 0, 0, _ :: _ => rfl
  | 0, _+1, _ :: _ => rfl
  | _+1, 0, _ :: _ => rfl
  | n+1, k+1, a :: as => by
    show look z k (modifyAt f dflt n as).2 =
      if k + 1 = n + 1 then (f (look z k as)).2 else look z k as
    rw [look_modifyAt f dflt z hz n k as]
    by_cases h : k = n
    · rw [ite_eq_left h, ite_eq_left (congrArg (· + 1) h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.succ.inj h'))]

theorem cellAt_check (h : BitVec d → BitVec v) (k : Nat) (pk : Packet d v)
    (st : State d v w c m) (n : Nat) :
    cellAt n (stepCheck h k pk st).2 =
      if n = k then (checkCell h pk (cellAt n st)).2 else cellAt n st :=
  look_modifyAt (checkCell h pk) (false, false) _ rfl k n st.cells

theorem cellAt_send (h : BitVec d → BitVec v) (k : Nat) (x : BitVec d)
    (st : State d v w c m) (n : Nat) :
    cellAt n (stepSend h k x st).2 =
      if n = k then (sendCell h x (cellAt n st)).2 else cellAt n st :=
  look_modifyAt (sendCell h x) (0, 0) _ rfl k n st.cells

theorem check_msg (h : BitVec d → BitVec v) (k : Nat) (pk : Packet d v)
    (st : State d v w c m) (n : Nat) :
    (cellAt n (stepCheck h k pk st).2).msg = (cellAt n st).msg := by
  rw [cellAt_check]
  split
  · exact checkCell_msg h pk _
  · rfl

theorem check_snd (h : BitVec d → BitVec v) (k : Nat) (pk : Packet d v)
    (st : State d v w c m) (n : Nat) :
    (cellAt n (stepCheck h k pk st).2).snd = (cellAt n st).snd := by
  rw [cellAt_check]
  split
  · exact checkCell_snd h pk _
  · rfl

theorem look_of_getAt {α : Type} (z : α) : ∀ (n : Nat) (l : List α) (a : α),
    getAt n l = some a → look z n l = a
  | n, [], _, h => by cases n <;> cases h
  | 0, _ :: _, _, h => Option.some.inj h
  | n+1, _ :: l, a, h => look_of_getAt z n l a h

theorem getAt_none_ge {α : Type} : ∀ (n : Nat) (l : List α), getAt n l = none → l.length ≤ n
  | _, [], _ => Nat.zero_le _
  | 0, _ :: _, h => nomatch h
  | n+1, _ :: l, h => Nat.succ_le_succ (getAt_none_ge n l h)

theorem look_snoc_msg (cell : Cell d v) (hc : cell.msg = none) :
    ∀ (n : Nat) (l : List (Cell d v)),
      (look (⟨none, none, none⟩ : Cell d v) n (l ++ [cell])).msg =
        (look (⟨none, none, none⟩ : Cell d v) n l).msg
  | 0, [] => hc
  | _+1, [] => rfl
  | 0, _ :: _ => rfl
  | n+1, _ :: l => look_snoc_msg cell hc n l

end Read

/-! ## What Alice sealed and what Bob opened -/

section Sealed

variable {d v w c m : Nat}

/-- A property of the state of the game with a strategy with marks that connects the log with
what is sealed under the pieces and what the receiver opened. Under a piece with which Alice
sealed something, her copy is gone. The pieces marked in the log as pieces of a control block are
exactly those under which Alice sealed a control block (`ctl`). As long as there was no forgery:
every text of the receiver's history is sealed by Alice under a piece whose packet the receiver
accepted, and under every piece whose packet he accepted a text from his history is sealed. -/
structure Tk0 (N : Nat) (ctl : BitVec d → Bool) (st : State d v w c m)
    (hist : List (BitVec d)) : Prop where
  used : ∀ n x, (cellAt n st).msg = some x → (cellAt n st).snd = none
  cells : ∀ n, n ∈ ticketCells N st.log ↔ ∃ x, (cellAt n st).msg = some x ∧ ctl x = true
  seen : st.bad = false → ∀ x, x ∈ hist →
    ∃ n, acceptedAt n st.log = true ∧ (cellAt n st).msg = some x
  kept : st.bad = false → ∀ n, acceptedAt n st.log = true →
    ∃ x, (cellAt n st).msg = some x ∧ x ∈ hist

theorem cellAt_start (n : Nat) :
    cellAt n (State.start : State d v w c m) = ⟨none, none, none⟩ := by
  cases n <;> rfl

theorem tk0_start (N : Nat) (ctl : BitVec d → Bool) :
    Tk0 N ctl (State.start : State d v w c m) [] := by
  refine ⟨fun n x h => ?_, fun n => ⟨fun h => absurd h List.not_mem_nil, fun ⟨x, h, _⟩ => ?_⟩,
    fun _ _ h => absurd h List.not_mem_nil, fun _ n h => ?_⟩
  · rw [cellAt_start] at h
    exact nomatch h
  · rw [cellAt_start] at h
    exact nomatch h
  · exact nomatch (h : false = true)

/-- A step of the receiver preserves the property. -/
theorem tk0_check (N : Nat) (ctl : BitVec d → Bool) (h : BitVec d → BitVec v) (k : Nat)
    (pk : Packet d v) (st : State d v w c m) (hist : List (BitVec d))
    (I : Tk0 N ctl st hist) :
    Tk0 N ctl (stepCheck h k pk st).2 (note hist (opened h k pk st)) := by
  have elog : (stepCheck h k pk st).2.log =
      .inr (.checked k pk (modifyAt (checkCell h pk) (false, false) k st.cells).1.1) ::
        st.log := rfl
  have ebad : (stepCheck h k pk st).2.bad =
      (st.bad || (modifyAt (checkCell h pk) (false, false) k st.cells).1.2) := rfl
  have acc : ∀ n, acceptedAt n (stepCheck h k pk st).2.log =
      (((modifyAt (checkCell h pk) (false, false) k st.cells).1.1 && decide (k = n)) ||
        acceptedAt n st.log) := fun n => by rw [elog]; rfl
  refine ⟨fun n x hx => ?_, fun n => ?_, fun hb x hx => ?_, fun hb n hn => ?_⟩
  · rw [check_msg] at hx
    rw [check_snd]
    exact I.used n x hx
  · rw [elog]
    show n ∈ ticketCells N st.log ↔ _
    rw [check_msg]
    exact I.cells n
  · rw [ebad] at hb
    have b0 : st.bad = false := by
      cases hs : st.bad with
      | false => rfl
      | true => rw [hs] at hb; exact nomatch hb
    have f0 : (modifyAt (checkCell h pk) (false, false) k st.cells).1.2 = false := by
      rw [b0] at hb
      exact hb
    have old : ∀ y, y ∈ hist →
        ∃ n, acceptedAt n (stepCheck h k pk st).2.log = true ∧
          (cellAt n (stepCheck h k pk st).2).msg = some y := fun y hy => by
      obtain ⟨n, h1, h2⟩ := I.seen b0 y hy
      refine ⟨n, ?_, ?_⟩
      · rw [acc, h1, Bool.or_true]
      · rw [check_msg]
        exact h2
    cases ho : opened h k pk st with
    | none =>
      rw [ho] at hx
      exact old x hx
    | some y =>
      rw [ho] at hx
      have hx' : x ∈ hist ++ [y] := hx
      rcases List.mem_append.mp hx' with mm | mm
      · exact old x mm
      · have e : x = y := List.mem_singleton.mp mm
        obtain ⟨cell, kk, hg, hr, hk⟩ := opened_some h k pk st y ho
        have fl : (checkCell h pk cell).1.2 = false := by
          rw [← modifyAt_fst (checkCell h pk) (false, false) k st.cells cell hg]
          exact f0
        have hv : verify h kk pk = true := by
          cases hv : verify h kk pk with
          | true => rfl
          | false =>
            have e2 : openPacket h kk pk = none := by
              unfold openPacket
              rw [hv]
              rfl
            rw [e2] at hk
            exact nomatch hk
        have hb1 : (modifyAt (checkCell h pk) (false, false) k st.cells).1.1 = true := by
          rw [modifyAt_fst (checkCell h pk) (false, false) k st.cells cell hg]
          unfold checkCell
          rw [hr]
          exact hv
        refine ⟨k, ?_, ?_⟩
        · rw [acc, hb1]
          show (decide (k = k) || _) = true
          rw [decide_eq_true rfl]
          rfl
        · rw [check_msg, e]
          show (look _ k st.cells).msg = some y
          rw [look_of_getAt _ k st.cells cell hg]
          exact clean_open h pk cell kk y hr hk fl
  · rw [ebad] at hb
    have b0 : st.bad = false := by
      cases hs : st.bad with
      | false => rfl
      | true => rw [hs] at hb; exact nomatch hb
    have f0 : (modifyAt (checkCell h pk) (false, false) k st.cells).1.2 = false := by
      rw [b0] at hb
      exact hb
    rw [acc] at hn
    have grow : ∀ y, y ∈ hist → y ∈ note hist (opened h k pk st) := fun y hy => by
      cases opened h k pk st with
      | none => exact hy
      | some z => exact List.mem_append_left _ hy
    cases ha : acceptedAt n st.log with
    | true =>
      obtain ⟨x, h1, h2⟩ := I.kept b0 n ha
      exact ⟨x, by rw [check_msg]; exact h1, grow x h2⟩
    | false =>
      rw [ha, Bool.or_false] at hn
      have hb1 : (modifyAt (checkCell h pk) (false, false) k st.cells).1.1 = true :=
        ((Bool.and_eq_true _ _).mp hn).1
      have ekn : k = n := of_decide_eq_true ((Bool.and_eq_true _ _).mp hn).2
      cases hg : getAt k st.cells with
      | none =>
        have e := Transfer.modifyAt_ge (checkCell h pk) (false, false) k st.cells
          (getAt_none_ge k st.cells hg)
        rw [e] at hb1
        exact nomatch hb1
      | some cell =>
        rw [modifyAt_fst (checkCell h pk) (false, false) k st.cells cell hg] at hb1 f0
        cases hr : cell.rcv with
        | none =>
          unfold checkCell at hb1
          rw [hr] at hb1
          exact nomatch hb1
        | some kk =>
          have hv : verify h kk pk = true := by
            unfold checkCell at hb1
            rw [hr] at hb1
            exact hb1
          have hk : openPacket h kk pk = some (pk.1 ^^^ outOf kk) := by
            unfold openPacket
            rw [ite_eq_left hv]
          have ho : opened h k pk st = some (pk.1 ^^^ outOf kk) := by
            unfold opened
            rw [hg]
            show (cell.rcv.bind fun k' => openPacket h k' pk) = _
            rw [hr]
            exact hk
          refine ⟨pk.1 ^^^ outOf kk, ?_, ?_⟩
          · rw [check_msg, ← ekn]
            show (look _ k st.cells).msg = _
            rw [look_of_getAt _ k st.cells cell hg]
            exact clean_open h pk cell kk _ hr hk f0
          · rw [ho]
            exact List.mem_append_right _ List.mem_cons_self

/-- A step of the sender preserves the property if the mark under the record tells the truth: it
stands for this piece exactly when the block is a control block and Alice's copy was in place. -/
theorem tk0_send (N : Nat) (ctl : BitVec d → Bool) (h : BitVec d → BitVec v) (k : Nat)
    (x : BitVec d) (st : State d v w c m) (hist : List (BitVec d)) (I : Tk0 N ctl st hist)
    (hT : ticketAt N k st.log = (ctl x && (cellAt k st).snd.isSome)) :
    Tk0 N ctl (stepSend h k x st).2 hist := by
  have elog : (stepSend h k x st).2.log =
      .inr (.sent k (modifyAt (sendCell h x) (0, 0) k st.cells).1) :: st.log := rfl
  have acc : ∀ n, acceptedAt n (stepSend h k x st).2.log = acceptedAt n st.log :=
    fun n => by rw [elog]; rfl
  have other : ∀ n, n ≠ k → cellAt n (stepSend h k x st).2 = cellAt n st := fun n hn => by
    rw [cellAt_send, ite_eq_right hn]
  have same : cellAt k (stepSend h k x st).2 = (sendCell h x (cellAt k st)).2 := by
    rw [cellAt_send, ite_eq_left rfl]
  have keepMsg : ∀ n y, (cellAt n st).msg = some y →
      (cellAt n (stepSend h k x st).2).msg = some y := fun n y hy => by
    by_cases hn : n = k
    · rw [hn, same]
      have hs : (cellAt k st).snd = none := I.used k y (hn ▸ hy)
      unfold sendCell
      rw [hs]
      exact hn ▸ hy
    · rw [other n hn]
      exact hy
  refine ⟨fun n y hy => ?_, fun n => ?_, fun hb y hy => ?_, fun hb n hn => ?_⟩
  · by_cases hn : n = k
    · rw [hn, same]
      unfold sendCell
      cases hs : (cellAt k st).snd with
      | none => exact hs
      | some _ => rfl
    · rw [other n hn] at hy ⊢
      exact I.used n y hy
  · rw [elog]
    show n ∈ (if ticketAt N k st.log = true then k :: ticketCells N st.log
      else ticketCells N st.log) ↔ _
    by_cases hn : n = k
    · rw [hn, same]
      cases hs : (cellAt k st).snd with
      | none =>
        have hT' : ticketAt N k st.log = false := by rw [hT, hs]; exact Bool.and_false _
        rw [hT']
        have e : (sendCell h x (cellAt k st)).2 = cellAt k st := by
          unfold sendCell
          rw [hs]
        rw [e]
        exact I.cells k
      | some sk =>
        have e : (sendCell h x (cellAt k st)).2.msg = some x := by
          unfold sendCell
          rw [hs]
        have nomsg : (cellAt k st).msg = none := by
          cases hm : (cellAt k st).msg with
          | none => rfl
          | some y =>
            have := I.used k y hm
            rw [hs] at this
            exact nomatch this
        have notin : k ∉ ticketCells N st.log := fun hk => by
          obtain ⟨y, hy, _⟩ := (I.cells k).mp hk
          rw [nomsg] at hy
          exact nomatch hy
        have hT' : ticketAt N k st.log = ctl x := by rw [hT, hs]; exact Bool.and_true _
        cases hc : ctl x with
        | true =>
          rw [hT', hc]
          exact ⟨fun _ => ⟨x, e, hc⟩, fun _ => List.mem_cons_self⟩
        | false =>
          rw [hT', hc]
          refine ⟨fun hk => absurd hk notin, fun ⟨y, hy, hcy⟩ => ?_⟩
          rw [e] at hy
          rw [← Option.some.inj hy, hc] at hcy
          exact nomatch hcy
    · rw [other n hn]
      have e : (n ∈ (if ticketAt N k st.log = true then k :: ticketCells N st.log
          else ticketCells N st.log)) ↔ n ∈ ticketCells N st.log := by
        split
        · exact ⟨fun hm => (List.mem_cons.mp hm).resolve_left hn, List.mem_cons_of_mem _⟩
        · exact Iff.rfl
      rw [e]
      exact I.cells n
  · obtain ⟨n, h1, h2⟩ := I.seen hb y hy
    exact ⟨n, by rw [acc]; exact h1, keepMsg n y h2⟩
  · rw [acc] at hn
    obtain ⟨y, h1, h2⟩ := I.kept hb n hn
    exact ⟨y, keepMsg n y h1, h2⟩

/-- The appearance of a piece preserves the property: nothing is sealed yet in the new piece. -/
theorem tk0_grow (N : Nat) (ctl : BitVec d → Bool) (st : State d v w c m) (ack acc : Bool)
    (ca cb : BitVec (d + v)) (rp : Option (BitVec c)) (hist : List (BitVec d))
    (I : Tk0 N ctl st hist) : Tk0 N ctl (vGrow st ack acc ca cb rp) hist := by
  have nm : (newChunk (d := d) (v := v) true ack acc ca cb).msg = none := rfl
  have msg : ∀ n, (cellAt n (vGrow st ack acc ca cb rp)).msg = (cellAt n st).msg :=
    fun n => look_snoc_msg _ nm n st.cells
  refine ⟨fun n x hx => ?_, fun n => ?_, fun hb x hx => ?_, fun hb n hn => ?_⟩
  · rw [msg] at hx
    have hs := I.used n x hx
    have lt : n < st.cells.length := by
      refine look_lt (⟨none, none, none⟩ : Cell d v) n st.cells (fun e => ?_)
      have e' : (cellAt n st).msg = none := by
        show (look _ n st.cells).msg = none
        rw [e]
      rw [e'] at hx
      exact nomatch hx
    show (look _ n (st.cells ++ [newChunk true ack acc ca cb])).snd = none
    rw [look_append _ n _ _ lt]
    exact hs
  · show n ∈ ticketCells N st.log ↔ _
    rw [msg]
    exact I.cells n
  · obtain ⟨n, h1, h2⟩ := I.seen hb x hx
    exact ⟨n, h1, by rw [msg]; exact h2⟩
  · obtain ⟨x, h1, h2⟩ := I.kept hb n hn
    exact ⟨x, by rw [msg]; exact h1, h2⟩

end Sealed

/-! ## The game with a strategy with marks: the ticket -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- The ledger forbids Alice a step under piece `n`: the piece exists, but its key has not been
supplied to the device. Under this condition the game skips the sending (`Carry.veilG`, step
`send`). -/
def Forbidden (s : Sys) (n : Nat) : Prop := (!holdsA s n && aliceSends toBob s n) = true

/-- The mark of a control block stands first in the log only if the ledger forbade sending under
its piece and the sending did not take place. -/
def Stale (N : Nat) (s : Sys) (log : List (Event d v w c m)) : Prop :=
  ∀ k q b rest, log = .inr (.checked k q b) :: rest → k = N + 1 → Forbidden s q.1.toNat

theorem stale_nil (N : Nat) (s : Sys) : Stale N s ([] : List (Event d v w c m)) :=
  fun _ _ _ _ e _ => nomatch e

theorem stale_sent (N : Nat) (s : Sys) (n : Nat) (pk : Packet d v)
    (log : List (Event d v w c m)) : Stale N s (.inr (.sent n pk) :: log) :=
  fun _ _ _ _ e _ => by cases e

theorem stale_checked (N : Nat) (s : Sys) (k0 : Nat) (q0 : Packet d v) (b0 : Bool)
    (log : List (Event d v w c m)) (hk0 : k0 ≠ N + 1) :
    Stale N s (.inr (.checked k0 q0 b0) :: log) :=
  fun _ _ _ _ e hk => by
    cases e
    exact absurd hk hk0

theorem holds_eq (s s' : Sys) (n : Nat) (hiff : Held s' n ↔ Held s n) :
    holdsA s' n = holdsA s n :=
  Bool.eq_iff_iff.mpr (by rw [holdsA_iff, holdsA_iff]; exact hiff)

/-- The prohibition of the ledger persists as long as the supplied keys and the list of attempts
do not change. -/
theorem stale_step (N : Nat) (s s' : Sys) (log : List (Event d v w c m))
    (hh : ∀ n, holdsA s' n = holdsA s n) (ht : s'.tries = s.tries) (I : Stale N s log) :
    Stale N s' log :=
  fun k q b rest e hk => by
    have f := I k q b rest e hk
    have ea : aliceSends toBob s' q.1.toNat = aliceSends toBob s q.1.toNat := by
      unfold aliceSends
      rw [ht]
    show (!holdsA s' q.1.toNat && aliceSends toBob s' q.1.toNat) = true
    rw [hh, ea]
    exact f

/-- Under a mark that stands first, sending is forbidden; hence, if sending under a piece is not
forbidden, there is no mark for it under the next record. -/
theorem ticketAt_stale (N : Nat) (s : Sys) (n : Nat) (log : List (Event d v w c m))
    (I : Stale N s log) (hn : ¬Forbidden s n) : ticketAt N n log = false := by
  cases log with
  | nil => rfl
  | cons ev rest =>
    cases ev with
    | inl t => rfl
    | inr o =>
      cases o with
      | sent k pk => rfl
      | checked k q b =>
        show (decide (k = N + 1) && decide (q.1.toNat = n) &&
          (look (false, false) n (flags rest)).1) = false
        by_cases hk : k = N + 1
        · by_cases hq : q.1.toNat = n
          · exact absurd (hq ▸ I k q b rest rfl hk) hn
          · rw [decide_eq_false hq, Bool.and_false, Bool.false_and]
        · rw [decide_eq_false hk, Bool.false_and, Bool.false_and]

theorem aliceSends_lt (s : Sys) (n : Nat) (h : aliceSends toBob s n = true) :
    n < s.tries.length := by
  unfold aliceSends at h
  cases hg : getAt n s.tries with
  | none =>
    rw [hg] at h
    exact nomatch h
  | some i => exact getAt_lt n s.tries i hg

theorem feed_some {α β : Type} (x : α) (f : α → β) (g : β) : feed (some x) f g = f x := rfl

theorem feed_none {α β : Type} (f : α → β) (g : β) : feed (none : Option α) f g = g := rfl

/-- Three properties together: the log is consistent with the ledger (`Rule.Good`), with what is
sealed and opened (`Tk0`), and the mark of a control block does not stand first without a
prohibition (`Stale`). -/
def All (p N R : Nat) (ctl : BitVec d → Bool) (r : Nat) (s : Sys) (st : State d v w c m)
    (hist : List (BitVec d)) : Prop :=
  Good p N R r s st ∧ Tk0 N ctl st hist ∧ Stale N s st.log

theorem all_start (p N R r : Nat) (ctl : BitVec d → Bool) (hr : r ≤ R) :
    All p N R ctl r (init p) (State.start : State d v w c m) [] :=
  ⟨good_start p N R r hr, tk0_start N ctl, stale_nil N _⟩

/-- `Rule.annot_sub` for the three properties together. Conditions beyond the previous ones: the
block of the stream with number `j` is a control block exactly when `tk j` (`link`), and the
numbers of the control blocks lie inside the stream (`tkIn`). -/
theorem annot_tk (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p N R : Nat) (hw : p + 2 * R ≤ 2^d)
    (tk : Nat → Bool) (ctl : BitVec d → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    (La Lb Lc : LeafPay d v w c m) (Ca Cb Cc : Cont K d v w c m)
    (hL : ∀ r e s air lost g st hist, All p N R ctl r s st hist →
      La e s air lost g st hist ≤ Lb e s air lost g st hist + Lc e s air lost g st hist)
    (hC : ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g st hist
        (next : VPlan d v w c m e r q) pool fl,
      Ca e stop k s mm air lost g st hist next pool fl ≤
        Cb e stop k s mm air lost g st hist next pool fl +
          Cc e stop k s mm air lost g st hist next pool fl)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Reserved N P → ∀ (s : Sys) (mm : Memo)
      (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
      (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m),
      All p N R ctl r s st hist →
      veilG hash h codes La Ca k s mm air lost g st hist (annotate N tk P) pool fl ≤
        veilG hash h codes Lb Cb k s mm air lost g st hist (annotate N tk P) pool fl +
          veilG hash h codes Lc Cc k s mm air lost g st hist (annotate N tk P) pool fl
  | _, r, _, .done, _, s, _, air, lost, g, st, hist, _, _, hA => by
    simp only [annotate, veilG]
    exact hL r _ s air lost g st hist hA
  | _, _, _, .send n j next, res, s, mm, air, lost, g, st, hist, pool, fl, hA => by
    rw [annotate]
    cases htk : tk j with
    | true =>
      simp only [veilG]
      have G1 := good_check p N R _ h (N+1) (slotWord n, 0) (Nat.succ_ne_self N) s st hA.1
      have T1 := tk0_check N ctl h (N+1) (slotWord n, 0) st hist hA.2.1
      cases hc : codes[j]? with
      | none =>
        have lt := tkIn j htk
        have := List.getElem?_eq_none_iff.mp hc
        omega
      | some x =>
        rw [feed_some, feed_some, feed_some]
        have bound : ∀ i, i < st.cells.length → i < 2^d := fun i hi => by
          have f := hA.1.fits
          omega
        split
        · rename_i hf
          have lt : n < 2^d := by
            have l1 := aliceSends_lt s n ((Bool.and_eq_true _ _).mp hf).2
            rw [← hA.1.cells] at l1
            exact bound n l1
          refine annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k
            (next (0, 0)) (res _) s mm air lost g _ _ pool fl ⟨G1, T1, ?_⟩
          intro k' q b rest e hk
          cases e
          show Forbidden s (slotWord (d := d) n).toNat
          rw [slotWord_toNat n lt]
          exact hf
        · refine annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k _
            (res _) s mm air lost g _ _ pool fl
            ⟨good_send p N R _ h n x s _ G1, tk0_send N ctl h n x _ _ T1 ?_,
              stale_sent N s n _ _⟩
          have ec : ctl x = true := by rw [link j x hc, htk]
          have es : (cellAt n (stepCheck h (N+1) (slotWord n, 0) st).2).snd = (cellAt n st).snd :=
            check_snd h (N+1) (slotWord n, 0) st n
          have ef : (look (false, false) n (flags st.log)).1 = (cellAt n st).snd.isSome := by
            rw [← hA.1.inv, look_map_snd]
            rfl
          show (decide (N + 1 = N + 1) && decide ((slotWord (d := d) n).toNat = n) &&
            (look (false, false) n (flags st.log)).1) = _
          rw [ec, es, ef, decide_eq_true rfl, Bool.true_and, Bool.true_and]
          cases hs : (cellAt n st).snd with
          | none => exact Bool.and_false _
          | some sk =>
            have lt : n < st.cells.length := by
              refine look_lt (⟨none, none, none⟩ : Cell d v) n st.cells (fun e => ?_)
              have e' : (cellAt n st).snd = none := by
                show (look _ n st.cells).snd = none
                rw [e]
              rw [e'] at hs
              exact nomatch hs
            rw [slotWord_toNat n (bound n lt), decide_eq_true rfl]
            rfl
    | false =>
      simp only [veilG]
      cases hc : codes[j]? with
      | none =>
        rw [feed_none, feed_none, feed_none]
        exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k
          (next (0, 0)) (res _) s mm air lost g st hist pool fl hA
      | some x =>
        rw [feed_some, feed_some, feed_some]
        split
        · exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k
            (next (0, 0)) (res _) s mm air lost g st hist pool fl hA
        · rename_i hnf
          refine annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k _
            (res _) s mm air lost g _ hist pool fl
            ⟨good_send p N R _ h n x s st hA.1, tk0_send N ctl h n x st hist hA.2.1 ?_,
              stale_sent N s n _ _⟩
          have ec : ctl x = false := by rw [link j x hc, htk]
          rw [ticketAt_stale N s n st.log hA.2.2 hnf, ec]
          rfl
  | _, _, _, .deliver n pk next, res, s, mm, air, lost, g, st, hist, pool, fl, hA => by
    simp only [annotate, veilG]
    exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k _ (res.2 _)
      s mm air lost g _ _ pool fl
      ⟨good_check p N R _ h n pk res.1.1 s st hA.1, tk0_check N ctl h n pk st hist hA.2.1,
        stale_checked N s n pk _ st.log res.1.2⟩
  | _, _, _, .start i taps next refused, res, s, mm, air, lost, g, st, hist, pool, fl, hA => by
    simp only [annotate, veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k _
        (res.1 _ _) s mm (i :: air) lost g st hist _ _ hA
    · exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k refused
        res.2 s mm air lost g st hist pool fl hA
  | _, _, _, .land i edits tagEdits echo next absent, res, s, mm, air, lost, g, st, hist, pool,
      fl, hA => by
    simp only [annotate, veilG]
    split
    · rename_i hair
      have sp : look Slot.off i s.alice.masks = .spare :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hair).2
      refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k _
        (res.1 _ _) _ _ _ _ _ _ _ _ _
        ⟨good_land p N R _ hw h i _ _ _ _ _ _ s st hA.1 sp,
          tk0_check N ctl h N _ _ hist (tk0_grow N ctl st _ _ _ _ _ hist hA.2.1),
          stale_checked N _ N _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self N))⟩
    · exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k absent
        res.2 s mm air lost g st hist pool fl hA
  | _, _, _, .early i z next, res, s, mm, air, lost, g, st, hist, pool, fl, hA => by
    simp only [annotate, veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k next res s
          mm air (i :: lost) g st hist pool fl hA)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist (annotate N tk next) pool fl
      · exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k next
          res s mm air (i :: lost) g st hist pool fl hA
    · exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k next res
        s mm air lost g st hist pool fl hA
  | _, _, _, .confirm i next, res, s, mm, air, lost, g, st, hist, pool, fl, hA => by
    simp only [annotate, veilG]
    refine feed_le_add _ _ _ _ _ _ _ (fun ok => ?_)
      (annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k (next false)
        (res false) s mm air lost g st hist pool fl hA)
    cases hg : gives s i ok with
    | true =>
      simp only [veilG]
      exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k
        (next true) (res true) _ mm air lost _ _ _ pool fl
        ⟨good_conf p N R _ hw h i ok s st hA.1 hg, tk0_check N ctl h N _ st hist hA.2.1,
          stale_checked N _ N _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self N))⟩
    | false =>
      refine annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k
        (next false) (res false) _ mm air lost _ st hist pool fl
        ⟨good_noconf p N R _ i ok s st hA.1 hg, hA.2.1,
          stale_step N s _ st.log (fun n => holds_eq s _ n ?_) (tries_confirm s i ok) hA.2.2⟩
      rw [held_confirm p s hA.1.kept, hg]
      exact ⟨fun hh => hh.elim id (fun h' => Bool.noConfusion h'.1), Or.inl⟩
  | _, _, _, .restartA next, res, s, mm, air, lost, g, st, hist, pool, fl, hA => by
    simp only [annotate, veilG]
    exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k next res _
      mm air air g st hist pool fl
      ⟨good_restartA p N R _ s st hA.1, hA.2.1,
        stale_step N s _ st.log (fun n => holds_eq s _ n (held_restartA s n)) rfl hA.2.2⟩
  | _, _, _, .restartB next, res, s, mm, air, lost, g, st, hist, pool, fl, hA => by
    simp only [annotate, veilG]
    exact annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k next res _
      mm air lost g st hist pool fl ⟨good_restartB hA.1, hA.2.1, hA.2.2⟩
  | _, _, _, .solo i key tg next, res, s, mm, air, lost, g, st, hist, pool, fl, hA => by
    simp only [annotate, veilG]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist (annotate N tk next) pool fl)
      (fun rest => annot_tk hash h codes p N R hw tk ctl link tkIn La Lb Lc Ca Cb Cc hL hC k
        next res _ mm air lost g st hist rest fl
        ⟨good_stray p N R _ i s st hA.1, hA.2.1,
          stale_step N s _ st.log (fun _ => rfl) rfl hA.2.2⟩)

/-- Payoffs of leaves that are equal at all leaves with the three properties give equal counts of
the game with a strategy with marks. -/
theorem annot_tk_inv (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p N R : Nat) (hw : p + 2 * R ≤ 2^d)
    (tk : Nat → Bool) (ctl : BitVec d → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    (La Lb : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hL : ∀ r e s air lost g st hist, All p N R ctl r s st hist →
      La e s air lost g st hist = Lb e s air lost g st hist)
    (k : K) {e r q : Nat} (P : VPlan d v w c m e r q) (res : Reserved N P) (s : Sys)
    (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (hA : All p N R ctl r s st hist) :
    veilG hash h codes La Cf k s mm air lost g st hist (annotate N tk P) pool fl =
      veilG hash h codes Lb Cf k s mm air lost g st hist (annotate N tk P) pool fl := by
  have ab := annot_tk hash h codes p N R hw tk ctl link tkIn La Lb noLeaf Cf Cf noCont
    (fun r e s air lost g st hist hi => Nat.le_of_eq (hL r e s air lost g st hist hi))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _) k P res s mm air lost g st hist pool
    fl hA
  have ba := annot_tk hash h codes p N R hw tk ctl link tkIn Lb La noLeaf Cf Cf noCont
    (fun r e s air lost g st hist hi => Nat.le_of_eq (hL r e s air lost g st hist hi).symm)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _) k P res s mm air lost g st hist pool
    fl hA
  rw [veilG_none, Nat.add_zero] at ab ba
  exact Nat.le_antisymm ab ba

end Game

/-! ## The device rule: Bob opened the ticket -/

section DeviceTicket

variable {K KD : Type} {d v w c m : Nat}

theorem ticketAt_strip (N n : Nat) : ∀ log : List (Event d v w c m),
    ticketAt N n (log.map stripEv) = ticketAt N n log
  | [] => rfl
  | .inl _ :: _ => rfl
  | .inr (.sent _ _) :: _ => rfl
  | .inr (.checked k q _) :: log => by
    show (decide (k = N + 1) && decide (q.1.toNat = n) &&
      (look (false, false) n (flags (log.map stripEv))).1) = _
    rw [flags_strip]
    rfl

theorem ticketCells_strip (N : Nat) : ∀ log : List (Event d v w c m),
    ticketCells N (log.map stripEv) = ticketCells N log
  | [] => rfl
  | .inl _ :: log => ticketCells_strip N log
  | .inr (.checked _ _ _) :: log => ticketCells_strip N log
  | .inr (.sent n _) :: log => by
    show (if ticketAt N n (log.map stripEv) = true then n :: ticketCells N (log.map stripEv)
      else ticketCells N (log.map stripEv)) = _
    rw [ticketAt_strip, ticketCells_strip N log]
    rfl

theorem acceptedAt_strip (n : Nat) : ∀ log : List (Event d v w c m),
    acceptedAt n (log.map stripEv) = acceptedAt n log
  | [] => rfl
  | .inl _ :: log => acceptedAt_strip n log
  | .inr (.sent _ _) :: log => acceptedAt_strip n log
  | .inr (.checked k _ b) :: log => by
    show ((b && decide (k = n)) || acceptedAt n (log.map stripEv)) = _
    rw [acceptedAt_strip n log]
    rfl

/-- As long as there was no forgery, the log says "the receiver accepted a packet under a piece of
a control block" exactly when the receiver's history contains a control block. -/
theorem seen_eq (N : Nat) (ctl : BitVec d → Bool) (st : State d v w c m)
    (hist : List (BitVec d)) (I : Tk0 N ctl st hist) (hb : st.bad = false) :
    ticketSeen N (strip st).log = hist.any ctl := by
  have e1 : ticketCells N (strip st).log = ticketCells N st.log := ticketCells_strip N st.log
  have e2 : ∀ n, acceptedAt n (strip st).log = acceptedAt n st.log :=
    fun n => acceptedAt_strip n st.log
  apply Bool.eq_iff_iff.mpr
  unfold ticketSeen
  rw [List.any_eq_true, List.any_eq_true, e1]
  constructor
  · rintro ⟨n, hn, ha⟩
    rw [e2] at ha
    obtain ⟨x, hx, hc⟩ := (I.cells n).mp hn
    obtain ⟨y, hy, hh⟩ := I.kept hb n ha
    have e : x = y := Option.some.inj (hx.symm.trans hy)
    exact ⟨y, hh, e ▸ hc⟩
  · rintro ⟨x, hx, hc⟩
    obtain ⟨n, ha, hm⟩ := I.seen hb x hx
    exact ⟨n, (I.cells n).mpr ⟨x, hm, hc⟩, by rw [e2]; exact ha⟩

/-- The rule of choice by the log for a rollover by ticket: if the receiver accepted a packet
under a piece under which Alice sealed a control block, take `t` pieces with the smallest bench
names among those whose keys Alice's device holds unused (`Transfer.benchList`); otherwise
nothing. -/
def selTicket (p N t : Nat) (log : List (Event d v w c m)) : List Nat :=
  if ticketSeen N log = true ∧ t ≤ (benchList p N log).length then (benchList p N log).take t
  else []

/-- The pieces that Alice's device names for the next session: the `t` smallest by name among
those whose keys it holds unused, if there are enough of them. -/
def heldRule (p t : Nat) (s : Sys) (st : State d v w c m) : List Nat :=
  if t ≤ (deviceList p s st).length then (deviceList p s st).take t else []

theorem heldRule_held (p t : Nat) (s : Sys) (st : State d v w c m) (n : Nat)
    (hn : n ∈ heldRule p t s st) : holdsA s n = true := by
  unfold heldRule at hn
  split at hn
  · have hk := (benchOrder_mem _ _ _ n (List.mem_of_mem_take hn)).2
    exact ((Bool.and_eq_true _ _).mp hk).2
  · exact nomatch hn

theorem selTicket_ok (p N t R : Nat) (log : List (Event d v w c m))
    (hR : (flags log).length ≤ R) :
    selTicket p N t log = [] ∨ OkSel (List.range R) t (selTicket p N t log) := by
  unfold selTicket
  split
  · rename_i hc
    right
    refine ⟨(benchOrder_nodup _ _ _).sublist (List.take_sublist _ _), ?_, fun n hn => ?_⟩
    · rw [List.length_take]
      exact Nat.min_eq_left hc.2
    · exact List.mem_range.mpr (Nat.lt_of_lt_of_le
        (benchOrder_mem _ _ _ n (List.mem_of_mem_take hn)).1 hR)
  · left
    rfl

/-- The payoff of a leaf of the two sessions with a rollover by ticket, as the devices see it.
The second session starts if the receiver opened a control block (its history contains a text
for which `ctl`), the list of pieces of Alice's device is valid, and both copies of each named
piece are in place; then the payoff is `G` of the log of the first session and the pad parts.
Otherwise it is `R` of the log. -/
def ticketLeaf (ctl : BitVec d → Bool) (NS : List Nat) (p t : Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) : LeafPay d v w c m :=
  fun e s _ _ _ st hist =>
    (if hist.any ctl = true ∧ OkSel NS t (heldRule p t s st) then
      feed (takePads (heldRule p t s st) st) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e

/-- The payoff `B` at leaves where a forgery of data occurred (the receiver accepted a packet,
and Alice sealed nothing under this piece or sealed a different text), and `L` in the rest. -/
def badLeaf (B L : LeafPay d v w c m) : LeafPay d v w c m :=
  fun e s air lost g st hist =>
    if st.bad then B e s air lost g st hist else L e s air lost g st hist

/-- At a leaf with the three properties and without forgery, the payoff with the rule that reads
the log equals the payoff as the devices see it. -/
theorem leaf_eq_tk (ctl : BitVec d → Bool) (NS : List Nat) (p N R r t : Nat) (ht : 0 < t)
    (G : List (Event d v w c m) → List (BitVec d) → Nat)
    (Rf : List (Event d v w c m) → Nat) (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (hA : All p N R ctl r s st hist)
    (hb : st.bad = false) :
    chainLeaf NS t (selTicket p N t) G Rf e s air lost g st hist =
      ticketLeaf ctl NS p t G Rf e s air lost g st hist := by
  have es : ticketSeen N (strip st).log = hist.any ctl := seen_eq N ctl st hist hA.2.1 hb
  have eb : benchList p N (strip st).log = deviceList p s st := benchList_eq p N R r s st hA.1
  show (if OkSel NS t (selTicket p N t (strip st).log) then
      feed (takeKeys (selTicket p N t (strip st).log) s st) (G (strip st).log)
        (Rf (strip st).log)
    else Rf (strip st).log) * _ =
    (if hist.any ctl = true ∧ OkSel NS t (heldRule p t s st) then
      feed (takePads (heldRule p t s st) st) (G (strip st).log) (Rf (strip st).log)
    else Rf (strip st).log) * _
  cases ha : hist.any ctl with
  | false =>
    have e0 : selTicket p N t (strip st).log = [] := by
      unfold selTicket
      rw [es, ha]
      exact ite_eq_right (fun hc => Bool.noConfusion hc.1)
    have no : ¬OkSel NS t ([] : List Nat) := fun hok => by
      have hl : ([] : List Nat).length = t := hok.2.1
      have h0 : 0 = t := hl
      omega
    rw [e0, ite_eq_right no, ite_eq_right (fun hc => Bool.noConfusion hc.1)]
  | true =>
    have e1 : selTicket p N t (strip st).log = heldRule p t s st := by
      unfold selTicket heldRule
      rw [es, ha, eb]
      by_cases hl : t ≤ (deviceList p s st).length
      · rw [ite_eq_left ⟨rfl, hl⟩, ite_eq_left hl]
      · rw [ite_eq_right (fun hc => hl hc.2), ite_eq_right hl]
    rw [e1, takeKeys_held s st _ (fun n hn => heldRule_held p t s st n hn)]
    by_cases ho : OkSel NS t (heldRule p t s st)
    · rw [ite_eq_left ho, ite_eq_left ⟨rfl, ho⟩]
    · rw [ite_eq_right ho, ite_eq_right (fun hc => ho hc.2)]

/-- The count of the two-session game with a strategy with marks does not change if, under the
provisos on forgery and on the divergence of copies, the rule that reads the log is replaced by
the payoff as the devices see it. -/
theorem chainCount_ticket (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (NS : List Nat) (p N R t : Nat) (ht : 0 < t) (hw : p + 2 * R ≤ 2^d) (tk : Nat → Bool)
    (ctl : BitVec d → Bool) (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    (A B : KD → LeafPay d v w c m) (G : List (Event d v w c m) → List (BitVec d) → Nat)
    (Rf : List (Event d v w c m) → Nat) (Nn : Nat) (C : KD → Nat → Cont K d v w c m)
    {e r q : Nat} (hr : r ≤ R) (P : VPlan d v w c m e r q) (res : Reserved N P) :
    chainCount dkeys dhash keys hash codes NS
        (fun kd => badLeaf (B kd) (splitLeaf (A kd) (chainLeaf NS t (selTicket p N t) G Rf)))
        Nn C p (annotate N tk P) =
      chainCount dkeys dhash keys hash codes NS
        (fun kd => badLeaf (B kd) (splitLeaf (A kd) (ticketLeaf ctl NS p t G Rf))) Nn C p
        (annotate N tk P) := by
  unfold chainCount stageSum
  refine mass_congr _ (fun kd => mass_congr _ (fun k => cellsSum_congr _ _ (fun pool => ?_)))
  refine annot_tk_inv hash (dhash kd) codes p N R hw tk ctl link tkIn _ _ _
    (fun r' e' s air lost g st hist hA => ?_) k P res (init p) [] [] [] Watch.start
    State.start [] pool (fun _ => none) (all_start p N R r ctl hr)
  show (if st.bad then _ else (if Agree.splitV st then _ else _)) =
    if st.bad then _ else (if Agree.splitV st then _ else _)
  cases hb : st.bad with
  | true => rfl
  | false =>
    show (if Agree.splitV st then _ else _) = if Agree.splitV st then _ else _
    rw [leaf_eq_tk ctl NS p N R r' t ht G Rf e' s air lost g st hist hA hb]

end DeviceTicket

/-! ## Forgery of data in fractions -/

section Forgery

variable {K KD : Type} {d v w c m : Nat}

/-- `Chain.split_gap` for any verdict `H` on the state and the history: two games whose payoffs
at leaves coincide at all leaves where `H` did not fire. The count of the first is at most the
count of the second plus `N` times the count of the stopped game `Veil.veilX` with the verdict
`H`. The condition: the payoff of a leaf of the first game is at most `N` times the number of
variants of the remaining sends. -/
theorem verdict_gap (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (ns : List Nat) (H : State d v w c m → List (BitVec d) → Bool)
    (La Lb : KD → LeafPay d v w c m) (N : Nat)
    (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q)
    (same : ∀ kd e s air lost g st hist, H st hist = false →
      La kd e s air lost g st hist = Lb kd e s air lost g st hist)
    (ba : ∀ kd e s air lost g st hist,
      La kd e s air lost g st hist ≤ N * (veilSize (((d + v) + c) + (w + w)) w m)^e) :
    chainCount dkeys dhash keys hash codes ns La N C p P ≤
      chainCount dkeys dhash keys hash codes ns Lb N C p P +
        N * mass dkeys (fun kd => veilSum keys hash (dhash kd) codes H p P) := by
  unfold chainCount stageSum veilSum veilGame
  rw [← mass_scale_left, ← mass_add]
  refine mass_mono _ (fun kd => ?_)
  rw [← mass_scale_left, ← mass_add]
  refine mass_mono _ (fun k => ?_)
  rw [← Confirm.Loss.cellsSum_scale_left, ← Confirm.Loss.cellsSum_add]
  refine Confirm.Loss.cellsSum_mono _ _ (fun pool => ?_)
  have s1 := veilG_sub hash (dhash kd) codes (La kd) (Lb kd) (leafX N (onHist H))
    (afterMark (afters ns codes.length (sumCont (List.range N) (C kd))))
    (afterMark (afters ns codes.length (sumCont (List.range N) (C kd)))) noCont
    (fun e s air lost g st hist => by
      cases hsp : H st hist with
      | false =>
        rw [same kd e s air lost g st hist hsp]
        exact Nat.le_add_right _ _
      | true =>
        show _ ≤ _ + N * ((if H st hist then 1 else 0) * _)
        rw [hsp]
        show _ ≤ _ + N * (1 * _)
        rw [Nat.one_mul]
        exact Nat.le_trans (ba kd e s air lost g st hist) (Nat.le_add_left _ _))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_add_right _ _) k P (init p) [] [] []
    Watch.start State.start [] pool (fun _ => none)
  have s2 := veilG_sub hash (dhash kd) codes (leafX N (onHist H))
    (leafX N (onHist H)) noLeaf (noCont (K := K)) (stopX N (onHist H)) noCont
    (fun _ _ _ _ _ _ _ => Nat.le_add_right _ _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _) k P (init p) [] [] []
    Watch.start State.start [] pool (fun _ => none)
  rw [veilG_none, Nat.add_zero, veilG_stop] at s2
  exact Nat.le_trans s1 (Nat.add_le_add_left s2 _)

/-- The bad outcome in the game with reading in flight, in fractions. The count of variants in which
the game `Veil.veilX` ends with a bad outcome (including forgery of data) or an early answer
matched, multiplied by `keys.length · 2^L · 2^c · dkeys.length`, is at most
`r · bound · keys.length · 2^L · 2^c + 4r · (keys.length + 2^L · share) · 2^c · dkeys.length +
q · keys.length · 2^L · dkeys.length`, multiplied by the number of all variants. That is, the
fraction of such variants is at most `r · bound / dkeys.length + 4r · (1 / 2^L + share /
keys.length) + q / 2^c`, where `L = d+v+c+2w`. The conditions are as in `Conceal.veil_bad_bound`.
-/
theorem veil_bad_fraction {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (codes : List (BitVec d)) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q)
    (inc : P.Incomplete) :
    keys.length * 2^(((d + v) + c) + (w + w)) * 2^c * dkeys.length *
        mass dkeys (fun kd => veilSum keys hash (dhash kd) codes badH p P) ≤
      (r * bound * (keys.length * 2^(((d + v) + c) + (w + w))) * 2^c +
          4 * r * (keys.length + 2^(((d + v) + c) + (w + w)) * share) * 2^c * dkeys.length +
          q * (keys.length * 2^(((d + v) + c) + (w + w))) * dkeys.length) *
        (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
          (veilSize (((d + v) + c) + (w + w)) w m)^e))) := by
  cases keys with
  | nil =>
    show 0 * 2^(((d + v) + c) + (w + w)) * 2^c * dkeys.length * _ ≤ _
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _
  | cons k0 ks =>
    have bound' := veil_bad_bound xu axu big codes p P inc
    have res := cancel_arith _ _ _ _ 0 _ _ _ _
      (Nat.le_trans bound' (Nat.le_add_left _ _))
      (badTol_closed (k0 :: ks) share bound dkeys.length d v w c m p e r q)
      (scale_pos _ _ _ _ _ _ _ _ (Nat.succ_pos _))
    rw [Nat.mul_zero, Nat.zero_add] at res
    exact res

/-- Profile arithmetic for the bad outcome: for `4 · W ≤ T` the coefficient is at most `(6r + q)`
times the common factor, and the factor cancels. -/
theorem frac6 (S W T b kl dl c2 share bound r q X Tot : Nat) (hk : kl = S * W)
    (hd : dl = b * W) (hc : W = c2) (hsh : S = share) (hb : b = bound) (hT : 4 * W ≤ T)
    (pos : 0 < S * W * T * (b * W))
    (h : kl * T * c2 * dl * X ≤
      (r * bound * (kl * T) * c2 + 4 * r * (kl + T * share) * c2 * dl +
        q * (kl * T) * dl) * Tot) :
    c2 * X ≤ (6 * r + q) * Tot := by
  subst hk hd hc hsh hb
  have small : r * (S * W * (b * W)) * (4 * W) ≤ r * (S * W * (b * W)) * T :=
    Nat.mul_le_mul_left _ hT
  have s1 : r * (S * W * (b * W)) * (4 * W) = 4 * (r * (S * W * W * (b * W))) := by ac_rfl
  have s2 : r * (S * W * (b * W)) * T = r * (S * W * T * (b * W)) := by ac_rfl
  have c1 : r * b * (S * W * T) * W + 4 * r * (S * W + T * S) * W * (b * W) +
        q * (S * W * T) * (b * W) =
      r * (S * W * T * (b * W)) +
        (4 * (r * (S * W * W * (b * W))) + 4 * (r * (S * W * T * (b * W)))) +
        q * (S * W * T * (b * W)) := by
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have c2' : (6 * r + q) * (S * W * T * (b * W)) =
      6 * (r * (S * W * T * (b * W))) + q * (S * W * T * (b * W)) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have coef : r * b * (S * W * T) * W + 4 * r * (S * W + T * S) * W * (b * W) +
        q * (S * W * T) * (b * W) ≤ (6 * r + q) * (S * W * T * (b * W)) := by
    rw [c1, c2']
    rw [s1, s2] at small
    omega
  have h2 := Nat.le_trans h (Nat.mul_le_mul_right Tot coef)
  have e0 : S * W * T * W * (b * W) * X = S * W * T * (b * W) * (W * X) := by ac_rfl
  have e2 : (6 * r + q) * (S * W * T * (b * W)) * Tot =
      S * W * T * (b * W) * ((6 * r + q) * Tot) := by ac_rfl
  rw [e0, e2] at h2
  exact Nat.le_of_mul_le_mul_left h2 pos

variable {s : Nat}

/-- The bad outcome for the Toeplitz profile with equal tag lengths, in fractions. A block of
`s + 1` bytes; the data tag, the round tag and the confirmation string have `w + 1` bits each;
the keys of the data tag hash and of the round hash and the `p` common masks are uniform and
unknown to the adversary. For any stream and any strategy that in each sending reads at most `m`
channels out of `m + 1`: the number of variants in which the game `Veil.veilX` ends with a bad
outcome (the receiver accepted an adversary's own sending, or a data packet that Alice did
not seal under this piece) or an early answer matched, multiplied by `2^(w+1)`, is at most
`(6r + q)` times the number of all variants. That is, the fraction of such variants is at most
`(6r + q) / 2^(w+1)`; for `IC-PILOT-3` this is `(6r + q) / 2^64`. This is a bound for the model;
`r` and `q` are the bounds of the strategy in the model. -/
theorem toeplitz_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) :
    2^(w+1) * mass (pubDataKeys s (w+1)) (fun kd =>
        veilSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes
          badH p P) ≤
      (6 * r + q) * stageTotal s w m p e :=
  frac6 (2^(pubBits s (w+1) w (w+1))) (2^(w+1))
    (2^(((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1)))) (2^(8 * s + 7)) _ _ _ _ _ r q _ _
    (pubKeys_split s w) (pubDataKeys_split s w) rfl rfl rfl
    (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 16)) (wide s w))
    (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
    (veil_bad_fraction (Toeplitz.exact_xu (w+1) (pubBits s (w+1) w (w+1)))
      (Toeplitz.axu (w+1) (8 * s + 7))
      (by rw [Toeplitz.lists_length, Nat.pow_add]; exact Nat.le_refl _) codes p P inc)

end Forgery

/-! ## The two-session theorem with a rollover by ticket -/

section Final

variable {m m2 : Nat}

/-- Arithmetic of the theorem on rollover by ticket: two provisos on forgery, one per world, on
top of the bound for the two-session game. -/
theorem ticket_arith (W Y0 X0 X1 Y1 N b0 b1 c1 k ST : Nat) (g0 : Y0 ≤ X0 + N * b0)
    (ch : W * X0 ≤ W * X1 + c1 * (N * ST)) (g1 : X1 ≤ Y1 + N * b1) (h0 : W * b0 ≤ k * ST)
    (h1 : W * b1 ≤ k * ST) : W * Y0 ≤ W * Y1 + (c1 + 2 * k) * (N * ST) := by
  have m0 := Nat.mul_le_mul_left W g0
  have m1 := Nat.mul_le_mul_left W g1
  have n0 := Nat.mul_le_mul_left N h0
  have n1 := Nat.mul_le_mul_left N h1
  have e0 : W * (X0 + N * b0) = W * X0 + N * (W * b0) := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  have e1 : W * (Y1 + N * b1) = W * Y1 + N * (W * b1) := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  have e2 : N * (k * ST) = k * (N * ST) := Nat.mul_left_comm _ _ _
  have e3 : (c1 + 2 * k) * (N * ST) = c1 * (N * ST) + (k * (N * ST) + k * (N * ST)) := by
    rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
  rw [e0] at m0
  rw [e1] at m1
  rw [e2] at n0 n1
  rw [e3]
  omega

/-- The two-session theorem with a rollover by ticket for the Toeplitz profile with a block of
`s + 1` bytes and a tag of `w + 1` bits.

The game. The first session is `Carry.veilG` on a stream `codes0` or `codes1` of the same length.
The stream contains control blocks: the block with number `j` is a control block (`ctl`) exactly
when `tk j`. The ticket is a control block that Alice seals under one of her pieces, like any data
block; the adversary brings it to the receiver, like any packet. When, and under which piece,
Alice seals the ticket and what she does afterwards is decided by the strategy: the theorem holds
for any of them.

A leaf of the strategy is the end of the first session, and the payoff at it is the one the
devices see (`ticketLeaf`). If the receiver opened a control block (its history of opened texts
contains a block for which `ctl`), Alice's device names `t` pieces with the smallest bench names
among those whose keys it holds unused (`heldRule`: the key is supplied by its ledger, and it
sealed nothing under the piece), and, if both copies of each of them are in place, the second
session starts, with a secret cut from their pad parts by the bench layout. Otherwise there is no
second session. At leaves where a forgery of data occurred (the receiver accepted a packet that
Alice did not seal under this piece) or where the copies of some piece diverged, the payoff is an
arbitrary bounded one, its own in each world (`B`, `A`): the theorem promises nothing about such
variants, and their fraction enters the bound.

The statement. The fraction of "yes" in the first world is at most the fraction in the second plus
`(60r + 10q + 19r₂ + 3q₂) / 2^(w+1)`: to the bound of `Chain.toeplitz_chain` two fractions of the
bad outcome `(6r + q) / 2^(w+1)` are added (`toeplitz_bad`), one per world. They include the
forgery of the ticket. The inequality is one-sided; the converse is the same theorem with the
worlds swapped.

The conditions are as in `Rule.toeplitz_ledger`, and in addition: `0 < t`; the control blocks
stand in both streams at the same places, and these places are inside the stream; the payoffs
`A0`, `A1`, `B0` are bounded (`B1` is arbitrary).

How to read this for the bench. After issuing the ticket, Alice closes the old session: not one
more step of hers. Then the list of her pieces at the leaf is the same as at the moment of issue,
and these are the keys named in the ticket. Bob closes the old session when he takes the ticket
by the rollover command; the leaf is this moment, and everything delivered to Bob between the
issue and the taking consists of steps of the first session up to the leaf. A repeated issue of
the ticket under a different piece is one more sending step. What is not here: receipts in the
payoff of the leaf and an adversary that sees the receipt (`Rollover.toeplitz_rollover`); a
session in which data flow in both directions; statements about the program of the bench. -/
theorem toeplitz_ticket {s w : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (ht0 : 0 < t) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (res : Reserved R P0)
    (p2 rest : Nat)
    (fit : t * (8 * (s+1)) =
      tagKeyBits s w + (1 + (roundKeyBits s w + (1 + (p2 * (w+1) + rest)))))
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log s w m → Log s w m2 → Bool)
    (D0 D1 : Log s w m → List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e2 r2 q2 : Nat} (P2 : Log s w m → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (Rf : Log s w m → Nat)
    (hR : ∀ ℓ, Rf ℓ ≤ secondSize s w m2 M e2)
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
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
        (Toeplitz.hash (w+1)) codes0 (List.range R)
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (ticketLeaf ctl (List.range R) p t (second (cutDB (tagKeyBits s w))
            (cutKB (tagKeyBits s w) (roundKeyBits s w))
            (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB0 M T D0 p2 P2) Rf)))
        (secondSize s w m2 M e2) C0 p (annotate R tk P0) ≤
      2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (ticketLeaf ctl (List.range R) p t (second (cutDB (tagKeyBits s w))
              (cutKB (tagKeyBits s w) (roundKeyBits s w))
              (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB1 M T D1 p2 P2) Rf)))
          (secondSize s w m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2) + 2 * (6 * r + q)) *
          (secondSize s w m2 M e2 * stageTotal s w m p e) := by
  have tkIn0 : ∀ j, tk j = true → j < codes0.length := fun j hj => by
    rw [hlen]
    exact tkIn j hj
  have E0 := chainCount_ticket (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes0 (List.range R) p R R t ht0 hw tk
    ctl link0 tkIn0 A0 B0
    (second (cutDB (tagKeyBits s w)) (cutKB (tagKeyBits s w) (roundKeyBits s w))
      (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB0 M T D0 p2 P2) Rf
    (secondSize s w m2 M e2) C0 hr P0 res
  have E1 := chainCount_ticket (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 (List.range R) p R R t ht0 hw tk
    ctl link1 tkIn A1 B1
    (second (cutDB (tagKeyBits s w)) (cutKB (tagKeyBits s w) (roundKeyBits s w))
      (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB1 M T D1 p2 P2) Rf
    (secondSize s w m2 M e2) C1 hr P0 res
  rw [← E0, ← E1]
  have chain := toeplitz_chain (s := s) (w := w) codes0 codes1 hlen (List.range R)
    List.nodup_range t (R - t) (by rw [List.length_range]; omega) (selTicket p R t)
    (List.range t) List.length_range p (annotate R tk P0) (annotate_incomplete R tk P0 inc)
    (annotate_skipsFrom R tk codes1.length P0 sk) p2 _ _ _ (2^(rest + 2))
    (cut_uniform_bench (List.range t) (tagKeyBits s w) (roundKeyBits s w) p2 rest
      (by rw [List.length_range]; exact fit))
    codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 Rf hR A0 A1 a0 C0 C1 b0 b1
  have g0 := verdict_gap (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes0 (List.range R) badH
    (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
      (chainLeaf (List.range R) t (selTicket p R t) (second (cutDB (tagKeyBits s w))
        (cutKB (tagKeyBits s w) (roundKeyBits s w))
        (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB0 M T D0 p2 P2) Rf)))
    (fun kd => splitLeaf (A0 kd)
      (chainLeaf (List.range R) t (selTicket p R t) (second (cutDB (tagKeyBits s w))
        (cutKB (tagKeyBits s w) (roundKeyBits s w))
        (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB0 M T D0 p2 P2) Rf))
    (secondSize s w m2 M e2) C0 p (annotate R tk P0)
    (fun kd e sy air lost g st hist hs => by
      show (if st.bad then _ else _) = _
      have hs' : st.bad = false := hs
      rw [hs']
      rfl)
    (fun kd e sy air lost g st hist => by
      show (if st.bad then _ else (if Agree.splitV st then _ else _)) ≤ _
      split
      · exact bb0 kd e sy air lost g st hist
      · split
        · exact a0 kd e sy air lost g st hist
        · exact chainLeaf_le _ t _ _ Rf _ (second_le _ _ _ codesB0 M T D0 p2 P2 d0) hR
            e sy air lost g st hist)
  have g1 := verdict_gap (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 (List.range R) badH
    (fun kd => splitLeaf (A1 kd)
      (chainLeaf (List.range R) t (selTicket p R t) (second (cutDB (tagKeyBits s w))
        (cutKB (tagKeyBits s w) (roundKeyBits s w))
        (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB1 M T D1 p2 P2) Rf))
    (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (chainLeaf (List.range R) t (selTicket p R t) (second (cutDB (tagKeyBits s w))
        (cutKB (tagKeyBits s w) (roundKeyBits s w))
        (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB1 M T D1 p2 P2) Rf)))
    (secondSize s w m2 M e2) C1 p (annotate R tk P0)
    (fun kd e sy air lost g st hist hs => by
      show _ = (if st.bad then _ else _)
      have hs' : st.bad = false := hs
      rw [hs']
      rfl)
    (fun kd e sy air lost g st hist => by
      show (if Agree.splitV st then _ else _) ≤ _
      split
      · exact a1 kd e sy air lost g st hist
      · exact chainLeaf_le _ t _ _ Rf _ (second_le _ _ _ codesB1 M T D1 p2 P2 d1) hR
          e sy air lost g st hist)
  exact ticket_arith _ _ _ _ _ _ _ _ _ _ _ g0 chain g1
    (toeplitz_bad codes0 p (annotate R tk P0) (annotate_incomplete R tk P0 inc))
    (toeplitz_bad codes1 p (annotate R tk P0) (annotate_incomplete R tk P0 inc))

end Final

/-! ## Bench profiles -/

section Profiles

variable {m m2 : Nat}

/-- The two-session theorem with a rollover by ticket for `IC-PILOT-3` (and for `IC-PILOT-4`: the
number of routes `m + 1` is arbitrary, and these profiles have one layout). A special case of
`toeplitz_ticket`: a block of 1024 bytes, tags of 64 bits, three named pieces, eight masks of
the second session. The fraction of "yes" in the first world is at most the fraction in the
second plus `(60r + 10q + 19r₂ + 3q₂) / 2^64`; with all four limits at `10^6`, at most
`4.99·10^-12`. -/
theorem pilot3_ticket (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (res : Reserved R P0)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log 1023 63 m → Log 1023 63 m2 → Bool)
    (D0 D1 : Log 1023 63 m → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (Rf : Log 1023 63 m → Nat)
    (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 63 m2 M e2)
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
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
        (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes0 (List.range R)
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (ticketLeaf ctl (List.range R) p 3 (second (cutDB (tagKeyBits 1023 63))
            (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
            (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB0 M T D0 8 P2) Rf)))
        (secondSize 1023 63 m2 M e2) C0 p (annotate R tk P0) ≤
      2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
          (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes1 (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (ticketLeaf ctl (List.range R) p 3 (second (cutDB (tagKeyBits 1023 63))
              (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
              (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB1 M T D1 8 P2) Rf)))
          (secondSize 1023 63 m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2) + 2 * (6 * r + q)) *
          (secondSize 1023 63 m2 M e2 * stageTotal 1023 63 m p e) :=
  toeplitz_ticket (s := 1023) (w := 63) codes0 codes1 hlen R 3 hR3 (by decide) p hw tk ctl
    link0 link1 tkIn hr P0 inc sk res 8 7296 pilot3_bench_fit codesB0 codesB1 same M T D0 D1 P2
    inc2 d0 d1 Rf hR A0 A1 B0 B1 a0 a1 bb0 C0 C1 b0 b1

/-- The two-session theorem with a rollover by ticket for `IC-PILOT-5`: tags, masks and
confirmation strings of 128 bits each. The fraction of "yes" in the first world is at most the
fraction in the second plus `(60r + 10q + 19r₂ + 3q₂) / 2^128`. -/
theorem pilot5_ticket (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (res : Reserved R P0)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log 1023 127 m → Log 1023 127 m2 → Bool)
    (D0 D1 : Log 1023 127 m → List Bool →
      Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 127 m → VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (Rf : Log 1023 127 m → Nat)
    (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 127 m2 M e2)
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
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^128 * chainCount (pubDataKeys 1023 (127+1)) (Toeplitz.hash (127+1))
        (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1)) codes0 (List.range R)
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (ticketLeaf ctl (List.range R) p 3 (second (cutDB (tagKeyBits 1023 127))
            (cutKB (tagKeyBits 1023 127) (roundKeyBits 1023 127))
            (cutPB (tagKeyBits 1023 127) (roundKeyBits 1023 127) 8) codesB0 M T D0 8 P2) Rf)))
        (secondSize 1023 127 m2 M e2) C0 p (annotate R tk P0) ≤
      2^128 * chainCount (pubDataKeys 1023 (127+1)) (Toeplitz.hash (127+1))
          (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1)) codes1 (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (ticketLeaf ctl (List.range R) p 3 (second (cutDB (tagKeyBits 1023 127))
              (cutKB (tagKeyBits 1023 127) (roundKeyBits 1023 127))
              (cutPB (tagKeyBits 1023 127) (roundKeyBits 1023 127) 8) codesB1 M T D1 8 P2)
              Rf)))
          (secondSize 1023 127 m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2) + 2 * (6 * r + q)) *
          (secondSize 1023 127 m2 M e2 * stageTotal 1023 127 m p e) :=
  toeplitz_ticket (s := 1023) (w := 127) codes0 codes1 hlen R 3 hR3 (by decide) p hw tk ctl
    link0 link1 tkIn hr P0 inc sk res 8 6400 pilot5_bench_fit codesB0 codesB1 same M T D0 D1 P2
    inc2 d0 d1 Rf hR A0 A1 B0 B1 a0 a1 bb0 C0 C1 b0 b1

end Profiles

/-! ## A receipt cannot be guessed -/

section Receipt

variable {K KD : Type} {d v w c m : Nat}

theorem xorL_cancel : ∀ (u y : List Bool), u.length = y.length →
    Toeplitz.xorL u (Toeplitz.xorL u y) = y
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: u, b :: y, h => by
    show (a ^^ (a ^^ b)) :: Toeplitz.xorL u (Toeplitz.xorL u y) = b :: y
    rw [xorL_cancel u y (Nat.succ.inj h)]
    cases a <;> cases b <;> rfl

theorem mass_mono_mem {X : Type} : ∀ (xs : List X) {f g : X → Nat},
    (∀ x, x ∈ xs → f x ≤ g x) → mass xs f ≤ mass xs g
  | [], _, _, _ => Nat.le_refl _
  | x :: xs, f, g, h => by
    show f x + mass xs f ≤ g x + mass xs g
    exact Nat.add_le_add (h x List.mem_cons_self)
      (mass_mono_mem xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Among lists of `k` bits a given list occurs at most once. -/
theorem lists_most_once (k : Nat) (z : List Bool) :
    mass (Toeplitz.lists k) (fun y => if y = z then 1 else 0) ≤ 1 := by
  by_cases hz : z.length = k
  · rw [← hz]
    exact Nat.le_of_eq (Toeplitz.lists_once z)
  · have h0 : mass (Toeplitz.lists k) (fun y => if y = z then 1 else 0) ≤
        mass (Toeplitz.lists k) (fun _ => 0) :=
      mass_mono_mem _ (fun y hy => by
        have ne : y ≠ z := fun e => hz (e ▸ Toeplitz.lists_mem k y hy)
        rw [ite_eq_right ne]
        exact Nat.le_refl _)
    rw [mass_const, Nat.mul_zero] at h0
    exact Nat.le_trans h0 (Nat.zero_le _)

/-- A value of the form "a function of the first `A` bits, added modulo two to the last `k` bits"
takes each value on at most `2^A` lists of `A + k` bits: the last bits are a one-time mask. -/
theorem masked_count (A k : Nat) (F : List Bool → List Bool) (hF : ∀ x, (F x).length = k)
    (g : List Bool) :
    mass (Toeplitz.lists (A + k))
        (fun l => if Toeplitz.xorL (F (l.take A)) (l.drop A) = g then 1 else 0) ≤ 2^A := by
  rw [lists_take A k (fun x y => if Toeplitz.xorL (F x) y = g then 1 else 0)]
  have inner : ∀ x, mass (Toeplitz.lists k)
      (fun y => if Toeplitz.xorL (F x) y = g then 1 else 0) ≤ 1 := fun x => by
    refine Nat.le_trans (mass_mono_mem _ (fun y hy => ?_))
      (lists_most_once k (Toeplitz.xorL (F x) g))
    by_cases h : Toeplitz.xorL (F x) y = g
    · have ey : y = Toeplitz.xorL (F x) g := by
        rw [← h, xorL_cancel (F x) y ((hF x).trans (Toeplitz.lists_mem k y hy).symm)]
      rw [ite_eq_left h, ite_eq_left ey]
      exact Nat.le_refl _
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  have total := mass_mono (Toeplitz.lists A) inner
  rw [mass_const, Toeplitz.lists_length, Nat.mul_one] at total
  exact total

/-- The receipt as the bench computes it, in the form needed for the bound: any function of the
first `A` bits of the keys in the bench order, added modulo two to the remaining bits. On the
bench the first bits are the new secret and the key of the receipt hash, and the others are the
masks of the receipt. -/
def maskedRho (A : Nat) (F : List Bool → List Bool) (ys : List (BitVec d)) : List Bool :=
  Toeplitz.xorL (F ((bitsBE ys).take A)) ((bitsBE ys).drop A)

/-- Such a receipt takes each value on at most `2^A` sets of keys. -/
theorem masked_balanced (ns : List Nat) (A k : Nat) (fit : ns.length * d = A + k)
    (F : List Bool → List Bool) (hF : ∀ x, (F x).length = k) (g : List Bool) :
    cellsSum (fun _ : Nat => words d) ns
        (fun ys => if maskedRho A F ys = g then 1 else 0) ≤ 2^A := by
  show cellsSum (fun _ : Nat => words d) ns (fun ys =>
    (fun l => if Toeplitz.xorL (F (l.take A)) (l.drop A) = g then 1 else 0) (bitsBE ys)) ≤ _
  rw [keys_bitsBE ns (fun l => if Toeplitz.xorL (F (l.take A)) (l.drop A) = g then 1 else 0),
    fit]
  exact masked_count A k F hF g

/-- The payoff "guessed": one of the named values equals the receipt. -/
def hitG {α : Type} (rho : α → List (BitVec d) → List Bool) (gs : α → List (List Bool)) :
    α → List (BitVec d) → Nat :=
  fun ℓ ys => if rho ℓ ys ∈ gs ℓ then 1 else 0

theorem hit_uniform (ns : List Nat) (rho : List (BitVec d) → List Bool) (cap : Nat)
    (bal : ∀ g, cellsSum (fun _ : Nat => words d) ns
      (fun ys => if rho ys = g then 1 else 0) ≤ cap) :
    ∀ gl : List (List Bool), cellsSum (fun _ : Nat => words d) ns
      (fun ys => if rho ys ∈ gl then 1 else 0) ≤ gl.length * cap
  | [] => by
    have e : cellsSum (fun _ : Nat => words d) ns
        (fun ys => if rho ys ∈ ([] : List (List Bool)) then 1 else 0) =
        cellsSum (fun _ : Nat => words d) ns (fun _ => 0) :=
      cellsSum_congr _ _ (fun ys => ite_eq_right List.not_mem_nil)
    rw [e, Confirm.Loss.cellsSum_const, Nat.mul_zero]
    exact Nat.zero_le _
  | g :: gl => by
    have step : cellsSum (fun _ : Nat => words d) ns
        (fun ys => if rho ys ∈ g :: gl then 1 else 0) ≤
        cellsSum (fun _ : Nat => words d) ns
          (fun ys => (if rho ys = g then 1 else 0) + (if rho ys ∈ gl then 1 else 0)) :=
      Confirm.Loss.cellsSum_mono _ _ (fun ys => by
        by_cases h1 : rho ys = g
        · rw [ite_eq_left (List.mem_cons.mpr (Or.inl h1)), ite_eq_left h1]
          exact Nat.le_add_right _ _
        · by_cases h2 : rho ys ∈ gl
          · rw [ite_eq_left (List.mem_cons.mpr (Or.inr h2)), ite_eq_left h2]
            exact Nat.le_add_left _ _
          · rw [ite_eq_right (fun hm => (List.mem_cons.mp hm).elim h1 h2)]
            exact Nat.zero_le _)
    rw [Confirm.Loss.cellsSum_add] at step
    have ih := hit_uniform ns rho cap bal gl
    have b := bal g
    show _ ≤ (gl.length + 1) * cap
    rw [Nat.succ_mul]
    omega

theorem afters_bounded (B : Nat) (Cf : Cont K d v w c m) (hB : Bounded B Cf) :
    ∀ (ns : List Nat) (j : Nat), Bounded B (afters ns j Cf)
  | [], _ => hB
  | n :: ns, j => fun e r q stop k s mm air lost g st hist next pool fl =>
    afters_bounded B Cf hB ns (j + 1) e r q stop k s mm air lost g st hist (thenSend n j next)
      pool fl

/-- The two-session game with zero payoffs has zero count. -/
theorem chainCount_zero (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (NS : List Nat) (t : Nat) (sel : List (Event d v w c m) → List Nat) (N p : Nat)
    {e r q : Nat} (P : VPlan d v w c m e r q) :
    chainCount dkeys dhash keys hash codes NS
        (fun _ => chainLeaf NS t sel (fun _ _ => 0) (fun _ => 0)) N (fun _ _ => noCont) p P =
      0 := by
  unfold chainCount stageSum
  have zero : ∀ (kd : KD) (k : K) (pool : List (MCell w)),
      veilG hash (dhash kd) codes (chainLeaf NS t sel (fun _ _ => 0) (fun _ => 0))
        (afterMark (afters NS codes.length (sumCont (List.range N) (fun _ => noCont)))) k
        (init p) [] [] [] Watch.start State.start [] P pool (fun _ => none) = 0 :=
    fun kd k pool => by
      have le := veilG_le hash (dhash kd) codes 0
        (chainLeaf NS t sel (fun _ _ => 0) (fun _ => 0))
        (afterMark (afters NS codes.length (sumCont (List.range N) (fun _ => noCont))))
        (fun e s air lost g st hist =>
          chainLeaf_le NS t sel _ _ 0 (fun _ _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) e s
            air lost g st hist)
        (fun e r q stop k s mm air lost g st hist next pool fl =>
          afters_bounded 0 _ (fun e r q stop k s mm air lost g st hist next pool fl => by
            show mass (List.range N) (fun _ => 0) ≤ _
            rw [mass_const, Nat.mul_zero]
            exact Nat.zero_le _) NS codes.length e r q stop k s mm air lost g st hist
            (thenMark next) pool fl)
        k P (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)
      rw [Nat.zero_mul] at le
      exact Nat.le_zero.mp le
  have e1 : ∀ kd : KD, mass keys (fun k => cellsSum (mconc w) (start p) (fun pool =>
      veilG hash (dhash kd) codes (chainLeaf NS t sel (fun _ _ => 0) (fun _ => 0))
        (afterMark (afters NS codes.length (sumCont (List.range N) (fun _ => noCont)))) k
        (init p) [] [] [] Watch.start State.start [] P pool (fun _ => none))) = 0 :=
    fun kd => by
      rw [mass_congr _ (fun k => (cellsSum_congr _ _ (fun pool => zero kd k pool)).trans
        (Confirm.Loss.cellsSum_const _ _ 0)), mass_const, Nat.mul_zero, Nat.mul_zero]
  rw [mass_congr _ e1, mass_const, Nat.mul_zero]

end Receipt

section ReceiptGuess

variable {m : Nat} {s w : Nat}

/-- A receipt cannot be guessed until it is released. The game of the first session is as in
`Chain.toeplitz_chain`; at a leaf where the rule `sel` named pieces and both copies of each are in
place, the adversary names by the log at most `a` values (`gs`), and the payoff is one if one of
them equals the receipt `rho`, a function of the log and of the pad parts of the named pieces. If
the receipt takes each value on at most `cap` sets of keys (`bal`), then the fraction of variants
"guessed or the game was stopped" is at most
`2 · (19r + 3q) / 2^(w+1) + a · cap / 2^(t · 8(s+1))`. For a receipt with a mask of `k` bits of
keys that enter nothing else (`masked_balanced`), the second term is `a / 2^k`.

What this means for the bench: Alice opens the new storage only after receiving the receipt, and
Bob releases it after closing the old session; therefore, apart from the variants of this
fraction, Alice does not start the second session before Bob has finished the first. That the
program of the bench behaves this way is not asserted by the theorem. -/
theorem receipt_guess (codes : List (BitVec (8 * (s+1)))) (NS : List Nat) (nd : NS.Nodup)
    (t u : Nat) (hNS : NS.length = t + u) (sel : Log s w m → List Nat) (ns0 : List Nat)
    (h0 : ns0.length = t) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes.length P)
    (rho : Log s w m → List (BitVec (8 * (s+1))) → List Bool)
    (gs : Log s w m → List (List Bool)) (a cap : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (bal : ∀ ℓ g, cellsSum (fun _ : Nat => words (8 * (s+1))) ns0
      (fun ys => if rho ℓ ys = g then 1 else 0) ≤ cap)
    (C0 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) :
    2^(w+1) * ((2^(8 * (s+1)))^NS.length *
        chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
          (Toeplitz.hash (w+1)) codes NS
          (fun _ => chainLeaf NS t sel (hitG rho gs) (fun _ => 0)) 1 C0 p P) ≤
      2 * ((19 * r + 3 * q) * ((2^(8 * (s+1)))^NS.length * (1 * stageTotal s w m p e))) +
        (2^(8 * (s+1)))^u * (2^(w+1) * (a * cap)) * stageTotal s w m p e := by
  have core := chain_core codes codes rfl NS nd t u hNS sel ns0 h0 p P inc sk (hitG rho gs)
    (fun _ _ => 0) (fun _ => 0) 1
    (fun ℓ ys => by
      show (if rho ℓ ys ∈ gs ℓ then 1 else 0) ≤ 1
      split
      · exact Nat.le_refl 1
      · exact Nat.zero_le 1)
    (fun _ _ => Nat.zero_le 1) (fun _ => Nat.zero_le 1) C0 (fun _ _ => noCont) b0
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _) (2^(w+1) * (a * cap))
    (fun ℓ => by
      have hu := hit_uniform ns0 (rho ℓ) cap (bal ℓ) (gs ℓ)
      have la := Nat.mul_le_mul_right cap (len ℓ)
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hu la)) (Nat.le_add_left _ _))
  rw [chainCount_zero, Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at core
  exact core

end ReceiptGuess

/-! ## Checking the definitions on small parameters -/

section Small

/-- The mark of a control block for piece `n` under the service number 9. -/
def markT (n : Nat) : Event 8 0 0 1 0 := .inr (.checked 10 (BitVec.ofNat 8 n, 0) false)

/-- Alice sealed something under piece `n`. -/
def sentT (n : Nat) : Event 8 0 0 1 0 := .inr (.sent n (0x5A#8, 0))

/-- The receiver accepted a packet under piece `n`. -/
def tookT (n : Nat) : Event 8 0 0 1 0 := .inr (.checked n (0x5A#8, 0) true)

/-- The log, from newest to oldest: two deliveries under masks at places 0 and 1, both accepted,
the key supplied for both; then Alice sealed a control block under piece 1. -/
def logSent : List (Event 8 0 0 1 0) :=
  [sentT 1, markT 1, noted 1, noted 0, noted 1, landed, noted 0, landed]

/-- The definitions are non-empty.

* By the log `logSent`, Alice sealed a control block under piece 1; the receiver has accepted
  nothing yet, and the rule names nothing.
* The receiver accepted a packet under piece 1: the ticket is open, and the rule names piece 0,
  the only key that Alice's device still holds.
* The receiver accepted a packet under piece 0, not under the piece of the ticket: the rule names
  nothing.
* A mask of two bits: the value `F ⊕ mask` for `F = 10` and mask `11` equals `01`.

Only the lists and the values are proved; the explanations are a reading. -/
theorem ticket_counts :
    ticketCells 9 logSent = [1] ∧ ticketSeen 9 logSent = false ∧
      selTicket 8 9 1 logSent = [] ∧
      ticketSeen 9 (tookT 1 :: logSent) = true ∧ selTicket 8 9 1 (tookT 1 :: logSent) = [0] ∧
      selTicket 8 9 1 (tookT 0 :: logSent) = [] ∧
      maskedRho (d := 4) 2 (fun _ => [true, false]) [0b0111#4] = [false, true] := by
  decide +kernel

end Small

end Ticket
end Retry
