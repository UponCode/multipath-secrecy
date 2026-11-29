import Transfer
import Devices

set_option autoImplicit false

/-!
# The rollover rule by ledger and by device names (stage M42)

`Transfer.lean` writes the bench rule as a function of the log: the strategy writes to the log the
places of the attempt masks and the key supply, and the rule reads them. This module proves that
the rule read in this way is the rule of Alice's device itself: it takes the keys issued by its
ledger (`Resume.holdsA`) and orders them by the device names of `Devices.lean`, written as a
number. The log turns out to be only a proof device: in the final theorem the leaf payoff does not
read the log for the choice.

## Why this is needed

Alice's copy of a piece appears in the game when the confirmation has arrived. The device counts
the key as its own later, when it has processed the answer (`Resume.step` on the event `confirm`),
and after a restart before the answer it never counts it. For a rollover the bench takes keys from
its store, that is, the issued ones. A rule that looks only at the copies would name other pieces
in such runs, and the theorem would not be about what the device does.

## What is proved

* `Kept`, `kept_init`, `kept_step`, `held_attempt`, `held_restartA`, `held_confirm`,
  `gives_iff` — Alice's ledger: a mask place occurs among the attempts at most once, and the mask
  of each attempt is spent; the key of a piece is issued only by an answer on which `Resume.gives`
  says "yes", and it is the key of the piece of the attempt under the mask of that answer; an
  issued key stays issued.
* `Good`, `good_start`, `good_send`, `good_check`, `good_land`, `good_conf`, `good_noconf`,
  `good_restartA`, `good_stray` — a property linking the log to the ledger, and its preservation
  by every step of the game with the strategy `Transfer.annotate N tk P`.
* `Reserved`, `annot_sub`, `annot_inv` — leaves of the game where the property `Good` is violated
  contribute nothing to the count: payoffs that are equal in all leaves with the property `Good`
  give equal counts. Conditions: `P` delivers no packets under the service index `N`; `r ≤ R`;
  `p + 2R ≤ 2^d`.
* `deviceList`, `deviceRule`, `takePads`, `deviceLeaf`, `benchList_eq`, `rule_eq`,
  `deviceRule_held`, `takeKeys_held`, `leaf_eq`, `chainCount_device` — the device rule by ledger;
  in a leaf with the property `Good` the rule that reads the log names the same pieces; the
  ledger condition in `Chain.takeKeys` does not trigger on the named pieces; the count of the
  game of two sessions does not change when one rule is replaced by the other.
* `code`, `Under`, `code_inj`, `Named`, `named_run`, `device_names` — bench names and device
  names: the number `code p x` for a name `x` from `Devices.lean`; different names give different
  numbers; the names of the pieces in the device dictionary, written as a number, are
  `Transfer.benchNames` of the ledger's list of attempts; Alice's device holds a key under the
  name of a piece exactly when the ledger has issued it.
* `pilot3_ledger` — the theorem on two sessions for `IC-PILOT-3` with the device rule and the
  bench byte layout; the estimate is `(48r + 8q + 19r₂ + 3q₂) / 2^64`.
* `rule_counts` — the definitions are not empty; an example with an answer lost at a restart.

## What is not here

* The steps of the ticket, the receipt and the two closings of the old session: they are in
  `Ticket.lean` and `Rollover.lean`. The bench does not cancel a rollover since V5.13.
* A session in which data go in both directions; three or more sessions
  (`Rollover.sessions_tilt`). Keys loaded without rounds: the bench does not do this since V5.13.
* Statements about the bench program. That `pilot/oem_pilot.py` executes the rules of
  `Devices.lean` and this choice rule is checked by the bench tests and by the vectors computed
  by Lean; there is no proof about the Python code. This is the boundary of any checking of a
  model: it is narrowed by tests and a second implementation, not by theorems.
* Everything named as absent in `Transfer.lean`, `Chain.lean` and `Devices.lean`.

The estimates refer to the model, not to the bench code.
-/

namespace Retry
namespace Rule

open WC (Tape tapes words mass tag)
open Counting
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

/-! ## Alice's device ledger: attempts, masks, issued keys -/

section Ledger

theorem getAt_mem {α : Type} : ∀ (n : Nat) (l : List α) (a : α), getAt n l = some a → a ∈ l
  | n, [], _, h => by cases n <;> cases h
  | 0, b :: _, a, h => by
    have e : b = a := Option.some.inj h
    rw [e]
    exact List.mem_cons_self
  | n+1, _ :: l, a, h => List.mem_cons_of_mem _ (getAt_mem n l a h)

/-- In a list without repetitions an element stands in one place. -/
theorem getAt_inj {α : Type} : ∀ (l : List α), l.Nodup → ∀ (a b : Nat) (x : α),
    getAt a l = some x → getAt b l = some x → a = b
  | [], _, a, _, _, h, _ => by cases a <;> cases h
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | y :: l, nd, 0, b+1, x, h1, h2 => by
    have e : y = x := Option.some.inj h1
    have mem := getAt_mem b l x h2
    rw [← e] at mem
    exact absurd mem (List.nodup_cons.mp nd).1
  | y :: l, nd, a+1, 0, x, h1, h2 => by
    have e : y = x := Option.some.inj h2
    have mem := getAt_mem a l x h1
    rw [← e] at mem
    exact absurd mem (List.nodup_cons.mp nd).1
  | _ :: l, nd, a+1, b+1, x, h1, h2 =>
    congrArg (· + 1) (getAt_inj l (List.nodup_cons.mp nd).2 a b x h1 h2)

theorem getAt_lt {α : Type} : ∀ (n : Nat) (l : List α) (a : α), getAt n l = some a →
    n < l.length
  | n, [], _, h => by cases n <;> cases h
  | 0, _ :: _, _, _ => Nat.succ_pos _
  | n+1, _ :: l, a, h => Nat.succ_lt_succ (getAt_lt n l a h)

/-- The list of attempts after one ledger event: the mask place is appended if the attempt took
place. -/
theorem tries_step (s : Sys) (e : Ev) :
    (step s e).tries = s.tries ++ (match useA s e with | some i => [i] | none => []) := by
  have h := tries_trace [e] s
  have e1 : (run s [e]).tries = (step s e).tries := rfl
  rw [e1] at h
  rw [h]
  show s.tries ++ (match useA s e with
    | some i => i :: trace useA (step s e) []
    | none => trace useA (step s e) []) = _
  cases useA s e <;> rfl

/-- The number of mask places at Alice after one event: an attempt adds two. -/
theorem masks_step (s : Sys) (e : Ev) :
    (step s e).alice.masks.length =
      s.alice.masks.length + (match useA s e with | some _ => 2 | none => 0) := by
  cases e with
  | attempt j acc =>
    by_cases sp : look Slot.off j s.alice.masks = .spare
    · have hu : useA s (.attempt j acc) = some j := ite_eq_left sp
      rw [hu, step_attempt, ite_eq_left sp]
      show (upd burn j s.alice.masks ++ [Slot.wait, Slot.wait]).length = _
      rw [List.length_append, upd_length]
      rfl
    · have hu : useA s (.attempt j acc) = none := ite_eq_right sp
      rw [hu, step_attempt, ite_eq_right sp]
      rfl
  | confirm j ok =>
    rw [step_confirm]
    cases findP j s.alice.pend with
    | none => rfl
    | some e =>
      show (upd _ (e.born + 1) (upd _ e.born s.alice.masks)).length = _
      rw [upd_length, upd_length]
      rfl
  | stray j => rfl
  | restartA =>
    show (s.alice.masks.map lapse).length = _
    rw [List.length_map]
    rfl
  | restartB => rfl

/-- The ledger is consistent for the rollover rule: each attempt remembers its piece
(`Resume.Lined`), a mask place occurs among the attempts at most once, the mask of each attempt is
spent, and the mask places number `p` initial ones and two per attempt. -/
structure Kept (p : Nat) (s : Sys) : Prop where
  lined : Lined s
  nodup : s.tries.Nodup
  used : ∀ i, i ∈ s.tries → look Slot.off i s.alice.masks = .used
  size : s.alice.masks.length = p + 2 * s.tries.length

theorem kept_init (p : Nat) : Kept p (init p) :=
  ⟨lined_init p, List.nodup_nil, fun _ h => absurd h List.not_mem_nil, by
    show (List.replicate p Slot.spare).length = p + 2 * 0
    rw [List.length_replicate]
    rfl⟩

theorem kept_step (p : Nat) (s : Sys) (e : Ev) (h : Kept p s) : Kept p (step s e) := by
  have ht := tries_step s e
  have hm := masks_step s e
  cases hu : useA s e with
  | none =>
    rw [hu] at ht hm
    have ht' : (step s e).tries = s.tries := by rw [ht, List.append_nil]
    refine ⟨lined_step s e h.lined, by rw [ht']; exact h.nodup, fun i hi => ?_, ?_⟩
    · rw [ht'] at hi
      exact alice_used_stays s e i (h.used i hi)
    · rw [hm, ht']
      exact h.size
  | some j =>
    rw [hu] at ht hm
    have sp := useA_spare s e j hu
    have nj : j ∉ s.tries := fun hj => by
      have hused := h.used j hj
      rw [sp.1] at hused
      exact Slot.noConfusion hused
    refine ⟨lined_step s e h.lined, ?_, fun i hi => ?_, ?_⟩
    · rw [ht]
      refine List.nodup_append.mpr ⟨h.nodup,
        List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      exact fun eq => nj (eq ▸ ha)
    · rw [ht] at hi
      rcases List.mem_append.mp hi with hi | hi
      · exact alice_used_stays s e i (h.used i hi)
      · rw [List.mem_singleton.mp hi]
        exact sp.2
    · rw [hm, ht, List.length_append, h.size]
      show p + 2 * s.tries.length + 2 = p + 2 * (s.tries.length + 1)
      omega

/-- The mask place of an attempt is less than the number of mask places. -/
theorem kept_lt (p : Nat) (s : Sys) (h : Kept p s) (i : Nat) (hi : i ∈ s.tries) :
    i < p + 2 * s.tries.length := by
  rw [← h.size]
  refine look_lt Slot.off i _ ?_
  rw [h.used i hi]
  exact fun e => Slot.noConfusion e

/-- The key of piece `n` is issued at Alice. -/
def Held (s : Sys) (n : Nat) : Prop := look Hold.off n s.alice.keys = .held

theorem holdsA_iff (s : Sys) (n : Nat) : holdsA s n = true ↔ Held s n :=
  decide_eq_true_iff

theorem look_snoc_wait : ∀ (l : List Hold) (n : Nat), l.length ≤ n →
    look Hold.off n (l ++ [Hold.wait]) ≠ .held
  | [], 0, _ => fun e => Hold.noConfusion e
  | [], _+1, _ => fun e => Hold.noConfusion e
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, n+1, h => look_snoc_wait l n (Nat.le_of_succ_le_succ h)

/-- An attempt issues no keys. -/
theorem held_attempt (s : Sys) (i : Nat) (acc : Bool) (n : Nat) :
    Held (step s (.attempt i acc)) n ↔ Held s n := by
  rw [step_attempt]
  split
  · show look Hold.off n (s.alice.keys ++ [Hold.wait]) = .held ↔
      look Hold.off n s.alice.keys = .held
    by_cases lt : n < s.alice.keys.length
    · rw [look_append Hold.off n _ _ lt]
    · have ge : s.alice.keys.length ≤ n := Nat.le_of_not_lt lt
      have e1 : look Hold.off n s.alice.keys = .off := Fidelity.look_ge Hold.off n _ ge
      rw [e1]
      exact ⟨fun h => absurd h (look_snoc_wait _ n ge), fun h => Hold.noConfusion h⟩
  · exact Iff.rfl

/-- A restart of Alice neither takes away issued keys nor issues new ones. -/
theorem held_restartA (s : Sys) (n : Nat) : Held (step s .restartA) n ↔ Held s n := by
  show look Hold.off n (s.alice.keys.map lapseK) = .held ↔ look Hold.off n s.alice.keys = .held
  rw [look_map Hold.off lapseK rfl]
  cases look Hold.off n s.alice.keys
  · exact ⟨fun h => Hold.noConfusion h, fun h => Hold.noConfusion h⟩
  · exact Iff.rfl
  · exact Iff.rfl

/-- Alice issues a key on the answer with index `i` exactly when the string matched, the attempt
under the mask `i` waits for an answer, and its piece still waits. -/
theorem gives_iff (s : Sys) (i : Nat) (ok : Bool) :
    gives s i ok = true ↔ ok = true ∧ ∃ e, findP i s.alice.pend = some e ∧
      look Hold.off e.chunk s.alice.keys = .wait := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨j, q, e1, e2, e3, e4⟩ := (issue_rule s _ n).mp hn
    cases e1
    exact ⟨rfl, q, e2, by rw [e3]; exact e4⟩
  · rintro ⟨hok, e, hf, hw⟩
    subst hok
    exact Option.isSome_iff_exists.mpr ⟨e.chunk, (issue_rule s _ e.chunk).mpr
      ⟨i, e, rfl, hf, rfl, hw⟩⟩

/-- After the answer with index `i`, the key of piece `n` is issued exactly when it was issued
earlier or this answer issued it; what it issues is the key of the piece of the attempt under the
mask `i`. -/
theorem held_confirm (p : Nat) (s : Sys) (hK : Kept p s) (i : Nat) (ok : Bool) (n : Nat) :
    Held (step s (.confirm i ok)) n ↔
      Held s n ∨ (gives s i ok = true ∧ getAt n s.tries = some i) := by
  constructor
  · intro h
    by_cases h0 : Held s n
    · exact Or.inl h0
    · right
      rw [step_confirm] at h
      cases hf : findP i s.alice.pend with
      | none =>
        rw [hf] at h
        exact absurd h h0
      | some e =>
        rw [hf] at h
        have h' : look Hold.off n (upd (if ok then issue else lapseK) e.chunk s.alice.keys) =
            .held := h
        have hfix : (if ok then issue else lapseK) Hold.off = Hold.off := by cases ok <;> rfl
        rw [look_upd Hold.off _ hfix] at h'
        by_cases en : n = e.chunk
        · rw [ite_eq_left en] at h'
          have hc : getAt e.chunk s.tries = some i :=
            pendOk_find s.tries i s.alice.pend e hK.lined.2 hf
          cases ok with
          | false =>
            have h'' : lapseK (look Hold.off n s.alice.keys) = .held := h'
            cases hk : look Hold.off n s.alice.keys with
            | wait => rw [hk] at h''; exact Hold.noConfusion h''
            | held => exact absurd hk h0
            | off => rw [hk] at h''; exact Hold.noConfusion h''
          | true =>
            have h'' : issue (look Hold.off n s.alice.keys) = .held := h'
            cases hk : look Hold.off n s.alice.keys with
            | wait =>
              refine ⟨(gives_iff s i true).mpr ⟨rfl, e, hf, ?_⟩, ?_⟩
              · rw [← en]
                exact hk
              · rw [en]
                exact hc
            | held => exact absurd hk h0
            | off => rw [hk] at h''; exact Hold.noConfusion h''
        · rw [ite_eq_right en] at h'
          exact absurd h' h0
  · rintro (h | ⟨hg, hn⟩)
    · exact held_stays s _ n h
    · obtain ⟨hok, e, hf, hw⟩ := (gives_iff s i ok).mp hg
      have hc : getAt e.chunk s.tries = some i :=
        pendOk_find s.tries i s.alice.pend e hK.lined.2 hf
      have en : n = e.chunk := getAt_inj s.tries hK.nodup n e.chunk i hn hc
      have hi : issued s (.confirm i ok) = some e.chunk :=
        (issue_rule s _ e.chunk).mpr ⟨i, e, by rw [hok], hf, rfl, hw⟩
      rw [en]
      exact (issued_held s _ e.chunk hi).2

end Ledger

/-! ## The log with labels and the ledger -/

section Marks

variable {d v w c m : Nat}

/-- The record of an attempt delivery is not first in the log: after each delivery the place of
its mask is already recorded. -/
def Covered : List (Event d v w c m) → Prop
  | .inl _ :: _ => False
  | _ => True

theorem slotList_sent (n : Nat) (pk : Packet d v) (log : List (Event d v w c m)) :
    slotList (.inr (.sent n pk) :: log) = slotList log := rfl

theorem slotList_mark (n : Nat) (pk : Packet d v) (b : Bool) (t : Tried d v w c m)
    (log : List (Event d v w c m)) :
    slotList (.inr (.checked n pk b) :: .inl t :: log) = slotList log ++ [pk.1.toNat] := rfl

theorem slotList_note (n : Nat) (pk : Packet d v) (b : Bool) (log : List (Event d v w c m))
    (hc : Covered log) : slotList (.inr (.checked n pk b) :: log) = slotList log := by
  cases log with
  | nil => rfl
  | cons ev rest =>
    cases ev with
    | inl t => exact absurd hc (fun h => h)
    | inr o => rfl

theorem confList_sent (N n : Nat) (pk : Packet d v) (log : List (Event d v w c m)) :
    confList N (.inr (.sent n pk) :: log) = confList N log := rfl

theorem confList_mark (N n : Nat) (pk : Packet d v) (b : Bool) (t : Tried d v w c m)
    (log : List (Event d v w c m)) :
    confList N (.inr (.checked n pk b) :: .inl t :: log) = confList N log := rfl

theorem confList_note (N n : Nat) (pk : Packet d v) (b : Bool) (log : List (Event d v w c m))
    (hc : Covered log) :
    confList N (.inr (.checked n pk b) :: log) =
      if n = N then pk.1.toNat :: confList N log else confList N log := by
  cases log with
  | nil => rfl
  | cons ev rest =>
    cases ev with
    | inl t => exact absurd hc (fun h => h)
    | inr o => rfl

theorem getAt_snoc {α : Type} : ∀ (n : Nat) (l : List α) (a x : α),
    getAt n (l ++ [a]) = some x → getAt n l = some x ∨ (n = l.length ∧ x = a)
  | 0, [], a, x, h => Or.inr ⟨rfl, (Option.some.inj h).symm⟩
  | n+1, [], _, _, h => by cases n <;> cases h
  | 0, _ :: _, _, _, h => Or.inl h
  | n+1, _ :: l, a, x, h =>
    match getAt_snoc n l a x h with
    | Or.inl h' => Or.inl h'
    | Or.inr ⟨h1, h2⟩ => Or.inr ⟨congrArg (· + 1) h1, h2⟩

theorem slotWord_toNat (i : Nat) (hi : i < 2^d) : (slotWord (d := d) i).toNat = i := by
  show (BitVec.ofNat d i).toNat = i
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hi

/-- A property of the state of the game with the strategy `annotate N tk P` that links the log to
Alice's ledger. The ledger is consistent (`Kept`); the log speaks correctly about the copies of
the pieces (`Chain.Inv`); behind each record of an attempt delivery stands the place of its mask,
and these places are the ledger's list of attempts; the places for which the log marks a key
issue are exactly the attempts whose piece keys the ledger has issued; there are as many pieces as
attempts, and together with the remaining index `r` of the strategy there are at most `R` of
them. -/
structure Good (p N R r : Nat) (s : Sys) (st : State d v w c m) : Prop where
  kept : Kept p s
  inv : Inv st
  cover : Covered st.log
  slots : slotList st.log = s.tries
  conf : ∀ i, i ∈ confList N st.log → i ∈ s.tries
  held : ∀ n, Held s n ↔ ∃ i, getAt n s.tries = some i ∧ i ∈ confList N st.log
  cells : st.cells.length = s.tries.length
  fits : st.cells.length + r ≤ R

theorem good_start (p N R r : Nat) (hr : r ≤ R) :
    Good p N R r (init p) (State.start : State d v w c m) :=
  ⟨kept_init p, inv_start, trivial, rfl, fun _ h => absurd h List.not_mem_nil,
    fun n => ⟨fun h => Hold.noConfusion (h : Hold.off = Hold.held),
      fun ⟨_, h, _⟩ => by cases n <;> cases h⟩, rfl, by
      show 0 + r ≤ R
      rw [Nat.zero_add]
      exact hr⟩

theorem good_send (p N R r : Nat) (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d)
    (s : Sys) (st : State d v w c m) (G : Good p N R r s st) :
    Good p N R r s (stepSend h n x st).2 :=
  ⟨G.kept, inv_send h n x st G.inv, trivial, G.slots, G.conf, G.held, by
    show (modifyAt (sendCell h x) (0, 0) n st.cells).2.length = _
    rw [modifyAt_length]
    exact G.cells, by
    show (modifyAt (sendCell h x) (0, 0) n st.cells).2.length + r ≤ R
    rw [modifyAt_length]
    exact G.fits⟩

theorem good_check (p N R r : Nat) (h : BitVec d → BitVec v) (n : Nat) (pk : Packet d v)
    (hn : n ≠ N) (s : Sys) (st : State d v w c m) (G : Good p N R r s st) :
    Good p N R r s (stepCheck h n pk st).2 := by
  have ec : confList N (stepCheck h n pk st).2.log = confList N st.log := by
    show confList N (.inr (.checked n pk _) :: st.log) = _
    rw [confList_note N n pk _ st.log G.cover, ite_eq_right hn]
  refine ⟨G.kept, inv_check h n pk st G.inv, trivial, ?_, ?_, ?_, ?_, ?_⟩
  · show slotList (.inr (.checked n pk _) :: st.log) = _
    rw [slotList_note n pk _ st.log G.cover]
    exact G.slots
  · rw [ec]
    exact G.conf
  · rw [ec]
    exact G.held
  · show (modifyAt (checkCell h pk) (false, false) n st.cells).2.length = _
    rw [modifyAt_length]
    exact G.cells
  · show (modifyAt (checkCell h pk) (false, false) n st.cells).2.length + r ≤ R
    rw [modifyAt_length]
    exact G.fits

theorem tries_confirm (s : Sys) (i : Nat) (ok : Bool) :
    (step s (.confirm i ok)).tries = s.tries := by
  rw [step_confirm]
  split <;> rfl

/-- The delivery of an attempt under a spare mask at place `i` and the record of this place. -/
theorem good_land (p N R r : Nat) (hw : p + 2 * R ≤ 2^d) (h : BitVec d → BitVec v) (i : Nat)
    (acc ack acc2 : Bool) (ca cb : BitVec (d + v)) (rp : Option (BitVec c)) (s : Sys)
    (st : State d v w c m) (G : Good p N R (r+1) s st)
    (sp : look Slot.off i s.alice.masks = .spare) :
    Good p N R r (step s (.attempt i acc))
      (stepCheck h N (slotWord i, 0) (vGrow st ack acc2 ca cb rp)).2 := by
  have hu : useA s (.attempt i acc) = some i := ite_eq_left sp
  have ht : (step s (.attempt i acc)).tries = s.tries ++ [i] := by
    rw [tries_step, hu]
  have ni : i ∉ s.tries := fun hi => by
    have hused := G.kept.used i hi
    rw [sp] at hused
    exact Slot.noConfusion hused
  have lt : i < 2^d := by
    have l1 : i < s.alice.masks.length :=
      look_lt Slot.off i _ (by rw [sp]; exact fun e => Slot.noConfusion e)
    rw [G.kept.size, ← G.cells] at l1
    have l2 := G.fits
    omega
  have ec : confList N (stepCheck h N (slotWord i, 0) (vGrow st ack acc2 ca cb rp)).2.log =
      confList N st.log := rfl
  refine ⟨kept_step p s _ G.kept, inv_check h N _ _ (inv_grow st ack acc2 ca cb rp G.inv),
    trivial, ?_, ?_, fun n => ?_, ?_, ?_⟩
  · show slotList st.log ++ [(slotWord (d := d) i).toNat] = _
    rw [slotWord_toNat i lt, G.slots, ht]
  · rw [ec, ht]
    exact fun j hj => List.mem_append_left _ (G.conf j hj)
  · rw [ec, ht, held_attempt, G.held n]
    constructor
    · rintro ⟨j, h1, h2⟩
      exact ⟨j, Resume.getAt_left n s.tries [i] j h1, h2⟩
    · rintro ⟨j, h1, h2⟩
      rcases getAt_snoc n s.tries i j h1 with h1 | ⟨_, e⟩
      · exact ⟨j, h1, h2⟩
      · exact absurd (e ▸ G.conf j h2) ni
  · show (modifyAt (checkCell h (slotWord i, 0)) (false, false) N
        (st.cells ++ [newChunk true ack acc2 ca cb])).2.length = _
    rw [modifyAt_length, List.length_append, ht, List.length_append, G.cells]
    rfl
  · show (modifyAt (checkCell h (slotWord i, 0)) (false, false) N
        (st.cells ++ [newChunk true ack acc2 ca cb])).2.length + r ≤ R
    rw [modifyAt_length, List.length_append]
    have l2 := G.fits
    show st.cells.length + 1 + r ≤ R
    omega

/-- An answer on which the ledger issued a key, and the record of this. -/
theorem good_conf (p N R r : Nat) (hw : p + 2 * R ≤ 2^d) (h : BitVec d → BitVec v) (i : Nat)
    (ok : Bool) (s : Sys) (st : State d v w c m) (G : Good p N R r s st)
    (hg : gives s i ok = true) :
    Good p N R r (step s (.confirm i ok)) (stepCheck h N (slotWord i, 0) st).2 := by
  have ht := tries_confirm s i ok
  have mi : i ∈ s.tries := by
    obtain ⟨_, e, hf, _⟩ := (gives_iff s i ok).mp hg
    exact getAt_mem e.chunk s.tries i (pendOk_find s.tries i s.alice.pend e G.kept.lined.2 hf)
  have lt : i < 2^d := by
    have l1 := kept_lt p s G.kept i mi
    rw [← G.cells] at l1
    have l2 := G.fits
    omega
  have ec : confList N (stepCheck h N (slotWord i, 0) st).2.log = i :: confList N st.log := by
    show confList N (.inr (.checked N (slotWord i, 0) _) :: st.log) = _
    rw [confList_note N N _ _ st.log G.cover, ite_eq_left rfl]
    show (slotWord (d := d) i).toNat :: confList N st.log = _
    rw [slotWord_toNat i lt]
  refine ⟨kept_step p s _ G.kept, inv_check h N _ st G.inv, trivial, ?_, ?_, fun n => ?_, ?_, ?_⟩
  · show slotList (.inr (.checked N (slotWord i, 0) _) :: st.log) = _
    rw [slotList_note N _ _ st.log G.cover, ht]
    exact G.slots
  · rw [ec, ht]
    intro j hj
    rcases List.mem_cons.mp hj with e | hj
    · rw [e]
      exact mi
    · exact G.conf j hj
  · rw [ec, ht, held_confirm p s G.kept, G.held n]
    constructor
    · rintro (⟨j, h1, h2⟩ | ⟨_, hn⟩)
      · exact ⟨j, h1, List.mem_cons_of_mem _ h2⟩
      · exact ⟨i, hn, List.mem_cons_self⟩
    · rintro ⟨j, h1, h2⟩
      rcases List.mem_cons.mp h2 with e | h2
      · exact Or.inr ⟨hg, e ▸ h1⟩
      · exact Or.inl ⟨j, h1, h2⟩
  · show (modifyAt (checkCell h (slotWord i, 0)) (false, false) N st.cells).2.length = _
    rw [modifyAt_length, ht]
    exact G.cells
  · show (modifyAt (checkCell h (slotWord i, 0)) (false, false) N st.cells).2.length + r ≤ R
    rw [modifyAt_length]
    exact G.fits

/-- An answer on which the ledger issued no key. -/
theorem good_noconf (p N R r : Nat) (i : Nat) (ok : Bool) (s : Sys) (st : State d v w c m)
    (G : Good p N R r s st) (hg : gives s i ok = false) :
    Good p N R r (step s (.confirm i ok)) st := by
  have ht := tries_confirm s i ok
  refine ⟨kept_step p s _ G.kept, G.inv, G.cover, ?_, ?_, fun n => ?_, ?_, G.fits⟩
  · rw [ht]
    exact G.slots
  · rw [ht]
    exact G.conf
  · rw [ht, held_confirm p s G.kept, ← G.held n, hg]
    exact ⟨fun h => h.elim id (fun h' => Bool.noConfusion h'.1), Or.inl⟩
  · rw [ht]
    exact G.cells

theorem good_restartA (p N R r : Nat) (s : Sys) (st : State d v w c m)
    (G : Good p N R r s st) : Good p N R r (step s .restartA) st :=
  ⟨kept_step p s _ G.kept, G.inv, G.cover, G.slots, G.conf,
    fun n => (held_restartA s n).trans (G.held n), G.cells, G.fits⟩

theorem good_stray (p N R r : Nat) (i : Nat) (s : Sys) (st : State d v w c m)
    (G : Good p N R (r+1) s st) : Good p N R r (step s (.stray i)) st :=
  ⟨kept_step p s _ G.kept, G.inv, G.cover, G.slots, G.conf, G.held, G.cells, by
    have l := G.fits
    omega⟩

end Marks

/-! ## The game with a strategy with labels -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- The strategy delivers no packets to the receiver under the service index `N`. Under this index
the strategy `annotate N tk P` writes to the log the mask places and the key supply; the strategy
may write its own notes under any other index that is not among the pieces. -/
def Reserved (N : Nat) : {e r q : Nat} → VPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, Reserved N (next p)
  | _, _, _, .deliver n _ next => (n ≠ N ∧ n ≠ N + 1) ∧ ∀ ok, Reserved N (next ok)
  | _, _, _, .start _ _ next refused => (∀ ko to, Reserved N (next ko to)) ∧ Reserved N refused
  | _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, Reserved N (next acc rp)) ∧ Reserved N absent
  | _, _, _, .early _ _ next => Reserved N next
  | _, _, _, .confirm _ next => ∀ b, Reserved N (next b)
  | _, _, _, .restartA next => Reserved N next
  | _, _, _, .restartB next => Reserved N next
  | _, _, _, .solo _ _ _ next => Reserved N next

theorem good_restartB {p N R r : Nat} {s : Sys} {st : State d v w c m}
    (G : Good p N R r s st) : Good p N R r (step s .restartB) st := G

/-- `Chain.veilG_sub_inv` for a strategy with labels and the property `Good` that links the log to
the ledger. If in every leaf with the property `Good` the payoff of the first game is at most the
sum of the payoffs of the second and the third, and at the stop points this holds always, then
from a state with the property `Good` the count of the first game is at most the sum of the counts
of the second and the third. Conditions: the strategy `P` delivers no packets under the service
index `N`; the mask places fit into the first part of the packet (`p + 2R ≤ 2^d`). -/
theorem annot_sub (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p N R : Nat) (hw : p + 2 * R ≤ 2^d)
    (tk : Nat → Bool) (La Lb Lc : LeafPay d v w c m) (Ca Cb Cc : Cont K d v w c m)
    (hL : ∀ r e s air lost g st hist, Good p N R r s st →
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
      Good p N R r s st →
      veilG hash h codes La Ca k s mm air lost g st hist (annotate N tk P) pool fl ≤
        veilG hash h codes Lb Cb k s mm air lost g st hist (annotate N tk P) pool fl +
          veilG hash h codes Lc Cc k s mm air lost g st hist (annotate N tk P) pool fl
  | _, r, _, .done, _, s, _, air, lost, g, st, hist, _, _, hG => by
    simp only [annotate, veilG]
    exact hL r _ s air lost g st hist hG
  | _, _, _, .send n j next, res, s, mm, air, lost, g, st, hist, pool, fl, hG => by
    rw [annotate]
    split
    · have hM := good_check p N R _ h (N+1) (slotWord n, 0) (Nat.succ_ne_self N) s st hG
      simp only [veilG]
      refine feed_le_add _ _ _ _ _ _ _ (fun x => ?_)
        (annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k (next (0, 0)) (res _) s
          mm air lost g _ _ pool fl hM)
      split
      · exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k (next (0, 0))
          (res _) s mm air lost g _ _ pool fl hM
      · exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k _ (res _) s mm air
          lost g _ _ pool fl (good_send p N R _ h n x s _ hM)
    · simp only [veilG]
      refine feed_le_add _ _ _ _ _ _ _ (fun x => ?_)
        (annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k (next (0, 0)) (res _) s
          mm air lost g st hist pool fl hG)
      split
      · exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k (next (0, 0))
          (res _) s mm air lost g st hist pool fl hG
      · exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k _ (res _) s mm air
          lost g _ hist pool fl (good_send p N R _ h n x s st hG)
  | _, _, _, .deliver n pk next, res, s, mm, air, lost, g, st, hist, pool, fl, hG => by
    simp only [annotate, veilG]
    exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k _ (res.2 _) s mm air lost g
      _ _ pool fl (good_check p N R _ h n pk res.1.1 s st hG)
  | _, _, _, .start i taps next refused, res, s, mm, air, lost, g, st, hist, pool, fl, hG => by
    simp only [annotate, veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k _ (res.1 _ _) s mm
        (i :: air) lost g st hist _ _ hG
    · exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k refused res.2 s mm
        air lost g st hist pool fl hG
  | _, _, _, .land i edits tagEdits echo next absent, res, s, mm, air, lost, g, st, hist, pool,
      fl, hG => by
    simp only [annotate, veilG]
    split
    · rename_i hair
      have sp : look Slot.off i s.alice.masks = .spare :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hair).2
      refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k _ (res.1 _ _) _ _ _ _ _ _
        _ _ _ (good_land p N R _ hw h i _ _ _ _ _ _ s st hG sp)
    · exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k absent res.2 s mm air
        lost g st hist pool fl hG
  | _, _, _, .early i z next, res, s, mm, air, lost, g, st, hist, pool, fl, hG => by
    simp only [annotate, veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k next res s mm air
          (i :: lost) g st hist pool fl hG)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist (annotate N tk next) pool fl
      · exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k next res s mm air
          (i :: lost) g st hist pool fl hG
    · exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k next res s mm air
        lost g st hist pool fl hG
  | _, _, _, .confirm i next, res, s, mm, air, lost, g, st, hist, pool, fl, hG => by
    simp only [annotate, veilG]
    refine feed_le_add _ _ _ _ _ _ _ (fun ok => ?_)
      (annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k (next false) (res false) s mm
        air lost g st hist pool fl hG)
    cases hg : gives s i ok with
    | true =>
      simp only [veilG]
      exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k (next true) (res true) _
        mm air lost _ _ _ pool fl (good_conf p N R _ hw h i ok s st hG hg)
    | false =>
      exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k (next false) (res false)
        _ mm air lost _ st hist pool fl (good_noconf p N R _ i ok s st hG hg)
  | _, _, _, .restartA next, res, s, mm, air, lost, g, st, hist, pool, fl, hG => by
    simp only [annotate, veilG]
    exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k next res _ mm air air
      g st hist pool fl (good_restartA p N R _ s st hG)
  | _, _, _, .restartB next, res, s, mm, air, lost, g, st, hist, pool, fl, hG => by
    simp only [annotate, veilG]
    exact annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k next res _ mm air lost
      g st hist pool fl (good_restartB hG)
  | _, _, _, .solo i key tg next, res, s, mm, air, lost, g, st, hist, pool, fl, hG => by
    simp only [annotate, veilG]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist (annotate N tk next) pool fl)
      (fun rest => annot_sub hash h codes p N R hw tk La Lb Lc Ca Cb Cc hL hC k next res _ mm
        air lost g st hist rest fl (good_stray p N R _ i s st hG))

/-- Leaf payoffs that are equal in all leaves with the property `Good` give equal counts of the
game with a strategy with labels. -/
theorem annot_inv (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p N R : Nat) (hw : p + 2 * R ≤ 2^d)
    (tk : Nat → Bool) (La Lb : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hL : ∀ r e s air lost g st hist, Good p N R r s st →
      La e s air lost g st hist = Lb e s air lost g st hist)
    (k : K) {e r q : Nat} (P : VPlan d v w c m e r q) (res : Reserved N P) (s : Sys)
    (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (hG : Good p N R r s st) :
    veilG hash h codes La Cf k s mm air lost g st hist (annotate N tk P) pool fl =
      veilG hash h codes Lb Cf k s mm air lost g st hist (annotate N tk P) pool fl := by
  have ab := annot_sub hash h codes p N R hw tk La Lb noLeaf Cf Cf noCont
    (fun r e s air lost g st hist hi => Nat.le_of_eq (hL r e s air lost g st hist hi))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _) k P res s mm air lost g st hist pool
    fl hG
  have ba := annot_sub hash h codes p N R hw tk Lb La noLeaf Cf Cf noCont
    (fun r e s air lost g st hist hi => Nat.le_of_eq (hL r e s air lost g st hist hi).symm)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _) k P res s mm air lost g st hist pool
    fl hG
  rw [veilG_none, Nat.add_zero] at ab ba
  exact Nat.le_antisymm ab ba

end Game

/-! ## The device rule by ledger -/

section DeviceRule

variable {K KD : Type} {d v w c m : Nat}

/-- The pieces whose keys Alice's device holds unused, by ledger and state: the key of the piece
is issued (`Resume.holdsA`) and Alice's copy is in place, that is, she sent nothing under the
piece. Ordered by increasing bench name; the names are computed from the ledger's list of attempts
(`benchNames p s.tries`). The log is not read here. -/
def deviceList (p : Nat) (s : Sys) (st : State d v w c m) : List Nat :=
  benchOrder (benchNames p s.tries) (fun k => (heldKey k st).isSome && holdsA s k)
    st.cells.length

/-- The device rule: take `t` pieces with the smallest names among those whose keys Alice's device
holds unused, in the order of names, if there is one more such piece for the ticket and both its
copies are in place; otherwise nothing. -/
def deviceRule (p t : Nat) (s : Sys) (st : State d v w c m) : List Nat :=
  if t < (deviceList p s st).length ∧
      ((heldKey ((deviceList p s st).getD t 0) st).isSome &&
        (rcvKey ((deviceList p s st).getD t 0) st).isSome) = true then
    (deviceList p s st).take t
  else []

/-- The pad parts of the pieces of a list, in the order of the list; there is a result only if both
copies of each piece are in place. This is `Chain.takeKeys` without the ledger condition. -/
def takePads : List Nat → State d v w c m → Option (List (BitVec d))
  | [], _ => some []
  | n :: ns, st => (padBoth n st).bind (fun y => (takePads ns st).map (fun ys => y :: ys))

/-- Under the pieces whose keys the ledger has issued, the ledger condition in `Chain.takeKeys`
does not trigger. -/
theorem takeKeys_held (s : Sys) (st : State d v w c m) : ∀ L : List Nat,
    (∀ n, n ∈ L → holdsA s n = true) → takeKeys L s st = takePads L st
  | [], _ => rfl
  | n :: ns, hL => by
    have hn : holdsA s n = true := hL n List.mem_cons_self
    show (if (!holdsA s n && aliceSends toBob s n) = true then none
      else (padBoth n st).bind (fun y => (takeKeys ns s st).map (fun ys => y :: ys))) = _
    rw [hn, takeKeys_held s st ns (fun k hk => hL k (List.mem_cons_of_mem _ hk))]
    rfl

theorem slotList_strip : ∀ log : List (Event d v w c m),
    slotList (log.map stripEv) = slotList log
  | [] => rfl
  | .inl t :: log => by
    show slotList (log.map stripEv) ++ [0] = slotList log ++ [0]
    rw [slotList_strip log]
  | .inr (.sent _ _) :: log => slotList_strip log
  | .inr (.checked _ _ _) :: [] => rfl
  | .inr (.checked _ pk _) :: .inl t :: log => by
    show slotList (log.map stripEv) ++ [pk.1.toNat] = slotList log ++ [pk.1.toNat]
    rw [slotList_strip log]
  | .inr (.checked _ _ _) :: .inr o :: log => slotList_strip (.inr o :: log)

theorem confList_strip (N : Nat) : ∀ log : List (Event d v w c m),
    confList N (log.map stripEv) = confList N log
  | [] => rfl
  | .inl t :: log => confList_strip N log
  | .inr (.sent _ _) :: log => confList_strip N log
  | .inr (.checked n pk _) :: [] => rfl
  | .inr (.checked _ _ _) :: .inl t :: log => confList_strip N log
  | .inr (.checked n pk _) :: .inr o :: log => by
    show (if n = N then pk.1.toNat :: confList N ((.inr o :: log).map stripEv)
      else confList N ((.inr o :: log).map stripEv)) =
      if n = N then pk.1.toNat :: confList N (.inr o :: log) else confList N (.inr o :: log)
    rw [confList_strip N (.inr o :: log)]

theorem getAt_getD : ∀ (k : Nat) (l : List Nat), k < l.length → getAt k l = some (l.getD k 0)
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | k+1, _ :: l, h => getAt_getD k l (Nat.lt_of_succ_lt_succ h)

/-- In a state with the property `Good`, the list of pieces read from the log is the device list by
ledger. -/
theorem benchList_eq (p N R r : Nat) (s : Sys) (st : State d v w c m)
    (G : Good p N R r s st) : benchList p N (strip st).log = deviceList p s st := by
  have e1 : slotList (strip st).log = s.tries := (slotList_strip st.log).trans G.slots
  have e2 : confList N (strip st).log = confList N st.log := confList_strip N st.log
  have e3 : flags (strip st).log = st.cells.map present := by
    show flags (st.log.map stripEv) = _
    rw [flags_strip]
    exact G.inv.symm
  unfold benchList deviceList benchOrder
  rw [e1, e2, e3, List.length_map]
  congr 1
  refine List.filter_congr (fun k hk => ?_)
  have lt : k < s.tries.length := by
    rw [← G.cells]
    exact List.mem_range.mp hk
  unfold heldAt
  rw [getD_look, look_map_snd]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [holdsA_iff, G.held k]
  constructor
  · intro hc
    exact ⟨s.tries.getD k 0, getAt_getD k s.tries lt, List.contains_iff_mem.mp hc⟩
  · rintro ⟨i, h1, h2⟩
    have e : s.tries.getD k 0 = i := Option.some.inj ((getAt_getD k s.tries lt).symm.trans h1)
    rw [e]
    exact List.contains_iff_mem.mpr h2

/-- In a state with the property `Good`, the rule that reads the log names the same pieces as the
device rule by ledger. -/
theorem rule_eq (p N R r t : Nat) (s : Sys) (st : State d v w c m) (G : Good p N R r s st) :
    selBench p N t (strip st).log = deviceRule p t s st := by
  have e3 : flags (strip st).log = flags st.log := flags_strip st.log
  unfold selBench deviceRule
  rw [benchList_eq p N R r s st G, e3, both_inv _ st G.inv]

/-- Every piece named by the device rule is a piece whose key the ledger has issued. -/
theorem deviceRule_held (p t : Nat) (s : Sys) (st : State d v w c m) (n : Nat)
    (hn : n ∈ deviceRule p t s st) : holdsA s n = true := by
  unfold deviceRule at hn
  split at hn
  · have hk := (benchOrder_mem _ _ _ n (List.mem_of_mem_take hn)).2
    exact ((Bool.and_eq_true _ _).mp hk).2
  · exact nomatch hn

/-- The leaf payoff of two sessions in which the pieces are named by the device rule by ledger. If
the list is valid (`Chain.OkSel`) and both copies of each named piece are in place, the payoff is
`G` of the log of the first session and of the pad parts; otherwise it is `R` of the same log.
There is no separate ledger condition: the rule names only pieces whose keys the ledger has
issued. -/
def deviceLeaf (NS : List Nat) (p t : Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) : LeafPay d v w c m :=
  fun e s _ _ _ st _ =>
    (if OkSel NS t (deviceRule p t s st) then
      feed (takePads (deviceRule p t s st) st) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e

/-- In a leaf with the property `Good`, the payoff with the rule that reads the log equals the
payoff with the device rule. -/
theorem leaf_eq (NS : List Nat) (p N R r t : Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat)
    (Rf : List (Event d v w c m) → Nat) (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (hG : Good p N R r s st) :
    chainLeaf NS t (selBench p N t) G Rf e s air lost g st hist =
      deviceLeaf NS p t G Rf e s air lost g st hist := by
  show (if OkSel NS t (selBench p N t (strip st).log) then
      feed (takeKeys (selBench p N t (strip st).log) s st) (G (strip st).log) (Rf (strip st).log)
    else Rf (strip st).log) * _ = _
  rw [rule_eq p N R r t s st hG,
    takeKeys_held s st _ (fun n hn => deviceRule_held p t s st n hn)]
  rfl

/-- The count of the game of two sessions with a strategy with labels does not change if the rule
that reads the log is replaced by the device rule by ledger. Conditions: the strategy `P` delivers
no packets under the service index `N`; `r ≤ R`; the mask places fit into the first part of the
packet. -/
theorem chainCount_device (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (NS : List Nat) (p N R t : Nat) (hw : p + 2 * R ≤ 2^d)
    (A : KD → LeafPay d v w c m) (G : List (Event d v w c m) → List (BitVec d) → Nat)
    (Rf : List (Event d v w c m) → Nat) (Nn : Nat) (C : KD → Nat → Cont K d v w c m)
    (tk : Nat → Bool) {e r q : Nat} (hr : r ≤ R) (P : VPlan d v w c m e r q)
    (res : Reserved N P) :
    chainCount dkeys dhash keys hash codes NS
        (fun kd => splitLeaf (A kd) (chainLeaf NS t (selBench p N t) G Rf)) Nn C p
        (annotate N tk P) =
      chainCount dkeys dhash keys hash codes NS
        (fun kd => splitLeaf (A kd) (deviceLeaf NS p t G Rf)) Nn C p (annotate N tk P) := by
  unfold chainCount stageSum
  refine mass_congr _ (fun kd => mass_congr _ (fun k => cellsSum_congr _ _ (fun pool => ?_)))
  refine annot_inv hash (dhash kd) codes p N R hw tk _ _ _
    (fun r' e' s air lost g st hist hG => ?_)
    k P res (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)
    (good_start p N R r hr)
  show (if Agree.splitV st then _ else _) = if Agree.splitV st then _ else _
  rw [leaf_eq NS p N R r' t G Rf e' s air lost g st hist hG]

end DeviceRule

/-! ## Bench names and device names -/

section Names

open Retry.Devices

/-- The number by which the bench writes a mask name from `Devices.lean` with `p` initial masks:
the initial mask number `i` is `p + i`; the two masks after an attempt under the mask with number
`n` are `2n` and `2n + 1` (section 2 of `pilot/SPEC.md`; on the bench `p = 8`). -/
def code (p : Nat) : Name → Nat
  | .root i => p + i
  | .kid x b => 2 * code p x + (if b then 1 else 0)

/-- The name is built from one of the `p` initial masks. -/
def Under (p : Nat) : Name → Prop
  | .root i => i < p
  | .kid x _ => Under p x

theorem code_ge (p : Nat) : ∀ x : Name, Under p x → p ≤ code p x
  | .root i, _ => Nat.le_add_right p i
  | .kid x b, h => by
    have ih := code_ge p x h
    show p ≤ 2 * code p x + (if b then 1 else 0)
    omega

/-- Different device names are written as different numbers. -/
theorem code_inj (p : Nat) : ∀ x y : Name, Under p x → Under p y → code p x = code p y → x = y
  | .root i, .root j, _, _, h => by
    have h' : p + i = p + j := h
    have e : i = j := by omega
    rw [e]
  | .root i, .kid y b, hx, hy, h => by
    have hi : i < p := hx
    have gy := code_ge p y hy
    cases b with
    | false =>
      have h' : p + i = 2 * code p y + 0 := h
      omega
    | true =>
      have h' : p + i = 2 * code p y + 1 := h
      omega
  | .kid x b, .root j, hx, hy, h => by
    have hj : j < p := hy
    have gx := code_ge p x hx
    cases b with
    | false =>
      have h' : 2 * code p x + 0 = p + j := h
      omega
    | true =>
      have h' : 2 * code p x + 1 = p + j := h
      omega
  | .kid x b, .kid y b', hx, hy, h => by
    have bit : ∀ b : Bool, (if b then 1 else 0 : Nat) ≤ 1 := fun b => by cases b <;> decide
    have h' : 2 * code p x + (if b then 1 else 0) = 2 * code p y + (if b' then 1 else 0) := h
    have b1 := bit b
    have b2 := bit b'
    have ec : code p x = code p y := by omega
    have eb : b = b' := by
      rw [ec] at h'
      have h'' : (if b then 1 else 0 : Nat) = (if b' then 1 else 0) := by omega
      cases b <;> cases b' <;> first | rfl | exact absurd h'' (by decide)
    rw [code_inj p x y hx hy ec, eb]

theorem getAt_some {α : Type} : ∀ (i : Nat) (l : List α), i < l.length → getAt i l ≠ none
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => fun e => nomatch e
  | i+1, _ :: l, h => getAt_some i l (Nat.lt_of_succ_lt_succ h)

theorem getAt_of_mem {α : Type} : ∀ (l : List α) (x : α), x ∈ l → ∃ k, getAt k l = some x
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with e | h'
    · exact ⟨0, by rw [e]; rfl⟩
    · obtain ⟨k, hk⟩ := getAt_of_mem l x h'
      exact ⟨k+1, hk⟩

/-- A list in which each element stands in one place is without repetitions. -/
theorem nodup_of_getAt {α : Type} : ∀ (l : List α),
    (∀ a b x, getAt a l = some x → getAt b l = some x → a = b) → l.Nodup
  | [], _ => List.nodup_nil
  | y :: l, h => List.nodup_cons.mpr ⟨fun hy => by
      obtain ⟨k, hk⟩ := getAt_of_mem l y hy
      exact Nat.succ_ne_zero k (h (k+1) 0 y hk rfl),
    nodup_of_getAt l (fun a b x ha hb => Nat.succ.inj (h (a+1) (b+1) x ha hb))⟩

theorem nodup_map_code (p : Nat) : ∀ (l : List Name), (∀ x, x ∈ l → Under p x) → l.Nodup →
    (l.map (code p)).Nodup
  | [], _, _ => List.nodup_nil
  | y :: l, hu, nd => by
    have nd' := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨fun hm => ?_,
      nodup_map_code p l (fun x hx => hu x (List.mem_cons_of_mem _ hx)) nd'.2⟩
    obtain ⟨z, hz, ez⟩ := List.mem_map.mp hm
    have e : z = y :=
      code_inj p z y (hu z (List.mem_cons_of_mem _ hz)) (hu y List.mem_cons_self) ez
    exact nd'.1 (e ▸ hz)

theorem roots_code (p : Nat) : ∀ q : Nat,
    (roots q).map (code p) = (List.range q).map (fun k => p + k)
  | 0 => rfl
  | q+1 => by
    show (roots q ++ [Name.root q]).map (code p) = _
    rw [List.map_append, roots_code p q, List.range_succ, List.map_append]
    rfl

theorem roots_under : ∀ (q p : Nat), q ≤ p → ∀ x, x ∈ roots q → Under p x
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | q+1, p, hq, x, h => by
    have h' : x ∈ roots q ++ [Name.root q] := h
    rcases List.mem_append.mp h' with h1 | h1
    · exact roots_under q p (Nat.le_of_succ_le hq) x h1
    · rw [List.mem_singleton.mp h1]
      exact hq

theorem growNames_snoc : ∀ (slots names : List Nat) (i : Nat),
    growNames names (slots ++ [i]) = growNames names slots ++
      [2 * (growNames names slots).getD i 0, 2 * (growNames names slots).getD i 0 + 1]
  | [], _, _ => rfl
  | _ :: slots, _, i => growNames_snoc slots _ i

theorem cellNames_snoc : ∀ (slots names : List Nat) (i : Nat),
    cellNames names (slots ++ [i]) = cellNames names slots ++ [(growNames names slots).getD i 0]
  | [], _, _ => rfl
  | j :: slots, names, i => by
    show names.getD j 0 :: cellNames _ (slots ++ [i]) = names.getD j 0 :: cellNames _ slots ++ _
    rw [cellNames_snoc slots _ i]
    rfl

theorem getD_map_code (p : Nat) : ∀ (i : Nat) (names : List Name) (x : Name),
    getAt i names = some x → (names.map (code p)).getD i 0 = code p x
  | i, [], _, h => by cases i <;> cases h
  | 0, y :: _, x, h => by
    have e : y = x := Option.some.inj h
    rw [e]
    rfl
  | i+1, _ :: names, x, h => getD_map_code p i names x h

/-- The dictionary `Devices.World` and the bench names: the names of the mask places, written as a
number, are `growNames` of the ledger's list of attempts; the names of the pieces are
`benchNames`; all names are built from the initial masks. -/
structure Named (p : Nat) (s : Sys) (u : World) : Prop where
  link : Link s u
  names : u.names.map (code p) = growNames (rootNames p) s.tries
  chunks : u.chunks.map (code p) = benchNames p s.tries
  under : ∀ x, x ∈ u.names → Under p x
  underC : ∀ x, x ∈ u.chunks → Under p x

theorem named_init (p : Nat) : Named p (init p) (winit p) :=
  ⟨link_init p, roots_code p p, rfl, roots_under p p (Nat.le_refl p),
    fun _ h => absurd h List.not_mem_nil⟩

theorem named_step (p : Nat) (s : Sys) (u : World) (h : Named p s u) (e : Ev) :
    Named p (step s e) (wstep u e) := by
  have L := link_step s u h.link e
  cases e with
  | attempt i acc =>
    cases hx : getAt i u.names with
    | none =>
      have ns : look Slot.off i s.alice.masks ≠ .spare := by
        have ge : s.alice.masks.length ≤ i := by
          rw [← h.link.lenA]
          exact Nat.le_of_not_lt (fun lt => getAt_some i u.names lt hx)
        rw [Fidelity.look_ge Slot.off i _ ge]
        exact fun e => Slot.noConfusion e
      have es : step s (.attempt i acc) = s := by rw [step_attempt, ite_eq_right ns]
      have eu : wstep u (.attempt i acc) = u := by
        show (match getAt i u.names with
          | some x => if u.alice.masks x = Slot.spare then _ else u
          | none => u) = u
        rw [hx]
      rw [es, eu]
      exact h
    | some x =>
      by_cases sp : look Slot.off i s.alice.masks = .spare
      · have spx : u.alice.masks x = .spare := (same_start s u h.link i x hx).mpr sp
        have hu : useA s (.attempt i acc) = some i := ite_eq_left sp
        have ht : (step s (.attempt i acc)).tries = s.tries ++ [i] := by rw [tries_step, hu]
        have eu : wstep u (.attempt i acc) = ⟨stepA u.alice (.start x), stepB u.bob (.recv x acc),
            u.names ++ [.kid x false, .kid x true], u.chunks ++ [x]⟩ := by
          show (match getAt i u.names with
            | some x => if u.alice.masks x = Slot.spare then _ else u
            | none => u) = _
          rw [hx]
          show (if u.alice.masks x = Slot.spare then _ else u) = _
          rw [ite_eq_left spx]
        have ux : Under p x := h.under x (getAt_mem i u.names x hx)
        have ec : (growNames (rootNames p) s.tries).getD i 0 = code p x := by
          rw [← h.names]
          exact getD_map_code p i u.names x hx
        rw [eu] at L ⊢
        refine ⟨L, ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
        · show (u.names ++ [Name.kid x false, Name.kid x true]).map (code p) = _
          rw [ht, growNames_snoc, List.map_append, h.names, ec]
          rfl
        · show (u.chunks ++ [x]).map (code p) = _
          rw [ht]
          show _ = cellNames (rootNames p) (s.tries ++ [i])
          rw [cellNames_snoc, List.map_append, h.chunks, ec]
          rfl
        · have hy' : y ∈ u.names ++ [Name.kid x false, Name.kid x true] := hy
          rcases List.mem_append.mp hy' with h1 | h1
          · exact h.under y h1
          · rcases List.mem_cons.mp h1 with e1 | h2
            · rw [e1]
              exact ux
            · rw [List.mem_singleton.mp h2]
              exact ux
        · have hy' : y ∈ u.chunks ++ [x] := hy
          rcases List.mem_append.mp hy' with h1 | h1
          · exact h.underC y h1
          · rw [List.mem_singleton.mp h1]
            exact ux
      · have nspx : u.alice.masks x ≠ .spare :=
          fun hsp => sp ((same_start s u h.link i x hx).mp hsp)
        have es : step s (.attempt i acc) = s := by rw [step_attempt, ite_eq_right sp]
        have eu : wstep u (.attempt i acc) = u := by
          show (match getAt i u.names with
            | some x => if u.alice.masks x = Slot.spare then _ else u
            | none => u) = u
          rw [hx]
          show (if u.alice.masks x = Slot.spare then _ else u) = u
          rw [ite_eq_right nspx]
        rw [es, eu]
        exact h
  | confirm i ok =>
    have ht := tries_confirm s i ok
    have en : (wstep u (.confirm i ok)).names = u.names := by
      show (match getAt i u.names with
        | some x => (⟨stepA u.alice (.answer x ok), u.bob, u.names, u.chunks⟩ : World)
        | none => u).names = u.names
      cases getAt i u.names <;> rfl
    have ek : (wstep u (.confirm i ok)).chunks = u.chunks := by
      show (match getAt i u.names with
        | some x => (⟨stepA u.alice (.answer x ok), u.bob, u.names, u.chunks⟩ : World)
        | none => u).chunks = u.chunks
      cases getAt i u.names <;> rfl
    exact ⟨L, by rw [en, ht]; exact h.names, by rw [ek, ht]; exact h.chunks,
      by rw [en]; exact h.under, by rw [ek]; exact h.underC⟩
  | stray i =>
    have en : (wstep u (.stray i)).names = u.names := by
      show (match getAt i u.names with
        | some x => (⟨u.alice, stepB u.bob (.recv x false), u.names, u.chunks⟩ : World)
        | none => u).names = u.names
      cases getAt i u.names <;> rfl
    have ek : (wstep u (.stray i)).chunks = u.chunks := by
      show (match getAt i u.names with
        | some x => (⟨u.alice, stepB u.bob (.recv x false), u.names, u.chunks⟩ : World)
        | none => u).chunks = u.chunks
      cases getAt i u.names <;> rfl
    exact ⟨L, by rw [en]; exact h.names, by rw [ek]; exact h.chunks,
      by rw [en]; exact h.under, by rw [ek]; exact h.underC⟩
  | restartA => exact ⟨L, h.names, h.chunks, h.under, h.underC⟩
  | restartB => exact ⟨L, h.names, h.chunks, h.under, h.underC⟩

theorem named_run (p : Nat) : ∀ (evs : List Ev) (s : Sys) (u : World), Named p s u →
    Named p (run s evs) (wrun u evs)
  | [], _, _, h => h
  | e :: es, s, u, h => named_run p es (step s e) (wstep u e) (named_step p s u h e)

/-- The bench names are the device names of `Devices.lean`, written as a number. From `p` shared
masks and for any list of ledger events: the names of the pieces in the device dictionary, written
as a number (`code p`), are `benchNames` of the ledger's list of attempts; different pieces are
named by different numbers; and Alice's device holds a key under the name of a piece exactly when
the ledger has issued the key of this piece (`Resume.holdsA`). -/
theorem device_names (p : Nat) (evs : List Ev) :
    (wrun (winit p) evs).chunks.map (code p) = benchNames p (run (init p) evs).tries ∧
      (benchNames p (run (init p) evs).tries).Nodup ∧
      ∀ n x, getAt n (wrun (winit p) evs).chunks = some x →
        ((wrun (winit p) evs).alice.keys x = .held ↔ holdsA (run (init p) evs) n = true) := by
  have h := named_run p evs (init p) (winit p) (named_init p)
  refine ⟨h.chunks, ?_, fun n x hx => ?_⟩
  · rw [← h.chunks]
    refine nodup_map_code p _ h.underC ?_
    exact nodup_of_getAt _ h.link.kinj
  · rw [holdsA_iff]
    exact same_key _ _ h.link n x hx

end Names

/-! ## The two-session theorem with the device rule -/

section Final

variable {m m2 : Nat}

/-- The two-session theorem for `IC-PILOT-3`, in which the keys of the second session are named by
the device rule from its own ledger, and the secret is cut by the bench byte layout.

The game is as in `Chain.toeplitz_chain`. In a leaf of the strategy of the first session, the
device rule (`deviceRule p 3`) names the three pieces with the smallest bench names among those
whose keys Alice's device holds unused: the key is issued by the ledger (`Resume.holdsA`) and
Alice sent nothing under the piece. One more such piece, the next by name, is needed for the
ticket, and both its copies must be in place; otherwise the rule names nothing. The names are the
device names of `Devices.lean`, written as a number (`device_names`). The second session starts if
both copies of each named piece are in place; its secret is cut from the pad parts of these pieces
in the order of names as the bench cuts it (`Transfer.cutDB`, `cutKB`, `cutPB`).

Statement. The fraction of "yes" in the first world is at most the fraction in the second plus
`(48r + 8q + 19r₂ + 3q₂) / 2^64`, where `r`, `q` are the bounds of the strategy of the first
session and `r₂`, `q₂` those of the second. The inequality is one-sided; the converse is the same
theorem with the worlds swapped, for `A1` bounded.

The conditions are as in `Transfer.pilot3_device`, and three more. The strategy of the first
session is `annotate R P0` for any `P0`: in it the mask places and the key supply are written to
the log so that the rule of the second stage can read them; the leaf payoff itself does not read
the log for the choice. `P0` delivers no packets under the service index `R` (`Reserved`); under
any other index that is not among the pieces it writes anything. The mask places fit into the
first part of the packet: `p + 2R ≤ 2^8192`. The condition `r ≤ R` is used here: there are at
most `R` pieces.

What is not here: the steps of the ticket and the receipt (`Ticket.lean`, `Rollover.lean`); a
session in which data go in both directions; that the bench program executes the rules of
`Devices.lean` (this is checked by the bench tests, not by a theorem). -/
theorem pilot3_ledger (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk : Nat → Bool) {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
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
    (A0 A1 : List Bool → LeafPay (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
        (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes0 (List.range R)
        (fun kd => splitLeaf (A0 kd)
          (deviceLeaf (List.range R) p 3 (second (cutDB (tagKeyBits 1023 63))
            (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
            (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB0 M T D0 8 P2) Rf))
        (secondSize 1023 63 m2 M e2) C0 p (annotate R tk P0) ≤
      2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
          (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes1 (List.range R)
          (fun kd => splitLeaf (A1 kd)
            (deviceLeaf (List.range R) p 3 (second (cutDB (tagKeyBits 1023 63))
              (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
              (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB1 M T D1 8 P2) Rf))
          (secondSize 1023 63 m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2)) *
          (secondSize 1023 63 m2 M e2 * stageTotal 1023 63 m p e) := by
  have e0 := chainCount_device (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
    (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes0 (List.range R) p R R 3 hw A0
    (second (cutDB (tagKeyBits 1023 63)) (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
      (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB0 M T D0 8 P2) Rf
    (secondSize 1023 63 m2 M e2) C0 tk hr P0 res
  have e1 := chainCount_device (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
    (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes1 (List.range R) p R R 3 hw A1
    (second (cutDB (tagKeyBits 1023 63)) (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
      (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB1 M T D1 8 P2) Rf
    (secondSize 1023 63 m2 M e2) C1 tk hr P0 res
  rw [← e0, ← e1]
  exact pilot3_device codes0 codes1 hlen R hR3 p tk hr P0 inc sk codesB0 codesB1 same M T D0 D1 P2
    inc2 d0 d1 Rf hR A0 A1 a0 C0 C1 b0 b1

end Final

/-! ## Checking the definitions on small parameters -/

section Small

open Retry.Devices

/-- Four attempts under masks at places 1, 0, 2 and 4, all accepted, each answered by a matching
reply. There are two initial masks. -/
def evsAll : List Ev :=
  [.attempt 1 true, .confirm 1 true, .attempt 0 true, .confirm 0 true,
   .attempt 2 true, .confirm 2 true, .attempt 4 true, .confirm 4 true]

/-- Three attempts; before the answer to the second, Alice is restarted, and the answer has
nothing to attach to. -/
def evsLost : List Ev :=
  [.attempt 1 true, .confirm 1 true, .attempt 0 true, .restartA, .confirm 0 true,
   .attempt 2 true, .confirm 2 true]

/-- The definitions are not empty.

* Four attempts (`evsAll`): the ledger recorded places 1, 0, 2, 4; the device dictionary names the
  pieces by numbers 3, 2, 6, 4, as `Transfer.benchNames` does; the keys of all four pieces are
  issued.
* An answer lost at a restart (`evsLost`): there are three attempts, the key of the second piece
  is not issued although the attempt was accepted; those of the first and third are issued. The
  device rule does not take such a piece.
* Name numbers: initial mask number 1 with eight initial masks is 9, its second mask is 19.

Only the lists and values are proved; the explanations are a reading. -/
theorem rule_counts :
    (run (init 2) evsAll).tries = [1, 0, 2, 4] ∧
      (wrun (winit 2) evsAll).chunks.map (code 2) = [3, 2, 6, 4] ∧
      benchNames 2 [1, 0, 2, 4] = [3, 2, 6, 4] ∧
      (List.range 4).map (holdsA (run (init 2) evsAll)) = [true, true, true, true] ∧
      (run (init 2) evsLost).tries = [1, 0, 2] ∧
      (List.range 3).map (holdsA (run (init 2) evsLost)) = [true, false, true] ∧
      code 8 (.root 1) = 9 ∧ code 8 (.kid (.root 1) true) = 19 := by
  decide

end Small

/-! ## Any tag length, profiles `IC-PILOT-4` and `IC-PILOT-5` -/

section Profiles

variable {m m2 : Nat}

/-- The two-session theorem with the device rule and the bench layout for the Toeplitz profile with
a block of `s + 1` bytes and a tag of `w + 1` bits. The device rule names `t` pieces
(`deviceRule p t`); the secret of the second session is cut by the bench layout: the key of the
data tag hash, an unread bit, the key of the round hash, an unread bit, `p2` masks of `w + 1` bits.
The fraction of "yes" in the first world is at most the fraction in the second plus
`(48r + 8q + 19r₂ + 3q₂) / 2^(w+1)`.

The conditions are as in `pilot3_ledger`; the lengths add up (`fit`). `pilot3_ledger` is the case
`s = 1023`, `w = 63`, `t = 3`, `p2 = 8`, `rest = 7296`. -/
theorem toeplitz_ledger {s w : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1)))
    (tk : Nat → Bool) {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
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
    (A0 A1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
        (Toeplitz.hash (w+1)) codes0 (List.range R)
        (fun kd => splitLeaf (A0 kd)
          (deviceLeaf (List.range R) p t (second (cutDB (tagKeyBits s w))
            (cutKB (tagKeyBits s w) (roundKeyBits s w))
            (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB0 M T D0 p2 P2) Rf))
        (secondSize s w m2 M e2) C0 p (annotate R tk P0) ≤
      2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 (List.range R)
          (fun kd => splitLeaf (A1 kd)
            (deviceLeaf (List.range R) p t (second (cutDB (tagKeyBits s w))
              (cutKB (tagKeyBits s w) (roundKeyBits s w))
              (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB1 M T D1 p2 P2) Rf))
          (secondSize s w m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2)) *
          (secondSize s w m2 M e2 * stageTotal s w m p e) := by
  have e0 := chainCount_device (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes0 (List.range R) p R R t hw A0
    (second (cutDB (tagKeyBits s w)) (cutKB (tagKeyBits s w) (roundKeyBits s w))
      (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB0 M T D0 p2 P2) Rf
    (secondSize s w m2 M e2) C0 tk hr P0 res
  have e1 := chainCount_device (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 (List.range R) p R R t hw A1
    (second (cutDB (tagKeyBits s w)) (cutKB (tagKeyBits s w) (roundKeyBits s w))
      (cutPB (tagKeyBits s w) (roundKeyBits s w) p2) codesB1 M T D1 p2 P2) Rf
    (secondSize s w m2 M e2) C1 tk hr P0 res
  rw [← e0, ← e1]
  exact toeplitz_chain (s := s) (w := w) codes0 codes1 hlen (List.range R) List.nodup_range t
    (R - t) (by rw [List.length_range]; omega) (selBench p R t) (List.range t)
    List.length_range p (annotate R tk P0) (annotate_incomplete R tk P0 inc)
    (annotate_skipsFrom R tk codes1.length P0 sk) p2 _ _ _ (2^(rest + 2))
    (cut_uniform_bench (List.range t) (tagKeyBits s w) (roundKeyBits s w) p2 rest
      (by rw [List.length_range]; exact fit))
    codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 Rf hR A0 A1 a0 C0 C1 b0 b1

/-- The two-session theorem with the device rule and the bench layout for `IC-PILOT-4`: two routes,
of which the adversary reads at most one in each sending. This is `pilot3_ledger` with `m = 1` in
both sessions: the lengths and the layout of profiles 3 and 4 are the same. -/
theorem pilot4_ledger (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk : Nat → Bool) {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 1 e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (res : Reserved R P0)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log 1023 63 1 → Log 1023 63 1 → Bool)
    (D0 D1 : Log 1023 63 1 → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) 1)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 1 → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 1 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (Rf : Log 1023 63 1 → Nat)
    (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 63 1 M e2)
    (A0 A1 : List Bool → LeafPay (8 * (1023+1)) (63+1) (63+1) (63+1) 1)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 1 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) 1)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) 1)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
        (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes0 (List.range R)
        (fun kd => splitLeaf (A0 kd)
          (deviceLeaf (List.range R) p 3 (second (cutDB (tagKeyBits 1023 63))
            (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
            (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB0 M T D0 8 P2) Rf))
        (secondSize 1023 63 1 M e2) C0 p (annotate R tk P0) ≤
      2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
          (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes1 (List.range R)
          (fun kd => splitLeaf (A1 kd)
            (deviceLeaf (List.range R) p 3 (second (cutDB (tagKeyBits 1023 63))
              (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
              (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB1 M T D1 8 P2) Rf))
          (secondSize 1023 63 1 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2)) *
          (secondSize 1023 63 1 M e2 * stageTotal 1023 63 1 p e) :=
  pilot3_ledger codes0 codes1 hlen R hR3 p hw tk hr P0 inc sk res codesB0 codesB1 same M T D0 D1
    P2 inc2 d0 d1 Rf hR A0 A1 a0 C0 C1 b0 b1

/-- The length condition for the bench layout of `IC-PILOT-5` (tag of 128 bits) is satisfiable:
three pieces of 8192 bits each hold the key of the data tag hash (8319 bits), an unread bit, the
key of the round hash (8831 bits), an unread bit and eight masks of 128 bits, exactly 2272 bytes,
and 6400 bits remain. -/
theorem pilot5_bench_fit :
    3 * (8 * (1023+1)) =
      tagKeyBits 1023 127 + (1 + (roundKeyBits 1023 127 + (1 + (8 * (127+1) + 6400)))) := by
  decide

theorem pilot5_bench_bytes :
    tagKeyBits 1023 127 + 1 + (roundKeyBits 1023 127 + 1) + 8 * (127+1) = 8 * 2272 := by
  decide

/-- The two-session theorem with the device rule and the bench layout for `IC-PILOT-5`: tags, masks
and confirmation strings of 128 bits each. The fraction of "yes" in the first world is at most the
fraction in the second plus `(48r + 8q + 19r₂ + 3q₂) / 2^128`. The conditions are as in
`pilot3_ledger`. -/
theorem pilot5_ledger (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk : Nat → Bool) {e r q : Nat} (hr : r ≤ R)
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
    (A0 A1 : List Bool → LeafPay (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^128 * chainCount (pubDataKeys 1023 (127+1)) (Toeplitz.hash (127+1))
        (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1)) codes0 (List.range R)
        (fun kd => splitLeaf (A0 kd)
          (deviceLeaf (List.range R) p 3 (second (cutDB (tagKeyBits 1023 127))
            (cutKB (tagKeyBits 1023 127) (roundKeyBits 1023 127))
            (cutPB (tagKeyBits 1023 127) (roundKeyBits 1023 127) 8) codesB0 M T D0 8 P2) Rf))
        (secondSize 1023 127 m2 M e2) C0 p (annotate R tk P0) ≤
      2^128 * chainCount (pubDataKeys 1023 (127+1)) (Toeplitz.hash (127+1))
          (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1)) codes1 (List.range R)
          (fun kd => splitLeaf (A1 kd)
            (deviceLeaf (List.range R) p 3 (second (cutDB (tagKeyBits 1023 127))
              (cutKB (tagKeyBits 1023 127) (roundKeyBits 1023 127))
              (cutPB (tagKeyBits 1023 127) (roundKeyBits 1023 127) 8) codesB1 M T D1 8 P2) Rf))
          (secondSize 1023 127 m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2)) *
          (secondSize 1023 127 m2 M e2 * stageTotal 1023 127 m p e) :=
  toeplitz_ledger (s := 1023) (w := 127) codes0 codes1 hlen R 3 hR3 p hw tk hr P0 inc sk res 8 6400
    pilot5_bench_fit codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 Rf hR A0 A1 a0 C0 C1 b0 b1

end Profiles

end Rule
end Retry
