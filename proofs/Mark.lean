import Joint

set_option autoImplicit false

/-!
# Payoffs that read the sender's wait marks

Before this module, all bounds for games that account for the device (`Settle.lean`, `Known.lean`,
`Joint.lean`) required that the payoffs do not read Alice's wait marks (`Settle.BlindL`,
`Settle.BlindC`). The reason lay in the method of proof. The game `Settle.veilF`, in which a
mismatched late answer clears a wait, was reduced to the game `LateAcc.veilA`, in which the ledger
does not change after such an answer, by permuting ledger events: the mismatched answer was moved to
the end, where only payoffs that read wait marks can see it. For such payoffs the counts of the two
games differ (`Settle.faith_counts`), and there was no bound. Among them is a description of what
the devices do after a stop, if it depends on whether the sender is waiting for an answer.

Here this bound is obtained, with the same number, for payoffs after a stop that do not read the
rest of the strategy; in the games `Known.veilK` and `Joint.veilJ` this was already required by the
condition `Routes.Flat`. Which payoffs in which theorems may read wait marks is stated in the
section "Assumptions".

## How

The adversary itself knows for which attempts it brought Alice a mismatched string: these are its
own steps. It can write this into the log. The strategy `late N air lost dn P` is the strategy `P`
that after each such step brings the receiver a zero packet under the number `N + 2 + i`, where `i`
is the number of the attempt; there are no pieces with such numbers, and the step changes only the
log. The payoff `liftL N Lf` (`liftC N Cf`) reads these marks, applies to the ledger of the game
`veilA` the mismatched answers to the marked attempts, removes the marks from the log and computes
the original payoff on the result. A strategy with marks is an ordinary strategy, a value of the
same type. To decide where to put a mark, the translation uses three lists. It maintains the lists
`air` and `lost` as the game does, and in the equality `late_exact` they are common to the game and
the translation. The list `dn` (the attempts delivered to Bob) is not maintained in the game; its
relation to the ledger is recorded by the conditions of `late_exact`.

* `late_exact`, `wait_game`: the count of the game `Settle.veilF` of the strategy `P`, for any leaf
  payoff and payoffs after a stop that do not read the rest of the strategy, equals the count of the
  game `LateAcc.veilA` of the strategy with marks, for payoffs with a restored ledger. The equality
  is exact: for every hash key and every mask reserve.
* `wait_tilt`, `wait_bound`: therefore any bound for the game `LateAcc.accGame` that holds for the
  strategy with marks and payoffs with a restored ledger holds for the game `Settle.faithGame` of
  the original strategy and payoffs.
* `wait_carry_sec`, `wait_last_bad`: the last session: `19r + 3q + 4 · (p + 3r)` and
  `11r + 2q + 2 · (p + 3r)`, the numbers of `LateAcc.lean`.
* `wait_made`, `wait_made_bad`: a rolling session in which the blocks are composed by the device:
  the numbers `LateAcc.acc_made` and `acc_made_bad` (the bounds `Late.late_made`, `late_made_bad`
  with the addends `2 · (p + 3r)` and `p + 3r`), the same as for `Joint.joint_made`,
  `joint_made_bad`.
* `wait_known_carry_sec`, `wait_known_last_bad`: the same for the game `Known.veilK`.
* `wait_joint_carry_sec`, `wait_joint_last_bad`, `wait_joint_made`, `wait_joint_made_bad`: the same
  for the joint game `Joint.veilJ`: the numbers of `Joint.lean`, without the condition on wait
  marks.
* `mark_counts`, `mark_edges`: examples with small parameters and the boundaries of the conditions
  `Settle.Tame` and `Below`.

The numbers do not change because a strategy with marks is an ordinary strategy with the same
indices (`late_incomplete`, `late_skips`, `late_reserved`, `late_annotate`), and payoffs with a
restored ledger are bounded by the same number (`bounded_lift`) and, for the payoffs that the
theorems themselves build, have the same form (`lift_seen`, `lift_badLeaf`, `lift_badStop`,
`lift_roll`, `lift_chain`).

## Assumptions

* On the strategy: `Settle.Tame` (in the joint game `Joint.XTame`), as before; the conditions of the
  earlier theorems. The number of marks `N` does not enter the statements of the bounds: every
  strategy has a number above which it brings no packets (`below_exists`), and that one is taken.
* On the payoffs after a stop: they do not read the rest of the strategy (`Deaf`). In the games
  `Known.veilK` and `Joint.veilJ` this is part of the condition `Routes.Flat`, which was already
  there.
* Which payoffs may read wait marks. In the general theorems `late_exact`, `wait_game`, `wait_tilt`,
  `wait_bound` the leaf payoff is arbitrary. In the comparison of the two worlds of the last session
  (`wait_carry_sec` and its variants for `veilK` and the joint game) the leaf payoff is fixed (a
  verdict by the log), and wait marks may be read by the payoffs after a stop `C`, `D`. In the
  comparison of the two worlds of a rolling session (`wait_made`, `wait_joint_made`) they may be
  read also by the leaf payoffs `A`, `B`. In the bounds on the bad outcome (`…_last_bad`,
  `…_made_bad`) there is one parameter, the payoff `D` after a matching late answer; the other
  payoffs are fixed. All payoff parameters are bounded, as in the earlier theorems.
* On the block selection rule in the general theorems `late_exact`, `wait_game`, `wait_tilt`,
  `wait_bound`: it reads neither wait marks nor records of deliveries under the numbers from
  `N + 2`. The product's rules satisfy this (`Settle.blind_stream`, `Settle.blind_made`,
  `quiet_stream`, `Recall.quiet_madeText`); in the bounds for sessions there is no condition on the
  rule.

## What is not here

* For the game `Settle.veilF` there are now two sets of theorems: either the payoffs after a stop do
  not read wait marks (`Settle.lean`), or they do not read the rest of the strategy (here). For a
  payoff that reads both, there is no bound. The theorems `Settle.faith_…` therefore remain
  alongside the new ones: they cover, for example, a continuation that plays out the rest of the
  strategy.
* A block selection rule that reads wait marks is not considered: the bounds for sessions are
  written for the product's rules, and these do not read such marks.
* In the bounds for the last session the leaf verdict is a function of the log (`Conceal.seenV`) or
  a verdict on the bad outcome, as in `LateAcc.acc_carry_sec` and `acc_last_bad`: wait marks are
  read there by the payoffs after a stop. A leaf verdict that reads the ledger was not considered
  for the last session before either; in a rolling session the leaf payoffs `A`, `B` are arbitrary
  bounded ones.
* There are no examples on the boundaries of the condition `Deaf`, of the bound `r ≤ N` (the number
  of steps does not exceed the number of marks `N`) and of the conditions on the block selection
  rule. For the condition `Below` (the strategy makes no deliveries under numbers from `N + 2`,
  which are left to the marks) the boundary example is `high_not_below`.
* A mark is placed only after a step `early i z` for an attempt already delivered to Bob. An early
  answer to an attempt in flight and a string under the number of an attempt that did not exist do
  not change the ledger and receive no marks (`mark_counts`).
* Rolling sessions for the game `Known.veilK` with ordinary strategies are still not written out.
* The remaining discrepancies of the games with the device, named in `Settle.lean`, `Known.lean` and
  `Joint.lean`, remain: the condition `Tame`, waiting for attempts lost in flight, the condition
  `Routes.Flat`.
-/

namespace Retry
namespace Mark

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
open Retry.Late
open Retry.LateAcc
open Retry.Routes
open Retry.Settle
open Retry.Known
open Retry.Joint

/-! ## The ledger: which masks are consumed and whose waits it contains -/

section Ledger

/-- After an attempt under a spare mask, this mask is consumed. -/
theorem attempt_used (s : Sys) (i : Nat) (acc : Bool)
    (h : look Slot.off i s.alice.masks = .spare) :
    look Slot.off i (step s (.attempt i acc)).alice.masks = .used := by
  have lt : i < s.alice.masks.length :=
    look_lt Slot.off i _ (by rw [h]; exact fun e' => Slot.noConfusion e')
  rw [attempt_masks s i acc h, look_append Slot.off i _ _ (by rw [upd_length]; exact lt),
    look_upd Slot.off burn rfl, ite_eq_left rfl]
  show burn (look Slot.off i s.alice.masks) = Slot.used
  rw [h]
  rfl

/-- The waits after an event: the previous ones and, after an attempt, one new one, under the mask
of this attempt. -/
theorem pend_step (s : Sys) (ev : Ev) (x : Pend) (hx : x ∈ (step s ev).alice.pend) :
    x ∈ s.alice.pend ∨ ∃ acc, ev = .attempt x.mask acc := by
  cases ev with
  | attempt j acc =>
    rw [step_attempt] at hx
    split at hx
    · cases List.mem_cons.mp hx with
      | inl h1 => exact .inr ⟨acc, by rw [h1]⟩
      | inr h1 => exact .inl h1
    · exact .inl hx
  | confirm j ok =>
    rw [confirm_pend] at hx
    exact .inl (mem_dropP j x _ hx)
  | stray j => exact .inl hx
  | restartA => exact nomatch hx
  | restartB => exact .inl hx

/-- An event that is not an attempt adds no new waits. -/
theorem pend_keep (s : Sys) (ev : Ev) (dn : List Nat)
    (h2 : ∀ x : Pend, x ∈ s.alice.pend → x.mask ∈ dn) (hev : ∀ j acc, ev ≠ .attempt j acc) :
    ∀ x : Pend, x ∈ (step s ev).alice.pend → x.mask ∈ dn := fun x hx =>
  match pend_step s ev x hx with
  | .inl h1 => h2 x h1
  | .inr ⟨acc, ea⟩ => absurd ea (hev _ acc)

end Ledger

/-! ## Marks in the log -/

section Log

variable {d v w c m : Nat}

theorem unmark_drop (N n : Nat) (p : Packet d v) (ok : Bool) (log : List (Event d v w c m))
    (hle : N + 2 ≤ n) :
    Recall.unmark N (.inr (.checked n p ok) :: log) = Recall.unmark N log := by
  show (if N + 2 ≤ n then _ else _) = _
  split
  · rfl
  · exact absurd hle (by assumption)

theorem unmark_keep (N n : Nat) (p : Packet d v) (ok : Bool) (log : List (Event d v w c m))
    (hlt : ¬ N + 2 ≤ n) :
    Recall.unmark N (.inr (.checked n p ok) :: log) =
      .inr (.checked n p ok) :: Recall.unmark N log := by
  show (if N + 2 ≤ n then _ else _) = _
  split
  · exact absurd (by assumption) hlt
  · rfl

theorem heard_keep (N n : Nat) (p : Packet d v) (ok : Bool) (log : List (Event d v w c m))
    (hlt : ¬ N + 2 ≤ n) :
    Recall.heard N (.inr (.checked n p ok) :: log) = Recall.heard N log := by
  show (if N + 2 ≤ n then _ else _) = _
  split
  · exact absurd (by assumption) hlt
  · rfl

/-- A log from which the records under numbers from `N + 2` have already been removed does not
change on a second removal. -/
theorem unmark_idem (N : Nat) : ∀ (log : List (Event d v w c m)),
    Recall.unmark N (Recall.unmark N log) = Recall.unmark N log
  | [] => rfl
  | .inl t :: log =>
    congrArg (fun l => (.inl t : Event d v w c m) :: l) (unmark_idem N log)
  | .inr (.sent n p) :: log =>
    congrArg (fun l => (.inr (.sent n p) : Event d v w c m) :: l) (unmark_idem N log)
  | .inr (.checked n p ok) :: log => by
    by_cases hle : N + 2 ≤ n
    · rw [unmark_drop N n p ok log hle]
      exact unmark_idem N log
    · rw [unmark_keep N n p ok log hle, unmark_keep N n p ok _ hle, unmark_idem N log]

/-- The state of the data game without marks: the pieces and the forgery flag are the same, and the
records of deliveries under numbers from `N + 2` are removed from the log. -/
def base (N : Nat) (st : State d v w c m) : State d v w c m :=
  ⟨st.cells, st.bad, Recall.unmark N st.log⟩

/-- The numbers from the log records of deliveries under numbers from `N + 2`, from older to newer:
the record's number minus `N + 2`. In the game from the start of a strategy with marks, which itself
makes no such deliveries (`Below`), these are the numbers of the attempts for which Alice was
brought a mismatched string after delivery. -/
def tally (N : Nat) (st : State d v w c m) : List Nat := (Recall.heard N st.log).reverse

/-- The relation between two states of the data game: `st'` is `st` with marks under numbers from
`N + 2` added to its log, and the numbers of the marks in order are the list `D`. -/
def Tie (N : Nat) (D : List Nat) (st st' : State d v w c m) : Prop :=
  st'.cells = st.cells ∧ st'.bad = st.bad ∧ Recall.unmark N st'.log = st.log ∧ tally N st' = D

theorem tie_start (N : Nat) : Tie N [] (State.start : State d v w c m) State.start :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem tie_base (N : Nat) (D : List Nat) (st st' : State d v w c m) (hT : Tie N D st st') :
    base N st' = st := by
  obtain ⟨hc, hb, hl, _⟩ := hT
  cases st
  show (⟨st'.cells, st'.bad, Recall.unmark N st'.log⟩ : State d v w c m) = _
  rw [hc, hb, hl]

theorem tie_tally (N : Nat) (D : List Nat) (st st' : State d v w c m) (hT : Tie N D st st') :
    tally N st' = D := hT.2.2.2

theorem tie_same (N : Nat) (D : List Nat) (st st' : State d v w c m) (hT : Tie N D st st') :
    Recall.Same N st st' := by
  obtain ⟨hc, hb, hl, _⟩ := hT
  refine ⟨hc.symm, hb.symm, ?_⟩
  rw [← hl, unmark_idem]

theorem tie_send (N : Nat) (D : List Nat) (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d)
    (st st' : State d v w c m) (hT : Tie N D st st') :
    (stepSend h n x st').1 = (stepSend h n x st).1 ∧
      Tie N D (stepSend h n x st).2 (stepSend h n x st').2 := by
  obtain ⟨hc, hb, hl, hd⟩ := hT
  unfold stepSend
  rw [hc]
  exact ⟨rfl, rfl, hb, congrArg (fun l => (.inr (.sent n _) : Event d v w c m) :: l) hl, hd⟩

theorem tie_check (N : Nat) (D : List Nat) (h : BitVec d → BitVec v) (n : Nat)
    (p : Packet d v) (st st' : State d v w c m) (hn : n < N + 2) (hT : Tie N D st st') :
    (stepCheck h n p st').1 = (stepCheck h n p st).1 ∧
      opened h n p st' = opened h n p st ∧
      Tie N D (stepCheck h n p st).2 (stepCheck h n p st').2 := by
  obtain ⟨hc, hb, hl, hd⟩ := hT
  have hlt : ¬ N + 2 ≤ n := by omega
  unfold stepCheck opened
  rw [hc, hb]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · show Recall.unmark N (.inr (.checked n p _) :: st'.log) = .inr (.checked n p _) :: st.log
    rw [unmark_keep N n p _ _ hlt, hl]
  · show (Recall.heard N (.inr (.checked n p _) :: st'.log)).reverse = D
    rw [heard_keep N n p _ _ hlt]
    exact hd

theorem tie_grow (N : Nat) (D : List Nat) (st st' : State d v w c m) (ack acc : Bool)
    (ca cb : BitVec (d + v)) (rp : Option (BitVec c)) (hT : Tie N D st st') :
    Tie N D (vGrow st ack acc ca cb rp) (vGrow st' ack acc ca cb rp) := by
  obtain ⟨hc, hb, hl, hd⟩ := hT
  unfold vGrow
  rw [hc]
  exact ⟨rfl, hb, congrArg (fun l => (.inl _ : Event d v w c m) :: l) hl, hd⟩

/-- The mark step: the delivery of a zero packet under the number `N + 2 + i` adds the number `i` to
the list of numbers and changes nothing else. -/
theorem tie_mark (N : Nat) (D : List Nat) (i : Nat) (st st' : State d v w c m)
    (hT : Tie N D st st') :
    Tie N (D ++ [i]) st
      ⟨st'.cells, st'.bad, .inr (.checked (N + 2 + i) (0, 0) false) :: st'.log⟩ := by
  obtain ⟨hc, hb, hl, hd⟩ := hT
  refine ⟨hc, hb, (Recall.unmark_note N i _ _ _).trans hl, ?_⟩
  show (Recall.heard N (.inr (.checked (N + 2 + i) (0, 0) false) :: st'.log)).reverse =
    D ++ [i]
  rw [Recall.heard_note, List.reverse_cons]
  exact congrArg (fun l => l ++ [i]) hd

end Log

/-! ## A strategy that marks mismatched late answers -/

section Plans

variable {d v w c m : Nat}

/-- The strategy makes no deliveries under numbers from `N + 2`: these numbers are left to the
marks. -/
def Below (N : Nat) : {e r q : Nat} → VPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, Below N (next p)
  | _, _, _, .deliver n _ next => n < N + 2 ∧ ∀ ok, Below N (next ok)
  | _, _, _, .start _ _ next refused => (∀ ko to, Below N (next ko to)) ∧ Below N refused
  | _, _, _, .land _ _ _ _ next absent => (∀ acc rp, Below N (next acc rp)) ∧ Below N absent
  | _, _, _, .early _ _ next => Below N next
  | _, _, _, .confirm _ next => ∀ b, Below N (next b)
  | _, _, _, .restartA next => Below N next
  | _, _, _, .restartB next => Below N next
  | _, _, _, .solo _ _ _ next => Below N next

/-- The strategy `P` with marks. After each step `early i z` that is not an early answer to an
attempt in flight and refers to an attempt already delivered to Bob, there is a step
`deliver (N + 2 + i) (0, 0)`: a zero packet under a number that is not among the pieces. In the game
such a step changes only the log (`Transfer.check_beyond`). The other steps are the same, the
indices of the strategy do not change.

To know where to put a mark, the translation maintains three lists, as the game maintains them:
attempts in flight (`air`), attempts in flight that Alice no longer waits for (`lost`), and the
numbers of attempts delivered to Bob (`dn`). The strategy knows all this itself: these are its own
steps and the branches it has followed. -/
def late (N : Nat) : {e r q : Nat} → List Nat → List Nat → List Nat →
    VPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, _, _, _, .done => .done
  | _, _, _, air, lost, dn, .send n j next => .send n j (fun p => late N air lost dn (next p))
  | _, _, _, air, lost, dn, .deliver n p next =>
    .deliver n p (fun ok => late N air lost dn (next ok))
  | _, _, _, air, lost, dn, .start i taps next refused =>
    .start i taps (fun ko to => late N (i :: air) lost dn (next ko to))
      (late N air lost dn refused)
  | _, _, _, air, lost, dn, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo
      (fun acc rp => late N (without i air) (without i lost) (i :: dn) (next acc rp))
      (late N air lost dn absent)
  | _, _, _, air, lost, dn, .early i z next =>
    if awaits air lost i then .early i z (late N air (i :: lost) dn next)
    else if i ∈ dn then
      .early i z (.deliver (N + 2 + i) (0, 0) (fun _ => late N air lost dn next))
    else .early i z (late N air lost dn next)
  | _, _, _, air, lost, dn, .confirm i next =>
    .confirm i (fun b => late N air lost dn (next b))
  | _, _, _, air, _, dn, .restartA next => .restartA (late N air air dn next)
  | _, _, _, air, lost, dn, .restartB next => .restartB (late N air lost dn next)
  | _, _, _, air, lost, dn, .solo i key tg next => .solo i key tg (late N air lost dn next)

end Plans

/-! ## Payoffs that restore the device's ledger from the marks -/

section Lift

variable {K : Type} {d v w c m : Nat}

/-- A leaf payoff that first restores the device's ledger and the state without marks: the
mismatched answers to the attempts with numbers from the marks of the log are applied to the ledger,
and the marks are removed from the log. -/
def liftL (N : Nat) (Lf : LeafPay d v w c m) : LeafPay d v w c m :=
  fun e s air lost g st hist => Lf e (settle (tally N st) s) air lost g (base N st) hist

/-- The same for a payoff after a stop. The rest of the strategy is passed to the payoff as it is;
in the game of the strategy with marks it is the rest with marks. Therefore the equality
`late_exact` requires that the payoff does not read the rest of the strategy (`Deaf`). -/
def liftC (N : Nat) (Cf : Cont K d v w c m) : Cont K d v w c m :=
  fun e _ _ stop k s mm air lost g st hist next pool fl =>
    Cf e stop k (settle (tally N st) s) mm air lost g (base N st) hist next pool fl

/-- A payoff after a stop does not read the rest of the strategy. -/
def Deaf (Cf : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    (next next' : VPlan d v w c m e r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m),
    Cf e stop k s mm air lost g st hist next pool fl =
      Cf e stop k s mm air lost g st hist next' pool fl

theorem deaf_of_flat (Cf : Cont K d v w c m) (hF : Flat Cf) : Deaf Cf :=
  fun e r q stop k s mm air lost g st hist next next' pool fl =>
    hF e r q stop k s mm air lost g st hist next next' pool fl fl

theorem liftC_tie (N : Nat) (Cf : Cont K d v w c m) (dC : Deaf Cf) (e : Nat) {r q : Nat}
    (stop : StopAt d v w c) (k : K) (D : List Nat) (s : Sys) (mm : Memo)
    (air lost : List Nat) (g : Watch) (st st' : State d v w c m) (hist : List (BitVec d))
    (next next' : VPlan d v w c m e r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (hT : Tie N D st st') :
    Cf e stop k (settle D s) mm air lost g st hist next pool fl =
      liftC N Cf e stop k s mm air lost g st' hist next' pool fl := by
  show _ = Cf e stop k (settle (tally N st') s) mm air lost g (base N st') hist next' pool fl
  rw [tie_base N D st st' hT, tie_tally N D st st' hT]
  exact dC e r q stop k _ mm air lost g st hist next next' pool fl

end Lift

/-! ## The main equality -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- The main equality. The count of the game `Settle.veilF` of the strategy `P`, for any leaf payoff
and payoffs after a stop that do not read the rest of the strategy, equals the count of the game
`LateAcc.veilA` of the strategy with marks `late N air lost dn P`, for payoffs that restore the
device's ledger from the marks (`liftL`, `liftC`): for every hash key and every mask reserve, from
any state in which the relation between the two games holds.

Conditions on the strategy: it does not place a step `confirm i` after a step `early i`
(`Settle.Tame`) and makes no deliveries under numbers from `N + 2` (`Below`). Condition on the block
selection rule: it reads neither Alice's wait marks nor records of deliveries under numbers from
`N + 2` (`Settle.BlindT`, `Recall.QuietText`). There is one condition on the payoffs after a stop:
they do not read the rest of the strategy (`Deaf`); the leaf payoff is arbitrary.

The relation between the games. The ledger of the game `veilF` is obtained from the ledger of the
game `veilA` by the mismatched answers to the attempts of the list `D`; the strategy places no step
`confirm i` for the attempts of this list (`Settle.NoConfirm`); the list of waits of the ledger of
the game `veilA` is in order (`Settle.Neat`); the masks of the attempts of the list `D` are
consumed. The log of the game `veilA` is the log of the game `veilF` with marks whose numbers in
order are exactly `D` (`Tie`). The lists `air`, `lost` are common to the games, and the
translation's list `dn` contains the numbers of all attempts that have a wait in the ledger, and the
masks of all attempts in `dn` are consumed. The pieces now and the deliveries ahead together number
at most `N` (`st'.cells.length + r ≤ N`). -/
theorem late_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (N : Nat) (bt : BlindT txt) (qt : Recall.QuietText N txt)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (dC : Deaf Cf) (dM : Deaf Mf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (D : List Nat) (s : Sys) (mm : Memo)
      (air lost dn : List Nat) (g : Watch) (st st' : State d v w c m)
      (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m)
      (pa : Pending c) (mu : List Nat) (pb : Pending c),
      Tame P → (∀ i, i ∈ D → NoConfirm i P) → Neat s →
      (∀ i, i ∈ D → look Slot.off i s.alice.masks = .used) →
      (∀ i, i ∈ dn → look Slot.off i s.alice.masks = .used) →
      (∀ x : Pend, x ∈ s.alice.pend → x.mask ∈ dn) →
      Tie N D st st' → st'.cells.length + r ≤ N → Below N P →
      veilF hash h txt Lf Cf Mf k (settle D s) mm air lost g st hist P pool fl pa mu pb =
        veilA hash h txt (liftL N Lf) (liftC N Cf) (liftC N Mf) k s mm air lost g st' hist
          (late N air lost dn P) pool fl pa mu pb
  | _, _, _, .done, D, s, _, air, lost, _, g, st, st', hist, _, _, _, _, _, _, _, _, _, _, _,
      hT, _, _ => by
    simp only [veilF, veilA, late, liftL]
    rw [tie_base N D st st' hT, tie_tally N D st st' hT]
  | _, _, _, .send n j next, D, s, mm, air, lost, dn, g, st, st', hist, pool, fl, pa, mu, pb,
      tm, hD, hn, hu, h1, h2, hT, hc, hb => by
    simp only [veilF, veilA, late]
    rw [blindT_settle txt bt j D s st, settle_holdsA D s n, settle_aliceSends toBob D s n,
      qt j s st st' (tie_same N D st st' hT)]
    refine feed_same _ _ _ _ _ (fun x => ?_)
      (late_exact hash h txt N bt qt Lf Cf Mf dC dM k (next (0, 0)) D s mm air lost dn g st st'
        hist pool fl pa mu pb (tm _) (fun i hi => hD i hi _) hn hu h1 h2 hT hc (hb _))
    have ss := tie_send N D h n x st st' hT
    have ln : (stepSend h n x st').2.cells.length = st'.cells.length :=
      modifyAt_length _ _ _ _
    split
    · exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k (next (0, 0)) D s mm air lost dn g
        st st' hist pool fl pa mu pb (tm _) (fun i hi => hD i hi _) hn hu h1 h2 hT hc (hb _)
    · rw [ss.1]
      exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k _ D s mm air lost dn g _ _ hist pool
        fl pa mu pb (tm _) (fun i hi => hD i hi _) hn hu h1 h2 ss.2 (by rw [ln]; exact hc)
        (hb _)
  | _, _, _, .deliver n p next, D, s, mm, air, lost, dn, g, st, st', hist, pool, fl, pa, mu,
      pb, tm, hD, hn, hu, h1, h2, hT, hc, hb => by
    simp only [veilF, veilA, late]
    have ss := tie_check N D h n p st st' hb.1 hT
    have ln : (stepCheck h n p st').2.cells.length = st'.cells.length :=
      modifyAt_length _ _ _ _
    rw [ss.1, ss.2.1]
    exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k _ D s mm air lost dn g _ _ _ pool fl
      pa mu pb (tm _) (fun i hi => hD i hi _) hn hu h1 h2 ss.2.2 (by rw [ln]; exact hc)
      (hb.2 _)
  | _, _, _, .start i taps next refused, D, s, mm, air, lost, dn, g, st, st', hist, pool, fl,
      pa, mu, pb, tm, hD, hn, hu, h1, h2, hT, hc, hb => by
    simp only [veilF, veilA, late]
    rw [settle_mayStart D s air i]
    split
    · refine feed_same _ _ _ _ _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k _ D s mm (i :: air) lost dn g st st'
        hist _ _ pa _ pb (tm.1 _ _) (fun j hj => (hD j hj).1 _ _) hn hu h1 h2 hT hc
        (hb.1 _ _)
    · exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k refused D s mm air lost dn g st st'
        hist pool fl pa mu pb tm.2 (fun j hj => (hD j hj).2) hn hu h1 h2 hT hc hb.2
  | _, _, _, .land i edits tagEdits echo next absent, D, s, mm, air, lost, dn, g, st, st',
      hist, pool, fl, pa, mu, pb, tm, hD, hn, hu, h1, h2, hT, hc, hb => by
    simp only [veilF, veilA, late]
    rw [settle_inAir D s air i]
    split
    · rename_i hin
      have hsp : look Slot.off i s.alice.masks = .spare :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp hin).2
      refine feed_same _ _ _ _ _ (fun f => ?_) rfl
      rw [settle_step (.attempt i _) D s hn hu (fun _ _ _ hh => nomatch hh), settle_tried]
      exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k _ D _ _ _ _ _ _ _ _ hist _ _ _ _ _
        (tm.1 _ _) (fun j hj => (hD j hj).1 _ _) (neat_step s _ hn)
        (fun j hj => alice_used_stays s _ j (hu j hj))
        (fun j hj => by
          cases List.mem_cons.mp hj with
          | inl e1 =>
            rw [e1]
            exact attempt_used s i _ hsp
          | inr e1 => exact alice_used_stays s _ j (h1 j e1))
        (fun x hx => by
          cases pend_step s _ x hx with
          | inl e1 => exact List.mem_cons_of_mem _ (h2 x e1)
          | inr e1 =>
            obtain ⟨a, ea⟩ := e1
            rw [← (Ev.attempt.inj ea).1]
            exact List.mem_cons_self)
        (tie_grow N D st st' _ _ _ _ _ hT)
        (by
          show (st'.cells ++ [_]).length + _ ≤ N
          rw [List.length_append, List.length_singleton]
          omega)
        (hb.1 _ _)
    · exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k absent D s mm air lost dn g st st'
        hist pool fl pa mu pb tm.2 (fun j hj => (hD j hj).2) hn hu h1 h2 hT hc hb.2
  | _, _, _, .early i z next, D, s, mm, air, lost, dn, g, st, st', hist, pool, fl, pa, mu, pb,
      tm, hD, hn, hu, h1, h2, hT, hc, hb => by
    cases ha : awaits air lost i with
    | true =>
      have e1 : late N air lost dn (VPlan.early i z next) =
          .early i z (late N air (i :: lost) dn next) := by
        rw [late, ite_eq_left ha]
      rw [e1]
      simp only [veilF, veilA, ha, ↓reduceIte]
      refine feed_same _ _ _ _ _ (fun f => ?_)
        (late_exact hash h txt N bt qt Lf Cf Mf dC dM k next D s mm air (i :: lost) dn g st st'
          hist pool fl pa mu pb tm.2 hD hn hu h1 h2 hT hc hb)
      split
      · exact liftC_tie N Cf dC _ _ k D s mm air lost g st st' hist _ _ pool fl hT
      · exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k next D s mm air (i :: lost) dn g
          st st' hist pool fl pa mu pb tm.2 hD hn hu h1 h2 hT hc hb
    | false =>
      have hna : ¬ awaits air lost i = true := by
        rw [ha]
        exact Bool.false_ne_true
      by_cases hi : i ∈ dn
      · have e1 : late N air lost dn (VPlan.early i z next) =
            .early i z (.deliver (N + 2 + i) (0, 0) (fun _ => late N air lost dn next)) := by
          rw [late, ite_eq_right hna, ite_eq_left hi]
        rw [e1]
        simp only [veilF, veilA, ha, Bool.false_eq_true, ↓reduceIte]
        have key : ∀ (pa' pb' : Pending c),
            veilF hash h txt Lf Cf Mf k (step (settle D s) (.confirm i false)) mm air lost g st
                hist next pool fl pa' mu pb' =
              veilA hash h txt (liftL N Lf) (liftC N Cf) (liftC N Mf) k s mm air lost g
                (stepCheck h (N + 2 + i) (0, 0) st').2
                (note hist (opened h (N + 2 + i) (0, 0) st'))
                (late N air lost dn next) pool fl pa' mu pb' := by
          intro pa' pb'
          have nb := check_beyond h (N + 2 + i) (0, 0) st' (by omega)
          rw [nb.2.1, nb.2.2, ← settle_snoc D i s]
          exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k next (D ++ [i]) s mm air lost dn
            g st _ hist pool fl pa' mu pb' tm.2
            (fun j hj => by
              cases List.mem_append.mp hj with
              | inl h3 => exact hD j h3
              | inr h3 =>
                rw [List.mem_singleton.mp h3]
                exact tm.1)
            hn
            (fun j hj => by
              cases List.mem_append.mp hj with
              | inl h3 => exact hu j h3
              | inr h3 =>
                rw [List.mem_singleton.mp h3]
                exact h1 i hi)
            h1 h2 (tie_mark N D i st st' hT) hc hb
        refine feed_same _ _ _ _ _ (fun y => ?_) ?_
        · split
          · exact liftC_tie N Mf dM _ _ k D s mm air lost g st st' hist _ _ pool fl hT
          · refine feed_same _ _ _ _ _ (fun x => ?_) (key _ _)
            split
            · exact liftC_tie N Mf dM _ _ k D s mm air lost g st st' hist _ _ pool fl hT
            · exact key _ _
        · refine feed_same _ _ _ _ _ (fun x => ?_) (key _ _)
          split
          · exact liftC_tie N Mf dM _ _ k D s mm air lost g st st' hist _ _ pool fl hT
          · exact key _ _
      · have e1 : late N air lost dn (VPlan.early i z next) =
            .early i z (late N air lost dn next) := by
          rw [late, ite_eq_right hna, ite_eq_right hi]
        rw [e1]
        simp only [veilF, veilA, ha, Bool.false_eq_true, ↓reduceIte]
        have hno : findP i (settle D s).alice.pend = none := by
          cases hf : findP i (settle D s).alice.pend with
          | none => rfl
          | some e0 =>
            have hm := Await.findP_mem i _ e0 hf
            have hin := h2 e0 (settle_pend_sub D s e0 hm.1)
            rw [hm.2] at hin
            exact absurd hin hi
        have key : ∀ (pa' pb' : Pending c),
            veilF hash h txt Lf Cf Mf k (step (settle D s) (.confirm i false)) mm air lost g st
                hist next pool fl pa' mu pb' =
              veilA hash h txt (liftL N Lf) (liftC N Cf) (liftC N Mf) k s mm air lost g st'
                hist (late N air lost dn next) pool fl pa' mu pb' := by
          intro pa' pb'
          rw [confirm_none (settle D s) i false hno]
          exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k next D s mm air lost dn g st st'
            hist pool fl pa' mu pb' tm.2 hD hn hu h1 h2 hT hc hb
        refine feed_same _ _ _ _ _ (fun y => ?_) ?_
        · split
          · exact liftC_tie N Mf dM _ _ k D s mm air lost g st st' hist _ _ pool fl hT
          · refine feed_same _ _ _ _ _ (fun x => ?_) (key _ _)
            split
            · exact liftC_tie N Mf dM _ _ k D s mm air lost g st st' hist _ _ pool fl hT
            · exact key _ _
        · refine feed_same _ _ _ _ _ (fun x => ?_) (key _ _)
          split
          · exact liftC_tie N Mf dM _ _ k D s mm air lost g st st' hist _ _ pool fl hT
          · exact key _ _
  | _, _, _, .confirm i next, D, s, mm, air, lost, dn, g, st, st', hist, pool, fl, pa, mu, pb,
      tm, hD, hn, hu, h1, h2, hT, hc, hb => by
    simp only [veilF, veilA, late]
    have hi : ¬ i ∈ D := fun hh => (hD i hh).1 rfl
    refine feed_same _ _ _ _ _ (fun ok => ?_)
      (late_exact hash h txt N bt qt Lf Cf Mf dC dM k (next false) D s mm air lost dn g st st'
        hist pool fl pa mu pb (tm _) (fun j hj => (hD j hj).2 _) hn hu h1 h2 hT hc (hb _))
    rw [settle_step (.confirm i ok) D s hn hu
        (fun j hj _ hh => (hD j hj).1 (Ev.confirm.inj hh).1),
      settle_answered g toBob i ok st.cells D s hn hi, settle_gives i ok D s hn hi, hT.1]
    exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k _ D _ mm air lost dn _ st st' hist
      pool fl pa mu pb (tm _) (fun j hj => (hD j hj).2 _) (neat_step s _ hn)
      (fun j hj => alice_used_stays s _ j (hu j hj))
      (fun j hj => alice_used_stays s _ j (h1 j hj))
      (pend_keep s _ dn h2 (fun _ _ hh => nomatch hh)) hT hc (hb _)
  | _, _, _, .restartA next, D, s, mm, air, lost, dn, g, st, st', hist, pool, fl, pa, mu, pb,
      tm, hD, hn, hu, h1, h2, hT, hc, hb => by
    simp only [veilF, veilA, late]
    rw [settle_step .restartA D s hn hu (fun _ _ _ hh => nomatch hh)]
    exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k next D _ mm air air dn g st st' hist
      pool fl [] mu [] tm hD (neat_step s _ hn)
      (fun j hj => alice_used_stays s _ j (hu j hj))
      (fun j hj => alice_used_stays s _ j (h1 j hj))
      (pend_keep s _ dn h2 (fun _ _ hh => nomatch hh)) hT hc hb
  | _, _, _, .restartB next, D, s, mm, air, lost, dn, g, st, st', hist, pool, fl, pa, mu, pb,
      tm, hD, hn, hu, h1, h2, hT, hc, hb => by
    simp only [veilF, veilA, late]
    rw [settle_step .restartB D s hn hu (fun _ _ _ hh => nomatch hh)]
    exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k next D _ mm air lost dn g st st' hist
      pool fl pa mu pb tm hD (neat_step s _ hn)
      (fun j hj => alice_used_stays s _ j (hu j hj))
      (fun j hj => alice_used_stays s _ j (h1 j hj))
      (pend_keep s _ dn h2 (fun _ _ hh => nomatch hh)) hT hc hb
  | _, _, _, .solo i key tg next, D, s, mm, air, lost, dn, g, st, st', hist, pool, fl, pa, mu,
      pb, tm, hD, hn, hu, h1, h2, hT, hc, hb => by
    simp only [veilF, veilA, late]
    refine solo_same _ _ _ _ _ _ _ _ _
      (liftC_tie N Cf dC _ _ k D s mm air lost g st st' hist _ _ pool fl hT) (fun rest => ?_)
    rw [settle_step (.stray i) D s hn hu (fun _ _ _ hh => nomatch hh)]
    exact late_exact hash h txt N bt qt Lf Cf Mf dC dM k next D _ mm air lost dn g st st' hist
      rest fl pa mu pb tm hD (neat_step s _ hn)
      (fun j hj => alice_used_stays s _ j (hu j hj))
      (fun j hj => alice_used_stays s _ j (h1 j hj))
      (pend_keep s _ dn h2 (fun _ _ hh => nomatch hh)) hT (by omega) hb

end Game

/-! ## Every strategy has a number above which it brings no packets -/

section Finite

/-- A type has a complete list of values. -/
def Listed (X : Type) : Prop := ∃ l : List X, ∀ x : X, x ∈ l

theorem listed_bool : Listed Bool :=
  ⟨[false, true], fun b => by
    cases b
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem listed_bv (n : Nat) : Listed (BitVec n) := ⟨words n, words_mem⟩

theorem listed_option {X : Type} (hX : Listed X) : Listed (Option X) := by
  obtain ⟨l, hl⟩ := hX
  refine ⟨none :: l.map some, fun o => ?_⟩
  cases o with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hl x, rfl⟩)

theorem listed_prod {X Y : Type} (hX : Listed X) (hY : Listed Y) : Listed (X × Y) := by
  obtain ⟨l, hl⟩ := hX
  obtain ⟨t, ht⟩ := hY
  refine ⟨l.flatMap (fun a => t.map (fun b => (a, b))), fun xy => ?_⟩
  exact List.mem_flatMap.mpr ⟨xy.1, hl xy.1, List.mem_map.mpr ⟨xy.2, ht xy.2, rfl⟩⟩

theorem listed_tape {X : Type} (hX : Listed X) : ∀ n : Nat, Listed (Tape X n)
  | 0 => ⟨[.nil], fun t => by
      cases t
      exact List.mem_cons_self⟩
  | n+1 => by
    obtain ⟨l, hl⟩ := hX
    obtain ⟨ts, hts⟩ := listed_tape ⟨l, hl⟩ n
    refine ⟨l.flatMap (fun x => ts.map (Tape.cons x)), fun t => ?_⟩
    cases t with
    | cons x t' =>
      exact List.mem_flatMap.mpr ⟨x, hl x, List.mem_map.mpr ⟨t', hts t', rfl⟩⟩

/-- If for every value of a finite type there is a suitable number, and the suitable numbers go
upward, then there is one number suitable for all values. -/
theorem listed_sup {X : Type} (hX : Listed X) (Q : X → Nat → Prop)
    (mono : ∀ x a b, a ≤ b → Q x a → Q x b) (hq : ∀ x, ∃ N, Q x N) : ∃ N, ∀ x, Q x N := by
  obtain ⟨l, hl⟩ := hX
  have all : ∀ t : List X, ∃ N, ∀ x, x ∈ t → Q x N := by
    intro t
    induction t with
    | nil => exact ⟨0, fun _ hh => nomatch hh⟩
    | cons a t ih =>
      obtain ⟨N1, h1⟩ := ih
      obtain ⟨N2, h2⟩ := hq a
      refine ⟨N1 + N2, fun x hx => ?_⟩
      cases List.mem_cons.mp hx with
      | inl e1 =>
        rw [e1]
        exact mono a N2 _ (Nat.le_add_left _ _) h2
      | inr e1 => exact mono x N1 _ (Nat.le_add_right _ _) (h1 x e1)
  obtain ⟨N, hN⟩ := all l
  exact ⟨N, fun x => hN x (hl x)⟩

end Finite

section Bounds

variable {d v w c m : Nat}

theorem below_mono (N N' : Nat) (hle : N ≤ N') :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Below N P → Below N' P
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => below_mono N N' hle (next p) (h p)
  | _, _, _, .deliver _ _ next, h =>
    ⟨Nat.lt_of_lt_of_le h.1 (Nat.add_le_add_right hle 2),
      fun ok => below_mono N N' hle (next ok) (h.2 ok)⟩
  | _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => below_mono N N' hle (next ko to) (h.1 ko to),
      below_mono N N' hle refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => below_mono N N' hle (next acc rp) (h.1 acc rp),
      below_mono N N' hle absent h.2⟩
  | _, _, _, .early _ _ next, h => below_mono N N' hle next h
  | _, _, _, .confirm _ next, h => fun b => below_mono N N' hle (next b) (h b)
  | _, _, _, .restartA next, h => below_mono N N' hle next h
  | _, _, _, .restartB next, h => below_mono N N' hle next h
  | _, _, _, .solo _ _ _ next, h => below_mono N N' hle next h

/-- Every strategy has a number `N` above which it brings no packets: a strategy is a finite tree.
-/
theorem below_exists : ∀ {e r q : Nat} (P : VPlan d v w c m e r q), ∃ N, Below N P
  | _, _, _, .done => ⟨0, trivial⟩
  | _, _, _, .send _ _ next =>
    listed_sup (listed_prod (listed_bv d) (listed_bv v)) (fun p N => Below N (next p))
      (fun p a b hab hq => below_mono a b hab (next p) hq) (fun p => below_exists (next p))
  | _, _, _, .deliver n _ next => by
    obtain ⟨N1, h1⟩ := listed_sup listed_bool (fun ok N => Below N (next ok))
      (fun ok a b hab hq => below_mono a b hab (next ok) hq) (fun ok => below_exists (next ok))
    exact ⟨N1 + n, by omega,
      fun ok => below_mono N1 _ (Nat.le_add_right _ _) (next ok) (h1 ok)⟩
  | _, _, _, .start _ _ next refused => by
    obtain ⟨N1, h1⟩ := listed_sup
      (listed_tape (listed_option (listed_bv (((d + v) + c) + (w + w)))) (m+1))
      (fun ko N => ∀ to, Below N (next ko to))
      (fun ko a b hab hq to => below_mono a b hab (next ko to) (hq to))
      (fun ko => listed_sup (listed_tape (listed_option (listed_bv w)) (m+1))
        (fun to N => Below N (next ko to))
        (fun to a b hab hq => below_mono a b hab (next ko to) hq)
        (fun to => below_exists (next ko to)))
    obtain ⟨N2, h2⟩ := below_exists refused
    exact ⟨N1 + N2, fun ko to => below_mono N1 _ (Nat.le_add_right _ _) _ (h1 ko to),
      below_mono N2 _ (Nat.le_add_left _ _) _ h2⟩
  | _, _, _, .land _ _ _ _ next absent => by
    obtain ⟨N1, h1⟩ := listed_sup listed_bool (fun acc N => ∀ rp, Below N (next acc rp))
      (fun acc a b hab hq rp => below_mono a b hab (next acc rp) (hq rp))
      (fun acc => listed_sup (listed_option (listed_bv c))
        (fun rp N => Below N (next acc rp))
        (fun rp a b hab hq => below_mono a b hab (next acc rp) hq)
        (fun rp => below_exists (next acc rp)))
    obtain ⟨N2, h2⟩ := below_exists absent
    exact ⟨N1 + N2, fun acc rp => below_mono N1 _ (Nat.le_add_right _ _) _ (h1 acc rp),
      below_mono N2 _ (Nat.le_add_left _ _) _ h2⟩
  | _, _, _, .early _ _ next => below_exists next
  | _, _, _, .confirm _ next =>
    listed_sup listed_bool (fun b N => Below N (next b))
      (fun b x y hxy hq => below_mono x y hxy (next b) hq) (fun b => below_exists (next b))
  | _, _, _, .restartA next => below_exists next
  | _, _, _, .restartB next => below_exists next
  | _, _, _, .solo _ _ _ next => below_exists next

/-- The annotation `Transfer.annotate` brings packets only under the numbers `R` and `R + 1`. -/
theorem below_annotate (N R : Nat) (hR : R ≤ N) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Below N P → Below N (annotate R tk P)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send n j next, h => by
    rw [annotate]
    cases tk j with
    | true =>
      exact ⟨by omega, fun _ p => below_annotate N R hR tk (next p) (h p)⟩
    | false => exact fun p => below_annotate N R hR tk (next p) (h p)
  | _, _, _, .deliver _ _ next, h =>
    ⟨h.1, fun ok => below_annotate N R hR tk (next ok) (h.2 ok)⟩
  | _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => below_annotate N R hR tk (next ko to) (h.1 ko to),
      below_annotate N R hR tk refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => ⟨by omega, fun _ => below_annotate N R hR tk (next acc rp) (h.1 acc rp)⟩,
      below_annotate N R hR tk absent h.2⟩
  | _, _, _, .early _ _ next, h => below_annotate N R hR tk next h
  | _, _, _, .confirm _ next, h => fun b => by
    cases b with
    | true => exact ⟨by omega, fun _ => below_annotate N R hR tk (next true) (h true)⟩
    | false => exact below_annotate N R hR tk (next false) (h false)
  | _, _, _, .restartA next, h => below_annotate N R hR tk next h
  | _, _, _, .restartB next, h => below_annotate N R hR tk next h
  | _, _, _, .solo _ _ _ next, h => below_annotate N R hR tk next h

/-! ## Marks preserve the conditions on the strategy -/

theorem late_incomplete (N : Nat) :
    ∀ {e r q : Nat} (air lost dn : List Nat) (P : VPlan d v w c m e r q),
      P.Incomplete → (late N air lost dn P).Incomplete
  | _, _, _, _, _, _, .done, _ => trivial
  | _, _, _, air, lost, dn, .send _ _ next, h =>
    fun p => late_incomplete N air lost dn (next p) (h p)
  | _, _, _, air, lost, dn, .deliver _ _ next, h =>
    fun ok => late_incomplete N air lost dn (next ok) (h ok)
  | _, _, _, air, lost, dn, .start i _ next refused, h =>
    ⟨h.1, fun ko to => late_incomplete N (i :: air) lost dn (next ko to) (h.2.1 ko to),
      late_incomplete N air lost dn refused h.2.2⟩
  | _, _, _, air, lost, dn, .land i _ _ _ next absent, h =>
    ⟨fun acc rp => late_incomplete N _ _ (i :: dn) (next acc rp) (h.1 acc rp),
      late_incomplete N air lost dn absent h.2⟩
  | _, _, _, air, lost, dn, .early i _ next, h => by
    rw [late]
    split
    · exact late_incomplete N air (i :: lost) dn next h
    · split
      · exact fun _ => late_incomplete N air lost dn next h
      · exact late_incomplete N air lost dn next h
  | _, _, _, air, lost, dn, .confirm _ next, h =>
    fun b => late_incomplete N air lost dn (next b) (h b)
  | _, _, _, air, _, dn, .restartA next, h => late_incomplete N air air dn next h
  | _, _, _, air, lost, dn, .restartB next, h => late_incomplete N air lost dn next h
  | _, _, _, air, lost, dn, .solo _ _ _ next, h => late_incomplete N air lost dn next h

theorem late_skips (N j : Nat) :
    ∀ {e r q : Nat} (air lost dn : List Nat) (P : VPlan d v w c m e r q),
      Skips j P → Skips j (late N air lost dn P)
  | _, _, _, _, _, _, .done, _ => trivial
  | _, _, _, air, lost, dn, .send _ _ next, h =>
    ⟨h.1, fun p => late_skips N j air lost dn (next p) (h.2 p)⟩
  | _, _, _, air, lost, dn, .deliver _ _ next, h =>
    fun ok => late_skips N j air lost dn (next ok) (h ok)
  | _, _, _, air, lost, dn, .start i _ next refused, h =>
    ⟨fun ko to => late_skips N j (i :: air) lost dn (next ko to) (h.1 ko to),
      late_skips N j air lost dn refused h.2⟩
  | _, _, _, air, lost, dn, .land i _ _ _ next absent, h =>
    ⟨fun acc rp => late_skips N j _ _ (i :: dn) (next acc rp) (h.1 acc rp),
      late_skips N j air lost dn absent h.2⟩
  | _, _, _, air, lost, dn, .early i _ next, h => by
    rw [late]
    split
    · exact late_skips N j air (i :: lost) dn next h
    · split
      · exact fun _ => late_skips N j air lost dn next h
      · exact late_skips N j air lost dn next h
  | _, _, _, air, lost, dn, .confirm _ next, h =>
    fun b => late_skips N j air lost dn (next b) (h b)
  | _, _, _, air, _, dn, .restartA next, h => late_skips N j air air dn next h
  | _, _, _, air, lost, dn, .restartB next, h => late_skips N j air lost dn next h
  | _, _, _, air, lost, dn, .solo _ _ _ next, h => late_skips N j air lost dn next h

theorem late_skipsFrom (N j : Nat) {e r q : Nat} (air lost dn : List Nat)
    (P : VPlan d v w c m e r q) (h : SkipsFrom j P) : SkipsFrom j (late N air lost dn P) :=
  fun i hi => late_skips N i air lost dn P (h i hi)

/-- The marks stand under numbers from `N + 2`, and the service numbers of the annotation are `R`
and `R + 1`: for `R ≤ N` they do not intersect. -/
theorem late_reserved (N R : Nat) (hR : R ≤ N) :
    ∀ {e r q : Nat} (air lost dn : List Nat) (P : VPlan d v w c m e r q),
      Reserved R P → Reserved R (late N air lost dn P)
  | _, _, _, _, _, _, .done, _ => trivial
  | _, _, _, air, lost, dn, .send _ _ next, h =>
    fun p => late_reserved N R hR air lost dn (next p) (h p)
  | _, _, _, air, lost, dn, .deliver _ _ next, h =>
    ⟨h.1, fun ok => late_reserved N R hR air lost dn (next ok) (h.2 ok)⟩
  | _, _, _, air, lost, dn, .start i _ next refused, h =>
    ⟨fun ko to => late_reserved N R hR (i :: air) lost dn (next ko to) (h.1 ko to),
      late_reserved N R hR air lost dn refused h.2⟩
  | _, _, _, air, lost, dn, .land i _ _ _ next absent, h =>
    ⟨fun acc rp => late_reserved N R hR _ _ (i :: dn) (next acc rp) (h.1 acc rp),
      late_reserved N R hR air lost dn absent h.2⟩
  | _, _, _, air, lost, dn, .early i _ next, h => by
    rw [late]
    split
    · exact late_reserved N R hR air (i :: lost) dn next h
    · split
      · exact ⟨⟨by omega, by omega⟩, fun _ => late_reserved N R hR air lost dn next h⟩
      · exact late_reserved N R hR air lost dn next h
  | _, _, _, air, lost, dn, .confirm _ next, h =>
    fun b => late_reserved N R hR air lost dn (next b) (h b)
  | _, _, _, air, _, dn, .restartA next, h => late_reserved N R hR air air dn next h
  | _, _, _, air, lost, dn, .restartB next, h => late_reserved N R hR air lost dn next h
  | _, _, _, air, lost, dn, .solo _ _ _ next, h => late_reserved N R hR air lost dn next h

end Bounds

section Annotate

variable {d v w c m : Nat}

/-- The marks and the annotation `Transfer.annotate` commute: the annotation adds steps `deliver`
under the numbers `R` and `R + 1` and does not change the translation's lists. -/
theorem late_annotate (N R : Nat) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (air lost dn : List Nat) (P : VPlan d v w c m e r q),
      late N air lost dn (annotate R tk P) = annotate R tk (late N air lost dn P)
  | _, _, _, _, _, _, .done => rfl
  | _, _, _, air, lost, dn, .send n j next => by
    have ih : (fun p => late N air lost dn (annotate R tk (next p))) =
        (fun p => annotate R tk (late N air lost dn (next p))) :=
      funext (fun p => late_annotate N R tk air lost dn (next p))
    rw [annotate, late, annotate]
    cases tk j with
    | true =>
      show VPlan.deliver (R+1) (slotWord n, 0)
          (fun _ => .send n j (fun p => late N air lost dn (annotate R tk (next p)))) =
        VPlan.deliver (R+1) (slotWord n, 0)
          (fun _ => .send n j (fun p => annotate R tk (late N air lost dn (next p))))
      rw [ih]
    | false =>
      show VPlan.send n j (fun p => late N air lost dn (annotate R tk (next p))) =
        VPlan.send n j (fun p => annotate R tk (late N air lost dn (next p)))
      rw [ih]
  | _, _, _, air, lost, dn, .deliver n p next => by
    have ih : (fun ok => late N air lost dn (annotate R tk (next ok))) =
        (fun ok => annotate R tk (late N air lost dn (next ok))) :=
      funext (fun ok => late_annotate N R tk air lost dn (next ok))
    show VPlan.deliver n p (fun ok => late N air lost dn (annotate R tk (next ok))) =
      VPlan.deliver n p (fun ok => annotate R tk (late N air lost dn (next ok)))
    rw [ih]
  | _, _, _, air, lost, dn, .start i taps next refused => by
    have ih : (fun (ko : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1))
          (to : Tape (Option (BitVec w)) (m+1)) =>
          late N (i :: air) lost dn (annotate R tk (next ko to))) =
        (fun ko to => annotate R tk (late N (i :: air) lost dn (next ko to))) :=
      funext (fun ko => funext (fun to => late_annotate N R tk (i :: air) lost dn (next ko to)))
    show VPlan.start i taps
        (fun ko to => late N (i :: air) lost dn (annotate R tk (next ko to)))
        (late N air lost dn (annotate R tk refused)) =
      VPlan.start i taps
        (fun ko to => annotate R tk (late N (i :: air) lost dn (next ko to)))
        (annotate R tk (late N air lost dn refused))
    rw [ih, late_annotate N R tk air lost dn refused]
  | _, _, _, air, lost, dn, .land i edits tagEdits echo next absent => by
    have ih : (fun (acc : Bool) (rp : Option (BitVec c)) =>
          VPlan.deliver (d := d) (v := v) (w := w) (c := c) (m := m) R (slotWord i, 0)
            (fun _ => late N (without i air) (without i lost) (i :: dn)
              (annotate R tk (next acc rp)))) =
        (fun acc rp => VPlan.deliver R (slotWord i, 0)
            (fun _ => annotate R tk
              (late N (without i air) (without i lost) (i :: dn) (next acc rp)))) :=
      funext (fun acc => funext (fun rp => by
        rw [late_annotate N R tk (without i air) (without i lost) (i :: dn) (next acc rp)]))
    show VPlan.land i edits tagEdits echo
        (fun acc rp => .deliver R (slotWord i, 0)
          (fun _ => late N (without i air) (without i lost) (i :: dn)
            (annotate R tk (next acc rp))))
        (late N air lost dn (annotate R tk absent)) =
      VPlan.land i edits tagEdits echo
        (fun acc rp => .deliver R (slotWord i, 0)
          (fun _ => annotate R tk
            (late N (without i air) (without i lost) (i :: dn) (next acc rp))))
        (annotate R tk (late N air lost dn absent))
    rw [ih, late_annotate N R tk air lost dn absent]
  | _, _, _, air, lost, dn, .early i z next => by
    have e0 : annotate R tk (VPlan.early i z next) = .early i z (annotate R tk next) := rfl
    rw [e0, late, late]
    split
    · show VPlan.early i z (late N air (i :: lost) dn (annotate R tk next)) =
        VPlan.early i z (annotate R tk (late N air (i :: lost) dn next))
      rw [late_annotate N R tk air (i :: lost) dn next]
    · split
      · show VPlan.early i z (.deliver (N + 2 + i) (0, 0)
            (fun _ => late N air lost dn (annotate R tk next))) =
          VPlan.early i z (.deliver (N + 2 + i) (0, 0)
            (fun _ => annotate R tk (late N air lost dn next)))
        rw [late_annotate N R tk air lost dn next]
      · show VPlan.early i z (late N air lost dn (annotate R tk next)) =
          VPlan.early i z (annotate R tk (late N air lost dn next))
        rw [late_annotate N R tk air lost dn next]
  | _, _, _, air, lost, dn, .confirm i next => by
    rw [annotate, late, late, annotate]
    refine congrArg (VPlan.confirm i) (funext (fun b => ?_))
    cases b with
    | false => exact late_annotate N R tk air lost dn (next false)
    | true =>
      show VPlan.deliver R (slotWord i, 0)
          (fun _ => late N air lost dn (annotate R tk (next true))) =
        VPlan.deliver R (slotWord i, 0)
          (fun _ => annotate R tk (late N air lost dn (next true)))
      rw [late_annotate N R tk air lost dn (next true)]
  | _, _, _, air, lost, dn, .restartA next => by
    show VPlan.restartA (late N air air dn (annotate R tk next)) =
      VPlan.restartA (annotate R tk (late N air air dn next))
    rw [late_annotate N R tk air air dn next]
  | _, _, _, air, lost, dn, .restartB next => by
    show VPlan.restartB (late N air lost dn (annotate R tk next)) =
      VPlan.restartB (annotate R tk (late N air lost dn next))
    rw [late_annotate N R tk air lost dn next]
  | _, _, _, air, lost, dn, .solo i key tg next => by
    show VPlan.solo i key tg (late N air lost dn (annotate R tk next)) =
      VPlan.solo i key tg (annotate R tk (late N air lost dn next))
    rw [late_annotate N R tk air lost dn next]

end Annotate

/-! ## The payoffs that the theorems build, after restoring the ledger -/

section Pays

variable {K : Type} {d v w c m : Nat}

theorem unmark_strip (N : Nat) : ∀ (log : List (Event d v w c m)),
    Recall.unmark N (log.map stripEv) = (Recall.unmark N log).map stripEv
  | [] => rfl
  | .inl t :: log =>
    congrArg (fun l => (stripEv (.inl t) : Event d v w c m) :: l) (unmark_strip N log)
  | .inr (.sent n p) :: log =>
    congrArg (fun l => (.inr (.sent n p) : Event d v w c m) :: l) (unmark_strip N log)
  | .inr (.checked n p ok) :: log => by
    show Recall.unmark N (.inr (.checked n p ok) :: log.map stripEv) =
      (Recall.unmark N (.inr (.checked n p ok) :: log)).map stripEv
    by_cases hle : N + 2 ≤ n
    · rw [unmark_drop N n p ok _ hle, unmark_drop N n p ok _ hle]
      exact unmark_strip N log
    · rw [unmark_keep N n p ok _ hle, unmark_keep N n p ok _ hle, unmark_strip N log]
      rfl

/-- The log without round observations of a state without marks is the log without round
observations from which the marks are removed. -/
theorem strip_base (N : Nat) (st : State d v w c m) :
    (strip (base N st)).log = Recall.unmark N (strip st).log :=
  (unmark_strip N st.log).symm

theorem bounded_lift (N M : Nat) (Cf : Cont K d v w c m) (hB : Bounded M Cf) :
    Bounded M (liftC N Cf) :=
  fun e r q stop k _ mm air lost g _ hist next pool fl =>
    hB e r q stop k _ mm air lost g _ hist next pool fl

theorem deaf_lift (N : Nat) (Cf : Cont K d v w c m) (dC : Deaf Cf) : Deaf (liftC N Cf) :=
  fun e r q stop k _ mm air lost g _ hist next next' pool fl =>
    dC e r q stop k _ mm air lost g _ hist next next' pool fl

theorem deaf_allCont :
    Deaf (allCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem deaf_afterMark (Cf : Cont K d v w c m) (dC : Deaf Cf) : Deaf (afterMark Cf) :=
  fun e r q stop k s mm air lost g st hist _ _ pool fl =>
    dC e r q stop k s mm air lost g st hist _ _ pool fl

theorem deaf_after (n j : Nat) (Cf : Cont K d v w c m) (dC : Deaf Cf) : Deaf (after n j Cf) :=
  fun e r q stop k s mm air lost g st hist _ _ pool fl =>
    dC e r q stop k s mm air lost g st hist _ _ pool fl

theorem deaf_afters (Cf : Cont K d v w c m) (dC : Deaf Cf) :
    ∀ (ns : List Nat) (j : Nat), Deaf (afters ns j Cf)
  | [], _ => dC
  | n :: ns, j => deaf_after n j _ (deaf_afters Cf dC ns (j + 1))

theorem deaf_sumCont {X : Type} (xs : List X) (C : X → Cont K d v w c m)
    (dC : ∀ x, Deaf (C x)) : Deaf (sumCont xs C) :=
  fun e r q stop k s mm air lost g st hist next next' pool fl =>
    mass_congr _ (fun x => dC x e r q stop k s mm air lost g st hist next next' pool fl)

theorem lift_afters (N : Nat) (Cf : Cont K d v w c m) :
    ∀ (ns : List Nat) (j : Nat), liftC N (afters ns j Cf) = afters ns j (liftC N Cf)
  | [], _ => rfl
  | n :: ns, j => by
    show liftC N (after n j (afters ns (j + 1) Cf)) = after n j (afters ns (j + 1) (liftC N Cf))
    rw [← lift_afters N Cf ns (j + 1)]
    rfl

/-- The continuation of the chain annotation after restoring the ledger is the same continuation
assembled from payoffs with a restored ledger: the label at the end, the supply of pieces and the
sum change only the rest of the strategy. -/
theorem lift_chain (N : Nat) {X : Type} (ns : List Nat) (j : Nat) (xs : List X)
    (C : X → Cont K d v w c m) :
    liftC N (afterMark (afters ns j (sumCont xs C))) =
      afterMark (afters ns j (sumCont xs (fun x => liftC N (C x)))) := by
  have e1 : liftC N (afterMark (afters ns j (sumCont xs C))) =
      afterMark (liftC N (afters ns j (sumCont xs C))) := rfl
  rw [e1, lift_afters N (sumCont xs C) ns j]
  rfl

/-- A verdict by the log after restoring the ledger is a verdict by the log without marks. -/
theorem lift_seen (N M : Nat) (T : List (Event d v w c m) → Bool) :
    liftL N (leafX M (onHist (seenV T))) =
      leafX M (onHist (seenV (fun ℓ => T (Recall.unmark N ℓ)))) := by
  funext e s air lost g st hist
  show M * ((if T (strip (base N st)).log = true then 1 else 0) * _) =
    M * ((if T (Recall.unmark N (strip st).log) = true then 1 else 0) * _)
  rw [strip_base]

/-- A verdict on the bad outcome reads the pieces and the forgery flag: restoring the ledger does
not change it. -/
theorem lift_badLeaf (N M : Nat) :
    liftL N (leafX M (onHist (badSplit (d := d) (v := v) (w := w) (c := c) (m := m)))) =
      leafX M (onHist badSplit) := rfl

theorem lift_badStop (N M : Nat) :
    liftC N (stopX (K := K) M (onHist (badSplit (d := d) (v := v) (w := w) (c := c)
      (m := m)))) = stopX M (onHist badSplit) := by
  funext e r q stop k s mm air lost g st hist next pool fl
  cases stop <;> rfl

theorem held_base (N p t : Nat) (D : List Nat) (s : Sys) (st : State d v w c m) :
    heldRule p t (settle D s) (base N st) = heldRule p t s st :=
  (show heldRule p t (settle D s) (base N st) = heldRule p t (settle D s) st from rfl).trans
    (settle_inv (fun x => heldRule p t x st) (fun x i => blind_heldRule p t x i st) D s)

/-- The leaf payoff of a rolling session after restoring the ledger is a payoff of the same form:
the clauses `A`, `B` are taken with the restored ledger, and everything that the payoff
`Rollover.rollLeaf` reads from the log, it reads without marks. It does not itself read wait marks.
-/
theorem lift_roll (N : Nat) (A B : LeafPay d v w c m) (ctl : BitVec d → Bool) (NS : List Nat)
    (p t : Nat) (rho : List (Event d v w c m) → List (BitVec d) → List Bool)
    (gs : List (Event d v w c m) → List (List Bool))
    (H S : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) :
    liftL N (badLeaf B (splitLeaf A (rollLeaf ctl NS p t rho gs H S R))) =
      badLeaf (liftL N B) (splitLeaf (liftL N A)
        (rollLeaf ctl NS p t (fun ℓ => rho (Recall.unmark N ℓ))
          (fun ℓ => gs (Recall.unmark N ℓ)) (fun ℓ => H (Recall.unmark N ℓ))
          (fun ℓ => S (Recall.unmark N ℓ)) (fun ℓ => R (Recall.unmark N ℓ)))) := by
  funext e s air lost g st hist
  simp only [liftL, badLeaf, splitLeaf, rollLeaf]
  rw [held_base N p t (tally N st) s st, strip_base]
  rfl

end Pays

/-! ## The game from the start -/

section Start

variable {K : Type} {d v w c m : Nat}

/-- A game rule on a stream does not read the state of the data game at all. -/
theorem quiet_stream (N : Nat) (codes : List (BitVec d)) :
    Recall.QuietText (v := v) (w := w) (c := c) (m := m) N (streamText codes) :=
  fun _ _ _ _ _ => rfl

/-- From the start, the count of the game `Settle.faithGame`, for any leaf payoff and payoffs after
a stop that do not read the rest of the strategy, equals the count of the game `LateAcc.accGame` of
the strategy with marks, for payoffs that restore the device's ledger from the marks: for every hash
key and every mask reserve. The conditions are as for `late_exact`: `Settle.Tame`; the strategy
makes no deliveries under numbers from `N + 2`, and its delivery bound is at most `N`; the block
selection rule reads neither wait marks nor records under numbers from `N + 2`; the payoffs after a
stop do not read the rest of the strategy. -/
theorem wait_game (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (N : Nat) (bt : BlindT txt) (qt : Recall.QuietText N txt)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (dC : Deaf Cf) (dM : Deaf Mf) (k : K)
    (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) (tm : Tame P) (hr : r ≤ N)
    (hb : Below N P) (pool : List (MCell w)) :
    faithGame hash h txt Lf Cf Mf k p P pool =
      accGame hash h txt (liftL N Lf) (liftC N Cf) (liftC N Mf) k p (late N [] [] [] P) pool :=
  late_exact hash h txt N bt qt Lf Cf Mf dC dM k P [] (init p) [] [] [] [] Watch.start
    State.start State.start [] pool (fun _ => none) [] [] [] tm (fun _ hh => nomatch hh)
    (neat_init p) (fun _ hh => nomatch hh) (fun _ hh => nomatch hh) (fun _ hh => nomatch hh)
    (tie_start N) (by
      show ([] : List (Cell d v)).length + r ≤ N
      rw [List.length_nil, Nat.zero_add]
      exact hr) hb

/-- The game `Known.veilK` from the start is the game `Settle.faithGame` of a strategy in which
Alice's string, where the adversary knows it, is named at delivery (`Known.echoFix`). There is one
condition: the continuation after a stop and the payoff after a matching late answer do not read
the rest of the strategy and the attempts in flight (`Routes.Flat`). The payoffs may read wait
marks. -/
theorem known_faith (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (hF : Flat Cf) (hM : Flat Mf) (k : K)
    (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) (pool : List (MCell w)) :
    knownGame hash h txt Lf Cf Mf k p P pool =
      faithGame hash h txt Lf Cf Mf k p (echoFix noTab P) pool :=
  known_exact hash h txt Lf Cf Mf hF hM k P noTab (init p) [] [] [] Watch.start State.start []
    pool (fun _ => none) [] [] [] (tied_none _)

/-- The joint game from the start is the game `Settle.faithGame` of the translated strategy: the
choice of routes is replaced by reading the first routes in order (`Routes.tr`), and Alice's string,
where the adversary knows it, is named at delivery (`Known.echoFix`). There is one condition: the
continuation after a stop and the payoff after a matching late answer do not read the rest of the
strategy and the attempts in flight (`Routes.Flat`). The payoffs may read wait marks. -/
theorem joint_faith (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (hF : Flat Cf) (hM : Flat Mf) (k : K)
    (p : Nat) {e r q : Nat} (A : XPlan d v w c m e r q) (pool : List (MCell w)) :
    jointGame hash h txt Lf Cf Mf k p A pool =
      faithGame hash h txt Lf Cf Mf k p (echoFix noTab (tr A)) pool :=
  (joint_exact hash h txt Lf Cf Mf hF hM k A (init p) [] [] [] Watch.start State.start [] pool
    (fun _ => none) [] [] []).trans
    (known_faith hash h txt Lf Cf Mf hF hM k p (tr A) pool)

end Start

/-! ## Bounds for any bounded payoffs -/

section Top

variable {s w m : Nat}

/-- Transfer of the comparison of two worlds. Any bound of the form `Rollover.SecTilt` for the pair
of games `LateAcc.accGame` of the strategy with marks and payoffs with a restored ledger holds for
the pair of games `Settle.faithGame` of the original strategy and the original payoffs, with the
same number. The leaf payoffs are arbitrary; the payoffs after a stop do not read the rest of the
strategy. The other conditions are as for `wait_game`. -/
theorem wait_tilt
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt0 txt1 : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m →
      Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : Tame P)
    (N : Nat) (hr : r ≤ N) (hb : Below N P)
    (L0 L1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (R β : Nat)
    (t0 : BlindT txt0) (t1 : BlindT txt1)
    (q0 : Recall.QuietText N txt0) (q1 : Recall.QuietText N txt1)
    (c0 : ∀ kd, Deaf (C0 kd)) (c1 : ∀ kd, Deaf (C1 kd))
    (d0 : ∀ kd, Deaf (D0 kd)) (d1 : ∀ kd, Deaf (D1 kd))
    (ht : SecTilt s w p
      (fun kd k pool => accGame hash (dh kd) txt0 (liftL N (L0 kd)) (liftC N (C0 kd))
        (liftC N (D0 kd)) k p (late N [] [] [] P) pool)
      (fun kd k pool => accGame hash (dh kd) txt1 (liftL N (L1 kd)) (liftC N (C1 kd))
        (liftC N (D1 kd)) k p (late N [] [] [] P) pool)
      R β) :
    SecTilt s w p
      (fun kd k pool => faithGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => faithGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool)
      R β := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        faithGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool) =
      (fun kd k pool => accGame hash (dh kd) txt0 (liftL N (L0 kd)) (liftC N (C0 kd))
        (liftC N (D0 kd)) k p (late N [] [] [] P) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      wait_game hash (dh kd) txt0 N t0 q0 (L0 kd) (C0 kd) (D0 kd) (c0 kd) (d0 kd) k p P tm hr hb
        pool
  have e1 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        faithGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool) =
      (fun kd k pool => accGame hash (dh kd) txt1 (liftL N (L1 kd)) (liftC N (C1 kd))
        (liftC N (D1 kd)) k p (late N [] [] [] P) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      wait_game hash (dh kd) txt1 N t1 q1 (L1 kd) (C1 kd) (D1 kd) (c1 kd) (d1 kd) k p P tm hr hb
        pool
  rw [e0, e1]
  exact ht

/-- The same for an upper bound of the form `ChainBad.SecBound`. -/
theorem wait_bound
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m → Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : Tame P)
    (N : Nat) (hr : r ≤ N) (hb : Below N P)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (R β : Nat)
    (bt : BlindT txt) (qt : Recall.QuietText N txt)
    (dc : ∀ kd, Deaf (C kd)) (dd : ∀ kd, Deaf (D kd))
    (hbd : SecBound s w p
      (fun kd k pool => accGame hash (dh kd) txt (liftL N (L kd)) (liftC N (C kd))
        (liftC N (D kd)) k p (late N [] [] [] P) pool) R β) :
    SecBound s w p
      (fun kd k pool => faithGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool) R β := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        faithGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool) =
      (fun kd k pool => accGame hash (dh kd) txt (liftL N (L kd)) (liftC N (C kd))
        (liftC N (D kd)) k p (late N [] [] [] P) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      wait_game hash (dh kd) txt N bt qt (L kd) (C kd) (D kd) (dc kd) (dd kd) k p P tm hr hb pool
  rw [e0]
  exact hbd

/-- The last session in the game `Settle.faithGame`, comparison of two worlds:
`19r + 3q + 4 · (p + 3r)`, the number of `LateAcc.acc_carry_sec`. The payoffs `C0`, `C1` after a
stop and `D0`, `D1` after a matching late answer are arbitrary, bounded by the number `M`, and do
not read the rest of the strategy; they may read Alice's wait marks. The other conditions: in every
sending the strategy reads at most `m` routes of `m + 1` (`VPlan.Incomplete`) and does not place a
step `confirm i` after a step `early i` (`Settle.Tame`); two streams of the same shape. For payoffs
that read the rest of the strategy and do not read wait marks, `Settle.faith_carry_sec` remains. -/
theorem wait_carry_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) (tm : Tame P)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (c0 : ∀ kd, Deaf (C0 kd)) (c1 : ∀ kd, Deaf (C1 kd))
    (f0 : ∀ kd, Deaf (D0 kd)) (f1 : ∀ kd, Deaf (D1 kd)) :
    SecTilt s w p
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p P pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q + 4 * (p + 3 * r)) := by
  obtain ⟨N0, hN0⟩ := below_exists P
  have hb : Below (N0 + r) P := below_mono N0 _ (Nat.le_add_right _ _) P hN0
  have fin := acc_carry_sec codes0 codes1 same p (late (N0 + r) [] [] [] P)
    (late_incomplete (N0 + r) [] [] [] P inc) (fun ℓ => T (Recall.unmark (N0 + r) ℓ)) M
    (fun kd => liftC (N0 + r) (C0 kd)) (fun kd => liftC (N0 + r) (C1 kd))
    (fun kd => liftC (N0 + r) (D0 kd)) (fun kd => liftC (N0 + r) (D1 kd))
    (fun kd => bounded_lift (N0 + r) M _ (b0 kd)) (fun kd => bounded_lift (N0 + r) M _ (b1 kd))
    (fun kd => bounded_lift (N0 + r) M _ (d0 kd)) (fun kd => bounded_lift (N0 + r) M _ (d1 kd))
  rw [← lift_seen (N0 + r) M T] at fin
  exact wait_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (streamText codes0) (streamText codes1) p P tm (N0 + r) (Nat.le_add_left _ _) hb
    (fun _ => leafX M (onHist (seenV T))) (fun _ => leafX M (onHist (seenV T))) C0 C1 D0 D1 _ _
    (blind_stream codes0) (blind_stream codes1) (quiet_stream _ codes0) (quiet_stream _ codes1)
    c0 c1 f0 f1 fin

/-- The last session in the game `Settle.faithGame`, bad outcome: `11r + 2q + 2 · (p + 3r)`, the
number of `LateAcc.acc_last_bad`. The payoff `D` after a matching late answer is arbitrary, at most
one, and does not read the rest of the strategy; it may read Alice's wait marks. The other
conditions: `VPlan.Incomplete` and `Settle.Tame`. For a payoff that reads the rest of the strategy
and does not read wait marks, `Settle.faith_last_bad` remains. -/
theorem wait_last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) (tm : Tame P)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded 1 (D kd)) (fd : ∀ kd, Deaf (D kd)) :
    SecBound s w p
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p P
        pool)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q + 2 * (p + 3 * r)) := by
  obtain ⟨N0, hN0⟩ := below_exists P
  have hb : Below (N0 + r) P := below_mono N0 _ (Nat.le_add_right _ _) P hN0
  have fin := acc_last_bad codes p (late (N0 + r) [] [] [] P)
    (late_incomplete (N0 + r) [] [] [] P inc) (fun kd => liftC (N0 + r) (D kd))
    (fun kd => bounded_lift (N0 + r) 1 _ (hD kd))
  rw [← lift_badLeaf (N0 + r) 1, ← lift_badStop (N0 + r) 1] at fin
  exact wait_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd) (streamText codes)
    p P tm (N0 + r) (Nat.le_add_left _ _) hb (fun _ => leafX 1 (onHist badSplit))
    (fun _ => stopX 1 (onHist badSplit)) D _ _ (blind_stream codes) (quiet_stream _ codes)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) fd fin

/-- The game of a device that composes the blocks itself, accounting for the device and for any
payoffs: the same function as `LateAcc.accMade` for the annotated strategy with marks and payoffs
with a restored ledger. Conditions: `Settle.Tame`; the number `M` is at least the delivery bound `r`
and the annotation's service number `R`, and the strategy makes no deliveries under numbers from
`M + 2`; the payoffs `C` of the next stages and the payoff `D` do not read the rest of the strategy.
The device rule `Compose.madeText` reads neither wait marks nor marks. -/
theorem wait_made_eq (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (R M : Nat) (tk : Nat → Bool) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : Tame P) (hr : r ≤ M)
    (hR : R ≤ M) (hb : Below M P)
    (dc : ∀ kd i, Deaf (C kd i)) (dd : ∀ kd, Deaf (D kd)) :
    faithMade codes p T NS L N C D (annotate R tk P) =
      accMade codes p T NS (fun kd => liftL M (L kd)) N (fun kd i => liftC M (C kd i))
        (fun kd => liftC M (D kd)) (annotate R tk (late M [] [] [] P)) :=
  funext fun kd => funext fun k => funext fun pool => by
    show faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Compose.madeText codes p T)
        (L kd)
        (afterMark (afters NS (codes.length + 2^(8 * (s+1))) (sumCont (List.range N) (C kd))))
        (D kd) k p (annotate R tk P) pool =
      accGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Compose.madeText codes p T)
        (liftL M (L kd))
        (afterMark (afters NS (codes.length + 2^(8 * (s+1)))
          (sumCont (List.range N) (fun i => liftC M (C kd i)))))
        (liftC M (D kd)) k p (annotate R tk (late M [] [] [] P)) pool
    rw [← lift_chain M NS _ (List.range N) (C kd), ← late_annotate M R tk [] [] [] P]
    exact wait_game (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Compose.madeText codes p T)
      M (blind_made codes p T) (Recall.quiet_madeText M codes p T) (L kd) _ (D kd)
      (deaf_afterMark _ (deaf_afters _ (deaf_sumCont _ _ (dc kd)) NS _)) (dd kd) k p
      (annotate R tk P) (tame_annotate R tk P tm) hr (below_annotate M R hR tk P hb) pool

/-- A rolling session in which the blocks are composed by the device, in the game
`Settle.faithGame`: comparison of two worlds. The number is the bound `Late.late_made` with one more
addend `2 · (p + 3r)` for late answers after accepted attempts; the next stage is any pair of games
with a bound `β`. The payoffs `A`, `B`, `C`, `D`, given by parameters, are arbitrary bounded ones;
they may read Alice's wait marks. The conditions are as for `Late.late_made`, and two more: the
strategy does not place a step `confirm i` after a step `early i` (`Settle.Tame`); the payoffs `C`
and `D` do not read the rest of the strategy (`Deaf`). For payoffs that read the rest of the
strategy and do not read wait marks, `Settle.faith_made` together with `LateAcc.acc_made` (the bound
`Late.late_made`) remains. -/
theorem wait_made (codes0 codes1 : List (BitVec (8 * (s+1))))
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
    (res : Reserved R P0) (tm : Tame P0)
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
    (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
    (fc0 : ∀ kd i, Deaf (C0 kd i)) (fc1 : ∀ kd i, Deaf (C1 kd i))
    (fd0 : ∀ kd, Deaf (D0 kd)) (fd1 : ∀ kd, Deaf (D1 kd)) :
    SecTilt s w p
      (faithMade codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
        (annotate R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (faithMade codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1
        (annotate R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r) +
        2 * (p + 3 * r)) := by
  obtain ⟨N0, hN0⟩ := below_exists P0
  have hb : Below (N0 + R) P0 := below_mono N0 _ (Nat.le_add_right _ _) P0 hN0
  have hRM : R ≤ N0 + R := Nat.le_add_left _ _
  have e0 := wait_made_eq codes0 p T (List.range R)
    (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
        (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0 R (N0 + R)
    (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) P0 tm (Nat.le_trans hr hRM) hRM hb
    fc0 fd0
  have l0 : (fun kd => liftL (N0 + R) (badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf)))) =
      (fun kd => badLeaf (liftL (N0 + R) (B0 kd)) (splitLeaf (liftL (N0 + R) (A0 kd))
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) (fun ℓ => H0 (Recall.unmark (N0 + R) ℓ))
          (nextPay p2 (benchBits s w p2 rest) (fun ℓ => F (Recall.unmark (N0 + R) ℓ))
            (fun ℓ => Γ0 (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ))))) :=
    funext fun kd => lift_roll (N0 + R) (A0 kd) (B0 kd) ctl _ p t _ gs H0 _ Rf
  have e1 := wait_made_eq codes1 p T (List.range R)
    (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
        (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1 R (N0 + R)
    (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) P0 tm (Nat.le_trans hr hRM) hRM hb
    fc1 fd1
  have l1 : (fun kd => liftL (N0 + R) (badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf)))) =
      (fun kd => badLeaf (liftL (N0 + R) (B1 kd)) (splitLeaf (liftL (N0 + R) (A1 kd))
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) (fun ℓ => H1 (Recall.unmark (N0 + R) ℓ))
          (nextPay p2 (benchBits s w p2 rest) (fun ℓ => F (Recall.unmark (N0 + R) ℓ))
            (fun ℓ => Γ1 (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ))))) :=
    funext fun kd => lift_roll (N0 + R) (A1 kd) (B1 kd) ctl _ p t _ gs H1 _ Rf
  rw [e0, e1, l0, l1]
  exact acc_made codes0 codes1 p T (List.range R) _ _ N _
    (fun kd i => liftC (N0 + R) (C0 kd i)) (fun kd i => liftC (N0 + R) (C1 kd i))
    (fun kd => liftC (N0 + R) (D0 kd)) (fun kd => liftC (N0 + R) (D1 kd)) _
    (annotate_incomplete R _ _ (late_incomplete (N0 + R) [] [] [] P0 inc))
    (Spare.leaf_le ctl R p t _ (fun ℓ => gs (Recall.unmark (N0 + R) ℓ))
      (fun kd => liftL (N0 + R) (A0 kd)) (fun kd => liftL (N0 + R) (B0 kd))
      (fun ℓ => H0 (Recall.unmark (N0 + R) ℓ)) _ (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ)) N
      (fun kd e' _ air lost g _ hist => a0 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => bb0 kd e' _ air lost g _ hist)
      (fun _ ys => h0 _ ys) (fun _ _ => (hΓ _ _).le0 _ _ _) (fun _ => hR _))
    (Spare.leaf_le ctl R p t _ (fun ℓ => gs (Recall.unmark (N0 + R) ℓ))
      (fun kd => liftL (N0 + R) (A1 kd)) (fun kd => liftL (N0 + R) (B1 kd))
      (fun ℓ => H1 (Recall.unmark (N0 + R) ℓ)) _ (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ)) N
      (fun kd e' _ air lost g _ hist => a1 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => bb1 kd e' _ air lost g _ hist)
      (fun _ ys => h1 _ ys) (fun _ _ => (hΓ _ _).le1 _ _ _) (fun _ => hR _))
    (fun kd i => bounded_lift (N0 + R) 1 _ (b0 kd i))
    (fun kd i => bounded_lift (N0 + R) 1 _ (b1 kd i))
    (fun kd => bounded_lift (N0 + R) N _ (d0 kd)) (fun kd => bounded_lift (N0 + R) N _ (d1 kd))
    (late_made codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1 tkIn hr
      (late (N0 + R) [] [] [] P0) (late_incomplete (N0 + R) [] [] [] P0 inc)
      (late_skipsFrom (N0 + R) _ [] [] [] P0 sk) (late_reserved (N0 + R) R hRM [] [] [] P0 res)
      p2 rest κ fit (fun ℓ => F (Recall.unmark (N0 + R) ℓ)) (fun _ x => hF _ x)
      (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) a γ (fun _ => len _) hγ
      (fun ℓ => Γ0 (Recall.unmark (N0 + R) ℓ)) (fun ℓ => Γ1 (Recall.unmark (N0 + R) ℓ)) N β
      (fun _ z => hΓ _ z)
      (fun ℓ => H0 (Recall.unmark (N0 + R) ℓ)) (fun ℓ => H1 (Recall.unmark (N0 + R) ℓ))
      (fun _ ys => h0 _ ys) (fun _ ys => h1 _ ys)
      (fun ℓ => Rf (Recall.unmark (N0 + R) ℓ)) (fun _ => hR _)
      (fun kd => liftL (N0 + R) (A0 kd)) (fun kd => liftL (N0 + R) (A1 kd))
      (fun kd => liftL (N0 + R) (B0 kd)) (fun kd => liftL (N0 + R) (B1 kd))
      (fun kd e' _ air lost g _ hist => a0 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => a1 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => bb0 kd e' _ air lost g _ hist)
      (fun kd e' _ air lost g _ hist => bb1 kd e' _ air lost g _ hist)
      (fun kd i => liftC (N0 + R) (C0 kd i)) (fun kd i => liftC (N0 + R) (C1 kd i))
      (fun kd i => bounded_lift (N0 + R) 1 _ (b0 kd i))
      (fun kd i => bounded_lift (N0 + R) 1 _ (b1 kd i))
      (fun kd => liftC (N0 + R) (D0 kd)) (fun kd => liftC (N0 + R) (D1 kd))
      (fun kd => bounded_lift (N0 + R) N _ (d0 kd))
      (fun kd => bounded_lift (N0 + R) N _ (d1 kd)))

/-- The same for the bad outcome: the bound `Late.late_made_bad` with one more addend `p + 3r`. The
payoff `D` after a matching late answer is an arbitrary bounded one that does not read the rest of
the strategy; it may read Alice's wait marks. The other conditions are as for `Late.late_made_bad`,
and `Settle.Tame`. -/
theorem wait_made_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat)
    (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + 2^(8 * (s+1))) P0)
    (res : Reserved R P0) (tm : Tame P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecBound s w p2 (Γ ℓ z) N β)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) (fd : ∀ kd, Deaf (D kd)) :
    SecBound s w p
      (faithMade codes p T (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
          (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
        N (fun _ _ => allCont) D
        (annotate R (Compose.tkMade codes.length (8 * (s+1)) kind tk0) P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) +
        (p + 3 * r)) := by
  obtain ⟨N0, hN0⟩ := below_exists P0
  have hb : Below (N0 + R) P0 := below_mono N0 _ (Nat.le_add_right _ _) P0 hN0
  have hRM : R ≤ N0 + R := Nat.le_add_left _ _
  have e0 := wait_made_eq codes p T (List.range R)
    (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0)))) N
    (fun _ _ => allCont) D R (N0 + R) (Compose.tkMade codes.length (8 * (s+1)) kind tk0) P0 tm
    (Nat.le_trans hr hRM) hRM hb (fun _ _ => deaf_allCont) fd
  have l0 : (fun (_ : List Bool) => liftL (N0 + R) (badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
          (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))) =
      (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F (Recall.unmark (N0 + R) ℓ)))
          (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) (fun _ _ => N)
          (nextPay p2 (benchBits s w p2 rest) (fun ℓ => F (Recall.unmark (N0 + R) ℓ))
            (fun ℓ => Γ (Recall.unmark (N0 + R) ℓ))) (fun _ => 0)))) :=
    funext fun _ => lift_roll (N0 + R) (allLeaf N) (allLeaf N) ctl _ p t _ gs (fun _ _ => N) _
      (fun _ => 0)
  have c0 : (fun (_ : List Bool) (_ : Nat) => liftC (N0 + R)
        (allCont (K := List Bool) (d := 8 * (s+1)) (v := w+1) (w := w+1) (c := w+1)
          (m := m))) = (fun _ _ => allCont) := rfl
  rw [e0, l0, c0]
  exact acc_made_bad codes p T (List.range R) _ N _ _ (fun kd => liftC (N0 + R) (D kd)) _
    (annotate_incomplete R _ _ (late_incomplete (N0 + R) [] [] [] P0 inc))
    (Spare.leaf_le ctl R p t _ (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) (fun _ => allLeaf N)
      (fun _ => allLeaf N) (fun _ _ => N) _ (fun _ => 0) N
      (fun _ _ _ _ _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ _ _ _ _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _) (fun _ _ => (hΓ _ _).le _ _ _) (fun _ => Nat.zero_le _))
    (fun _ _ => allCont_bounded) (fun kd => bounded_lift (N0 + R) N _ (hD kd))
    (late_made_bad codes R t ht p hw tk0 ctl kind T hT link tkIn hr
      (late (N0 + R) [] [] [] P0) (late_incomplete (N0 + R) [] [] [] P0 inc)
      (late_skipsFrom (N0 + R) _ [] [] [] P0 sk) (late_reserved (N0 + R) R hRM [] [] [] P0 res)
      p2 rest κ fit (fun ℓ => F (Recall.unmark (N0 + R) ℓ)) (fun _ x => hF _ x)
      (fun ℓ => gs (Recall.unmark (N0 + R) ℓ)) a γ (fun _ => len _) hγ
      (fun ℓ => Γ (Recall.unmark (N0 + R) ℓ)) N β (fun _ z => hΓ _ z)
      (fun kd => liftC (N0 + R) (D kd)) (fun kd => bounded_lift (N0 + R) N _ (hD kd)))

/-! ## The game `Known.veilK` for payoffs that read wait marks -/

/-- The last session in the game `Known.veilK`, comparison of two worlds, for payoffs that may read
Alice's wait marks: `19r + 3q + 4 · (p + 3r)`, the number of `Known.known_carry_sec`. The conditions
are as for `Known.known_carry_sec`, without the condition `Settle.BlindC`: in every sending the
strategy reads at most `m` routes of `m + 1` (`VPlan.Incomplete`) and does not place a step
`confirm i` after a step `early i` (`Settle.Tame`); two streams of the same shape; the payoffs `C0`,
`C1`, `D0`, `D1` are bounded by the number `M` and do not read the rest of the strategy and the
attempts in flight (`Routes.Flat`). -/
theorem wait_known_carry_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) (tm : Tame P)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    SecTilt s w p
      (fun kd k pool => knownGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => knownGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p P pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q + 4 * (p + 3 * r)) := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        knownGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p P pool) =
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p
        (echoFix noTab P) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      known_faith _ _ _ _ _ _ (fc0 kd) (fd0 kd) k p P pool
  have e1 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        knownGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p P pool) =
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p
        (echoFix noTab P) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      known_faith _ _ _ _ _ _ (fc1 kd) (fd1 kd) k p P pool
  rw [e0, e1]
  exact wait_carry_sec codes0 codes1 same p (echoFix noTab P)
    (echoFix_incomplete _ _ inc) (echoFix_tame _ _ tm) T M
    C0 C1 D0 D1 b0 b1 d0 d1 (fun kd => deaf_of_flat _ (fc0 kd))
    (fun kd => deaf_of_flat _ (fc1 kd)) (fun kd => deaf_of_flat _ (fd0 kd))
    (fun kd => deaf_of_flat _ (fd1 kd))

/-- The last session in the game `Known.veilK`, bad outcome, for a payoff `D` that may read Alice's
wait marks: `11r + 2q + 2 · (p + 3r)`, the number of `Known.known_last_bad`. The conditions are as
for `Known.known_last_bad`, without the condition `Settle.BlindC`: `VPlan.Incomplete`,
`Settle.Tame`; the payoff `D` is at most one and does not read the rest of the strategy and the
attempts in flight. -/
theorem wait_known_last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) (tm : Tame P)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded 1 (D kd)) (fd : ∀ kd, Flat (D kd)) :
    SecBound s w p
      (fun kd k pool => knownGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p P
        pool)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q + 2 * (p + 3 * r)) := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        knownGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p
          P pool) =
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p
        (echoFix noTab P) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      known_faith _ _ _ _ _ _ (flat_stopX 1 _) (fd kd) k p P pool
  rw [e0]
  exact wait_last_bad codes p (echoFix noTab P)
    (echoFix_incomplete _ _ inc) (echoFix_tame _ _ tm) D hD
    (fun kd => deaf_of_flat _ (fd kd))

/-! ## The joint game for payoffs that read wait marks -/

/-- The joint game of an annotated strategy is the same function as `Settle.faithMade` of the
annotated translation. There is one condition: the payoffs `C` and `D` do not read the rest of the
strategy and the attempts in flight. -/
theorem joint_made_faith (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (R : Nat) (tk : Nat → Bool) {e r q : Nat}
    (X : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (fc : ∀ kd i, Flat (C kd i)) (fd : ∀ kd, Flat (D kd)) :
    jointMade codes p T NS L N C D (annotateX R tk X) =
      faithMade codes p T NS L N C D (annotate R tk (echoFix noTab (tr X))) :=
  funext fun kd => funext fun k => funext fun pool => by
    show jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Compose.madeText codes p T)
        (L kd)
        (afterMark (afters NS (codes.length + 2^(8 * (s+1))) (sumCont (List.range N) (C kd))))
        (D kd) k p (annotateX R tk X) pool =
      faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Compose.madeText codes p T)
        (L kd)
        (afterMark (afters NS (codes.length + 2^(8 * (s+1))) (sumCont (List.range N) (C kd))))
        (D kd) k p (annotate R tk (echoFix noTab (tr X))) pool
    rw [joint_faith _ _ _ _ _ _
      (flat_afterMark _ (flat_afters _ (flat_sumCont _ _ (fc kd)) NS _)) (fd kd), tr_annotate,
      echoFix_annotate]

/-- The last session in the joint game, comparison of two worlds, for payoffs that may read Alice's
wait marks: `19r + 3q + 4 · (p + 3r)`, the number of `Joint.joint_carry_sec`. The conditions are as
for `Joint.joint_carry_sec`, without the condition `Settle.BlindC`: in every sending the strategy
reads at most `m` routes of `m + 1` (`XPlan.Incomplete`) and does not place a step `confirm i` after
a step `early i` (`XTame`); two streams of the same shape; the payoffs `C0`, `C1`, `D0`, `D1` are
bounded by the number `M` and do not read the rest of the strategy and the attempts in flight
(`Routes.Flat`). -/
theorem wait_joint_carry_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    SecTilt s w p
      (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p A pool)
      (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p A pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q + 4 * (p + 3 * r)) := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p A pool) =
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p
        (echoFix noTab (tr A)) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      joint_faith _ _ _ _ _ _ (fc0 kd) (fd0 kd) k p A pool
  have e1 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p A pool) =
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p
        (echoFix noTab (tr A)) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      joint_faith _ _ _ _ _ _ (fc1 kd) (fd1 kd) k p A pool
  rw [e0, e1]
  exact wait_carry_sec codes0 codes1 same p (echoFix noTab (tr A))
    (echoFix_incomplete _ _ (tr_incomplete A inc)) (echoFix_tame _ _ (tame_tr A tm)) T M
    C0 C1 D0 D1 b0 b1 d0 d1 (fun kd => deaf_of_flat _ (fc0 kd))
    (fun kd => deaf_of_flat _ (fc1 kd)) (fun kd => deaf_of_flat _ (fd0 kd))
    (fun kd => deaf_of_flat _ (fd1 kd))

/-- The last session in the joint game, bad outcome, for a payoff `D` that may read Alice's wait
marks: `11r + 2q + 2 · (p + 3r)`, the number of `Joint.joint_last_bad`. The conditions are as for
`Joint.joint_last_bad`, without the condition `Settle.BlindC`: `XPlan.Incomplete`, `XTame`; the
payoff `D` is at most one and does not read the rest of the strategy and the attempts in flight. -/
theorem wait_joint_last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded 1 (D kd)) (fd : ∀ kd, Flat (D kd)) :
    SecBound s w p
      (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p A
        pool)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q + 2 * (p + 3 * r)) := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p
          A pool) =
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p
        (echoFix noTab (tr A)) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      joint_faith _ _ _ _ _ _ (flat_stopX 1 _) (fd kd) k p A pool
  rw [e0]
  exact wait_last_bad codes p (echoFix noTab (tr A))
    (echoFix_incomplete _ _ (tr_incomplete A inc)) (echoFix_tame _ _ (tame_tr A tm)) D hD
    (fun kd => deaf_of_flat _ (fd kd))

/-- A rolling session in which the blocks are composed by the device, in the joint game: comparison
of two worlds for payoffs that may read Alice's wait marks. The number is the same as for
`Joint.joint_made`. The conditions are as for `Joint.joint_made`, without the conditions
`Settle.BlindL` and `Settle.BlindC`: in every sending the strategy reads at most `m` routes of
`m + 1` (`XPlan.Incomplete`), does not request blocks beyond the bound (`XPlan.SkipsFrom`), makes no
deliveries under the numbers `R` and `R + 1` (`XPlan.Reserved`) and does not place a step
`confirm i` after a step `early i` (`XTame`); the payoffs `C` and `D` do not read the rest of the
strategy and the attempts in flight (`Routes.Flat`); the conditions of `Late.late_made` on the
streams, the payoffs and the next stage. -/
theorem wait_joint_made (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes1.length + 2^(8 * (s+1))))
    (res : X0.Reserved R) (tm : XTame X0)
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
    (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
    (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    SecTilt s w p
      (jointMade codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
        (annotateX R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0))
      (jointMade codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1
        (annotateX R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r) +
        2 * (p + 3 * r)) := by
  have e0 := joint_made_faith codes0 p T (List.range R)
    (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
        (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0 R
    (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0 fc0 fd0
  have e1 := joint_made_faith codes1 p T (List.range R)
    (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
        (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1 R
    (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0 fc1 fd1
  rw [e0, e1]
  exact wait_made codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1 tkIn hr
    (echoFix noTab (tr X0)) (echoFix_incomplete _ _ (tr_incomplete X0 inc))
    (echoFix_skipsFrom _ _ _ (skipsFrom_tr _ X0 sk))
    (echoFix_reserved R _ _ (reserved_tr R X0 res)) (echoFix_tame _ _ (tame_tr X0 tm))
    p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0
    bb1 C0 C1 b0 b1 D0 D1 d0 d1 (fun kd i => deaf_of_flat _ (fc0 kd i))
    (fun kd i => deaf_of_flat _ (fc1 kd i)) (fun kd => deaf_of_flat _ (fd0 kd))
    (fun kd => deaf_of_flat _ (fd1 kd))

/-- The same for the bad outcome: the number `Joint.joint_made_bad`. The conditions are as for
`Joint.joint_made_bad`, without the condition `Settle.BlindC`: the payoff `D` after a matching late
answer does not read the rest of the strategy and the attempts in flight (`Routes.Flat`), and may
read Alice's wait marks. -/
theorem wait_joint_made_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat)
    (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes.length + 2^(8 * (s+1))))
    (res : X0.Reserved R) (tm : XTame X0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecBound s w p2 (Γ ℓ z) N β)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) (fd : ∀ kd, Flat (D kd)) :
    SecBound s w p
      (jointMade codes p T (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
          (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
        N (fun _ _ => allCont) D
        (annotateX R (Compose.tkMade codes.length (8 * (s+1)) kind tk0) X0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) +
        (p + 3 * r)) := by
  have e0 := joint_made_faith codes p T (List.range R)
    (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0)))) N
    (fun _ _ => allCont) D R (Compose.tkMade codes.length (8 * (s+1)) kind tk0) X0
    (fun _ _ => flat_allCont) fd
  rw [e0]
  exact wait_made_bad codes R t ht p hw tk0 ctl kind T hT link tkIn hr
    (echoFix noTab (tr X0)) (echoFix_incomplete _ _ (tr_incomplete X0 inc))
    (echoFix_skipsFrom _ _ _ (skipsFrom_tr _ X0 sk))
    (echoFix_reserved R _ _ (reserved_tr R X0 res)) (echoFix_tame _ _ (tame_tr X0 tm))
    p2 rest κ fit F hF gs a γ len hγ Γ N β hΓ D hD (fun kd => deaf_of_flat _ (fd kd))

end Top

/-! ## Checking the definitions on small parameters -/

section Small

/-- The leaf payoff of the examples: the numbers of the marks in the log are exactly the list `l`.
-/
def tallyL (N : Nat) (l : List Nat) : LeafPay 0 0 1 3 0 :=
  fun _ _ _ _ _ st _ => if tally N st = l then 1 else 0

/-- An early answer to an attempt in flight: the string `0` is brought while the attempt is not
delivered. -/
def inFlight : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .early 0 0 (.land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil)
      (fun _ _ => none) (fun _ _ => .done) .done)) .done

/-- A string under the number of an attempt that did not exist. -/
def noAttempt : VPlan 0 0 1 3 0 0 0 1 := .early 0 0 .done

/-- A strategy that itself brings a packet under a mark number: the condition `Below 1` is violated.
-/
def high : VPlan 0 0 1 3 0 0 0 0 := .deliver 3 (0, 0) (fun _ => .done)

theorem high_not_below : ¬ Below 1 high := fun hh => absurd hh.1 (by decide)

theorem choose_below (b : Option Bool) : Below 1 (choose b) := by
  cases b with
  | none => exact ⟨fun _ _ => ⟨fun _ _ => trivial, trivial⟩, trivial⟩
  | some t =>
    cases t with
    | false => exact ⟨fun _ _ => ⟨fun _ _ => trivial, trivial⟩, trivial⟩
    | true => exact ⟨fun _ _ => ⟨fun _ _ => fun _ => trivial, trivial⟩, trivial⟩

/-- The definitions are non-empty, and there are examples on the boundaries. The parameters are as
in `Settle.faith_counts`: one channel, a confirmation string of three bits, a constant hash, one
shared mask; 32 variants of sending; the number of marks `N = 1`. The strategies are
`Settle.choose`: Bob accepted the attempt, the adversary assigned Alice her string at delivery and
then brought it (`some true`), brought another one (`some false`) or nothing (`none`). The seven
lines of the statement go in this order.

* The payoff "the ledger has a wait" after a string different from Alice's string. In the game
  `LateAcc.veilA` of the strategy with marks the payoff with a restored ledger sees no wait in any
  variant, like the payoff itself in the game `Settle.veilF` (`Settle.faith_counts`). The same
  payoff without restoration sees a wait in all 32: the ledger of the game `veilA` does not reflect
  the mismatched answer. Two lines.
* If nothing is brought, there is a wait in all 32 variants, also after restoration.
* A mark. After a string different from Alice's string, the log has one mark with the attempt number
  `0`, in all 32 variants. If her string is brought by the step `confirm`, there are no marks. Two
  lines.
* `inFlight`: an early answer to an attempt in flight receives no mark. There are no marks in 28
  variants; in the other 4 the early answer matched and the game stopped.
* `noAttempt`: a string under the number of an attempt that did not exist receives no mark. -/
theorem mark_counts :
    veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) (liftL 1 waitLeaf) noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (late 1 [] [] [] (choose (some false))) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) waitLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (late 1 [] [] [] (choose (some false))) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 32 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) (liftL 1 waitLeaf) noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (late 1 [] [] [] (choose none)) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 32 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) (tallyL 1 [0]) noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (late 1 [] [] [] (choose (some false))) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 32 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) (tallyL 1 []) noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (late 1 [] [] [] (choose (some true))) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 32 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) (tallyL 1 []) noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (late 1 [] [] [] inFlight) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 28 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) (tallyL 1 []) noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (late 1 [] [] [] noAttempt) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 1 := by
  decide

/-- The leaf payoff of the examples: the number of records in the log. -/
def logLeaf : LeafPay 0 0 1 3 0 := fun _ _ _ _ _ st _ => st.log.length

/-- The boundaries of the conditions of the main equality. The parameters are the same as in
`mark_counts`. The four lines of the statement go in this order.

* The condition `Settle.Tame`. The strategy `Settle.untame` places a step `confirm` after a step
  `early`. In the game `Settle.veilF` Alice's key is not issued in any variant; in the game
  `LateAcc.veilA` of the strategy with marks the payoff with a restored ledger sees the key in all
  32. Without the condition `Tame` there is no equality `late_exact`. Two lines.
* The condition `Below`. The strategy `high` itself brings a packet under a mark number. The payoff
  "the number of records in the log" in the game `veilF` equals one; in the game `veilA` with
  restoration it equals zero: the strategy's record is taken for a mark and removed. Two lines. -/
theorem mark_edges :
    veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] untame [(some 0, some 0)] (fun _ => none) [] [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) (liftL 1 heldLeaf) noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (late 1 [] [] [] untame) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 32 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) logLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] high [(some 0, some 0)] (fun _ => none) [] [] [] = 1 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) (liftL 1 logLeaf) noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (late 1 [] [] [] high) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 0 := by
  decide

end Small

end Mark
end Retry
