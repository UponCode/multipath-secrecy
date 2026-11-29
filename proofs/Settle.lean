import LateAcc

set_option autoImplicit false

/-!
# A late answer on the sender's ledger

Question. In the games with a late answer (`Late.veilL`, `LateAcc.veilA`) two places diverged
from the device rule `Resume.step`.

1. After a late answer that did not match, the real Alice no longer waits for the attempt: her
   places for new masks and for a piece become empty. In the game the ledger did not change, and
   a payoff that reads the wait marks saw the difference.
2. If Bob accepted the attempt and no packet was replaced on any unread route, the adversary
   knows Alice's string already at delivery (`LateAcc.known_conf`). A real adversary can decide
   later, by what it sees next: to deliver this string, to deliver another one, or to deliver
   nothing. In the game the string was assigned by the rule `echo` at delivery; later the
   adversary decided only whether to deliver what had been assigned.

Here a game is defined in which a late answer not counted as matched removes Alice's wait, and it
is proved under which conditions its count equals the count of the previous game. The game
follows the device rule at this one place; where its ledger still diverges from the device is
stated below. Everything said refers to the model; for the bench code there is no proof.

## The game

`veilF` is the game `LateAcc.veilA` with one difference. The step `early i z` that is not an
early answer to an attempt in flight applies the event `confirm i false` to the ledger every time
the game goes on after it: if the ledger has a wait for attempt `i`, it is removed. This applies
also to an attempt for which there is no late comparison: then the step is a string delivered to
Alice that the game counts as unmatched.

The deferred decision after an accepted attempt is expressed as follows. At delivery the
adversary assigns Alice her string by the rule `rightEcho` with a correction computed from what
was read in flight and the modifications; that such a rule assigns exactly Alice's string is
proved (`known_echo`). Later it chooses: the step `confirm` is a matched string, the step `early`
is an unmatched one, and without a step Alice goes on waiting. Only the decision on Alice's
ledger is deferred. In the game with data, Alice's piece and the mark "the string matched" in the
log appear at delivery, in all three outcomes.

The behavior of an adversary that delivers one string to Alice after delivery is written as a
strategy; this is a reading, not a theorem. If it knows Alice's string, it assigns it at
delivery, as said above. If it does not know it, it stays silent at delivery, and then the late
string is compared (the lists `pa`, `pb` of the game `LateAcc.veilA`).

## What is proved

* `faith_game`. From the start, the count of the game `veilF` equals the count of the game
  `veilA` with the same strategy, for every hash key and every reserve of masks. There are two
  conditions. The strategy does not place a step `confirm i` after a step `early i` (`Tame`). The
  block-choice rule and the three payoffs do not read Alice's wait marks: they give the same
  value before and after the event `confirm i false` (`BlindT`, `BlindL`, `BlindC`).
* `settle_exact`. The same from any state in which the ledger of the game `veilF` is obtained
  from the ledger of the game `veilA` by unmatched answers to the attempts of the list `D`. There
  are more conditions: the wait list is in order (`Neat`), the masks of the attempts of the list
  `D` are spent, and the strategy has no `confirm` steps for them.
* `faith_tilt`, `faith_bound`. Hence any estimate of the form `SecTilt` or `SecBound` for the
  game `LateAcc.accGame` holds for the game `faithGame` with the same number, without an
  additional term.
* Sessions: `faith_carry_sec` (`19r + 3q + 4 · (p + 3r)`), `faith_last_bad`
  (`11r + 2q + 2 · (p + 3r)`), the numbers of `LateAcc.acc_carry_sec` and
  `LateAcc.acc_last_bad`; `faith_made`: the game of a device that composes the blocks itself
  coincides with `LateAcc.accMade`, so the estimates `LateAcc.acc_made` and
  `LateAcc.acc_made_bad` hold for it too.
* Which rules and payoffs do not read the wait marks: the game on a stream (`blind_stream`); the
  device rule `Compose.madeText` (`blind_made`: from the ledger it reads the issued keys and the
  list of attempts); verdicts on the state of the game with data and on the receiver's history
  (`blind_leafX`, `blind_stopX`); payoffs of the following stages built from such ones
  (`blind_sumCont`, `blind_afterMark`, `blind_afters`).
* The ledger: when the wait list is in order, an unmatched answer to an attempt under a spent
  mask commutes with any event that is not an answer to the same attempt (`reject_comm`,
  `settle_step`); the order is preserved by every event (`neat_step`).
* `faith_counts`, `faith_edges`, `wait_not_blind`, `untame_not_tame` — small parameters, the
  boundaries of both conditions, and an example for the first item of the next section.

## What the game definition denies the adversary, and where it diverges from the device

* The step `early i z` after delivery, when there is no late comparison for the attempt, counts
  the string `z` as unmatched, whatever it is. In the device, a string equal to Alice's string
  would issue the key (example `blunt` in `faith_edges`). A matched string in this case is
  expressed by the rule `echo` at delivery and the step `confirm`. The move "assign one string
  at delivery or stay silent, and later deliver another, matched one" is not in the game. That
  an adversary who knows the string loses nothing by assigning it at delivery is an argument, not
  a theorem.
* Alice's material in the game with data and the mark "the string matched" in the log appear at
  delivery, when the assigned string matched: earlier than Alice has received anything, and even
  if she never will. The ledger does not allow using the material before the key is issued.
  Verdicts that read the log and the state of the game with data do not see the deferred
  decision: it is visible only in the ledger. This is a convention of the earlier games
  (`Resume.sim`); it is unchanged here.
* An attempt that Alice stopped waiting for while it was still in flight (an unmatched early
  answer, a restart) leaves a waiting record in the ledger of the game at delivery, as in all
  games starting with `Await.flyT`; in the device there is no wait by then. In the game `veilF`
  such a record is removed only by the next step `early i` or by a restart. A payoff that reads
  the wait marks sees this difference too.

## What is not here

* Estimates for payoffs and block-choice rules that read Alice's wait marks. For them the counts
  of the games `veilF` and `veilA` differ (`faith_counts`), and this module has no estimate for
  the game `veilF`. For payoffs after a stop that do not read the rest of the strategy
  (`Mark.Deaf`), it was obtained later, in `Mark.lean`: the transfer of any estimate under any
  leaf payoff (`wait_tilt`, `wait_bound`) and the estimates `wait_carry_sec`, `wait_last_bad`,
  `wait_made` (in it the leaf payoffs may read the marks), `wait_made_bad`. For block-choice
  rules that read the marks there is no estimate there either.
* Lemmas saying that any strategy can be brought to the form `Tame` without changing the count.
  The condition is wider than its justification: it forbids a step `confirm i` after any step
  `early i`. After an unmatched string, for a delivered attempt the step `confirm i` does nothing
  in the device, while in the game `veilA` it issues a key, so without the condition there is no
  equality (`faith_counts`). But the condition also excludes strategies in which a step
  `early i` stands before the attempt `i` is sent or while it is in flight, and a step
  `confirm i` comes later. That such strategies can be rewritten without loss is an argument, not
  a lemma.
* Lemmas that the condition `Tame` preserves the record of what was read (`Recall.record`), and
  an inductive type of chains. Preservation of the condition by annotation (`Transfer.annotate`)
  and by translation of strategies with a choice of routes (`Routes.tr`), and a game for the
  strategies `Routes.XPlan`, appeared later, in `Joint.lean`.
* Statements about the bench program.
-/
namespace Retry
namespace Settle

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

/-! ## Alice's ledger after unmatched answers -/

section Ledger

/-- The ledger after unmatched strings under the attempt indices of the list `D` have been
delivered to Alice in turn. Each such string is the event `confirm i false` of the device rules
(`Resume.step`): the wait for the attempt is removed, and its places for new masks and for a
piece become empty. -/
def settle : List Nat → Sys → Sys
  | [], s => s
  | i :: D, s => settle D (step s (.confirm i false))

theorem settle_snoc : ∀ (D : List Nat) (i : Nat) (s : Sys),
    settle (D ++ [i]) s = step (settle D s) (.confirm i false)
  | [], _, _ => rfl
  | j :: D, i, s => settle_snoc D i (step s (.confirm j false))

/-- What does not change under one unmatched answer does not change under any list of them. -/
theorem settle_inv {α : Type} (F : Sys → α) (hF : ∀ s i, F (step s (.confirm i false)) = F s) :
    ∀ (D : List Nat) (s : Sys), F (settle D s) = F s
  | [], _ => rfl
  | i :: D, s => (settle_inv F hF D (step s (.confirm i false))).trans (hF s i)

/-! ### Lists -/

theorem upd_comm {α : Type} (f g : α → α) (hfg : ∀ x, f (g x) = g (f x)) :
    ∀ (n k : Nat) (l : List α), upd f n (upd g k l) = upd g k (upd f n l)
  | _, _, [] => rfl
  | 0, 0, a :: l => by
    show f (g a) :: l = g (f a) :: l
    rw [hfg]
  | 0, _+1, _ :: _ => rfl
  | _+1, 0, _ :: _ => rfl
  | n+1, k+1, a :: l => by
    show a :: upd f n (upd g k l) = a :: upd g k (upd f n l)
    rw [upd_comm f g hfg n k l]

theorem upd_swap {α : Type} (f g : α → α) :
    ∀ (n k : Nat) (l : List α), n ≠ k → upd f n (upd g k l) = upd g k (upd f n l)
  | _, _, [], _ => rfl
  | 0, 0, _ :: _, h => absurd rfl h
  | 0, _+1, _ :: _, _ => rfl
  | _+1, 0, _ :: _, _ => rfl
  | n+1, k+1, a :: l, h => by
    show a :: upd f n (upd g k l) = a :: upd g k (upd f n l)
    rw [upd_swap f g n k l (fun e => h (congrArg (· + 1) e))]

theorem upd_append {α : Type} (f : α → α) :
    ∀ (n : Nat) (l t : List α), n < l.length → upd f n (l ++ t) = upd f n l ++ t
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _, _ => rfl
  | n+1, a :: l, t, h => by
    show a :: upd f n (l ++ t) = a :: (upd f n l ++ t)
    rw [upd_append f n l t (Nat.lt_of_succ_lt_succ h)]

theorem map_upd {α : Type} (f : α → α) (hf : ∀ x, f (f x) = f x) :
    ∀ (n : Nat) (l : List α), (upd f n l).map f = l.map f
  | _, [] => rfl
  | 0, a :: l => by
    show f (f a) :: l.map f = f a :: l.map f
    rw [hf]
  | n+1, a :: l => by
    show f a :: (upd f n l).map f = f a :: l.map f
    rw [map_upd f hf n l]

theorem mem_dropP (i : Nat) (e : Pend) : ∀ l : List Pend, e ∈ dropP i l → e ∈ l
  | [], h => h
  | q :: l, h => by
    have h2 : e ∈ (if q.mask = i then dropP i l else q :: dropP i l) := h
    by_cases eq : q.mask = i
    · rw [ite_eq_left eq] at h2
      exact List.mem_cons_of_mem _ (mem_dropP i e l h2)
    · rw [ite_eq_right eq] at h2
      cases List.mem_cons.mp h2 with
      | inl h3 =>
        rw [h3]
        exact List.mem_cons_self
      | inr h3 => exact List.mem_cons_of_mem _ (mem_dropP i e l h3)

theorem findP_dropP (i j : Nat) (hji : j ≠ i) :
    ∀ l : List Pend, findP j (dropP i l) = findP j l
  | [] => rfl
  | q :: l => by
    show findP j (if q.mask = i then dropP i l else q :: dropP i l) =
      if q.mask = j then some q else findP j l
    by_cases eq : q.mask = i
    · rw [ite_eq_left eq, findP_dropP i j hji l,
        ite_eq_right (fun e' => hji (e'.symm.trans eq))]
    · rw [ite_eq_right eq]
      show (if q.mask = j then some q else findP j (dropP i l)) = _
      rw [findP_dropP i j hji l]

theorem dropP_none (i : Nat) : ∀ l : List Pend, findP i l = none → dropP i l = l
  | [], _ => rfl
  | q :: l, h => by
    have h2 : (if q.mask = i then some q else findP i l) = none := h
    by_cases eq : q.mask = i
    · rw [ite_eq_left eq] at h2
      exact nomatch h2
    · rw [ite_eq_right eq] at h2
      show (if q.mask = i then dropP i l else q :: dropP i l) = q :: l
      rw [ite_eq_right eq, dropP_none i l h2]

theorem dropP_comm (i j : Nat) : ∀ l : List Pend, dropP j (dropP i l) = dropP i (dropP j l)
  | [] => rfl
  | q :: l => by
    show dropP j (if q.mask = i then dropP i l else q :: dropP i l) =
      dropP i (if q.mask = j then dropP j l else q :: dropP j l)
    by_cases ei : q.mask = i
    · by_cases ej : q.mask = j
      · rw [ite_eq_left ei, ite_eq_left ej]
        exact dropP_comm i j l
      · rw [ite_eq_left ei, ite_eq_right ej]
        show dropP j (dropP i l) =
          (if q.mask = i then dropP i (dropP j l) else q :: dropP i (dropP j l))
        rw [ite_eq_left ei]
        exact dropP_comm i j l
    · by_cases ej : q.mask = j
      · rw [ite_eq_right ei, ite_eq_left ej]
        show (if q.mask = j then dropP j (dropP i l) else q :: dropP j (dropP i l)) = _
        rw [ite_eq_left ej]
        exact dropP_comm i j l
      · rw [ite_eq_right ei, ite_eq_right ej]
        show (if q.mask = j then dropP j (dropP i l) else q :: dropP j (dropP i l)) =
          (if q.mask = i then dropP i (dropP j l) else q :: dropP i (dropP j l))
        rw [ite_eq_right ej, ite_eq_right ei, dropP_comm i j l]

/-! ### One answer -/

theorem sys_ext : ∀ (a b : Sys), a.alice.masks = b.alice.masks → a.alice.keys = b.alice.keys →
    a.alice.pend = b.alice.pend → a.bob = b.bob → a.tries = b.tries → a = b
  | ⟨⟨_, _, _⟩, _, _⟩, ⟨⟨_, _, _⟩, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl

theorem confirm_none (s : Sys) (i : Nat) (ok : Bool) (h : findP i s.alice.pend = none) :
    step s (.confirm i ok) = s := by
  rw [step_confirm, h]

theorem confirm_bob (s : Sys) (i : Nat) (ok : Bool) : (step s (.confirm i ok)).bob = s.bob := by
  rw [step_confirm]
  split <;> rfl

theorem confirm_tries (s : Sys) (i : Nat) (ok : Bool) :
    (step s (.confirm i ok)).tries = s.tries := by
  rw [step_confirm]
  split <;> rfl

theorem confirm_pend (s : Sys) (i : Nat) (ok : Bool) :
    (step s (.confirm i ok)).alice.pend = dropP i s.alice.pend := by
  cases h : findP i s.alice.pend with
  | none => rw [confirm_none s i ok h, dropP_none i _ h]
  | some e =>
    rw [step_confirm, h]

theorem confirm_masks (s : Sys) (i : Nat) (ok : Bool) (e : Pend)
    (h : findP i s.alice.pend = some e) :
    (step s (.confirm i ok)).alice.masks =
      upd (if ok then grant else lapse) (e.born + 1)
        (upd (if ok then grant else lapse) e.born s.alice.masks) := by
  rw [step_confirm, h]

theorem confirm_keys (s : Sys) (i : Nat) (ok : Bool) (e : Pend)
    (h : findP i s.alice.pend = some e) :
    (step s (.confirm i ok)).alice.keys =
      upd (if ok then issue else lapseK) e.chunk s.alice.keys := by
  rw [step_confirm, h]

theorem reject_masks (s : Sys) (i : Nat) (e : Pend) (h : findP i s.alice.pend = some e) :
    (step s (.confirm i false)).alice.masks =
      upd lapse (e.born + 1) (upd lapse e.born s.alice.masks) :=
  confirm_masks s i false e h

theorem reject_keys (s : Sys) (i : Nat) (e : Pend) (h : findP i s.alice.pend = some e) :
    (step s (.confirm i false)).alice.keys = upd lapseK e.chunk s.alice.keys :=
  confirm_keys s i false e h

theorem lapse_spare (x : Slot) : lapse x = .spare ↔ x = .spare := by
  cases x <;> simp [lapse]

theorem lapseK_held (x : Hold) : lapseK x = .held ↔ x = .held := by
  cases x <;> simp [lapseK]

/-- An unmatched answer neither makes a mask a spare nor takes a spare away. -/
theorem reject_spare (s : Sys) (i j : Nat) :
    look Slot.off j (step s (.confirm i false)).alice.masks = .spare ↔
      look Slot.off j s.alice.masks = .spare := by
  cases h : findP i s.alice.pend with
  | none => rw [confirm_none s i false h]
  | some e =>
    rw [reject_masks s i e h, Fidelity.look_upd_pair Slot.off lapse rfl]
    split
    · exact lapse_spare _
    · exact Iff.rfl

/-- An unmatched answer neither issues a key nor takes an issued one away. -/
theorem reject_held (s : Sys) (i n : Nat) :
    look Hold.off n (step s (.confirm i false)).alice.keys = .held ↔
      look Hold.off n s.alice.keys = .held := by
  cases h : findP i s.alice.pend with
  | none => rw [confirm_none s i false h]
  | some e =>
    rw [reject_keys s i e h, look_upd Hold.off lapseK rfl]
    split
    · exact lapseK_held _
    · exact Iff.rfl

theorem reject_mayStart (s : Sys) (i : Nat) (air : List Nat) (j : Nat) :
    mayStart (step s (.confirm i false)) air j = mayStart s air j := by
  unfold mayStart
  rw [decide_eq_decide.mpr (reject_spare s i j)]

theorem reject_inAir (s : Sys) (i : Nat) (air : List Nat) (j : Nat) :
    inAir (step s (.confirm i false)) air j = inAir s air j := by
  unfold inAir
  rw [decide_eq_decide.mpr (reject_spare s i j)]

theorem reject_holdsA (s : Sys) (i n : Nat) :
    holdsA (step s (.confirm i false)) n = holdsA s n := by
  unfold holdsA
  rw [decide_eq_decide.mpr (reject_held s i n)]

theorem reject_aliceSends (dir : Nat → Bool) (s : Sys) (i n : Nat) :
    aliceSends dir (step s (.confirm i false)) n = aliceSends dir s n := by
  unfold aliceSends
  rw [confirm_tries]

theorem reject_bobHas (s : Sys) (i j : Nat) :
    bobHas (step s (.confirm i false)) j = bobHas s j := by
  unfold bobHas
  rw [confirm_bob]

theorem reject_tried (g : Watch) (s : Sys) (i j : Nat) (acc : Bool) :
    g.tried (step s (.confirm i false)) j acc = g.tried s j acc := by
  unfold Watch.tried
  rw [reject_bobHas]

theorem settle_mayStart (D : List Nat) (s : Sys) (air : List Nat) (j : Nat) :
    mayStart (settle D s) air j = mayStart s air j :=
  settle_inv (fun t => mayStart t air j) (fun t i => reject_mayStart t i air j) D s

theorem settle_inAir (D : List Nat) (s : Sys) (air : List Nat) (j : Nat) :
    inAir (settle D s) air j = inAir s air j :=
  settle_inv (fun t => inAir t air j) (fun t i => reject_inAir t i air j) D s

theorem settle_holdsA (D : List Nat) (s : Sys) (n : Nat) :
    holdsA (settle D s) n = holdsA s n :=
  settle_inv (fun t => holdsA t n) (fun t i => reject_holdsA t i n) D s

theorem settle_aliceSends (dir : Nat → Bool) (D : List Nat) (s : Sys) (n : Nat) :
    aliceSends dir (settle D s) n = aliceSends dir s n :=
  settle_inv (fun t => aliceSends dir t n) (fun t i => reject_aliceSends dir t i n) D s

theorem settle_tried (g : Watch) (D : List Nat) (s : Sys) (j : Nat) (acc : Bool) :
    g.tried (settle D s) j acc = g.tried s j acc :=
  settle_inv (fun t => g.tried t j acc) (fun t i => reject_tried g t i j acc) D s

theorem settle_tries (D : List Nat) (s : Sys) : (settle D s).tries = s.tries :=
  settle_inv (fun t => t.tries) (fun t i => confirm_tries t i false) D s

theorem settle_pend_sub : ∀ (D : List Nat) (s : Sys) (e : Pend),
    e ∈ (settle D s).alice.pend → e ∈ s.alice.pend
  | [], _, _, h => h
  | i :: D, s, e, h => by
    have h1 := settle_pend_sub D (step s (.confirm i false)) e h
    rw [confirm_pend] at h1
    exact mem_dropP i e _ h1

end Ledger

/-! ### Order in the wait list -/

section Neat

/-- The places of two waiting attempts do not intersect: each has its own two places for new
masks and its own place for a piece. -/
def Apart (e e' : Pend) : Prop :=
  e'.born ≠ e.born ∧ e'.born ≠ e.born + 1 ∧ e'.born + 1 ≠ e.born ∧ e'.chunk ≠ e.chunk

/-- Order in Alice's wait list: the places of each waiting attempt lie inside the lists of masks
and pieces, its own mask is spent, and the places of attempts under different masks do not
intersect. This holds from the start (`Resume.init`) and is preserved by every event
(`neat_init`, `neat_step`). -/
def Neat (s : Sys) : Prop :=
  ∀ e, e ∈ s.alice.pend →
    (e.born + 1 < s.alice.masks.length ∧ e.chunk < s.alice.keys.length ∧
      look Slot.off e.mask s.alice.masks = .used) ∧
    ∀ e', e' ∈ s.alice.pend → e'.mask ≠ e.mask → Apart e e'

theorem neat_init (p : Nat) : Neat (init p) := fun _ h => nomatch h

theorem attempt_idle (s : Sys) (j : Nat) (acc : Bool)
    (h : ¬ look Slot.off j s.alice.masks = .spare) : step s (.attempt j acc) = s := by
  rw [step_attempt, ite_eq_right h]

theorem attempt_masks (s : Sys) (j : Nat) (acc : Bool)
    (h : look Slot.off j s.alice.masks = .spare) :
    (step s (.attempt j acc)).alice.masks = upd burn j s.alice.masks ++ [.wait, .wait] := by
  rw [step_attempt, ite_eq_left h]

theorem attempt_keys (s : Sys) (j : Nat) (acc : Bool)
    (h : look Slot.off j s.alice.masks = .spare) :
    (step s (.attempt j acc)).alice.keys = s.alice.keys ++ [.wait] := by
  rw [step_attempt, ite_eq_left h]

theorem attempt_pend (s : Sys) (j : Nat) (acc : Bool)
    (h : look Slot.off j s.alice.masks = .spare) :
    (step s (.attempt j acc)).alice.pend =
      ⟨j, s.alice.keys.length, s.alice.masks.length⟩ :: s.alice.pend := by
  rw [step_attempt, ite_eq_left h]

theorem attempt_bob (s : Sys) (j : Nat) (acc : Bool)
    (h : look Slot.off j s.alice.masks = .spare) :
    (step s (.attempt j acc)).bob =
      ⟨upd burn j s.bob.masks ++ [fresh (acc && bobHas s j), fresh (acc && bobHas s j)],
        s.bob.keys ++ [if acc && bobHas s j then .held else .off]⟩ := by
  rw [step_attempt, ite_eq_left h]

theorem attempt_tries (s : Sys) (j : Nat) (acc : Bool)
    (h : look Slot.off j s.alice.masks = .spare) :
    (step s (.attempt j acc)).tries = s.tries ++ [j] := by
  rw [step_attempt, ite_eq_left h]

theorem used_ne_off : (Slot.used : Slot) ≠ Slot.off := fun e => Slot.noConfusion e

/-- Every event preserves the order in the wait list. -/
theorem neat_step (s : Sys) (ev : Ev) (hn : Neat s) : Neat (step s ev) := by
  cases ev with
  | attempt j acc =>
    by_cases sp : look Slot.off j s.alice.masks = .spare
    · have jl : j < s.alice.masks.length :=
        look_lt Slot.off j _ (by rw [sp]; exact fun e' => Slot.noConfusion e')
      have burnt : ∀ k, look Slot.off k s.alice.masks = .used →
          look Slot.off k (upd burn j s.alice.masks ++ [Slot.wait, Slot.wait]) = .used := by
        intro k hk
        have kl : k < s.alice.masks.length :=
          look_lt Slot.off k _ (by rw [hk]; exact used_ne_off)
        rw [look_append Slot.off k _ _ (by rw [upd_length]; exact kl),
          look_upd Slot.off burn rfl]
        split
        · rw [hk]
          rfl
        · exact hk
      have newUsed :
          look Slot.off j (upd burn j s.alice.masks ++ [Slot.wait, Slot.wait]) = .used := by
        rw [look_append Slot.off j _ _ (by rw [upd_length]; exact jl),
          look_upd Slot.off burn rfl, ite_eq_left rfl, sp]
        rfl
      intro e he
      rw [attempt_pend s j acc sp] at he
      rw [attempt_masks s j acc sp, attempt_keys s j acc sp, attempt_pend s j acc sp]
      have lm : (upd burn j s.alice.masks ++ [Slot.wait, Slot.wait]).length =
          s.alice.masks.length + 2 := by
        rw [List.length_append, upd_length]
        rfl
      have lk : (s.alice.keys ++ [Hold.wait]).length = s.alice.keys.length + 1 := by
        rw [List.length_append]
        rfl
      rw [lm, lk]
      cases List.mem_cons.mp he with
      | inl h0 =>
        subst h0
        refine ⟨⟨Nat.lt_succ_self _, Nat.lt_succ_self _, newUsed⟩, ?_⟩
        intro e' he' hne
        cases List.mem_cons.mp he' with
        | inl h1 =>
          subst h1
          exact absurd rfl hne
        | inr h1 =>
          have b := (hn e' h1).1
          have b1 : e'.born + 1 < s.alice.masks.length := b.1
          have b2 : e'.chunk < s.alice.keys.length := b.2.1
          refine ⟨?_, ?_, ?_, ?_⟩
          · show e'.born ≠ s.alice.masks.length
            omega
          · show e'.born ≠ s.alice.masks.length + 1
            omega
          · show e'.born + 1 ≠ s.alice.masks.length
            omega
          · show e'.chunk ≠ s.alice.keys.length
            omega
      | inr h0 =>
        have b := (hn e h0).1
        have b1 : e.born + 1 < s.alice.masks.length := b.1
        have b2 : e.chunk < s.alice.keys.length := b.2.1
        refine ⟨⟨by omega, by omega, burnt _ b.2.2⟩, ?_⟩
        intro e' he' hne
        cases List.mem_cons.mp he' with
        | inl h1 =>
          subst h1
          refine ⟨?_, ?_, ?_, ?_⟩
          · show s.alice.masks.length ≠ e.born
            omega
          · show s.alice.masks.length ≠ e.born + 1
            omega
          · show s.alice.masks.length + 1 ≠ e.born
            omega
          · show s.alice.keys.length ≠ e.chunk
            omega
        | inr h1 => exact (hn e h0).2 e' h1 hne
    · rw [attempt_idle s j acc sp]
      exact hn
  | confirm j ok =>
    cases hf : findP j s.alice.pend with
    | none =>
      rw [confirm_none s j ok hf]
      exact hn
    | some p =>
      intro e he
      rw [confirm_pend] at he
      have he0 := mem_dropP j e _ he
      rw [confirm_masks s j ok p hf, confirm_keys s j ok p hf, confirm_pend, upd_length,
        upd_length, upd_length]
      have b := (hn e he0).1
      refine ⟨⟨b.1, b.2.1, ?_⟩, ?_⟩
      · cases ok with
        | false =>
          show look Slot.off e.mask (upd lapse (p.born + 1) (upd lapse p.born s.alice.masks)) = _
          rw [Fidelity.look_upd_pair Slot.off lapse rfl]
          split
          · rw [b.2.2]
            rfl
          · exact b.2.2
        | true =>
          show look Slot.off e.mask (upd grant (p.born + 1) (upd grant p.born s.alice.masks)) = _
          rw [Fidelity.look_upd_pair Slot.off grant rfl]
          split
          · rw [b.2.2]
            rfl
          · exact b.2.2
      · intro e' he' hne
        exact (hn e he0).2 e' (mem_dropP j e' _ he') hne
  | stray j => exact hn
  | restartA => exact fun _ h => nomatch h
  | restartB => exact hn

/-- An unmatched answer to the attempt under the mask `i` commutes with any other event: the
ledger comes out the same in whatever order they go. Conditions: the wait list is in order; the
mask `i` is spent (there will be no new attempt under it); the other event is not an answer to
the same attempt. -/
theorem reject_comm (s : Sys) (i : Nat) (ev : Ev) (hn : Neat s)
    (hu : look Slot.off i s.alice.masks = .used) (hev : ∀ ok, ev ≠ .confirm i ok) :
    step (step s (.confirm i false)) ev = step (step s ev) (.confirm i false) := by
  have notSpare : ¬ look Slot.off i s.alice.masks = .spare := by
    rw [hu]
    exact fun e' => Slot.noConfusion e'
  cases hf : findP i s.alice.pend with
  | none =>
    rw [confirm_none s i false hf]
    refine (confirm_none (step s ev) i false ?_).symm
    cases ev with
    | attempt j acc =>
      by_cases sp : look Slot.off j s.alice.masks = .spare
      · have hji : j ≠ i := fun e' => notSpare (e' ▸ sp)
        rw [attempt_pend s j acc sp]
        show (if j = i then some _ else findP i s.alice.pend) = none
        rw [ite_eq_right hji]
        exact hf
      · rw [attempt_idle s j acc sp]
        exact hf
    | confirm j ok =>
      rw [confirm_pend, findP_dropP j i (fun e' => hev ok (by rw [e'])), hf]
    | stray j => exact hf
    | restartA => rfl
    | restartB => exact hf
  | some e =>
    have hm := Await.findP_mem i _ e hf
    have b := (hn e hm.1).1
    have b1 : e.born + 1 < s.alice.masks.length := b.1
    have b2 : e.chunk < s.alice.keys.length := b.2.1
    cases ev with
    | attempt j acc =>
      by_cases sp : look Slot.off j s.alice.masks = .spare
      · have hji : j ≠ i := fun e' => notSpare (e' ▸ sp)
        have sp1 : look Slot.off j (step s (.confirm i false)).alice.masks = .spare :=
          (reject_spare s i j).mpr sp
        have h2 : findP i (step s (.attempt j acc)).alice.pend = some e := by
          rw [attempt_pend s j acc sp]
          show (if j = i then some _ else findP i s.alice.pend) = some e
          rw [ite_eq_right hji]
          exact hf
        have hc : ∀ x : Slot, lapse (burn x) = burn (lapse x) := by
          intro x
          cases x <;> rfl
        refine sys_ext _ _ ?_ ?_ ?_ ?_ ?_
        · rw [attempt_masks _ j acc sp1, reject_masks s i e hf, reject_masks _ i e h2,
            attempt_masks s j acc sp,
            upd_append lapse e.born _ _ (by rw [upd_length]; omega),
            upd_append lapse (e.born + 1) _ _ (by rw [upd_length, upd_length]; omega),
            upd_comm lapse burn hc e.born j, upd_comm lapse burn hc (e.born + 1) j]
        · rw [attempt_keys _ j acc sp1, reject_keys s i e hf, reject_keys _ i e h2,
            attempt_keys s j acc sp, upd_append lapseK e.chunk _ _ b2]
        · rw [attempt_pend _ j acc sp1, confirm_pend, confirm_pend, attempt_pend s j acc sp,
            reject_masks s i e hf, reject_keys s i e hf, upd_length, upd_length, upd_length]
          show _ = (if j = i then dropP i s.alice.pend
            else ⟨j, s.alice.keys.length, s.alice.masks.length⟩ :: dropP i s.alice.pend)
          rw [ite_eq_right hji]
        · rw [attempt_bob _ j acc sp1, confirm_bob (step s (Ev.attempt j acc)) i false,
            attempt_bob s j acc sp, confirm_bob s i false, reject_bobHas]
        · rw [attempt_tries _ j acc sp1, confirm_tries, confirm_tries, attempt_tries s j acc sp]
      · rw [attempt_idle s j acc sp,
          attempt_idle _ j acc (fun h => sp ((reject_spare s i j).mp h))]
    | confirm j ok =>
      have hji : j ≠ i := fun e' => hev ok (by rw [e'])
      cases hj : findP j s.alice.pend with
      | none =>
        have h1 : findP j (step s (.confirm i false)).alice.pend = none := by
          rw [confirm_pend, findP_dropP i j hji, hj]
        rw [confirm_none _ j ok h1, confirm_none s j ok hj]
      | some p =>
        have hpm := Await.findP_mem j _ p hj
        have ap : Apart e p := (hn e hm.1).2 p hpm.1 (by rw [hpm.2, hm.2]; exact hji)
        have h1 : findP j (step s (.confirm i false)).alice.pend = some p := by
          rw [confirm_pend, findP_dropP i j hji, hj]
        have h2 : findP i (step s (.confirm j ok)).alice.pend = some e := by
          rw [confirm_pend, findP_dropP j i (fun e' => hji e'.symm), hf]
        refine sys_ext _ _ ?_ ?_ ?_ ?_ ?_
        · rw [confirm_masks _ j ok p h1, reject_masks s i e hf, reject_masks _ i e h2,
            confirm_masks s j ok p hj,
            upd_swap _ lapse p.born (e.born + 1) _ ap.2.1,
            upd_swap _ lapse p.born e.born _ ap.1,
            upd_swap _ lapse (p.born + 1) (e.born + 1) _ (fun h => ap.1 (Nat.succ.inj h)),
            upd_swap _ lapse (p.born + 1) e.born _ ap.2.2.1]
        · rw [confirm_keys _ j ok p h1, reject_keys s i e hf, reject_keys _ i e h2,
            confirm_keys s j ok p hj, upd_swap _ lapseK p.chunk e.chunk _ ap.2.2.2]
        · rw [confirm_pend, confirm_pend, confirm_pend, confirm_pend, dropP_comm]
        · rw [confirm_bob, confirm_bob, confirm_bob, confirm_bob]
        · rw [confirm_tries, confirm_tries, confirm_tries, confirm_tries]
    | stray j =>
      have h2 : findP i (step s (.stray j)).alice.pend = some e := hf
      refine sys_ext _ _ ?_ ?_ ?_ ?_ ?_
      · rw [reject_masks _ i e h2]
        exact reject_masks s i e hf
      · rw [reject_keys _ i e h2]
        exact reject_keys s i e hf
      · rw [confirm_pend]
        exact confirm_pend s i false
      · rw [confirm_bob]
        show (⟨upd burn j (step s (.confirm i false)).bob.masks,
          (step s (.confirm i false)).bob.keys⟩ : Bob) = _
        rw [confirm_bob]
        rfl
      · rw [confirm_tries]
        exact confirm_tries s i false
    | restartA =>
      have hl : ∀ x : Slot, lapse (lapse x) = lapse x := by
        intro x
        cases x <;> rfl
      have hk : ∀ x : Hold, lapseK (lapseK x) = lapseK x := by
        intro x
        cases x <;> rfl
      rw [confirm_none (step s .restartA) i false rfl]
      refine sys_ext _ _ ?_ ?_ rfl ?_ ?_
      · show (step s (.confirm i false)).alice.masks.map lapse = s.alice.masks.map lapse
        rw [reject_masks s i e hf, map_upd lapse hl, map_upd lapse hl]
      · show (step s (.confirm i false)).alice.keys.map lapseK = s.alice.keys.map lapseK
        rw [reject_keys s i e hf, map_upd lapseK hk]
      · exact confirm_bob s i false
      · exact confirm_tries s i false
    | restartB => rfl

/-- A list of unmatched answers commutes with any event that is not an answer to an attempt of the
list. Conditions: the wait list is in order; the masks of the attempts of the list are spent. -/
theorem settle_step (ev : Ev) : ∀ (D : List Nat) (s : Sys), Neat s →
    (∀ i, i ∈ D → look Slot.off i s.alice.masks = .used) →
    (∀ i, i ∈ D → ∀ ok, ev ≠ .confirm i ok) →
    step (settle D s) ev = settle D (step s ev)
  | [], _, _, _, _ => rfl
  | i :: D, s, hn, hu, hev => by
    show step (settle D (step s (.confirm i false))) ev =
      settle D (step (step s ev) (.confirm i false))
    rw [← reject_comm s i ev hn (hu i List.mem_cons_self) (hev i List.mem_cons_self)]
    exact settle_step ev D (step s (.confirm i false)) (neat_step s _ hn)
      (fun j hj => alice_used_stays s _ j (hu j (List.mem_cons_of_mem _ hj)))
      (fun j hj => hev j (List.mem_cons_of_mem _ hj))

theorem settle_neat : ∀ (D : List Nat) (s : Sys), Neat s → Neat (settle D s)
  | [], _, h => h
  | i :: D, s, h => settle_neat D (step s (.confirm i false)) (neat_step s _ h)

/-- An unmatched answer to the attempt under the mask `i` does not change whether Alice issues a
key on an answer under another index. -/
theorem reject_issued (s : Sys) (hn : Neat s) (i j : Nat) (hji : j ≠ i) (ok : Bool) :
    issued (step s (.confirm i false)) (.confirm j ok) = issued s (.confirm j ok) := by
  cases ok with
  | false => rfl
  | true =>
    cases hf : findP i s.alice.pend with
    | none => rw [confirm_none s i false hf]
    | some e =>
      have hm := Await.findP_mem i _ e hf
      show (match findP j (step s (.confirm i false)).alice.pend with
        | some p => if look Hold.off p.chunk (step s (.confirm i false)).alice.keys = Hold.wait
            then some p.chunk else none
        | none => none) =
        (match findP j s.alice.pend with
        | some p => if look Hold.off p.chunk s.alice.keys = Hold.wait then some p.chunk else none
        | none => none)
      rw [confirm_pend, findP_dropP i j hji, reject_keys s i e hf]
      cases hj : findP j s.alice.pend with
      | none => rfl
      | some p =>
        have hpm := Await.findP_mem j _ p hj
        have ap : Apart e p := (hn e hm.1).2 p hpm.1 (by rw [hpm.2, hm.2]; exact hji)
        show (if look Hold.off p.chunk (upd lapseK e.chunk s.alice.keys) = Hold.wait
          then some p.chunk else none) = _
        rw [look_upd Hold.off lapseK rfl, ite_eq_right ap.2.2.2]

theorem settle_issued (j : Nat) (ok : Bool) : ∀ (D : List Nat) (s : Sys), Neat s → ¬ j ∈ D →
    issued (settle D s) (.confirm j ok) = issued s (.confirm j ok)
  | [], _, _, _ => rfl
  | i :: D, s, hn, hj =>
    (settle_issued j ok D (step s (.confirm i false)) (neat_step s _ hn)
      (fun h => hj (List.mem_cons_of_mem _ h))).trans
      (reject_issued s hn i j (fun e' => hj (e' ▸ List.mem_cons_self)) ok)

theorem settle_gives (j : Nat) (ok : Bool) (D : List Nat) (s : Sys) (hn : Neat s)
    (hj : ¬ j ∈ D) : gives (settle D s) j ok = gives s j ok := by
  unfold gives
  rw [settle_issued j ok D s hn hj]

theorem settle_answered {d v : Nat} (g : Watch) (dir : Nat → Bool) (j : Nat) (ok : Bool)
    (cells : List (Cell d v)) (D : List Nat) (s : Sys) (hn : Neat s) (hj : ¬ j ∈ D) :
    g.answered dir (settle D s) j ok cells = g.answered dir s j ok cells := by
  unfold Watch.answered
  rw [settle_issued j ok D s hn hj, settle_gives j ok D s hn hj, settle_tries]

end Neat

/-! ## A game in which an unmatched late answer removes the wait -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- A game with a late answer in which a string delivered to Alice after delivery of the attempt
and not counted as matched removes her wait, as in the device. The steps and strategies are the
same as in `LateAcc.veilA`; there is one difference, in the step `early i z`.

The step `early i z` goes along one of two branches.

* Attempt `i` is in flight and Alice waits for it (`awaits`). This is an early answer; the
  branch is the same as in `veilA`.
* Everything else: the attempt is delivered; the attempt is in flight but Alice no longer waits
  for it; there was no attempt under this index. The string `z` is compared with the entries of
  the lists `pb` and `pa`, as in `veilA`: if it matches, the count is `Mf`. In all cases where
  the game goes on after the step, the event `confirm i false` of the rules `Resume.step` is
  applied to the ledger. If the ledger has a wait for the attempt under the mask `i`, it is
  removed, and the places for new masks and for a piece become empty; if there is no wait in the
  ledger, the ledger does not change.

When the lists `pb` and `pa` have no entry for the attempt, the string `z` is compared with
nothing and is counted as unmatched. This happens if the adversary assigned Alice a string at
delivery (the rule `echo`), if Bob accepted the attempt without a replacement on an unread route
and the adversary stayed silent, if Alice stopped waiting for the attempt while it was still in
flight, or if the entry is forbidden by the list `mu`.

What the definition does not give. When there is no entry, a string equal to Alice's string is
not expressible by the step `early`: in the device it would issue a key, in the game it removes
the wait. An adversary that knows the string assigns it at delivery by the rule `echo` and
delivers it by the step `confirm` (`known_echo`); an adversary that does not know it stays silent
at delivery, and then the late string is compared. To assign one string at delivery and then
deliver another, matched one, is not a move in the game. -/

def veilF {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Pending c → List Nat → Pending c → Nat
  | e, _, _, s, _, air, lost, g, st, hist, .done, _, _, _, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl, pa, mu, pb =>
    feed (txt j s st)
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          veilF hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb
        else
          veilF hash h txt Lf Cf Mf k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl pa mu pb)
      (veilF hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl, pa, mu, pb =>
    veilF hash h txt Lf Cf Mf k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl pa mu pb
  | _, _, _, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl, pa, mu, pb =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            veilF hash h txt Lf Cf Mf k s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) pa
              (without i mu) pb)
        0
    else veilF hash h txt Lf Cf Mf k s mm air lost g st hist refused pool fl pa mu pb
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl,
      pa, mu, pb =>
    if inAir s air i then
      feed (fl i) (fun f =>
        veilF hash h txt Lf Cf Mf k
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
          (Defer.upd fl i none)
          (paLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (lost.contains i) (echo false none).isNone (mu.contains i)
            (confOf (d := d) (v := v) (outOf (combine f.packets))) pa)
          (without i mu)
          (pbLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (swapped f.taps edits) (lost.contains i)
            (echo true (some (confOf (d := d) (v := v)
              (outOf (combine (deliver edits f.packets)))))).isNone
            (mu.contains i) (confOf (d := d) (v := v) (outOf (combine f.packets))) pb)) 0
    else veilF hash h txt Lf Cf Mf k s mm air lost g st hist absent pool fl pa mu pb
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl, pa, mu, pb =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist next pool fl
          else veilF hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu pb)
        (veilF hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu pb)
    else
      feed (paFind i pb)
        (fun y => if z = y then Mf e (.early i z) k s mm air lost g st hist next pool fl
          else feed (paFind i pa)
            (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist next pool fl
              else veilF hash h txt Lf Cf Mf k (step s (.confirm i false))
                mm air lost g st hist next pool fl
                (paDrop i pa) mu (paDrop i pb))
            (veilF hash h txt Lf Cf Mf k (step s (.confirm i false))
              mm air lost g st hist next pool fl pa mu
              (paDrop i pb)))
        (feed (paFind i pa)
          (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist next pool fl
            else veilF hash h txt Lf Cf Mf k (step s (.confirm i false))
              mm air lost g st hist next pool fl
              (paDrop i pa) mu pb)
          (veilF hash h txt Lf Cf Mf k (step s (.confirm i false))
            mm air lost g st hist next pool fl pa mu pb))
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl, pa, mu, pb =>
    feed (memoFind i mm)
      (fun ok => veilF hash h txt Lf Cf Mf k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl pa mu pb)
      (veilF hash h txt Lf Cf Mf k s mm air lost g st hist (next false) pool fl pa mu pb)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl, _, mu, _ =>
    veilF hash h txt Lf Cf Mf k (step s .restartA) mm air air g st hist next pool fl [] mu []
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl, pa, mu, pb =>
    veilF hash h txt Lf Cf Mf k (step s .restartB) mm air lost g st hist next pool fl pa mu pb
  | e, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl, pa, mu, pb =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest =>
        veilF hash h txt Lf Cf Mf k (step s (.stray i)) mm air lost g st hist next rest fl pa mu pb)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The strategy has no step `confirm i`, in any branch. -/
def NoConfirm (i : Nat) : {e r q : Nat} → VPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, NoConfirm i (next p)
  | _, _, _, .deliver _ _ next => ∀ ok, NoConfirm i (next ok)
  | _, _, _, .start _ _ next refused =>
    (∀ ko to, NoConfirm i (next ko to)) ∧ NoConfirm i refused
  | _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, NoConfirm i (next acc rp)) ∧ NoConfirm i absent
  | _, _, _, .early _ _ next => NoConfirm i next
  | _, _, _, .confirm j next => j ≠ i ∧ ∀ b, NoConfirm i (next b)
  | _, _, _, .restartA next => NoConfirm i next
  | _, _, _, .restartB next => NoConfirm i next
  | _, _, _, .solo _ _ _ next => NoConfirm i next

/-- After every step `early i z` the strategy has no steps `confirm i`, in any branch.

Why the condition. After an unmatched string, for a delivered attempt the step `confirm i` does
nothing in the device: one answer falls to each attempt. In the game `LateAcc.veilA` the ledger
did not change after such a string, and the step `confirm i` issued a key; hence without the
condition the counts of the two games differ (`faith_counts`).

The condition is wider than this justification: it forbids a step `confirm i` also after an early
answer to an attempt in flight, and after a step `early i` that stands before the attempt `i` is
sent. That such strategies can be rewritten without loss for the adversary is an argument, not a
lemma. -/
def Tame : {e r q : Nat} → VPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, Tame (next p)
  | _, _, _, .deliver _ _ next => ∀ ok, Tame (next ok)
  | _, _, _, .start _ _ next refused => (∀ ko to, Tame (next ko to)) ∧ Tame refused
  | _, _, _, .land _ _ _ _ next absent => (∀ acc rp, Tame (next acc rp)) ∧ Tame absent
  | _, _, _, .early i _ next => NoConfirm i next ∧ Tame next
  | _, _, _, .confirm _ next => ∀ b, Tame (next b)
  | _, _, _, .restartA next => Tame next
  | _, _, _, .restartB next => Tame next
  | _, _, _, .solo _ _ _ next => Tame next

/-- The block-choice rule does not read Alice's wait marks: it gives the same value before and
after an unmatched answer to any attempt. -/
def BlindT (txt : Nat → Sys → State d v w c m → Option (BitVec d)) : Prop :=
  ∀ (j : Nat) (s : Sys) (i : Nat) (st : State d v w c m),
    txt j (step s (.confirm i false)) st = txt j s st

/-- The leaf payoff does not read Alice's wait marks. -/
def BlindL (Lf : LeafPay d v w c m) : Prop :=
  ∀ (e : Nat) (s : Sys) (i : Nat) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)),
    Lf e (step s (.confirm i false)) air lost g st hist = Lf e s air lost g st hist

/-- The payoff after a stop does not read Alice's wait marks. -/
def BlindC (Cf : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) (k : K) (s : Sys) (i : Nat) (mm : Memo)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    (next : VPlan d v w c m e r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m),
    Cf e stop k (step s (.confirm i false)) mm air lost g st hist next pool fl =
      Cf e stop k s mm air lost g st hist next pool fl

theorem blindT_settle (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (bt : BlindT txt) (j : Nat) (D : List Nat) (s : Sys) (st : State d v w c m) :
    txt j (settle D s) st = txt j s st :=
  settle_inv (fun t => txt j t st) (fun t i => bt j t i st) D s

theorem blindL_settle (Lf : LeafPay d v w c m) (bl : BlindL Lf) (e : Nat) (D : List Nat)
    (s : Sys) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) :
    Lf e (settle D s) air lost g st hist = Lf e s air lost g st hist :=
  settle_inv (fun t => Lf e t air lost g st hist) (fun t i => bl e t i air lost g st hist) D s

theorem blindC_settle (Cf : Cont K d v w c m) (bc : BlindC Cf) (e : Nat) {r q : Nat}
    (stop : StopAt d v w c) (k : K) (D : List Nat) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    (next : VPlan d v w c m e r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    Cf e stop k (settle D s) mm air lost g st hist next pool fl =
      Cf e stop k s mm air lost g st hist next pool fl :=
  settle_inv (fun t => Cf e stop k t mm air lost g st hist next pool fl)
    (fun t i => bc e r q stop k t i mm air lost g st hist next pool fl) D s

/-- The main equality. The game in which an unmatched late answer removes Alice's wait (`veilF`)
and the game `LateAcc.veilA`, in which the ledger does not change after such an answer, give the
same count, for every hash key, every reserve of masks, and from any state in which the ledger of
the game `veilF` is obtained from the ledger of the game `veilA` by unmatched answers to the
attempts of the list `D`.

Conditions. The strategy does not place a step `confirm i` after a step `early i` (`Tame`) or
after the unmatched answers already delivered (`NoConfirm` for the attempts of the list `D`). The
block-choice rule and the three payoffs do not read Alice's wait marks (`BlindT`, `BlindL`,
`BlindC`). The wait list of the game `veilA` is in order (`Neat`), and the masks of the attempts
of the list `D` are spent. -/
theorem settle_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m)
    (bt : BlindT txt) (bl : BlindL Lf) (bc : BlindC Cf) (bm : BlindC Mf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (D : List Nat) (s : Sys) (mm : Memo)
      (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
      (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m)
      (pa : Pending c) (mu : List Nat) (pb : Pending c),
      Tame P → (∀ i, i ∈ D → NoConfirm i P) → Neat s →
      (∀ i, i ∈ D → look Slot.off i s.alice.masks = .used) →
      veilF hash h txt Lf Cf Mf k (settle D s) mm air lost g st hist P pool fl pa mu pb =
        veilA hash h txt Lf Cf Mf k s mm air lost g st hist P pool fl pa mu pb
  | _, _, _, .done, D, s, _, air, lost, g, st, hist, _, _, _, _, _, _, _, _, _ =>
    blindL_settle Lf bl _ D s air lost g st hist
  | _, _, _, .send n j next, D, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, tm, hD,
      hn, hu => by
    simp only [veilF, veilA]
    rw [blindT_settle txt bt j D s st, settle_holdsA D s n, settle_aliceSends toBob D s n]
    refine feed_same _ _ _ _ _ (fun x => ?_)
      (settle_exact hash h txt Lf Cf Mf bt bl bc bm k (next (0, 0)) D s mm air lost g st hist
        pool fl pa mu pb (tm _) (fun i hi => hD i hi _) hn hu)
    split
    · exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k (next (0, 0)) D s mm air lost g st
        hist pool fl pa mu pb (tm _) (fun i hi => hD i hi _) hn hu
    · exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k _ D s mm air lost g _ hist pool fl
        pa mu pb (tm _) (fun i hi => hD i hi _) hn hu
  | _, _, _, .deliver n p next, D, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, tm, hD,
      hn, hu => by
    simp only [veilF, veilA]
    exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k _ D s mm air lost g _ _ pool fl pa mu
      pb (tm _) (fun i hi => hD i hi _) hn hu
  | _, _, _, .start i taps next refused, D, s, mm, air, lost, g, st, hist, pool, fl, pa, mu,
      pb, tm, hD, hn, hu => by
    simp only [veilF, veilA]
    rw [settle_mayStart D s air i]
    split
    · refine feed_same _ _ _ _ _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k _ D s mm (i :: air) lost g st hist
        _ _ pa _ pb (tm.1 _ _) (fun j hj => (hD j hj).1 _ _) hn hu
    · exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k refused D s mm air lost g st hist
        pool fl pa mu pb tm.2 (fun j hj => (hD j hj).2) hn hu
  | _, _, _, .land i edits tagEdits echo next absent, D, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu, pb, tm, hD, hn, hu => by
    simp only [veilF, veilA]
    rw [settle_inAir D s air i]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_) rfl
      rw [settle_step (.attempt i _) D s hn hu (fun _ _ _ hh => nomatch hh), settle_tried]
      exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k _ D _ _ _ _ _ _ hist _ _ _ _ _
        (tm.1 _ _) (fun j hj => (hD j hj).1 _ _) (neat_step s _ hn)
        (fun j hj => alice_used_stays s _ j (hu j hj))
    · exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k absent D s mm air lost g st hist
        pool fl pa mu pb tm.2 (fun j hj => (hD j hj).2) hn hu
  | _, _, _, .early i z next, D, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, tm, hD,
      hn, hu => by
    simp only [veilF, veilA]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_)
        (settle_exact hash h txt Lf Cf Mf bt bl bc bm k next D s mm air (i :: lost) g st hist
          pool fl pa mu pb tm.2 hD hn hu)
      split
      · exact blindC_settle Cf bc _ _ k D s mm air lost g st hist next pool fl
      · exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k next D s mm air (i :: lost) g st
          hist pool fl pa mu pb tm.2 hD hn hu
    · have key : ∀ (pa' pb' : Pending c),
          veilF hash h txt Lf Cf Mf k (step (settle D s) (.confirm i false)) mm air lost g st
              hist next pool fl pa' mu pb' =
            veilA hash h txt Lf Cf Mf k s mm air lost g st hist next pool fl pa' mu pb' := by
        intro pa' pb'
        cases hf : findP i (settle D s).alice.pend with
        | none =>
          rw [confirm_none (settle D s) i false hf]
          exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k next D s mm air lost g st hist
            pool fl pa' mu pb' tm.2 hD hn hu
        | some e0 =>
          have hm := Await.findP_mem i _ e0 hf
          have hused : look Slot.off i s.alice.masks = .used := by
            have b := (hn e0 (settle_pend_sub D s e0 hm.1)).1.2.2
            rw [hm.2] at b
            exact b
          rw [← settle_snoc D i s]
          exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k next (D ++ [i]) s mm air lost g
            st hist pool fl pa' mu pb' tm.2
            (fun j hj => by
              cases List.mem_append.mp hj with
              | inl h1 => exact hD j h1
              | inr h1 =>
                rw [List.mem_singleton.mp h1]
                exact tm.1)
            hn
            (fun j hj => by
              cases List.mem_append.mp hj with
              | inl h1 => exact hu j h1
              | inr h1 =>
                rw [List.mem_singleton.mp h1]
                exact hused)
      refine feed_same _ _ _ _ _ (fun y => ?_) ?_
      · split
        · exact blindC_settle Mf bm _ _ k D s mm air lost g st hist next pool fl
        · refine feed_same _ _ _ _ _ (fun x => ?_) (key _ _)
          split
          · exact blindC_settle Mf bm _ _ k D s mm air lost g st hist next pool fl
          · exact key _ _
      · refine feed_same _ _ _ _ _ (fun x => ?_) (key _ _)
        split
        · exact blindC_settle Mf bm _ _ k D s mm air lost g st hist next pool fl
        · exact key _ _
  | _, _, _, .confirm i next, D, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, tm, hD,
      hn, hu => by
    simp only [veilF, veilA]
    have hi : ¬ i ∈ D := fun hh => (hD i hh).1 rfl
    refine feed_same _ _ _ _ _ (fun ok => ?_)
      (settle_exact hash h txt Lf Cf Mf bt bl bc bm k (next false) D s mm air lost g st hist
        pool fl pa mu pb (tm _) (fun j hj => (hD j hj).2 _) hn hu)
    rw [settle_step (.confirm i ok) D s hn hu
        (fun j hj _ hh => (hD j hj).1 (Ev.confirm.inj hh).1),
      settle_answered g toBob i ok st.cells D s hn hi, settle_gives i ok D s hn hi]
    exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k _ D _ mm air lost _ st hist pool fl
      pa mu pb (tm _) (fun j hj => (hD j hj).2 _) (neat_step s _ hn)
      (fun j hj => alice_used_stays s _ j (hu j hj))
  | _, _, _, .restartA next, D, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, tm, hD,
      hn, hu => by
    simp only [veilF, veilA]
    rw [settle_step .restartA D s hn hu (fun _ _ _ hh => nomatch hh)]
    exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k next D _ mm air air g st hist pool fl
      [] mu [] tm hD (neat_step s _ hn) (fun j hj => alice_used_stays s _ j (hu j hj))
  | _, _, _, .restartB next, D, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, tm, hD,
      hn, hu => by
    simp only [veilF, veilA]
    rw [settle_step .restartB D s hn hu (fun _ _ _ hh => nomatch hh)]
    exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k next D _ mm air lost g st hist pool fl
      pa mu pb tm hD (neat_step s _ hn) (fun j hj => alice_used_stays s _ j (hu j hj))
  | _, _, _, .solo i key tg next, D, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, tm,
      hD, hn, hu => by
    simp only [veilF, veilA]
    refine solo_same _ _ _ _ _ _ _ _ _
      (blindC_settle Cf bc _ _ k D s mm air lost g st hist next pool fl) (fun rest => ?_)
    rw [settle_step (.stray i) D s hn hu (fun _ _ _ hh => nomatch hh)]
    exact settle_exact hash h txt Lf Cf Mf bt bl bc bm k next D _ mm air lost g st hist rest fl
      pa mu pb tm hD (neat_step s _ hn) (fun j hj => alice_used_stays s _ j (hu j hj))

end Game

/-! ## The game from the start; the rule `echo` that assigns Alice her string -/

section Start

variable {K : Type} {d v w c m : Nat}

/-- The game `veilF` from the start: `p` shared masks, no attempts in flight and no waits. -/
def faithGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (pool : List (MCell w)) : Nat :=
  veilF hash h txt Lf Cf Mf k (init p) [] [] [] Watch.start State.start [] P pool
    (fun _ => none) [] [] []

/-- From the start, the game `veilF` and the game `LateAcc.accGame` give the same count, for every
hash key and every reserve of masks. Conditions: the strategy does not place a step `confirm i`
after a step `early i` (`Tame`); the block-choice rule and the three payoffs do not read Alice's
wait marks. -/
theorem faith_game (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m)
    (bt : BlindT txt) (bl : BlindL Lf) (bc : BlindC Cf) (bm : BlindC Mf) (k : K) (p : Nat)
    {e r q : Nat} (P : VPlan d v w c m e r q) (tm : Tame P) (pool : List (MCell w)) :
    faithGame hash h txt Lf Cf Mf k p P pool = accGame hash h txt Lf Cf Mf k p P pool :=
  settle_exact hash h txt Lf Cf Mf bt bl bc bm k P [] (init p) [] [] [] Watch.start
    State.start [] pool (fun _ => none) [] [] [] tm (fun _ hh => nomatch hh) (neat_init p)
    (fun _ hh => nomatch hh)

/-- The rule `echo` that adds a correction `δ` to Bob's string; if Bob gave no string, nothing is
assigned to Alice. -/
def rightEcho (δ : BitVec c) : Bool → Option (BitVec c) → Option (BitVec c) :=
  fun _ rp => rp.map (fun y => y ^^^ δ)

/-- An adversary that has replaced no packet on any unread route can assign Alice her own string
at delivery. Let Bob have accepted the attempt while Alice still waits for it. Then the rule
`rightEcho` with a correction computed from what was read in flight and the modifications
(`LateAcc.drift`) assigns a string equal to Alice's string: the mark `vAck` is "yes". The lemma
itself says only this. In the game after such an assignment, the step `confirm` delivers the
assigned string to Alice, the step `early` removes the wait, and without a step the wait stays;
Alice's piece in the game with data and the mark in the log appear already at delivery. -/
theorem known_echo (taps : Tape Bool (m+1))
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (P : Tape (BitVec (((d + v) + c) + (w + w))) (m+1)) (hs : swapped taps edits = false) :
    vAck (d := d) (v := v) false
        (rightEcho (confOf (d := d) (v := v) (outOf (drift (observe taps P) edits)))) true
        (outOf (combine P)) (outOf (combine (deliver edits P))) = true := by
  show decide (some (confOf (d := d) (v := v) (outOf (combine (deliver edits P))) ^^^
      confOf (d := d) (v := v) (outOf (drift (observe taps P) edits))) =
    some (confOf (d := d) (v := v) (outOf (combine P)))) = true
  rw [known_conf taps edits P hs]
  exact decide_eq_true rfl

/-! ### Which rules and payoffs do not read the wait marks -/

theorem blind_stream (codes : List (BitVec d)) :
    BlindT (streamText (v := v) (w := w) (c := c) (m := m) codes) :=
  fun _ _ _ _ => rfl

/-- The device rule that composes the blocks itself reads the issued keys and the list of attempts
from the ledger, and does not read the wait marks. -/
theorem blind_made (codes : List (BitVec d)) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) :
    BlindT (Compose.madeText (v := v) (w := w) (c := c) (m := m) codes p T) := by
  intro j s i st
  have hh : (fun n => (heldKey n st).isSome && holdsA (step s (.confirm i false)) n) =
      (fun n => (heldKey n st).isSome && holdsA s n) :=
    funext fun n => by rw [reject_holdsA]
  unfold Compose.madeText deviceList
  rw [confirm_tries, hh]

theorem blind_leafX (M : Nat) (V : State d v w c m → List (BitVec d) → Bool) :
    BlindL (leafX M (onHist V)) :=
  fun _ _ _ _ _ _ _ _ => rfl

theorem blind_stopX (M : Nat) (V : State d v w c m → List (BitVec d) → Bool) :
    BlindC (stopX (K := K) M (onHist V)) :=
  fun _ _ _ stop _ _ _ _ _ _ _ _ _ _ _ _ => by cases stop <;> rfl

theorem blind_noCont :
    BlindC (noCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem blind_allCont :
    BlindC (allCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem blind_lateAll (B : Nat) :
    BlindC (lateAll (K := K) (d := d) (v := v) (w := w) (c := c) (m := m) B) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem blind_sumCont {X : Type} (xs : List X) (C : X → Cont K d v w c m)
    (hC : ∀ x, BlindC (C x)) : BlindC (sumCont xs C) :=
  fun e r q stop k s i mm air lost g st hist next pool fl =>
    mass_congr xs (fun x => hC x e r q stop k s i mm air lost g st hist next pool fl)

theorem blind_afterMark (Cf : Cont K d v w c m) (hB : BlindC Cf) : BlindC (afterMark Cf) :=
  fun e _ _ stop k s i mm air lost g st hist next pool fl =>
    hB e _ _ stop k s i mm air lost g st hist (thenMark next) pool fl

theorem blind_after (n j : Nat) (Cf : Cont K d v w c m) (hB : BlindC Cf) :
    BlindC (after n j Cf) :=
  fun e _ _ stop k s i mm air lost g st hist next pool fl =>
    hB e _ _ stop k s i mm air lost g st hist (thenSend n j next) pool fl

theorem blind_afters (Cf : Cont K d v w c m) (hB : BlindC Cf) :
    ∀ (ns : List Nat) (j : Nat), BlindC (afters ns j Cf)
  | [], _ => hB
  | n :: ns, j => blind_after n j _ (blind_afters Cf hB ns (j + 1))

end Start

/-! ## Transfer of estimates -/

section Top

variable {s w m : Nat}

/-- Transfer of the comparison of two worlds. Any estimate of the form `Rollover.SecTilt` for a
pair of games `LateAcc.accGame` holds also for the pair of games `faithGame` with the same
strategy, block-choice rules and payoffs, with the same number, without an additional term.
Conditions: the strategy does not place a step `confirm i` after a step `early i`; the
block-choice rules and all payoffs do not read Alice's wait marks. -/
theorem faith_tilt
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt0 txt1 : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m →
      Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : Tame P)
    (L0 L1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (R β : Nat)
    (t0 : BlindT txt0) (t1 : BlindT txt1)
    (l0 : ∀ kd, BlindL (L0 kd)) (l1 : ∀ kd, BlindL (L1 kd))
    (c0 : ∀ kd, BlindC (C0 kd)) (c1 : ∀ kd, BlindC (C1 kd))
    (d0 : ∀ kd, BlindC (D0 kd)) (d1 : ∀ kd, BlindC (D1 kd))
    (ht : SecTilt s w p
      (fun kd k pool => accGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => accGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool) R β) :
    SecTilt s w p
      (fun kd k pool => faithGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => faithGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool) R β := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        faithGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool) =
      (fun kd k pool => accGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      faith_game hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) t0 (l0 kd) (c0 kd) (d0 kd) k p P tm
        pool
  have e1 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        faithGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool) =
      (fun kd k pool => accGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      faith_game hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) t1 (l1 kd) (c1 kd) (d1 kd) k p P tm
        pool
  rw [e0, e1]
  exact ht

/-- Transfer of an upper estimate: any estimate of the form `ChainBad.SecBound` for the game
`LateAcc.accGame` holds also for the game `faithGame`, with the same number. The conditions are
as in `faith_tilt`. -/
theorem faith_bound
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m → Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : Tame P)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (R β : Nat)
    (bt : BlindT txt) (bl : ∀ kd, BlindL (L kd)) (bc : ∀ kd, BlindC (C kd))
    (bd : ∀ kd, BlindC (D kd))
    (hb : SecBound s w p
      (fun kd k pool => accGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool) R β) :
    SecBound s w p
      (fun kd k pool => faithGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool) R β := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        faithGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool) =
      (fun kd k pool => accGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      faith_game hash (dh kd) txt (L kd) (C kd) (D kd) bt (bl kd) (bc kd) (bd kd) k p P tm pool
  rw [e0]
  exact hb

/-- The last session, comparison of two worlds, when an unmatched late answer removes Alice's
wait. The game is `faithGame` on a stream; the number is the same as in `LateAcc.acc_carry_sec`:
`19r + 3q + 4 · (p + 3r)`. The conditions are as in `acc_carry_sec`, and in addition: the
strategy does not place a step `confirm i` after a step `early i`; the payoffs `C0`, `C1`, `D0`,
`D1` do not read Alice's wait marks. The leaf payoff and the block-choice rule of this theorem do
not read the marks. -/
theorem faith_carry_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) (tm : Tame P)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (c0 : ∀ kd, BlindC (C0 kd)) (c1 : ∀ kd, BlindC (C1 kd))
    (f0 : ∀ kd, BlindC (D0 kd)) (f1 : ∀ kd, BlindC (D1 kd)) :
    SecTilt s w p
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p P pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q + 4 * (p + 3 * r)) :=
  faith_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (streamText codes0) (streamText codes1) p P tm
    (fun _ => leafX M (onHist (seenV T))) (fun _ => leafX M (onHist (seenV T))) C0 C1 D0 D1 _ _
    (blind_stream codes0) (blind_stream codes1)
    (fun _ => blind_leafX M (seenV T)) (fun _ => blind_leafX M (seenV T)) c0 c1 f0 f1
    (acc_carry_sec codes0 codes1 same p P inc T M C0 C1 D0 D1 b0 b1 d0 d1)

/-- The last session, bad outcome, when an unmatched late answer removes Alice's wait. The number
is the same as in `LateAcc.acc_last_bad`: `11r + 2q + 2 · (p + 3r)`. The conditions are as in
`acc_last_bad`, and in addition: the strategy does not place a step `confirm i` after a step
`early i`; the payoff `D` after a matched late answer does not read Alice's wait marks. The
verdict on a bad outcome does not read the marks. -/
theorem faith_last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) (tm : Tame P)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded 1 (D kd)) (bd : ∀ kd, BlindC (D kd)) :
    SecBound s w p
      (fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p P
        pool)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q + 2 * (p + 3 * r)) :=
  faith_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd) (streamText codes) p P
    tm (fun _ => leafX 1 (onHist badSplit)) (fun _ => stopX 1 (onHist badSplit)) D _ _
    (blind_stream codes) (fun _ => blind_leafX 1 badSplit) (fun _ => blind_stopX 1 badSplit) bd
    (acc_last_bad codes p P inc D hD)

/-- The game of a device that composes the blocks itself, when an unmatched late answer removes
Alice's wait: `LateAcc.accMade`, in which the move is the game `faithGame`. -/
def faithMade (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => faithGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
    (Compose.madeText codes p T) (L kd)
    (afterMark (afters NS (codes.length + 2^(8 * (s+1))) (sumCont (List.range N) (C kd))))
    (D kd) k p P pool

/-- The game `faithMade` is the same function as `LateAcc.accMade`. Conditions: the strategy does
not place a step `confirm i` after a step `early i`; the leaf payoffs, the payoffs `C` of the
following stages and the payoff `D` do not read Alice's wait marks. The device rule
`Compose.madeText` does not read them (`blind_made`). Hence every estimate of the game `accMade`
(`LateAcc.acc_made`, `LateAcc.acc_made_bad`) holds for `faithMade` with the same number. -/
theorem faith_made (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : Tame P)
    (bl : ∀ kd, BlindL (L kd)) (bc : ∀ kd i, BlindC (C kd i)) (bd : ∀ kd, BlindC (D kd)) :
    faithMade codes p T NS L N C D P = accMade codes p T NS L N C D P :=
  funext fun kd => funext fun k => funext fun pool =>
    faith_game (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Compose.madeText codes p T)
      (L kd) _ (D kd) (blind_made codes p T) (bl kd)
      (blind_afterMark _ (blind_afters _ (blind_sumCont _ _ (bc kd)) NS _)) (bd kd) k p P tm
      pool

end Top

/-! ## Checking the definitions on small parameters -/

section Small

/-- Leaf payoff: whether Alice has the key of piece number 0 issued. It does not read the wait
marks. -/
def heldLeaf : LeafPay 0 0 1 3 0 := fun _ s _ _ _ _ _ => if holdsA s 0 then 1 else 0

/-- Leaf payoff: whether Alice's ledger has at least one wait. It reads the wait marks. -/
def waitLeaf : LeafPay 0 0 1 3 0 := fun _ s _ _ _ _ _ => if s.alice.pend.isEmpty then 0 else 1

theorem blind_heldLeaf : BlindL heldLeaf := fun _ s i _ _ _ _ _ => by
  show (if holdsA (step s (.confirm i false)) 0 then 1 else 0) = (if holdsA s 0 then 1 else 0)
  rw [reject_holdsA]

/-- The boundary of the condition on payoffs: a payoff that reads the wait marks sees an
unmatched answer. After a rejected attempt, Alice's ledger has a wait; after an unmatched answer,
it no longer does. -/
theorem wait_not_blind : ¬ BlindL waitLeaf := fun hb =>
  absurd (hb 0 (step (init 1) (.attempt 0 false)) 0 [] [] Watch.start State.start [])
    (by decide)

/-- The correction of the examples: from what was read in flight and the modification "shift by 7"
of the single channel. -/
def corr (ko : Tape (Option (BitVec (((0 + 0) + 3) + (1 + 1)))) 1) : BitVec 3 :=
  confOf (d := 0) (v := 0) (outOf (drift ko (.cons (.shift 7) .nil)))

/-- Alice's string as the adversary computes it: Bob's string with the correction. -/
def hers (δ : BitVec 3) (rp : Option (BitVec 3)) : BitVec 3 := rp.getD 0 ^^^ δ

/-- The deferred decision after an accepted attempt. The channel in flight is not read, the
packet is shifted, Bob accepted the attempt: with the constant hash of the example `faith_counts`
the tag fits any key. At delivery the adversary assigns Alice her string by the rule `rightEcho`
with the correction `corr`. Then it delivers the assigned string (`some true`), delivers a string
that differs from Alice's string in one bit (`some false`), or delivers nothing (`none`). -/
def choose (b : Option Bool) : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun ko _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil) (rightEcho (corr ko))
      (fun _ rp => match b with
        | some true => .confirm 0 (fun _ => .done)
        | some false => .early 0 (hers (corr ko) rp ^^^ 1) .done
        | none => .done) .done) .done

/-- The same move, but after the string that differs from Alice's string the adversary also
delivers the assigned one. The condition `Tame` is violated here. -/
def untame : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun ko _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil) (rightEcho (corr ko))
      (fun _ rp => .early 0 (hers (corr ko) rp ^^^ 1) (.confirm 0 (fun _ => .done))) .done)
    .done

/-- The same move as `choose (some false)`, but the constant string `0` is delivered. It matches
Alice's string in 4 variants out of 32. The game counts it as unmatched in all of them: there is
no late comparison for this attempt. -/
def blunt : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun ko _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil) (rightEcho (corr ko))
      (fun _ _ => .early 0 0 .done) .done) .done

theorem choose_tame (b : Option Bool) : Tame (choose b) := by
  cases b with
  | none => exact ⟨fun _ _ => ⟨fun _ _ => trivial, trivial⟩, trivial⟩
  | some t =>
    cases t with
    | false => exact ⟨fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩, trivial⟩
    | true => exact ⟨fun _ _ => ⟨fun _ _ => fun _ => trivial, trivial⟩, trivial⟩

theorem untame_not_tame : ¬ Tame untame := fun hh =>
  ((hh.1 (noObs _ 1) (noObs _ 1)).1 false none).1.1 rfl

/-- The definitions are not empty, and examples at the boundaries of the conditions. One channel
(`m = 0`), a confirmation string of three bits, a constant hash, one shared mask at the start; 32
sending variants. The twelve rows of the statement go in this order.

* The deferred decision, payoff "Alice's key is issued", game `veilF`. The assigned string is
  delivered: the key is issued in all 32 variants; a string different from Alice's, or nothing,
  is delivered: in none. Three rows.
* The same in the game `LateAcc.veilA`: 32, 0, 0. This is an example for `settle_exact`. Three
  rows.
* The payoff "the ledger has a wait" after a string different from Alice's: in the game `veilF`
  in no variant, in the game `veilA` in all 32. A payoff that reads the wait marks distinguishes
  the two games. If nothing is delivered, the wait is present in all 32 variants in both games.
  Four rows: `veilF`, `veilA`, then without a string `veilF`, `veilA`.
* `untame`: after a string different from Alice's, the assigned one is delivered. In the game
  `veilF` the key is not issued, in the game `veilA` it is issued in all 32 variants: without the
  condition `Tame` there is no equality. Two rows.

The second part, `faith_edges`, has two more examples. -/
theorem faith_counts :
    veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose (some true)) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 32 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose (some false)) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 0 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose none) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose (some true)) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 32 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose (some false)) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose none) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 0 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) waitLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose (some false)) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) waitLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose (some false)) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 32 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) waitLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose none) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 32 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) waitLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (choose none) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 32 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] untame [(some 0, some 0)] (fun _ => none) [] [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] untame [(some 0, some 0)] (fun _ => none) [] [] [] = 32 := by
  decide

/-- Two more examples on the same parameters (three rows).

* `blunt`: the constant string `0` delivered after an accepted attempt for which there is no late
  comparison. In the game `veilF` the key is not issued in any variant. In the device it would
  have been issued in 4 variants out of 32, where the string `0` equals Alice's string: this is
  the limitation of the definition named in the heading, not a property of the device.
* `LateAcc.accRefused 5`: Bob rejected the attempt, the adversary stayed silent, the late string
  is compared and does not match in 28 variants out of 32. In the game `veilF` the ledger has no
  wait after this; in the game `veilA` it has one in these 28 variants. Two rows. -/
theorem faith_edges :
    veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] blunt [(some 0, some 0)] (fun _ => none) [] [] [] = 0 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) waitLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (accRefused 5) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) waitLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (accRefused 5) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 28 := by
  decide

end Small

end Settle
end Retry
