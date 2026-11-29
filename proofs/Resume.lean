import RetryData

set_option autoImplicit false

/-!
# Deferred confirmation and device restarts

In `RetryData.lean` Bob's answer is part of the attempt: Alice compares the returned string with
her own immediately, before any other step. That file therefore does not describe what the
devices do when Bob has accepted an attempt but his answer is delayed: Alice has already started
the next attempt under a spare mask, the two sides' spares have diverged, one of the devices has
restarted, and only then does the old answer arrive. This module treats that case.

## Device rules

What a device stores. Persistent memory of each side holds the hash keys, the supply of masks
with their marks, and the received pieces of the key; a restart does not touch them. Alice's
volatile memory holds the attempts for which she awaits an answer: the mask number of the attempt
and the round output (the piece, the confirmation string, two new masks). A restart of Alice
erases volatile memory, and only that. Bob has nothing in volatile memory between steps. The marks
that a piece has already sealed a message, or that a packet has already been checked under it,
are also in persistent memory and are written before the packet is released and before the answer
to it: in the game this is the state of a piece, and a restart does not touch it.

Attempt. Alice starts an attempt only under a mask that she has marked as spare, and marks it as
used up before sending. Bob marks his mask under that number as used up before checking the tag.
If the tag matches, Bob puts the piece and two new masks into persistent memory and answers with
the mask number of the attempt and a confirmation string.

Answer. Alice learns which attempt an answer belongs to from the mask number in it: a mask is
used once, so a mask number names exactly one attempt. If an attempt with this number is waiting
for an answer, it stops waiting, whatever the answer is: one comparison is made per attempt. If
the string matches, Alice supplies the key of the piece and accepts the two new masks; if not, the
places become empty. If no attempt with this number is among the waiting ones, the answer has no
effect. This is how a repeated answer, an answer after a restart of Alice and an answer with a
foreign number are handled.

Restart. Alice forgets the waiting attempts; their pieces and new masks no longer reach her.
Masks marked as used up stay used up. A restart of Bob changes nothing in the ledger.

Key supply. Alice supplies the key of a piece only on an answer carrying the number of its
attempt, while that attempt is waiting, and only if the string matches. Bob receives the piece
when he accepts the attempt; at that moment he does not know whether Alice has supplied the key.

These rules are written as the function `step` over the ledger `Sys`. The ledger stores states
(spare, used up, waiting, supplied), not values: the values of masks and pieces live in the game.

The ledger `Sys` is kept by places in the lists of the game. This is the bookkeeping of the game,
not the memory of a device: the place of a new mask depends on the number of attempts Alice has
made, and Bob does not know it, because he cannot tell a rejected attempt of Alice from an
adversary's own sending. The memory of the devices by names derived from the name of the
attempt mask, and its agreement with this ledger, are described in `Devices.lean`.

## What is proved about the ledger

For any initial ledger and any list of events (attempts, answers with arbitrary numbers and in
any quantity, adversary's own sendings, restarts of both sides):

* `alice_mask_once`, `bob_mask_once`: each side uses the mask under each number at most once;
* `key_once`: the key of each piece is supplied at most once;
* `issue_rule`: the exact condition under which a key is supplied;
* `restart_no_issue`, `no_pending_no_issue`, `stale_ignored`: after a restart of Alice, until she
  starts a new attempt, and on an answer with no waiting attempt, no key is supplied;
* `answer_names_attempt`: the key supplied on an answer with number `i` is the key of the attempt
  under mask `i` (from the common initial supply);
* `dead_end`: with no spare masks and no waiting attempts Alice starts and supplies nothing more:
  what remains is a stop and a new initial session;
* `demo_ledger`, `demo_stop`: the scenario from the review is reachable; the ledger after it is
  written out.

## Game and bounds

The adversary strategy `APlan` is the strategy from `RetryData.lean`, in which the answer is
separated from the attempt (node `confirm`) and restarts are added. The game is defined by a
translation `sim` into the game from `RetryData.lean`: there Alice receives the piece and the new
masks immediately, while here she does not use them until the ledger has supplied the key. Sending
under a piece, checking under a piece and an attempt under a mask are the only actions with
Alice's material, and the translation skips all three if the ledger does not allow them.

* `resume_forgery_bound`, `resume_secrecy`, `resume_false_ack_bound`: bounds on authenticity,
  secrecy and false key supply; the numbers are the same as in `RetryData.lean`.
* `matrix_resume_boot`: the result of the whole work for the matrix hash: a broker only at the
  start.
* `demo_run_delivers`, `demo_run_zero`, `boot_demo_run_zero`: one run without interference,
  following the scenario from the review: after delayed answers and restarts of both sides, the
  keys of two pieces are common to the sides, the packets under them are accepted, and the text is
  the same. The third attempt in it runs under a mask accepted on a delayed answer.
* `demoLate_counts`, `demoOld_counts`: examples with `c = 1`: a string brought later at random,
  and an old answer brought under a new attempt, succeed in half of the variants.

## Assumptions beyond `RetryData.lean`

* What to bring to Alice in answer to an attempt, the adversary decides no later than Bob's answer
  to that attempt (rule `echo` in node `attempt`); later he decides only when to bring it and
  whether to bring it at all. He can bring an old string under a new attempt: by the time of the
  new attempt it is known to him. He cannot bring a string chosen according to what he saw after
  Bob's answer (a newer answer under an old attempt, a string guessed from data packets).
* A restart falls into the gap between steps. A write to persistent memory is finished before the
  next action of the device: in the model the step `step` is one transition.
* An attempt is still atomic: Bob receives it at once and under the same mask number.
* The start is `p` common spare masks (`init`); in the game it is the supply `start p`.

## What is fixed by the types

* The attempt number in an answer is not protected. In the game this is expressed by the rule
  `echo`: under number `i` Alice is brought what the adversary assigned to attempt `i`, and he may
  assign anything.
* The continuation after `confirm` is told whether Alice supplied the key.
* In the game log of `RetryData.lean`, for every attempt it is recorded at once whether the
  assigned string equals Alice's string. The check in `resume_secrecy` is thus given this earlier
  than the adversary would learn it; the bound is only stronger for it.
* A step that Alice cannot execute according to the ledger does not enter the log.
* An attempt under a mask that Alice does not have according to the ledger spends a step of the
  experiment and goes along the branch `idle`.
* The number of steps `r` counts the attempts and the adversary's own sendings. Answers and
  restarts take no steps; the strategy has as many of them as it likes.
* The adversary cannot bring later a string that is known to be wrong: it would only reset the
  waiting of the attempt, and in the strategy this is answered by "bring nothing".

## What is not here

* A string chosen after Bob's answer; the bound `r / 2^c` is not proved for it.
* Delay of the attempt itself, substitution of the mask number in it, a restart in the middle of a
  step.
* Theorems on the correspondence between the ledger and the supply of the game (a mask that is
  spare according to the ledger is present in Alice's game; the place named by `deadIx` is empty
  there). They are proved in `Fidelity.lean`: `no_slip`, `no_gap`. The bounds of this module do
  not depend on the correspondence: they hold for any strategy of the game.
* The memory of the devices by names: it is described in `Devices.lean`.
* A general theorem on operation without interference under arbitrary delays and restarts: one
  run, `demoRun`, is proved.
* A bound on false key supply for the whole work with the initial session.
* The way in which Bob learns that Alice has supplied the key. Under a piece that only Bob has,
  Bob's packet will not be read; secrecy and authenticity do not suffer from this.
-/

namespace Retry
namespace Resume

open WC (Tape tapes words mass tag)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu untouched Attack)
open KeyGrowth (View outOf padOf roundSize)
open KeyUse (Packet sealPacket verify)
open Confirm.Loss (Cell Obs modifyAt sendCell checkCell cellsSum cellsSize getAt)
open Retry.Data

/-! ## Ledger of the devices -/

/-- What a side knows about the mask under one number. `wait`: the place is reserved for the mask
of an attempt whose answer Alice still awaits; it cannot be used. `spare`: the mask is present
and not used up. `used`: used up. `off`: there is no mask and there will be none. -/
inductive Slot where
  | wait | spare | used | off
deriving DecidableEq

/-- What a side knows about the piece of the key under one number. `wait`: Alice awaits the answer
to the attempt that will give this piece. `held`: the piece is with the side, the key is supplied.
`off`: there is no piece and there will be none. -/
inductive Hold where
  | wait | held | off
deriving DecidableEq

/-- An attempt whose answer Alice awaits: the mask number of the attempt (the answer is
recognized by it), the number of the piece the attempt will give, and the number of the first of
its two new masks (the second is the next one). -/
structure Pend where
  mask : Nat
  chunk : Nat
  born : Nat
deriving DecidableEq

/-- Alice's memory. `masks` and `keys` are in persistent memory and survive a restart. `pend` is
volatile memory: it is lost on a restart. -/
structure Alice where
  masks : List Slot
  keys : List Hold
  pend : List Pend
deriving DecidableEq

/-- Bob's memory. All of it is persistent: Bob awaits no answers and holds nothing in volatile
memory between steps. -/
structure Bob where
  masks : List Slot
  keys : List Hold
deriving DecidableEq

/-- The ledger of the two devices. `tries` lists, in order, the mask numbers of the attempts that
took place: piece number `n` was given by the attempt under mask `tries[n]`. This list is open to
everyone. -/
structure Sys where
  alice : Alice
  bob : Bob
  tries : List Nat
deriving DecidableEq

/-- An event at the devices. `attempt i acc`: Alice starts an attempt under mask number `i`, Bob
receives it at once; `acc` says whether his tag matched. `confirm i ok`: an answer with attempt
number `i` has come to Alice; `ok` says whether the string brought matched the string of that
attempt. `stray i`: an adversary's own sending under number `i` has come to Bob, and he
rejected it. `restartA`, `restartB`: a restart of the device. -/
inductive Ev where
  | attempt (i : Nat) (acc : Bool)
  | confirm (i : Nat) (ok : Bool)
  | stray (i : Nat)
  | restartA
  | restartB
deriving DecidableEq

/-- The entry under number `n`; past the end of the list it is `dflt`. -/
def look {α : Type} (dflt : α) (n : Nat) (l : List α) : α :=
  match l, n with
  | [], _ => dflt
  | a :: _, 0 => a
  | _ :: l, n+1 => look dflt n l
termination_by structural l

/-- The list in which the entry under number `n` is changed by the rule `f`. Past the end of the
list nothing changes. -/
def upd {α : Type} (f : α → α) (n : Nat) (l : List α) : List α :=
  match l, n with
  | [], _ => []
  | a :: l, 0 => f a :: l
  | a :: l, n+1 => a :: upd f n l
termination_by structural l

/-- Use of a mask: a spare one becomes used up, the rest does not change. -/
def burn : Slot → Slot
  | .spare => .used
  | s => s

/-- Acceptance of a new mask: a waiting place becomes a spare mask, the rest does not change. -/
def grant : Slot → Slot
  | .wait => .spare
  | s => s

/-- Giving up the wait: a waiting place becomes empty, the rest does not change. -/
def lapse : Slot → Slot
  | .wait => .off
  | s => s

/-- Key supply: a waiting piece becomes supplied, the rest does not change. -/
def issue : Hold → Hold
  | .wait => .held
  | s => s

/-- Giving up the wait for a piece. -/
def lapseK : Hold → Hold
  | .wait => .off
  | s => s

/-- The first waiting attempt under mask number `i`. -/
def findP (i : Nat) : List Pend → Option Pend
  | [] => none
  | e :: l => if e.mask = i then some e else findP i l

/-- The waiting attempts without the attempts under mask number `i`. -/
def dropP (i : Nat) : List Pend → List Pend
  | [] => []
  | e :: l => if e.mask = i then dropP i l else e :: dropP i l

/-- Whether Bob has a spare mask under number `i`. -/
def bobHas (s : Sys) (i : Nat) : Bool := decide (look Slot.off i s.bob.masks = .spare)

/-- Bob's new mask: present if he accepted the attempt. -/
def fresh (acc : Bool) : Slot := if acc then .spare else .off

/-- The rules of the two devices.

An attempt under mask `i` takes place only if this mask is spare at Alice. Alice marks it as used
up, reserves two places for new masks and one for the piece, and stores the attempt in volatile
memory. Bob marks his mask under this number as used up in every outcome; if the tag matched and
he had the mask, he puts in two new masks and the piece.

An answer with number `i` belongs to the waiting attempt under mask `i`. If there is none, Alice
does nothing. If there is one, the attempt stops waiting, whatever the answer is: one comparison
is made per attempt. If the string matches, Alice accepts the two new masks and supplies the key;
otherwise the places become empty.

Bob checks an adversary's own sending with his mask and uses the mask up.

On a restart Alice loses the waiting attempts and marks the places reserved for them as empty.
A restart of Bob changes nothing. -/
def step (s : Sys) : Ev → Sys
  | .attempt i acc =>
    if look Slot.off i s.alice.masks = .spare then
      ⟨⟨upd burn i s.alice.masks ++ [.wait, .wait], s.alice.keys ++ [.wait],
          ⟨i, s.alice.keys.length, s.alice.masks.length⟩ :: s.alice.pend⟩,
        ⟨upd burn i s.bob.masks ++ [fresh (acc && bobHas s i), fresh (acc && bobHas s i)],
          s.bob.keys ++ [if acc && bobHas s i then .held else .off]⟩,
        s.tries ++ [i]⟩
    else s
  | .confirm i ok =>
    match findP i s.alice.pend with
    | none => s
    | some e =>
      ⟨⟨upd (if ok then grant else lapse) (e.born + 1)
            (upd (if ok then grant else lapse) e.born s.alice.masks),
          upd (if ok then issue else lapseK) e.chunk s.alice.keys, dropP i s.alice.pend⟩,
        s.bob, s.tries⟩
  | .stray i => ⟨s.alice, ⟨upd burn i s.bob.masks, s.bob.keys⟩, s.tries⟩
  | .restartA => ⟨⟨s.alice.masks.map lapse, s.alice.keys.map lapseK, []⟩, s.bob, s.tries⟩
  | .restartB => s

theorem step_attempt (s : Sys) (i : Nat) (acc : Bool) :
    step s (.attempt i acc) =
      if look Slot.off i s.alice.masks = .spare then
        ⟨⟨upd burn i s.alice.masks ++ [.wait, .wait], s.alice.keys ++ [.wait],
            ⟨i, s.alice.keys.length, s.alice.masks.length⟩ :: s.alice.pend⟩,
          ⟨upd burn i s.bob.masks ++ [fresh (acc && bobHas s i), fresh (acc && bobHas s i)],
            s.bob.keys ++ [if acc && bobHas s i then .held else .off]⟩,
          s.tries ++ [i]⟩
      else s := rfl

theorem step_confirm (s : Sys) (i : Nat) (ok : Bool) :
    step s (.confirm i ok) =
      match findP i s.alice.pend with
      | none => s
      | some e =>
        ⟨⟨upd (if ok then grant else lapse) (e.born + 1)
              (upd (if ok then grant else lapse) e.born s.alice.masks),
            upd (if ok then issue else lapseK) e.chunk s.alice.keys, dropP i s.alice.pend⟩,
          s.bob, s.tries⟩ := rfl

/-- The ledger after a list of events. -/
def run (s : Sys) : List Ev → Sys
  | [] => s
  | e :: es => run (step s e) es

/-- The start: the sides have `p` common spare masks, no pieces, and no attempts have taken
place. -/
def init (p : Nat) : Sys :=
  ⟨⟨List.replicate p .spare, [], []⟩, ⟨List.replicate p .spare, []⟩, []⟩

/-- The number of the mask that Alice uses up at this event. -/
def useA (s : Sys) : Ev → Option Nat
  | .attempt i _ => if look Slot.off i s.alice.masks = .spare then some i else none
  | _ => none

/-- The number of the mask with which Bob checks the tag at this event. -/
def useB (s : Sys) : Ev → Option Nat
  | .attempt i _ =>
    if look Slot.off i s.alice.masks = .spare ∧ look Slot.off i s.bob.masks = .spare
    then some i else none
  | .stray i => if look Slot.off i s.bob.masks = .spare then some i else none
  | _ => none

/-- The number of the piece whose key Alice supplies at this event. -/
def issued (s : Sys) : Ev → Option Nat
  | .confirm i true =>
    match findP i s.alice.pend with
    | some e => if look Hold.off e.chunk s.alice.keys = .wait then some e.chunk else none
    | none => none
  | _ => none

/-- The numbers that `f` gives on the events of the list, in order. -/
def trace (f : Sys → Ev → Option Nat) : Sys → List Ev → List Nat
  | _, [] => []
  | s, e :: es =>
    match f s e with
    | some i => i :: trace f (step s e) es
    | none => trace f (step s e) es

/-- How many times number `i` occurs in the list. -/
def times (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: l => (if j = i then 1 else 0) + times i l

/-! ### Properties of entries -/

theorem look_upd {α : Type} (dflt : α) (f : α → α) (hf : f dflt = dflt) :
    ∀ (n k : Nat) (l : List α),
      look dflt k (upd f n l) = if k = n then f (look dflt k l) else look dflt k l
  | n, k, [] => by
    show dflt = if k = n then f dflt else dflt
    split
    · exact hf.symm
    · rfl
  | 0, 0, _ :: _ => rfl
  | 0, k+1, a :: l => by
    show look dflt k l = if k + 1 = 0 then f (look dflt k l) else look dflt k l
    rw [ite_eq_right (Nat.succ_ne_zero k)]
  | n+1, 0, a :: l => by
    show a = if 0 = n + 1 then f a else a
    rw [ite_eq_right (fun e => Nat.succ_ne_zero n e.symm)]
  | n+1, k+1, a :: l => by
    show look dflt k (upd f n l) =
      if k + 1 = n + 1 then f (look dflt k l) else look dflt k l
    rw [look_upd dflt f hf n k l]
    by_cases e : k = n
    · rw [ite_eq_left e, ite_eq_left (congrArg (· + 1) e)]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e (Nat.succ.inj e'))]

theorem upd_length {α : Type} (f : α → α) : ∀ (n : Nat) (l : List α),
    (upd f n l).length = l.length
  | _, [] => rfl
  | 0, _ :: _ => rfl
  | n+1, _ :: l => congrArg (· + 1) (upd_length f n l)

theorem look_lt {α : Type} (dflt : α) : ∀ (k : Nat) (l : List α),
    look dflt k l ≠ dflt → k < l.length
  | _, [], h => absurd rfl h
  | 0, _ :: _, _ => Nat.succ_pos _
  | k+1, _ :: l, h => Nat.succ_lt_succ (look_lt dflt k l h)

theorem look_append {α : Type} (dflt : α) : ∀ (k : Nat) (l t : List α),
    k < l.length → look dflt k (l ++ t) = look dflt k l
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _, _ => rfl
  | k+1, _ :: l, t, h => look_append dflt k l t (Nat.lt_of_succ_lt_succ h)

theorem look_map {α : Type} (dflt : α) (f : α → α) (hf : f dflt = dflt) :
    ∀ (k : Nat) (l : List α), look dflt k (l.map f) = f (look dflt k l)
  | _, [] => hf.symm
  | 0, _ :: _ => rfl
  | k+1, _ :: l => look_map dflt f hf k l

/-! ### Single use -/

/-- General scheme. Let a number have a property `fin` that is lost at no event, and let the
number that `f` gives before the event lack this property and have it after the event. Then on
any list of events `f` gives each number at most once. -/
theorem trace_once (f : Sys → Ev → Option Nat) (fin : Sys → Nat → Prop)
    (stays : ∀ s e i, fin s i → fin (step s e) i)
    (fires : ∀ s e i, f s e = some i → ¬ fin s i ∧ fin (step s e) i) :
    ∀ (evs : List Ev) (s : Sys) (i : Nat), times i (trace f s evs) ≤ 1 := by
  have quiet : ∀ (evs : List Ev) (s : Sys) (i : Nat), fin s i → times i (trace f s evs) = 0 := by
    intro evs
    induction evs with
    | nil =>
      intro s i _
      rfl
    | cons e es ih =>
      intro s i hf
      show times i (match f s e with
        | some j => j :: trace f (step s e) es
        | none => trace f (step s e) es) = 0
      cases hj : f s e with
      | none => exact ih _ i (stays s e i hf)
      | some j =>
        show (if j = i then 1 else 0) + times i (trace f (step s e) es) = 0
        have ne : ¬ j = i := fun e' => (fires s e j hj).1 (e' ▸ hf)
        rw [ite_eq_right ne, ih _ i (stays s e i hf)]
  intro evs
  induction evs with
  | nil =>
    intro s i
    exact Nat.zero_le _
  | cons e es ih =>
    intro s i
    show times i (match f s e with
      | some j => j :: trace f (step s e) es
      | none => trace f (step s e) es) ≤ 1
    cases hj : f s e with
    | none => exact ih _ i
    | some j =>
      show (if j = i then 1 else 0) + times i (trace f (step s e) es) ≤ 1
      by_cases e' : j = i
      · subst e'
        rw [ite_eq_left rfl, quiet es _ j (fires s e j hj).2]
        exact Nat.le_refl _
      · rw [ite_eq_right e', Nat.zero_add]
        exact ih _ i

/-- A used-up mask of Alice stays used up after any event, including a restart and any
answer. -/
theorem alice_used_stays (s : Sys) (e : Ev) (i : Nat)
    (h : look Slot.off i s.alice.masks = .used) :
    look Slot.off i (step s e).alice.masks = .used := by
  have lt : i < s.alice.masks.length :=
    look_lt Slot.off i _ (by rw [h]; exact fun e' => Slot.noConfusion e')
  cases e with
  | attempt j acc =>
    rw [step_attempt]
    split
    · show look Slot.off i (upd burn j s.alice.masks ++ [.wait, .wait]) = .used
      rw [look_append Slot.off i _ _ (by rw [upd_length]; exact lt), look_upd Slot.off burn rfl,
        h]
      split <;> rfl
    · exact h
  | confirm j ok =>
    rw [step_confirm]
    split
    · exact h
    · rename_i p _
      show look Slot.off i (upd (if ok = true then grant else lapse) (p.born + 1)
        (upd (if ok = true then grant else lapse) p.born s.alice.masks)) = .used
      cases ok
      · show look Slot.off i (upd lapse (p.born + 1) (upd lapse p.born s.alice.masks)) = .used
        rw [look_upd Slot.off lapse rfl, look_upd Slot.off lapse rfl, h]
        split <;> split <;> rfl
      · show look Slot.off i (upd grant (p.born + 1) (upd grant p.born s.alice.masks)) = .used
        rw [look_upd Slot.off grant rfl, look_upd Slot.off grant rfl, h]
        split <;> split <;> rfl
  | stray j => exact h
  | restartA =>
    show look Slot.off i (s.alice.masks.map lapse) = .used
    rw [look_map Slot.off lapse rfl, h]
    rfl
  | restartB => exact h

/-- A used-up mask of Bob stays used up after any event. -/
theorem bob_used_stays (s : Sys) (e : Ev) (i : Nat)
    (h : look Slot.off i s.bob.masks = .used) :
    look Slot.off i (step s e).bob.masks = .used := by
  have lt : i < s.bob.masks.length :=
    look_lt Slot.off i _ (by rw [h]; exact fun e' => Slot.noConfusion e')
  cases e with
  | attempt j acc =>
    rw [step_attempt]
    split
    · show look Slot.off i (upd burn j s.bob.masks ++
        [fresh (acc && bobHas s j), fresh (acc && bobHas s j)]) = .used
      rw [look_append Slot.off i _ _ (by rw [upd_length]; exact lt), look_upd Slot.off burn rfl,
        h]
      split <;> rfl
    · exact h
  | confirm j ok =>
    rw [step_confirm]
    split
    · exact h
    · exact h
  | stray j =>
    show look Slot.off i (upd burn j s.bob.masks) = .used
    rw [look_upd Slot.off burn rfl, h]
    split <;> rfl
  | restartA => exact h
  | restartB => exact h

/-- A supplied key stays supplied after any event. -/
theorem held_stays (s : Sys) (e : Ev) (n : Nat)
    (h : look Hold.off n s.alice.keys = .held) :
    look Hold.off n (step s e).alice.keys = .held := by
  have lt : n < s.alice.keys.length :=
    look_lt Hold.off n _ (by rw [h]; exact fun e' => Hold.noConfusion e')
  cases e with
  | attempt j acc =>
    rw [step_attempt]
    split
    · show look Hold.off n (s.alice.keys ++ [.wait]) = .held
      rw [look_append Hold.off n _ _ lt, h]
    · exact h
  | confirm j ok =>
    rw [step_confirm]
    split
    · exact h
    · rename_i p _
      show look Hold.off n (upd (if ok = true then issue else lapseK) p.chunk s.alice.keys) =
        .held
      cases ok
      · show look Hold.off n (upd lapseK p.chunk s.alice.keys) = .held
        rw [look_upd Hold.off lapseK rfl, h]
        split <;> rfl
      · show look Hold.off n (upd issue p.chunk s.alice.keys) = .held
        rw [look_upd Hold.off issue rfl, h]
        split <;> rfl
  | stray j => exact h
  | restartA =>
    show look Hold.off n (s.alice.keys.map lapseK) = .held
    rw [look_map Hold.off lapseK rfl, h]
    rfl
  | restartB => exact h

/-- Alice uses up only a spare mask, and after the event the mask is marked as used up. -/
theorem useA_spare (s : Sys) (e : Ev) (i : Nat) (h : useA s e = some i) :
    look Slot.off i s.alice.masks = .spare ∧ look Slot.off i (step s e).alice.masks = .used := by
  cases e with
  | attempt j acc =>
    by_cases sp : look Slot.off j s.alice.masks = .spare
    · have e' : j = i := by
        have h2 : (if look Slot.off j s.alice.masks = .spare then some j else none) = some i := h
        rw [ite_eq_left sp] at h2
        exact Option.some.inj h2
      subst e'
      refine ⟨sp, ?_⟩
      have lt : j < s.alice.masks.length :=
        look_lt Slot.off j _ (by rw [sp]; exact fun e' => Slot.noConfusion e')
      rw [step_attempt]
      rw [ite_eq_left sp]
      show look Slot.off j (upd burn j s.alice.masks ++ [.wait, .wait]) = .used
      rw [look_append Slot.off j _ _ (by rw [upd_length]; exact lt), look_upd Slot.off burn rfl,
        ite_eq_left rfl, sp]
      rfl
    · have h2 : (if look Slot.off j s.alice.masks = .spare then some j else none) = some i := h
      rw [ite_eq_right sp] at h2
      cases h2
  | confirm j ok => cases h
  | stray j => cases h
  | restartA => cases h
  | restartB => cases h

/-- Bob checks a tag only with a spare mask, and after the event it is marked as used up. -/
theorem useB_spare (s : Sys) (e : Ev) (i : Nat) (h : useB s e = some i) :
    look Slot.off i s.bob.masks = .spare ∧ look Slot.off i (step s e).bob.masks = .used := by
  cases e with
  | attempt j acc =>
    by_cases sp : look Slot.off j s.alice.masks = .spare ∧ look Slot.off j s.bob.masks = .spare
    · have e' : j = i := by
        have h2 : (if look Slot.off j s.alice.masks = .spare ∧
            look Slot.off j s.bob.masks = .spare then some j else none) = some i := h
        rw [ite_eq_left sp] at h2
        exact Option.some.inj h2
      subst e'
      refine ⟨sp.2, ?_⟩
      have lt : j < s.bob.masks.length :=
        look_lt Slot.off j _ (by rw [sp.2]; exact fun e' => Slot.noConfusion e')
      rw [step_attempt]
      rw [ite_eq_left sp.1]
      show look Slot.off j (upd burn j s.bob.masks ++
        [fresh (acc && bobHas s j), fresh (acc && bobHas s j)]) = .used
      rw [look_append Slot.off j _ _ (by rw [upd_length]; exact lt), look_upd Slot.off burn rfl,
        ite_eq_left rfl, sp.2]
      rfl
    · have h2 : (if look Slot.off j s.alice.masks = .spare ∧
          look Slot.off j s.bob.masks = .spare then some j else none) = some i := h
      rw [ite_eq_right sp] at h2
      cases h2
  | confirm j ok => cases h
  | stray j =>
    by_cases sp : look Slot.off j s.bob.masks = .spare
    · have e' : j = i := by
        have h2 : (if look Slot.off j s.bob.masks = .spare then some j else none) = some i := h
        rw [ite_eq_left sp] at h2
        exact Option.some.inj h2
      subst e'
      refine ⟨sp, ?_⟩
      show look Slot.off j (upd burn j s.bob.masks) = .used
      rw [look_upd Slot.off burn rfl, ite_eq_left rfl, sp]
      rfl
    · have h2 : (if look Slot.off j s.bob.masks = .spare then some j else none) = some i := h
      rw [ite_eq_right sp] at h2
      cases h2
  | restartA => cases h
  | restartB => cases h

/-- The rule of key supply. Alice supplies the key of piece `n` exactly at such an event: an
answer with number `i` has come, the string matched, the attempt under mask `i` is waiting for
the answer, its piece is `n`, and the key of this piece is not yet supplied or cancelled. -/
theorem issue_rule (s : Sys) (ev : Ev) (n : Nat) :
    issued s ev = some n ↔
      ∃ i p, ev = .confirm i true ∧ findP i s.alice.pend = some p ∧ p.chunk = n ∧
        look Hold.off n s.alice.keys = .wait := by
  constructor
  · intro h
    cases ev with
    | attempt j acc => cases h
    | confirm j ok =>
      cases ok with
      | false => cases h
      | true =>
        cases hp : findP j s.alice.pend with
        | none =>
          have h2 : (match findP j s.alice.pend with
            | some e => if look Hold.off e.chunk s.alice.keys = .wait then some e.chunk else none
            | none => none) = some n := h
          rw [hp] at h2
          cases h2
        | some p =>
          have h2 : (match findP j s.alice.pend with
            | some e => if look Hold.off e.chunk s.alice.keys = .wait then some e.chunk else none
            | none => none) = some n := h
          rw [hp] at h2
          by_cases wt : look Hold.off p.chunk s.alice.keys = .wait
          · have h3 : (if look Hold.off p.chunk s.alice.keys = .wait then some p.chunk
                else none) = some n := h2
            rw [ite_eq_left wt] at h3
            have e' : p.chunk = n := Option.some.inj h3
            exact ⟨j, p, rfl, hp, e', e' ▸ wt⟩
          · have h3 : (if look Hold.off p.chunk s.alice.keys = .wait then some p.chunk
                else none) = some n := h2
            rw [ite_eq_right wt] at h3
            cases h3
    | stray j => cases h
    | restartA => cases h
    | restartB => cases h
  · intro ⟨i, p, e1, e2, e3, e4⟩
    subst e1
    subst e3
    show (match findP i s.alice.pend with
      | some e => if look Hold.off e.chunk s.alice.keys = .wait then some e.chunk else none
      | none => none) = some p.chunk
    rw [e2]
    exact ite_eq_left e4

/-- After the supply the key is marked as supplied. -/
theorem issued_held (s : Sys) (e : Ev) (n : Nat) (h : issued s e = some n) :
    look Hold.off n s.alice.keys = .wait ∧ look Hold.off n (step s e).alice.keys = .held := by
  obtain ⟨i, p, e1, e2, e3, e4⟩ := (issue_rule s e n).mp h
  subst e1
  subst e3
  refine ⟨e4, ?_⟩
  rw [step_confirm]
  rw [e2]
  show look Hold.off p.chunk (upd issue p.chunk s.alice.keys) = .held
  rw [look_upd Hold.off issue rfl, ite_eq_left rfl, e4]
  rfl

/-- Single use of a mask at Alice. For any initial ledger and any list of events (attempts,
answers with arbitrary numbers and in any quantity, the adversary's own sendings, restarts of
both sides), Alice uses up the mask under each number at most once. -/
theorem alice_mask_once (s : Sys) (evs : List Ev) (i : Nat) : times i (trace useA s evs) ≤ 1 :=
  trace_once useA (fun s i => look Slot.off i s.alice.masks = .used) alice_used_stays
    (fun s e i h => ⟨by rw [(useA_spare s e i h).1]; exact fun e' => Slot.noConfusion e',
      (useA_spare s e i h).2⟩) evs s i

/-- Single use of a mask at Bob. For any initial ledger and any list of events, Bob checks a tag
with the mask under each number at most once: both the attempts of Alice and the adversary's own
sendings are counted. -/
theorem bob_mask_once (s : Sys) (evs : List Ev) (i : Nat) : times i (trace useB s evs) ≤ 1 :=
  trace_once useB (fun s i => look Slot.off i s.bob.masks = .used) bob_used_stays
    (fun s e i h => ⟨by rw [(useB_spare s e i h).1]; exact fun e' => Slot.noConfusion e',
      (useB_spare s e i h).2⟩) evs s i

/-- Alice supplies the key of each piece at most once, however many times an answer arrives. -/
theorem key_once (s : Sys) (evs : List Ev) (n : Nat) : times n (trace issued s evs) ≤ 1 :=
  trace_once issued (fun s n => look Hold.off n s.alice.keys = .held) held_stays
    (fun s e n h => ⟨by rw [(issued_held s e n h).1]; exact fun e' => Hold.noConfusion e',
      (issued_held s e n h).2⟩) evs s n

/-! ### Which attempt an answer belongs to -/

/-- Every waiting attempt remembers the number of the piece that the attempt under its mask
gave. -/
def PendOk (tries : List Nat) : List Pend → Prop
  | [] => True
  | p :: l => getAt p.chunk tries = some p.mask ∧ PendOk tries l

/-- The ledger is consistent: Alice has as many pieces as there were attempts, and the waiting
attempts remember their pieces. -/
def Lined (s : Sys) : Prop :=
  s.alice.keys.length = s.tries.length ∧ PendOk s.tries s.alice.pend

theorem getAt_left {α : Type} : ∀ (k : Nat) (l t : List α) (a : α),
    getAt k l = some a → getAt k (l ++ t) = some a
  | k, [], _, _, h => by cases k <;> cases h
  | 0, _ :: _, _, _, h => h
  | k+1, _ :: l, t, a, h => getAt_left k l t a h

theorem getAt_end {α : Type} : ∀ (l : List α) (a : α), getAt l.length (l ++ [a]) = some a
  | [], _ => rfl
  | _ :: l, a => getAt_end l a

theorem pendOk_more (tries t : List Nat) : ∀ l : List Pend,
    PendOk tries l → PendOk (tries ++ t) l
  | [], _ => trivial
  | p :: l, h => ⟨getAt_left p.chunk tries t p.mask h.1, pendOk_more tries t l h.2⟩

theorem pendOk_drop (tries : List Nat) (i : Nat) : ∀ l : List Pend,
    PendOk tries l → PendOk tries (dropP i l)
  | [], _ => trivial
  | p :: l, h => by
    show PendOk tries (if p.mask = i then dropP i l else p :: dropP i l)
    split
    · exact pendOk_drop tries i l h.2
    · exact ⟨h.1, pendOk_drop tries i l h.2⟩

theorem pendOk_find (tries : List Nat) (i : Nat) : ∀ (l : List Pend) (p : Pend),
    PendOk tries l → findP i l = some p → getAt p.chunk tries = some i
  | [], _, _, h => nomatch h
  | q :: l, p, ok, h => by
    have h2 : (if q.mask = i then some q else findP i l) = some p := h
    by_cases e : q.mask = i
    · rw [ite_eq_left e] at h2
      have e' : q = p := Option.some.inj h2
      rw [← e', ← e]
      exact ok.1
    · rw [ite_eq_right e] at h2
      exact pendOk_find tries i l p ok.2 h2

theorem lined_init (p : Nat) : Lined (init p) := ⟨rfl, trivial⟩

theorem lined_step (s : Sys) (e : Ev) (h : Lined s) : Lined (step s e) := by
  cases e with
  | attempt j acc =>
    rw [step_attempt]
    split
    · refine ⟨?_, ?_, ?_⟩
      · show (s.alice.keys ++ [Hold.wait]).length = (s.tries ++ [j]).length
        rw [List.length_append, List.length_append, h.1]
        rfl
      · show getAt s.alice.keys.length (s.tries ++ [j]) = some j
        rw [h.1]
        exact getAt_end s.tries j
      · exact pendOk_more s.tries [j] s.alice.pend h.2
    · exact h
  | confirm j ok =>
    rw [step_confirm]
    split
    · exact h
    · rename_i p _
      refine ⟨?_, pendOk_drop s.tries j s.alice.pend h.2⟩
      show (upd (if ok = true then issue else lapseK) p.chunk s.alice.keys).length = _
      rw [upd_length]
      exact h.1
  | stray j => exact h
  | restartA =>
    refine ⟨?_, trivial⟩
    show (s.alice.keys.map lapseK).length = s.tries.length
    rw [List.length_map]
    exact h.1
  | restartB => exact h

theorem lined_run : ∀ (evs : List Ev) (s : Sys), Lined s → Lined (run s evs)
  | [], _, h => h
  | e :: es, s, h => lined_run es (step s e) (lined_step s e h)

/-- Which attempt an answer belongs to. Starting from the common supply and for any list of
events: if on an answer with number `i` Alice supplies the key of piece `n`, then piece `n` was
given by the attempt under mask `i`. Together with `alice_mask_once` this means that an answer
with number `i` can supply the key of only one attempt, the only one made under mask `i`. An
answer to an old attempt that arrives under its number does not supply the key of a new one. -/
theorem answer_names_attempt (p : Nat) (evs : List Ev) (i : Nat) (ok : Bool) (n : Nat)
    (h : issued (run (init p) evs) (.confirm i ok) = some n) :
    getAt n (run (init p) evs).tries = some i := by
  obtain ⟨j, q, e1, e2, e3, _⟩ := (issue_rule _ _ n).mp h
  have ej : i = j := by
    cases e1
    rfl
  subst ej
  subst e3
  exact pendOk_find _ i _ q (lined_run evs (init p) (lined_init p)).2 e2

/-- The list of attempts that took place consists of the numbers of the masks used up by Alice, in
order. -/
theorem tries_trace : ∀ (evs : List Ev) (s : Sys),
    (run s evs).tries = s.tries ++ trace useA s evs
  | [], s => (List.append_nil _).symm
  | e :: es, s => by
    show (run (step s e) es).tries = s.tries ++ (match useA s e with
      | some i => i :: trace useA (step s e) es
      | none => trace useA (step s e) es)
    rw [tries_trace es (step s e)]
    cases e with
    | attempt j acc =>
      by_cases sp : look Slot.off j s.alice.masks = .spare
      · have hu : useA s (.attempt j acc) = some j := ite_eq_left sp
        have ht : (step s (.attempt j acc)).tries = s.tries ++ [j] := by
          rw [step_attempt]
          rw [ite_eq_left sp]
        rw [hu, ht, List.append_assoc]
        rfl
      · have hu : useA s (.attempt j acc) = none := ite_eq_right sp
        have ht : step s (.attempt j acc) = s := by
          rw [step_attempt]
          rw [ite_eq_right sp]
        rw [hu, ht]
    | confirm j ok =>
      have ht : (step s (.confirm j ok)).tries = s.tries := by
        rw [step_confirm]
        split <;> rfl
      rw [ht]
      rfl
    | stray j => rfl
    | restartA => rfl
    | restartB => rfl

/-- A restart of Alice erases all waiting attempts. -/
theorem restart_forgets (s : Sys) : (step s .restartA).alice.pend = [] := rfl

/-- There are no attempts in the list of events. -/
def NoAttempt : List Ev → Prop
  | [] => True
  | .attempt _ _ :: _ => False
  | _ :: es => NoAttempt es

/-- A restart of Bob changes nothing in the ledger. -/
theorem restartB_same (s : Sys) : step s .restartB = s := rfl

/-- An answer with a number under which there is no waiting attempt changes nothing: this is how a
repeated answer, an answer after a restart and an answer with a foreign number are handled. -/
theorem stale_ignored (s : Sys) (i : Nat) (ok : Bool) (h : findP i s.alice.pend = none) :
    step s (.confirm i ok) = s := by
  rw [step_confirm]
  rw [h]

/-- As long as Alice has no waiting attempts and starts no new ones, no answer supplies a key,
however many answers, the adversary's own sendings and restarts occur. -/
theorem no_pending_no_issue : ∀ (evs : List Ev) (s : Sys), s.alice.pend = [] → NoAttempt evs →
    trace issued s evs = []
  | [], _, _, _ => rfl
  | e :: es, s, np, na => by
    cases e with
    | attempt j acc => exact na.elim
    | confirm j ok =>
      have hf : findP j s.alice.pend = none := by rw [np]; rfl
      have hi : issued s (.confirm j ok) = none := by
        cases ok
        · rfl
        · show (match findP j s.alice.pend with
            | some e => if look Hold.off e.chunk s.alice.keys = .wait then some e.chunk else none
            | none => none) = none
          rw [hf]
      show (match issued s (.confirm j ok) with
        | some i => i :: trace issued (step s (.confirm j ok)) es
        | none => trace issued (step s (.confirm j ok)) es) = []
      rw [hi, stale_ignored s j ok hf]
      exact no_pending_no_issue es s np na
    | stray j => exact no_pending_no_issue es _ np na
    | restartA => exact no_pending_no_issue es _ rfl na
    | restartB => exact no_pending_no_issue es _ np na

/-- After a restart of Alice no answer supplies a key until she starts a new attempt: on any list
of events without attempts (answers with arbitrary numbers, the adversary's own sendings,
restarts) the list of supplied keys is empty. An answer to an attempt started before the restart
has nothing to attach to. -/
theorem restart_no_issue (s : Sys) (evs : List Ev) (quiet : NoAttempt evs) :
    trace issued (step s .restartA) evs = [] :=
  no_pending_no_issue evs _ rfl quiet

/-- Stop. If Alice has no spare mask and no waiting attempt, then under any further events she
starts no attempt and supplies no key. A session in such a state can only be stopped; to resume
work a new common secret is needed, that is, a new initial session. -/
theorem dead_end : ∀ (evs : List Ev) (s : Sys),
    (∀ i, look Slot.off i s.alice.masks ≠ .spare) → s.alice.pend = [] →
      trace useA s evs = [] ∧ trace issued s evs = []
  | [], _, _, _ => ⟨rfl, rfl⟩
  | e :: es, s, ns, np => by
    have keep : (∀ i, look Slot.off i (step s e).alice.masks ≠ .spare) ∧
        (step s e).alice.pend = [] ∧ useA s e = none ∧ issued s e = none := by
      cases e with
      | attempt j acc =>
        have ht : step s (.attempt j acc) = s := by
          rw [step_attempt]
          rw [ite_eq_right (ns j)]
        rw [ht]
        exact ⟨ns, np, ite_eq_right (ns j), rfl⟩
      | confirm j ok =>
        have hf : findP j s.alice.pend = none := by rw [np]; rfl
        rw [stale_ignored s j ok hf]
        refine ⟨ns, np, rfl, ?_⟩
        cases ok
        · rfl
        · show (match findP j s.alice.pend with
            | some e => if look Hold.off e.chunk s.alice.keys = .wait then some e.chunk else none
            | none => none) = none
          rw [hf]
      | stray j => exact ⟨ns, np, rfl, rfl⟩
      | restartA =>
        refine ⟨?_, rfl, rfl, rfl⟩
        intro i
        show look Slot.off i (s.alice.masks.map lapse) ≠ .spare
        rw [look_map Slot.off lapse rfl]
        intro e'
        have := ns i
        cases hl : look Slot.off i s.alice.masks <;> rw [hl] at e' this <;>
          first | exact this rfl | cases e'
      | restartB => exact ⟨ns, np, rfl, rfl⟩
    obtain ⟨ns', np', hu, hi⟩ := keep
    have ih := dead_end es (step s e) ns' np'
    refine ⟨?_, ?_⟩
    · show (match useA s e with
        | some i => i :: trace useA (step s e) es
        | none => trace useA (step s e) es) = []
      rw [hu]
      exact ih.1
    · show (match issued s e with
        | some i => i :: trace issued (step s e) es
        | none => trace issued (step s e) es) = []
      rw [hi]
      exact ih.2

/-! ### Scenario -/

/-- The scenario from the review. Bob accepted the first attempt, the answer was delayed. Alice
started a second attempt under a spare mask, and Bob accepted it too. Bob restarted. The answer
to the first attempt arrived: Alice supplies the key of the first piece and accepts two new
masks. Alice restarted and forgot the second attempt. The answer to the second attempt and a
repeat of the answer to the first arrived: neither relates to anything. Alice started a third
attempt under mask number 2, the first of the masks accepted on the delayed answer; Bob accepted
it, and the answer arrived. -/
def demoEvents : List Ev :=
  [.attempt 0 true, .attempt 1 true, .restartB, .confirm 0 true, .restartA, .confirm 1 true,
    .confirm 0 true, .attempt 2 true, .confirm 2 true]

/-- The scenario is reachable, and the ledger after it is as follows. The start is two common
masks. At Alice: masks 0, 1, 2 are used up, the spare ones are 3 (from the first attempt) and
6, 7 (from the third); places 4 and 5 are empty; the keys of pieces 0 and 2 are supplied, piece 1
is absent. At Bob: masks 0, 1, 2 are used up, the spare ones are 3 through 7; pieces 0, 1, 2 are
present. The common spare masks number three; masks 4, 5 and piece 1 remained only with Bob. Each
side used up each of the masks 0, 1, 2 exactly once. -/
theorem demo_ledger :
    run (init 2) demoEvents =
      ⟨⟨[.used, .used, .used, .spare, .off, .off, .spare, .spare],
          [.held, .off, .held], []⟩,
        ⟨[.used, .used, .used, .spare, .spare, .spare, .spare, .spare],
          [.held, .held, .held]⟩,
        [0, 1, 2]⟩ ∧
      trace useA (init 2) demoEvents = [0, 1, 2] ∧ trace useB (init 2) demoEvents = [0, 1, 2] ∧
      trace issued (init 2) demoEvents = [0, 2] := by
  decide

/-- The same two attempts, but Alice restarted before the answers arrived: both attempts are
forgotten, and the answers have nothing to attach to. -/
def stopEvents : List Ev :=
  [.attempt 0 true, .attempt 1 true, .restartA, .confirm 0 true, .confirm 1 true]

/-- The ledger after `stopEvents` from two common masks: Alice has no spare masks, no keys and
no waiting attempts; Bob has pieces 0, 1 and masks 2 through 5, which Alice does not have. By
`dead_end`, only a stop is possible from here on. -/
theorem demo_stop :
    run (init 2) stopEvents =
      ⟨⟨[.used, .used, .off, .off, .off, .off], [.off, .off], []⟩,
        ⟨[.used, .used, .spare, .spare, .spare, .spare], [.held, .held]⟩, [0, 1]⟩ := by
  decide

/-! ## The game with deferred confirmation -/

section Game

variable {d v w c m : Nat}

/-- The adversary strategy when Bob's answer reaches Alice at any time and the devices restart.
The nodes `done`, `send`, `deliver`, `solo` are as in `Retry.Data.Plan`.

The node `attempt` is an attempt of Alice under mask number `i`: an attack on the round and a
rule `echo` that, from the observation and Bob's string, specifies what the adversary will bring
to Alice in answer to this attempt (`none`: nothing, ever). The content of the answer is thereby
fixed at the moment of Bob's answer; when to bring it and whether to bring it, the adversary
decides later. The continuation is given the observation and Bob's string; whether Alice accepts
the answer, it does not learn at this moment. The branch `idle` is for the case when Alice has no
spare mask under this number.

The node `confirm i`: an answer with attempt number `i` is brought to Alice, namely the very
content that was fixed for the attempt under mask `i`. The continuation is told whether Alice
supplied the key. The node may be placed anywhere and any number of times: later than subsequent
attempts, after a restart, repeatedly.

The nodes `restartA` and `restartB` are restarts of Alice and of Bob between steps.

What the adversary cannot do here: choose the string for an attempt according to what he saw
after Bob's answer to it (for example, bring under an old attempt a newer answer, or a string
guessed from data packets); decide later whether to bring the assigned string or a string known
to be wrong; delay the attempt itself or substitute the mask number in it (an attempt is atomic,
as in `Retry.lean`); restart a device in the middle of a step.

The number of steps `r` counts the nodes `attempt` and `solo`. The nodes `confirm`, `restartA`,
`restartB` take no steps, and the strategy has as many of them as it likes. -/
inductive APlan (d v w c m : Nat) : Nat → Type where
  | done {r : Nat} : APlan d v w c m r
  | send {r : Nat} (n : Nat) (message : BitVec d) (next : Packet d v → APlan d v w c m r) :
      APlan d v w c m r
  | deliver {r : Nat} (n : Nat) (packet : Packet d v) (next : Bool → APlan d v w c m r) :
      APlan d v w c m r
  | attempt {r : Nat} (i : Nat) (attack : Attack (((d + v) + c) + (w + w)) m w)
      (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) →
        Option (BitVec c))
      (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → APlan d v w c m r)
      (idle : APlan d v w c m r) : APlan d v w c m (r+1)
  | confirm {r : Nat} (i : Nat) (next : Bool → APlan d v w c m r) : APlan d v w c m r
  | restartA {r : Nat} (next : APlan d v w c m r) : APlan d v w c m r
  | restartB {r : Nat} (next : APlan d v w c m r) : APlan d v w c m r
  | solo {r : Nat} (i : Nat) (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w)
      (next : APlan d v w c m r) : APlan d v w c m (r+1)

/-- In each attempt the adversary reads at most `m` channels out of `m + 1`. -/
def APlan.Incomplete : {r : Nat} → APlan d v w c m r → Prop
  | _, .done => True
  | _, .send _ _ next => ∀ p, (next p).Incomplete
  | _, .deliver _ _ next => ∀ ok, (next ok).Incomplete
  | _, .attempt _ attack _ next idle =>
    Multipath.tapped attack.taps ≤ m ∧ (∀ vw rp, (next vw rp).Incomplete) ∧ idle.Incomplete
  | _, .confirm _ next => ∀ b, (next b).Incomplete
  | _, .restartA next => next.Incomplete
  | _, .restartB next => next.Incomplete
  | _, .solo _ _ _ next => next.Incomplete

/-- The same strategy with all messages replaced by zeros. -/
def APlan.blank : {r : Nat} → APlan d v w c m r → APlan d v w c m r
  | _, .done => .done
  | _, .send n _ next => .send n 0 (fun p => (next p).blank)
  | _, .deliver n p next => .deliver n p (fun ok => (next ok).blank)
  | _, .attempt i attack echo next idle =>
    .attempt i attack echo (fun vw rp => (next vw rp).blank) idle.blank
  | _, .confirm i next => .confirm i (fun b => (next b).blank)
  | _, .restartA next => .restartA next.blank
  | _, .restartB next => .restartB next.blank
  | _, .solo i key tg next => .solo i key tg next.blank

/-- What is fixed for the answers: by the mask number of the attempt, whether what the adversary
decided to bring equals Alice's string; `none`: he decided to bring nothing. -/
abbrev Memo : Type := List (Nat × Option Bool)

/-- What is fixed for the attempt under mask number `i`; if there was no such attempt, `none`. -/
def memoFind (i : Nat) : Memo → Option Bool
  | [] => none
  | (j, a) :: l => if j = i then a else memoFind i l

/-- Whether Alice's key of piece `n` is supplied. -/
def holdsA (s : Sys) (n : Nat) : Bool := decide (look Hold.off n s.alice.keys = .held)

/-- The sender under piece `n` is Alice. -/
def aliceSends (dir : Nat → Bool) (s : Sys) (n : Nat) : Bool :=
  match getAt n s.tries with
  | some i => dir i
  | none => false

/-- The receiver under piece `n` is Alice. -/
def aliceChecks (dir : Nat → Bool) (s : Sys) (n : Nat) : Bool :=
  match getAt n s.tries with
  | some i => !dir i
  | none => false

/-- The number of the first used-up mask; if there are none, the number past the end of the list.
According to the ledger, Alice has no spare mask under this number. -/
def deadIx : List Slot → Nat
  | [] => 0
  | .used :: _ => 0
  | _ :: l => deadIx l + 1

/-- Whether Alice will supply the key on an answer with number `i`. -/
def gives (s : Sys) (i : Nat) (ok : Bool) : Bool := (issued s (.confirm i ok)).isSome

/-- The game with deferred confirmation as a strategy in the game from `RetryData.lean`. The
ledger `s` is kept by the device rules, the memo `mm` holds the fixed content of the answers.

In the game from `RetryData.lean` Alice receives the piece and the new masks at once, as soon as
it is determined whether her string will match what is brought to her. Here she does not use them
until she has supplied the key by the rules of `step`: under a piece whose key is not supplied,
Alice sends nothing and checks nothing (the step is skipped: there is no packet, the answer is a
refusal), and she starts an attempt only under a mask that is spare in the ledger. There are no
other actions with Alice's material in the game, so "present but not used" reads as "not yet
there" or "no longer there".

An attempt under a mask that Alice does not have in the ledger is replaced by an attempt under
number `deadIx`: according to the ledger this is a used-up place or a place past the end of the
list, so the attempt does not take place, a step of the experiment is spent, and the game goes
along the branch `idle`. An answer is brought only if the adversary fixed content for it.

This reading relies on the correspondence between the ledger and the supply of the game: a mask
that is spare according to the ledger is present in Alice's game, and the place `deadIx` is empty
there. From the common initial supply (`init p` and `start p`) this is proved in `Fidelity.lean`
(`no_slip`); the bounds of this module do not depend on the correspondence. -/
def sim (dir : Nat → Bool) : {r : Nat} → Sys → Memo → APlan d v w c m r → Plan d v w c m r
  | _, _, _, .done => .done
  | _, s, mm, .send n x next =>
    if !holdsA s n && aliceSends dir s n then sim dir s mm (next (0, 0))
    else .send n x (fun p => sim dir s mm (next p))
  | _, s, mm, .deliver n p next =>
    if !holdsA s n && aliceChecks dir s n then sim dir s mm (next false)
    else .deliver n p (fun ok => sim dir s mm (next ok))
  | _, s, mm, .attempt i attack echo next idle =>
    if look Slot.off i s.alice.masks = .spare then
      .attempt i attack echo
        (fun vw rp ak => sim dir (step s (.attempt i vw.2.2))
          ((i, if (echo vw rp).isSome then some ak else none) :: mm) (next vw rp))
        (sim dir s mm idle)
    else
      .attempt (deadIx s.alice.masks) attack echo (fun _ _ _ => .done) (sim dir s mm idle)
  | _, s, mm, .confirm i next =>
    match memoFind i mm with
    | some ok => sim dir (step s (.confirm i ok)) mm (next (gives s i ok))
    | none => sim dir s mm (next false)
  | _, s, mm, .restartA next => sim dir (step s .restartA) mm next
  | _, s, mm, .restartB next => sim dir (step s .restartB) mm next
  | _, s, mm, .solo i key tg next => .solo i key tg (sim dir (step s (.stray i)) mm next)

/-- The game from the start: the sides have `p` common spare masks, no answers have occurred
yet. -/
def play (dir : Nat → Bool) (p : Nat) {r : Nat} (plan : APlan d v w c m r) : Plan d v w c m r :=
  sim dir (init p) [] plan

/-- If in each attempt the adversary reads not all channels, the same holds for the strategy in
the game from `RetryData.lean`. -/
theorem sim_incomplete (dir : Nat → Bool) : ∀ {r : Nat} (plan : APlan d v w c m r) (s : Sys)
    (mm : Memo), plan.Incomplete → (sim dir s mm plan).Incomplete
  | _, .done, _, _, _ => trivial
  | _, .send n x next, s, mm, inc => by
    rw [sim]
    split
    · exact sim_incomplete dir (next (0, 0)) s mm (inc _)
    · exact fun p => sim_incomplete dir (next p) s mm (inc p)
  | _, .deliver n p next, s, mm, inc => by
    rw [sim]
    split
    · exact sim_incomplete dir (next false) s mm (inc _)
    · exact fun ok => sim_incomplete dir (next ok) s mm (inc ok)
  | _, .attempt i attack echo next idle, s, mm, inc => by
    rw [sim]
    split
    · exact ⟨inc.1, fun vw rp ak => sim_incomplete dir (next vw rp) _ _ (inc.2.1 vw rp),
        sim_incomplete dir idle s mm inc.2.2⟩
    · exact ⟨inc.1, fun _ _ _ => trivial, sim_incomplete dir idle s mm inc.2.2⟩
  | _, .confirm i next, s, mm, inc => by
    rw [sim]
    split
    · exact sim_incomplete dir (next _) _ mm (inc _)
    · exact sim_incomplete dir (next false) s mm (inc _)
  | _, .restartA next, s, mm, inc => sim_incomplete dir next _ mm inc
  | _, .restartB next, s, mm, inc => sim_incomplete dir next _ mm inc
  | _, .solo i key tg next, s, mm, inc => sim_incomplete dir next _ mm inc

/-- Replacing messages by zeros commutes with the translation into the game from
`RetryData.lean`. -/
theorem sim_blank (dir : Nat → Bool) : ∀ {r : Nat} (plan : APlan d v w c m r) (s : Sys)
    (mm : Memo), (sim dir s mm plan).blank = sim dir s mm plan.blank
  | _, .done, _, _ => rfl
  | _, .send n x next, s, mm => by
    rw [APlan.blank, sim, sim]
    split
    · exact sim_blank dir (next (0, 0)) s mm
    · show Plan.send n 0 (fun p => (sim dir s mm (next p)).blank) = _
      congr 1
      funext p
      exact sim_blank dir (next p) s mm
  | _, .deliver n p next, s, mm => by
    rw [APlan.blank, sim, sim]
    split
    · exact sim_blank dir (next false) s mm
    · show Plan.deliver n p (fun ok => (sim dir s mm (next ok)).blank) = _
      congr 1
      funext ok
      exact sim_blank dir (next ok) s mm
  | _, .attempt i attack echo next idle, s, mm => by
    rw [APlan.blank, sim, sim]
    split
    · show Plan.attempt i attack echo
        (fun vw rp ak => (sim dir (step s (.attempt i vw.2.2))
          ((i, if (echo vw rp).isSome then some ak else none) :: mm) (next vw rp)).blank)
        (sim dir s mm idle).blank = _
      congr 1
      · funext vw rp ak
        exact sim_blank dir (next vw rp) _ _
      · exact sim_blank dir idle s mm
    · show Plan.attempt (deadIx s.alice.masks) attack echo (fun _ _ _ => Plan.done)
        (sim dir s mm idle).blank = _
      congr 1
      exact sim_blank dir idle s mm
  | _, .confirm i next, s, mm => by
    rw [APlan.blank, sim, sim]
    split
    · exact sim_blank dir (next _) _ mm
    · exact sim_blank dir (next false) s mm
  | _, .restartA next, s, mm => sim_blank dir next _ mm
  | _, .restartB next, s, mm => sim_blank dir next _ mm
  | _, .solo i key tg next, s, mm => by
    rw [APlan.blank, sim, sim]
    show Plan.solo i key tg (sim dir (step s (.stray i)) mm next).blank = _
    congr 1
    exact sim_blank dir next _ mm

end Game

/-! ## Bounds for the game with deferred confirmation -/

section Bounds

variable {K KD : Type} {d v w c m : Nat}

/-- Authenticity under deferred confirmation and restarts. The model of the session and the data
is the same as in `Retry.Data.retry_forgery_bound`; beyond it, Bob's answer reaches Alice at any
time, any number of times or not at all, the devices restart between steps, and Alice and Bob
follow the rules of `step`. The adversary fixes the content of the answer to an attempt no later
than Bob's answer to it. The start is `p` common spare masks. A bad outcome is: the receiver
accepted a packet under a piece that the sender had not used to seal anything, or had used to
seal a different text, or Bob accepted an adversary's own sending. The fraction of variants
with a bad outcome is at most
`r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share / keys.length)`: the bound is the same
as without delays and restarts. Here `r` is the number of attempts and the adversary's own sendings;
answers and restarts take no steps. -/
theorem resume_forgery_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool)
    (p : Nat) {r : Nat} (plan : APlan d v w c m r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        mass dkeys (fun kd =>
          realSum keys hash (start p)
            (compile (dhash kd) dir badV State.start (play dir p plan))) ≤
      (keys.length * 2^(((d + v) + c) + (w + w)))^r *
          (keys.length * (cellsSize (mconc w) (start p) * (r * bound * vol d v w c m r))) +
        dkeys.length * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r) :=
  retry_forgery_bound xu axu big dir (start p) (play dir p plan)
    (sim_incomplete dir plan _ _ incomplete)

/-- Secrecy of the data under deferred confirmation and restarts. The model is the same as in
`resume_forgery_bound`; nothing is required of the hash of the data tag. Two strategies differ
only in their messages. The test is given the game log from `RetryData.lean`: the observations
of the attempts, Bob's strings, the packets of the senders, the answers of the receivers and, for
each attempt, whether what the adversary decided to bring to Alice equals Alice's string. The
test sees only this log. Delivery of an answer, key supply and restarts do not enter it as
separate records; the strategy knows about them (the outcome of an answer is reported to it, the
restarts it chooses itself) and can reflect them in the log by later actions. Whether Bob
accepted an adversary's own sending is not written to the log: after an accepted
own sending the game ends, and the verdict is issued on the log as of that moment, so the test
tells the stopping of the game from its continuation only if the continuation recorded something.
The test fires on the first strategy no more often than on the second, with a tolerance of
`8r · (1 / 2^(d+v+c+2w) + share / keys.length)` in fractions. The guarantee refers to this log;
secrecy under direct observation of these events is not asserted by this theorem. -/
theorem resume_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    (dhash : KD → BitVec d → BitVec v) (xu : ExactXU keys hash share) (dir : Nat → Bool)
    (p : Nat) {r : Nat} (plan0 plan1 : APlan d v w c m r) (inc0 : plan0.Incomplete)
    (inc1 : plan1.Incomplete) (same : plan0.blank = plan1.blank)
    (T : List (Event d v w c m) → Bool) :
    (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        mass dkeys (fun kd =>
          realSum keys hash (start p)
            (compile (dhash kd) dir (logV T) State.start (play dir p plan0))) ≤
      (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          mass dkeys (fun kd =>
            realSum keys hash (start p)
              (compile (dhash kd) dir (logV T) State.start (play dir p plan1))) +
        dkeys.length *
          (2 * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)) :=
  retry_secrecy dkeys dhash xu dir (start p) (play dir p plan0) (play dir p plan1)
    (sim_incomplete dir plan0 _ _ inc0) (sim_incomplete dir plan1 _ _ inc1)
    (by unfold play; rw [sim_blank, sim_blank, same]) T

/-- False key supply under deferred confirmation and restarts. The model is the same as in
`resume_forgery_bound`; the hash function of the data tag is arbitrary. The event in the bound:
for at least one attempt rejected by Bob, the string that the adversary decided to bring to Alice
equals her string. The event is counted at the attempt, by the log; whether the answer is
delivered and whether Alice supplied the key is not taken into account in it. An actual key
supply for a rejected attempt is included in this event: the inclusion and the bound for it are
proved in `Fidelity.lean` (`wrong_le`, `false_issue_bound`). An old answer brought under a new
attempt is included too. The fraction of such variants is at most
`r / 2^c + 4r · (1 / 2^(d+v+c+2w) + share / keys.length)`. The inequality is written multiplied
by `2^c`. The adversary chooses the string no later than Bob's answer to the attempt; a choice
based on later observations is not covered by this bound. Events after an adversary's own sending
accepted by Bob are not counted: the game ends on it. -/
theorem resume_false_ack_bound {share : Nat} {keys : List K}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w} (xu : ExactXU keys hash share)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (p : Nat) {r : Nat}
    (plan : APlan d v w c m r) (incomplete : plan.Incomplete) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        realSum keys hash (start p)
          (compile h dir falseAckV State.start (play dir p plan))) ≤
      (keys.length * 2^(((d + v) + c) + (w + w)))^r *
          (keys.length * (cellsSize (mconc w) (start p) * (r * vol d v w c m r))) +
        2^c * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r) :=
  retry_false_ack_bound xu h dir (start p) (play dir p plan)
    (sim_incomplete dir plan _ _ incomplete)

end Bounds

/-- The result for the whole work with the matrix hash under deferred confirmation and restarts:
a broker only at the start, then a session with a supply of one-time masks and data over it.
The statements and numbers are the same as in `Retry.Data.matrix_retry_boot`; the adversary
strategy is `APlan`: Bob's answer reaches Alice at any time, any number of times or not at all,
the devices restart between steps, and Alice and Bob follow the rules of `step`. Assumptions
beyond `matrix_retry_boot`: the adversary fixes the content of the answer to an attempt no later
than Bob's answer to it; a restart does not fall in the middle of a step. The assumption that an
attempt is atomic remains: Bob checks the attempt at once and under the same mask number. Here
`ε = 1 / 2^((d+1)+v+c+2(w+1)) + 1 / 2^(w+1)`, and `r` is the number of attempts and
the adversary's own sendings.

First, authenticity: the fraction of variants with a bad outcome is at most
`r / 2^v + 4r · ε + r₀ / 2^w₀`. Second, secrecy: the variants "the secrets coincided and the test
fired" on the first strategy occur no more often than on the second, plus the variants with a
forgery in the initial session (their fraction is at most `r₀ / 2^w₀`) and a tolerance of
`8r · ε`. -/
theorem matrix_resume_boot {g₀ w₀ m₀ r₀ d v w c m r p : Nat}
    (size : (g₀+1) * r₀ =
      (v * (d+1) + (w+1) * ((((d+1) + v) + c) + ((w+1) + (w+1)))) + (w+1) * p)
    (plan₀ : PD.Plan (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀ r₀)
    (incomplete₀ : plan₀.Incomplete) (dir : Nat → Bool)
    (plan plan' : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      APlan (d+1) v (w+1) c m r)
    (incomplete : ∀ hist, (plan hist).Incomplete) (incomplete' : ∀ hist, (plan' hist).Incomplete)
    (same : ∀ hist, (plan hist).blank = (plan' hist).blank)
    (T : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      List (Event (d+1) v (w+1) c m) → Bool) :
    (WC.matrixKeys w₀ (g₀+1)).length *
        (((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
            2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad =>
              realX bitHash (compile (bitHash kd) dir badV State.start
                (play dir p (plan hist))) k
                (poolOf (Boot.unpack p pad))) plan₀ +
            (roundSize ((((d+1) + v) + c) + ((w+1) + (w+1))) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀))) ≤
      ((WC.matrixKeys w₀ (g₀+1)).length *
          (((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
              2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
              ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
                (cellsSize (mconc (w+1)) (start p) *
                  (r * (2^v)^d * vol (d+1) v (w+1) c m r))) +
            (WC.matrixKeys v (d+1)).length * (cellsSize (mconc (w+1)) (start p) *
              slack (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1))))
                ((2^(w+1))^((((d+1) + v) + c) + ((w+1) + w))) (((d+1) + v) + c) (w+1) m r)) +
          ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
              2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
            ((2^(g₀+1))^r₀ * ((roundSize ((((d+1) + v) + c) + ((w+1) + (w+1))) m)^r *
              (r₀ * (2^w₀)^g₀)))) *
        (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ ∧
    ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
          2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
        ((2^(g₀+1))^r₀ * Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
          (fun hist kd k pad =>
            realX bitHash (compile (bitHash kd) dir (logV (T hist)) State.start
                (play dir p (plan hist))) k
              (poolOf (Boot.unpack p pad))) plan₀) ≤
      ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
            2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad =>
              realX bitHash (compile (bitHash kd) dir (logV (T hist)) State.start
                (play dir p (plan' hist)))
                k (poolOf (Boot.unpack p pad))) plan₀ +
            (roundSize ((((d+1) + v) + c) + ((w+1) + (w+1))) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀)) +
        (WC.matrixKeys v (d+1)).length * (2 * (cellsSize (mconc (w+1)) (start p) *
          slack (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1))))
            ((2^(w+1))^((((d+1) + v) + c) + ((w+1) + w))) (((d+1) + v) + c) (w+1) m r)) *
          (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ :=
  matrix_retry_boot size plan₀ incomplete₀ dir (fun hist => play dir p (plan hist))
    (fun hist => play dir p (plan' hist))
    (fun hist => sim_incomplete dir (plan hist) _ _ (incomplete hist))
    (fun hist => sim_incomplete dir (plan' hist) _ _ (incomplete' hist))
    (fun hist => by unfold play; rw [sim_blank, sim_blank, same hist]) T

/-! ## A run without interference with resumption -/

section Honest

variable {K : Type} {d v w c m : Nat}

/-- An attempt without interference under a common mask in the game from `RetryData.lean`: Bob
accepts it, his string equals Alice's string, the keys of the sides are equal. If the count after
it is zero for every round key, it is zero together with it as well. -/
theorem honest_try_zero (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : State d v w c m → Bool)
    (taps : Tape Bool (m+1)) (i : Nat) {r : Nat} (s : State d v w c m)
    (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool → Plan d v w c m r)
    (idle : Plan d v w c m r) (k : K) (pool rest : List (MCell w)) (x : BitVec w)
    (cell : modifyAt takeRound (none, none) i pool = ((some x, some x), rest))
    (zero : ∀ (vw : View (((d + v) + c) + (w + w)) m w)
      (key : BitVec (((d + v) + c) + (w + w))), vw.2.2 = true →
      realX hash (compile h dir V
        (s.grow dir i ⟨vw, some (confOf (outOf key)), true⟩ (chunkOf (outOf key))
          (chunkOf (outOf key)))
        (next vw (some (confOf (outOf key))) true)) k (grown rest true true key key) = 0) :
    realX hash (compile h dir V s
      (.attempt i (tagShift taps 0) (fun _ rp => rp) next idle)) k pool = 0 := by
  show tryRound
      (afterR (fun vw a b => ackOf (fun _ rp => rp) vw a b) (fun vw a b ps =>
        realX hash (compile h dir V
          (s.grow dir i ⟨vw, replyOf vw b, ackOf (fun _ rp => rp) vw a b⟩ (chunkOf a)
            (chunkOf b))
          (next vw (replyOf vw b) (ackOf (fun _ rp => rp) vw a b))) k ps))
      (fun rest' => roundSize (((d + v) + c) + (w + w)) m *
        realX hash (compile h dir V s idle) k rest')
      hash (tagShift taps 0) k (modifyAt takeRound (none, none) i pool).1
      (modifyAt takeRound (none, none) i pool).2 = 0
  rw [cell]
  show mass (words (((d + v) + c) + (w + w))) (fun key =>
    mass (tapes (words (((d + v) + c) + (w + w))) m) (fun masks =>
      afterR (fun vw a b => ackOf (fun _ rp => rp) vw a b) (fun vw a b ps =>
        realX hash (compile h dir V
          (s.grow dir i ⟨vw, replyOf vw b, ackOf (fun _ rp => rp) vw a b⟩ (chunkOf a)
            (chunkOf b))
          (next vw (replyOf vw b) (ackOf (fun _ rp => rp) vw a b))) k ps) rest
        (tryView hash (tagShift taps 0) k x (some x) key masks) key
        (theirKey hash (tagShift taps 0) k x (some x) key masks))) = 0
  refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (((d + v) + c) + (w + w))) m)
    (fun _ => 0)) _ (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
  · obtain ⟨acc, tk2⟩ := shift_try (d := d) (v := v) (c := c) hash taps 0 k x key masks
    rw [tk2]
    have hv : (tryView hash (tagShift (d := d) (v := v) (c := c) taps 0) k x (some x) key
        masks).2.2 = true := by
      have e : (tryView hash (tagShift (d := d) (v := v) (c := c) taps 0) k x (some x) key
          masks).2.2 = decide ((0 : BitVec w) = 0) := acc
      rw [e]
      exact decide_eq_true rfl
    generalize tryView hash (tagShift (d := d) (v := v) (c := c) taps 0) k x (some x) key
      masks = tv at hv ⊢
    have hr : replyOf tv (outOf key) = some (confOf (outOf key)) := by
      unfold replyOf
      rw [hv]
      rfl
    have hak : ackOf (fun _ rp => rp) tv (outOf key) (outOf key) = true := by
      unfold ackOf
      rw [hr]
      exact decide_eq_true rfl
    show realX hash (compile h dir V
        (s.grow dir i ⟨tv, replyOf tv (outOf key),
          ackOf (fun _ rp => rp) tv (outOf key) (outOf key)⟩ (chunkOf (outOf key))
          (chunkOf (outOf key)))
        (next tv (replyOf tv (outOf key)) (ackOf (fun _ rp => rp) tv (outOf key) (outOf key))))
      k (grown rest (ackOf (fun _ rp => rp) tv (outOf key) (outOf key)) tv.2.2 key key) = 0
    rw [hak, hr, hv]
    exact zero tv key hv
  · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- The log contains an accepted packet under number `n`. -/
def taken (n : Nat) (log : List (Event d v w c m)) : Bool :=
  log.any (fun e =>
    match e with
    | .inr (.checked k _ true) => k == n
    | _ => false)

/-- The verdict "something is wrong": there was a forgery, or the packet under piece 0 or under
piece 2 was not accepted. -/
def missedV (s : State d v w c m) : Bool := s.bad || !(taken 0 s.log && taken 2 s.log)

/-- The piece of a successful and confirmed attempt with equal keys of the sides: both sides have
it, in either direction. -/
theorem newChunk_both (toBob : Bool) (u : BitVec (d + v)) :
    newChunk toBob true true u u = ⟨some u, some u, none⟩ := by
  cases toBob <;> rfl

/-- The data under the common pieces 0 and 2 without interference: both packets are accepted,
there is no forgery. -/
theorem data_zero (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (x y : BitVec d) (k : K)
    (pool : List (MCell w)) (s : State d v w c m) (u0 u2 : BitVec (d + v)) (mid : Cell d v)
    (hc : s.cells = [⟨some u0, some u0, none⟩, mid, ⟨some u2, some u2, none⟩])
    (hb : s.bad = false) :
    realX hash (compile h dir missedV s
      (.send 0 x (fun p0 => .deliver 0 p0 (fun _ =>
        .send 2 y (fun p2 => .deliver 2 p2 (fun _ => Plan.done (r := 0))))))) k pool = 0 := by
  obtain ⟨cells, bad, log⟩ := s
  have hc' : cells = [⟨some u0, some u0, none⟩, mid, ⟨some u2, some u2, none⟩] := hc
  have hb' : bad = false := hb
  subst hc'
  subst hb'
  have t0 : (sealPacket h u0 x).1 ^^^ outOf u0 = x := xor_cancel_right x (outOf u0)
  have t2 : (sealPacket h u2 y).1 ^^^ outOf u2 = y := xor_cancel_right y (outOf u2)
  show (if missedV
      (⟨[⟨none, none, some x⟩, mid, ⟨none, none, some y⟩],
        (false || (verify h u0 (sealPacket h u0 x) &&
          decide ((sealPacket h u0 x).1 ^^^ outOf u0 ≠ x))) ||
          (verify h u2 (sealPacket h u2 y) &&
            decide ((sealPacket h u2 y).1 ^^^ outOf u2 ≠ y)),
        .inr (.checked 2 (sealPacket h u2 y) (verify h u2 (sealPacket h u2 y))) ::
          .inr (.sent 2 (sealPacket h u2 y)) ::
          .inr (.checked 0 (sealPacket h u0 x) (verify h u0 (sealPacket h u0 x))) ::
          .inr (.sent 0 (sealPacket h u0 x)) :: log⟩ : State d v w c m) = true
      then 1 else 0) * _ = 0
  rw [KeyUse.verify_seal, KeyUse.verify_seal, t0, t2]
  have e : missedV
      (⟨[⟨none, none, some x⟩, mid, ⟨none, none, some y⟩],
        (false || (true && decide (x ≠ x))) || (true && decide (y ≠ y)),
        .inr (.checked 2 (sealPacket h u2 y) true) :: .inr (.sent 2 (sealPacket h u2 y)) ::
          .inr (.checked 0 (sealPacket h u0 x) true) :: .inr (.sent 0 (sealPacket h u0 x)) ::
          log⟩ : State d v w c m) = false := by
    simp [missedV, taken]
  rw [e]
  exact Nat.zero_mul _

/-- The scenario from the review as a run of the game without interference; the events are the
same as in `demoEvents`. The attempts under masks 0 and 1 reach Bob untouched, the answers to
them are delayed. Bob restarts; the answer to the first attempt arrives, and Alice supplies the
key of piece 0. Alice restarts and forgets the second attempt; the answer to it and a repeat of
the answer to the first arrive. The third attempt runs under mask number 2, the first of the
masks accepted on the delayed answer; the answer to it arrives. Then messages `x` and `y` are
sent under pieces 0 and 2, and the packets reach the receivers. -/
def demoRun (taps : Tape Bool (m+1)) (x y : BitVec d) : APlan d v w c m 3 :=
  .attempt 0 (tagShift taps 0) (fun _ rp => rp) (fun _ _ =>
    .attempt 1 (tagShift taps 0) (fun _ rp => rp) (fun _ _ =>
      .restartB (.confirm 0 (fun _ => .restartA (.confirm 1 (fun _ => .confirm 0 (fun _ =>
        .attempt 2 (tagShift taps 0) (fun _ rp => rp) (fun _ _ =>
          .confirm 2 (fun _ =>
            .send 0 x (fun p0 => .deliver 0 p0 (fun _ =>
              .send 2 y (fun p2 => .deliver 2 p2 (fun _ => .done))))))
          .done)))))) .done) .done

/-- In `demoRun` the adversary reads as many channels as the tape `taps` specifies. -/
theorem demoRun_incomplete (taps : Tape Bool (m+1)) (x y : BitVec d)
    (few : Multipath.tapped taps ≤ m) :
    (demoRun (v := v) (w := w) (c := c) taps x y).Incomplete :=
  ⟨few, fun _ _ => ⟨few, fun _ _ _ _ _ => ⟨few, fun _ _ _ _ _ _ _ => trivial, trivial⟩, trivial⟩,
    trivial⟩

/-- Resumption in the scenario from the review. For any hash keys, any two common initial masks,
any private randomness of Alice, any direction of the pieces and any messages, there is no
variant in which, after the run `demoRun`, a forgery occurred or the packet under piece 0 or
under piece 2 was not accepted. In other words, after the delayed answers and the restarts of
both sides, the keys of pieces 0 and 2 are common to the sides and work: the packet under each
is accepted, and the accepted text is the sender's text. The third attempt runs under a mask that
Alice accepted on the delayed answer to the first: without this answer she would have no spare
masks left (`demo_stop`). According to the ledger Alice has no piece 1, and the run does not
touch it. This is one run, not all runs without interference. -/
theorem demo_run_delivers (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (taps : Tape Bool (m+1)) (x y : BitVec d)
    (k : K) (a0 a1 : BitVec w) :
    realX hash (compile h dir missedV State.start (play dir 2 (demoRun taps x y))) k
      [(some a0, some a0), (some a1, some a1)] = 0 := by
  refine honest_try_zero hash h dir missedV taps 0 _ _ _ k _ _ a0 rfl ?_
  intro vw0 key0 hv0
  obtain ⟨o0, t0, b0⟩ := vw0
  have hb0 : b0 = true := hv0
  subst hb0
  refine honest_try_zero hash h dir missedV taps 1 _ _ _ k _ _ a1 rfl ?_
  intro vw1 key1 hv1
  obtain ⟨o1, t1, b1⟩ := vw1
  have hb1 : b1 = true := hv1
  subst hb1
  refine honest_try_zero hash h dir missedV taps 2 _ _ _ k _ _ (maskOne key0) rfl ?_
  intro vw2 key2 hv2
  obtain ⟨o2, t2, b2⟩ := vw2
  have hb2 : b2 = true := hv2
  subst hb2
  refine data_zero hash h dir x y k _ _ (chunkOf (outOf key0)) (chunkOf (outOf key2))
    (newChunk (dir 1) true true (chunkOf (outOf key1)) (chunkOf (outOf key1))) ?_ rfl
  show [newChunk (dir 0) true true (chunkOf (outOf key0)) (chunkOf (outOf key0)),
    newChunk (dir 1) true true (chunkOf (outOf key1)) (chunkOf (outOf key1)),
    newChunk (dir 2) true true (chunkOf (outOf key2)) (chunkOf (outOf key2))] = _
  rw [newChunk_both, newChunk_both (dir 2)]

/-- The same for uniform round hash key and two initial masks: there are no variants with a
forgery or with an unaccepted packet. -/
theorem demo_run_zero (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (taps : Tape Bool (m+1)) (x y : BitVec d) :
    realSum keys hash (start 2)
      (compile h dir missedV State.start (play dir 2 (demoRun taps x y))) = 0 := by
  unfold realSum
  have each : ∀ k : K, cellsSum (mconc w) (start 2) (fun pool =>
      realX hash (compile h dir missedV State.start (play dir 2 (demoRun taps x y))) k pool) =
      0 := by
    intro k
    show mass ((words w).map fun a => (some a, some a)) (fun c0 =>
      mass ((words w).map fun a => (some a, some a)) (fun c1 =>
        realX hash (compile h dir missedV State.start (play dir 2 (demoRun taps x y))) k
          [c0, c1])) = 0
    rw [mass_map]
    refine Eq.trans (mass_congr (g := fun _ => 0) _ (fun a0 => ?_)) (by rw [mass_const,
      Nat.mul_zero])
    rw [mass_map]
    refine Eq.trans (mass_congr (g := fun _ => 0) _ (fun a1 => ?_)) (by rw [mass_const,
      Nat.mul_zero])
    exact demo_run_delivers hash h dir taps x y k a0 a1
  rw [mass_congr _ each, mass_const, Nat.mul_zero]

end Honest

/-! ## The scenario after an initial session with a broker -/

section BootDemo

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {d v w c m : Nat}

/-- The supply of two masks received by the initial session consists of two common masks. -/
theorem pool_two (t : Tape (BitVec w) 2) :
    ∃ a0 a1, poolOf t = [(some a0, some a0), (some a1, some a1)] :=
  match t with
  | .cons a0 (.cons a1 .nil) => ⟨a0, a1, rfl⟩

/-- Resumption in the scenario from the review when the initial secret is obtained through a
broker and contains two masks of the supply. For any adversary strategy in the initial
session, there is no variant in which the secrets of the sides coincided and, after the run
`demoRun`, a forgery occurred or the packet under piece 0 or under piece 2 was not accepted. -/
theorem boot_demo_run_zero (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec (w * 2)) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool) (taps : Tape Bool (m+1))
    (x y : BitVec d) :
    Boot.bootW keys₀ hash₀ dec
      (fun _ kd k pad =>
        realX hash
          (compile (dhash kd) dir missedV State.start (play dir 2 (demoRun taps x y)))
          k (poolOf (Boot.unpack 2 pad)))
      plan₀ = 0 :=
  Boot.bootW_zero keys₀ hash₀ dec _ plan₀ (fun _ kd k pad => by
    obtain ⟨a0, a1, e⟩ := pool_two (Boot.unpack 2 pad)
    rw [e]
    exact demo_run_delivers hash (dhash kd) dir taps x y k a0 a1)

end BootDemo

/-! ## Examples with small parameters -/

/-- The verdict "the sender released at least one packet". -/
def spokeV {d v w c m : Nat} (s : State d v w c m) : Bool :=
  s.log.any (fun e =>
    match e with
    | .inr (.sent _ _) => true
    | _ => false)

/-- The verdict "Bob accepted at least one attempt". -/
def tookV {d v w c m : Nat} (s : State d v w c m) : Bool :=
  s.log.any (fun e =>
    match e with
    | .inl t => t.view.2.2
    | _ => false)

/-- An example of false key supply with a delay: the attempt is corrupted, Bob stays silent; the
adversary chooses the string `0` in advance and brings it to Alice later, after Bob's restart.
If Alice supplied the key, she sends a packet under it. -/
def demoLate : APlan 0 0 1 1 0 1 :=
  .attempt 0 (tagShift (.cons false .nil) 1) (fun _ _ => some 0)
    (fun _ _ => .restartB (.confirm 0 (fun b =>
      match b with
      | true => .send 0 0 (fun _ => .done)
      | false => .done))) .done

/-- In `demoLate` the adversary does not read the single channel. -/
theorem demoLate_incomplete : demoLate.Incomplete :=
  ⟨Nat.le_refl 0, fun _ _ b => by
    cases b
    · exact trivial
    · exact fun _ => trivial, trivial⟩

/-- The definitions are non-empty, and the term `r / 2^c` in `resume_false_ack_bound` is attained
under a deferred answer as well. In the experiment `demoLate` (`r = 1`, `c = 1`) Bob accepts the
attempt in no variant, and Alice supplies the key and sends a packet under it in 64 variants out
of 128: for `c = 1` this is one half, that is, `1 / 2^c`. -/
theorem demoLate_counts :
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 1)
      (compile (fun x => x) (fun _ => true) spokeV State.start
        (play (fun _ => true) 1 demoLate)) = 64 ∧
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 1)
      (compile (fun x => x) (fun _ => true) falseAckV State.start
        (play (fun _ => true) 1 demoLate)) = 64 ∧
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 1)
      (compile (fun x => x) (fun _ => true) tookV State.start
        (play (fun _ => true) 1 demoLate)) = 0 ∧
    (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))).length *
      (cellsSize (mconc 1) (start 1) * (roundSize (((0 + 0) + 1) + (1 + 1)) 0)^1) = 128 := by
  decide

/-- The example "old answer under a new attempt". The first attempt goes through, Bob answers.
The adversary corrupts the second attempt, Bob stays silent; the adversary decides to bring to
Alice, for the second attempt, the string from the answer to the first. If Alice supplied the key
of the second attempt, she sends a packet under it. -/
def demoOld : APlan 0 0 1 1 0 2 :=
  .attempt 0 (tagShift (.cons false .nil) 0) (fun _ rp => rp) (fun _ old =>
    .attempt 1 (tagShift (.cons false .nil) 1) (fun _ _ => old)
      (fun _ _ => .confirm 1 (fun b =>
        match b with
        | true => .send 1 0 (fun _ => .done)
        | false => .done)) .done) .done

/-- In `demoOld` the adversary does not read the single channel. -/
theorem demoOld_incomplete : demoOld.Incomplete :=
  ⟨Nat.le_refl 0, fun _ _ => ⟨Nat.le_refl 0, fun _ _ b => by
    cases b
    · exact trivial
    · exact fun _ => trivial, trivial⟩, trivial⟩

/-- An old answer can be taken for the answer to a new attempt only if the strings matched. In
the experiment `demoOld` (`c = 1`) Alice supplies the key of the second attempt, rejected by Bob,
in 1024 variants out of 2048: for `c = 1` this is one half, that is, `1 / 2^c`. -/
theorem demoOld_counts :
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 2)
      (compile (fun x => x) (fun _ => true) spokeV State.start
        (play (fun _ => true) 2 demoOld)) = 1024 ∧
    (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))).length *
      (cellsSize (mconc 1) (start 2) * (roundSize (((0 + 0) + 1) + (1 + 1)) 0)^2) = 2048 := by
  decide


end Resume
end Retry
