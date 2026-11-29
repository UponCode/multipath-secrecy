import Ticket

set_option autoImplicit false

/-!
# Rollover with a receipt and a chain of any number of sessions (stage M42)

`Ticket.lean` proves a theorem about two sessions in which the ticket is a step of the game.
Three places remained outside it. The receipt: Alice's device opens the next session only on the
receiver's receipt, and the adversary sees this receipt. The keys: there the second stage
receives the pad parts of the pieces only if both copies are in place, so the bound "the receipt
cannot be guessed" (`Ticket.receipt_guess`) said nothing about the leaves in which the adversary
had used up the receiver's copy. The number of sessions: two. This module closes all three
places.

## What is new in the model

* Keys by the sender's copy (`takeHeld`, `heldLeaf`, `held_core`). The second stage receives the
  pad parts of the named pieces from Alice's copies also when the receiver has used up his copy.
  Whether the receiver's copy is in place is visible from the log, and the payoff takes this
  into account itself.
* The receipt in the leaf (`rollLeaf`). The bits of the pad parts of the named pieces are divided
  into three parts with no common bits: the secret of the next session by the bench layout, the
  receipt key, and its mask, the last `κ` bits. The receipt is any function of the log and of
  all bits except the mask, added modulo two to the mask (`Ticket.maskedRho`). From the log the
  adversary names at most `a` values. If one of them equals the receipt, the payoff is any
  bounded one: Alice's device would have opened the next session while the receiver is still in
  this one, and the sequential game does not express such a move. The fraction of such variants
  enters the bound as the term `γ`.
* The adversary sees the receipt. The strategy, the check, and the continuations of the next
  session are functions of the log of this session and of the value of the receipt (`nextPay`,
  `carryNext`).
* The chain (`Sessions`): the last session is either a session with a rollover, after which, for
  every log and every value of the receipt, comes its own chain.

The rules of the steps of the game did not change. The ticket is a data block for which `ctl`
holds; on the bench `ctl` distinguishes the ticket block from the other blocks, including the
control block of the key supply, which for the game is an ordinary block. Reissuing a ticket is
one more sending step of such a block.

Content of the ticket. On the bench the ticket contains the names of the keys and the label of
the next session, so its text depends on the course of the session. In the game the stream is
named before the game, and which block of the stream to seal, and under which piece, is chosen
by the strategy at each step `send` by what it has seen. Therefore the course of the bench is
recorded as follows: in the streams of both worlds, at the same places, all possible ticket
blocks are written, one for each set of names (there are finitely many), and the strategy asks
to seal the one that corresponds to the course. The theorems hold for any streams and
strategies, and the bounds do not depend on the length of the stream. The same applies to the
block of the grant for the key supply. That the device seals the ticket precisely with the names
of its own rule, and that the strategy can compute these names from what it has seen, is not
stated as a theorem in this module. The first is checked by the tests and the Lean vectors. The
second is proved separately: for the ticket in `Adaptive.lean` (`Adaptive.device_eq`), for the
grant for the key supply in `Compose.lean` (`Compose.compose_eq`).

## What is proved

* `takeHeld`, `heldFlag`, `rcvFlag`, `pickHeld`, `readHeld`, `heldLeaf`, `pickHeld_shown`,
  `markHeld_real`, `pickHeld_shownI`, `markHeld_ideal_sum`, `realHeld`, `idealHeld_tilt`,
  `held_core` give the core of the theorem about two stages with keys by the sender's copy.
* `lists_xor`, `maskBE_take`, `poolBE_take`, `cut_lists`, `cut_prefix`, `UniformR`,
  `cut_uniformR`, `uniformR_size`: the secret by the bench layout and the receipt together are
  uniform: each pair "secret, value of the receipt" is obtained from the same number of tuples
  of keys.
* `rollPay`, `rollPay_le`, `rollPay_tilt` give the payoff of the second stage with a receipt and
  its bound: the bound of the next session plus twice the fraction of guessed receipts.
* `FromSecret`, `secSum`, `secCount`, `SecTilt`, `carry_sec`, `cut_tilt` give the bound of a game
  from a secret; the last session; that the strategy of the next session sees the receipt does
  not change the bound.
* `heldPads`, `rcvAll`, `selHeld`, `seenLog`, `rollLeaf`, `takeHeld_pads`, `leaf_eq_roll`,
  `chainCount_roll`: the leaf as the devices see it and the leaf with a rule that reads the log
  give the same count.
* `wrap_gap` gives the provisos about forgery of data and about divergence of copies on top of
  any pair of leaves.
* `roll_step`, `chainGame`, `roll_sec`, `roll_next` give a step of the chain: a session with a
  rollover on top of any next stage that has a bound; the bounds add up.
* `Sessions`, `sessions_tilt` give a chain of any number of sessions: the fraction of "yes" in
  one world is at most the fraction in the other plus `β / 2^(w+1)`, where `β` is the sum of
  `19r + 3q` for the last session and `60r + 10q + γ` for each session with a rollover.
* `spare_tilt`, `sessions_spare` are an averaging lemma: if a game has a bound against every game
  of a family, it has a bound against the average as well. For a family of chains with a common
  first world this is a comparison of the world in which the keys issued to another cipher
  are shown with the average over the values of the spare blocks; that such a family satisfies
  the conditions of the chain is a premise.
* `toeplitz_rollover`, `pilot3_rollover`, `pilot5_rollover` give two sessions explicitly:
  `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64` for `IC-PILOT-3` and `-4`, and the same with `2^128` for
  `IC-PILOT-5`.
* `rollover_counts`, `leaf_counts`, `sessions_three`: the definitions are non-empty.

## What is not here

* Statements about the program of the bench: that it executes these rules is checked by the tests
  and the vectors computed by Lean.
* A session in which data flow in both directions: under each piece Alice sends.
* Round observations in the arguments of the rule, of the guesses, and of the next session: these
  are functions of the log without what was read in flight, as in `Chain.lean`. The strategy can
  write what it read into the log itself; that any adversary is thereby covered is not stated
  as a lemma.
* Comparison of two secrets by the receipt. In the game the secret of the next session is the
  same for both sides; divergence of the copies is a proviso of the theorem (`Chain.splitLeaf`),
  and its fraction enters the bound. On the bench the receipt also catches divergence due to a
  storage failure, which is absent from the model; the strength of this check is a property of
  the Toeplitz family (`Toeplitz.exact_xu`) and is not part of the theorem.
* Cancellation of a rollover with a return to the old session: the bench does not do it.
* The reverse inequality in a single theorem: the bounds are one-sided; the reverse one is the
  same theorem with the worlds swapped.

The bounds refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Rollover

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr cellsSum_mass cellsSum_len)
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
open Retry.Ticket

/-! ## Keys by the sender's copy -/

section Held

variable {d v w c m : Nat}

/-- The pad parts of the pieces with numbers from the list, in the order of the list, taken from
the sender's copies. A result exists only if for every number the device ledger does not forbid
a step under this piece and the sender has the piece and it is unused. The receiver's copy is not
checked: unlike `Chain.takeKeys`, the keys are taken also when the receiver has used up his
copy. -/
def takeHeld : List Nat → Sys → State d v w c m → Option (List (BitVec d))
  | [], _, _ => some []
  | n :: ns, s, st =>
    if !holdsA s n && aliceSends toBob s n then none
    else (heldKey n st).bind (fun a => (takeHeld ns s st).map (fun ys => outOf a :: ys))

/-- From a list of flags: the sender's copy of piece `n` is in place. -/
def heldFlag (n : Nat) (fl : List (Bool × Bool)) : Bool := (look (false, false) n fl).1

/-- From a list of flags: the receiver's copy of piece `n` is in place. -/
def rcvFlag (n : Nat) (fl : List (Bool × Bool)) : Bool := (look (false, false) n fl).2

theorem heldFlag_inv (n : Nat) (st : State d v w c m) (hI : Inv st) :
    heldFlag n (flags st.log) = (heldKey n st).isSome := by
  have e : look (false, false) n (st.cells.map present) =
      present (look (⟨none, none, none⟩ : Cell d v) n st.cells) :=
    look_image present (⟨none, none, none⟩ : Cell d v) n st.cells
  rw [← hI]
  show (look (false, false) n (st.cells.map present)).1 = _
  rw [e]
  rfl

theorem rcvFlag_inv (n : Nat) (st : State d v w c m) (hI : Inv st) :
    rcvFlag n (flags st.log) = (rcvKey n st).isSome := by
  have e : look (false, false) n (st.cells.map present) =
      present (look (⟨none, none, none⟩ : Cell d v) n st.cells) :=
    look_image present (⟨none, none, none⟩ : Cell d v) n st.cells
  rw [← hI]
  show (look (false, false) n (st.cells.map present)).2 = _
  rw [e]
  rfl

/-- Reading the keys from the supply records by the sender's copy. For each number of the list,
in the order of the list: by the flags `fl` the sender's copy is in place, and among the records
there is a packet under this number; the key is the first part of the packet. -/
def pickHeld (fl : List (Bool × Bool)) (es : List (Nat × Packet d v)) :
    List Nat → Option (List (BitVec d))
  | [] => some []
  | n :: L =>
    if heldFlag n fl then
      (findSent n es).bind (fun p => (pickHeld fl es L).map (fun ys => p.1 :: ys))
    else none

/-- Payoff by the log for a second stage that takes the keys by the sender's copy: like
`Chain.readLog`, but with `pickHeld`. -/
def readHeld (NS : List Nat) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (log : List (Event d v w c m)) : Nat :=
  if OkSel NS t (sel (below log).tail) then
    feed (pickHeld (flags (below log).tail) (handed log).reverse (sel (below log).tail))
      (G (below log).tail) (R (below log).tail)
  else R (below log).tail

/-- Payoff of a leaf of two stages in which the keys are taken by the sender's copy. The rule
`sel`, by the log of the first session without round observations, names the piece numbers. If
the list is valid (`OkSel`) and the keys are taken (`takeHeld`), the payoff is `G` of this log
and of the keys; otherwise it is `R` of the same log. It is multiplied by the number of variants
of the remaining sendings of the first session. -/
def heldLeaf (NS : List Nat) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) : LeafPay d v w c m :=
  fun e s _ _ _ st _ =>
    (if OkSel NS t (sel (strip st).log) then
      feed (takeHeld (sel (strip st).log) s st) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e

theorem heldLeaf_le (NS : List Nat) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (N : Nat) (hG : ∀ ℓ ys, G ℓ ys ≤ N) (hR : ∀ ℓ, R ℓ ≤ N) (e : Nat) (s : Sys)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) :
    heldLeaf NS t sel G R e s air lost g st hist ≤
      N * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  refine Nat.mul_le_mul_right _ ?_
  show (if OkSel NS t (sel (strip st).log) then
      feed (takeHeld (sel (strip st).log) s st) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) ≤ N
  split
  · exact feed_le _ _ _ _ (hG _) (hR _)
  · exact hR _

theorem readHeld_le (NS : List Nat) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (N : Nat) (hG : ∀ ℓ ys, G ℓ ys ≤ N) (hR : ∀ ℓ, R ℓ ≤ N) (log : List (Event d v w c m)) :
    readHeld NS t sel G R log ≤ N := by
  unfold readHeld
  split
  · exact feed_le _ _ _ _ (hG _) (hR _)
  · exact hR _

/-- The supply records are read as keys exactly when the sender has the keys according to the
state. The conditions are as in `Chain.pick_shown`; the flags `fl` are correct for `st0` about
the sender's copy. -/
theorem pickHeld_shown (h : BitVec d → BitVec v) (fl : List (Bool × Bool)) (s : Sys)
    (st0 : State d v w c m) (hfl : ∀ n, heldFlag n fl = (heldKey n st0).isSome)
    (ns : List Nat) (st : State d v w c m) (nd : ns.Nodup)
    (H : ∀ k, k ∈ ns → heldKey k st = heldKey k st0) :
    ∀ (L : List Nat), (∀ n, n ∈ L → n ∈ ns) →
      pickHeld fl (shown h ns s st) L = takeHeld L s st0
  | [], _ => rfl
  | n :: L, hL => by
    have ih := pickHeld_shown h fl s st0 hfl ns st nd H L
      (fun k hk => hL k (List.mem_cons_of_mem n hk))
    show (if heldFlag n fl then
        (findSent n (shown h ns s st)).bind
          (fun p => (pickHeld fl (shown h ns s st) L).map (fun ys => p.1 :: ys))
      else none) =
      (if !holdsA s n && aliceSends toBob s n then none
        else (heldKey n st0).bind (fun a => (takeHeld L s st0).map (fun ys => outOf a :: ys)))
    rw [ih, findSent_shown h s st0 ns st nd H n (hL n List.mem_cons_self), hfl n]
    by_cases hr : (!holdsA s n && aliceSends toBob s n) = true
    · rw [ite_eq_left hr, ite_eq_left hr]
      cases heldKey n st0 <;> rfl
    · rw [ite_eq_right hr, ite_eq_right hr]
      cases heldKey n st0 <;> rfl

/-- After the label and the supply of all candidates, reading the log by the sender's copy gives
the same payoff as taking the keys by the state before the label. -/
theorem markHeld_real (h : BitVec d → BitVec v) (NS : List Nat) (nd : NS.Nodup) (t : Nat)
    (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (hI : Inv st) :
    markLeaf h (sealLeafs h NS (zeros d NS.length) (payLeaf (readHeld NS t sel G R))) e s air
        lost g st hist =
      heldLeaf NS t sel G R e s air lost g st hist := by
  show sealLeafs h NS (zeros d NS.length) (payLeaf (readHeld NS t sel G R)) e s air lost g
    (stepCheck h 0 (0, 0) st).2 (note hist (opened h 0 (0, 0) st)) = _
  rw [sealLeafs_log]
  have lg : (strip (stepCheck h 0 (0, 0) st).2).log =
      .inr (.checked 0 (0, 0) (stepCheck h 0 (0, 0) st).1) :: (strip st).log := rfl
  rw [lg]
  unfold readHeld
  rw [below_sent, handed_sent]
  show (if OkSel NS t (sel (strip st).log) then
      feed (pickHeld (flags (st.log.map stripEv))
        ((shown h NS s (stepCheck h 0 (0, 0) st).2).reverse ++ []).reverse
        (sel (strip st).log)) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * _ =
    (if OkSel NS t (sel (strip st).log) then
      feed (takeHeld (sel (strip st).log) s st) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * _
  rw [List.append_nil, List.reverse_reverse, flags_strip]
  by_cases ok : OkSel NS t (sel (strip st).log)
  · rw [pickHeld_shown h (flags st.log) s st (fun n => heldFlag_inv n st hI) NS
      (stepCheck h 0 (0, 0) st).2 nd (fun n _ => heldKey_stepCheck h 0 n (0, 0) st)
      (sel (strip st).log) ok.2.2]
  · rw [ite_eq_right ok, ite_eq_right ok]

/-- In the ideal world the supply records are read as keys exactly when the sender has the keys
according to the state, and the keys read are the strings at the places of the chosen numbers. -/
theorem pickHeld_shownI (h : BitVec d → BitVec v) (fl : List (Bool × Bool)) (s : Sys)
    (st0 : State d v w c m) (hfl : ∀ n, heldFlag n fl = (heldKey n st0).isSome)
    (ns : List Nat) (ys : List (BitVec d)) (st : State d v w c m)
    (hl : ys.length = ns.length) (nd : ns.Nodup)
    (H : ∀ k, k ∈ ns → heldKey k st = heldKey k st0) :
    ∀ (L : List Nat), (∀ n, n ∈ L → n ∈ ns) →
      pickHeld fl (shownI h ns ys s st) L =
        (takeHeld L s st0).map (fun _ => L.map (valOf ns ys))
  | [], _ => rfl
  | n :: L, hL => by
    have ih := pickHeld_shownI h fl s st0 hfl ns ys st hl nd H L
      (fun k hk => hL k (List.mem_cons_of_mem n hk))
    show (if heldFlag n fl then
        (findSent n (shownI h ns ys s st)).bind
          (fun p => (pickHeld fl (shownI h ns ys s st) L).map (fun zs => p.1 :: zs))
      else none) =
      (if !holdsA s n && aliceSends toBob s n then none
        else (heldKey n st0).bind
          (fun a => (takeHeld L s st0).map (fun zs => outOf a :: zs))).map
        (fun _ => valOf ns ys n :: L.map (valOf ns ys))
    rw [ih, findSent_shownI h s st0 ns ys st hl nd H n (hL n List.mem_cons_self), hfl n]
    by_cases hr : (!holdsA s n && aliceSends toBob s n) = true
    · rw [ite_eq_left hr, ite_eq_left hr]
      cases heldKey n st0 <;> rfl
    · rw [ite_eq_right hr, ite_eq_right hr]
      cases heldKey n st0 <;> cases takeHeld L s st0 <;> rfl

theorem markHeld_ideal (h : BitVec d → BitVec v) (NS : List Nat) (nd : NS.Nodup) (t : Nat)
    (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (hI : Inv st) (ys : List (BitVec d)) (hl : ys.length = NS.length) :
    markLeaf h (swapLeafs h NS ys (payLeaf (readHeld NS t sel G R))) e s air lost g st hist =
      (if OkSel NS t (sel (strip st).log) then
        feed ((takeHeld (sel (strip st).log) s st).map
            (fun _ => (sel (strip st).log).map (valOf NS ys)))
          (G (strip st).log) (R (strip st).log)
      else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  show swapLeafs h NS ys (payLeaf (readHeld NS t sel G R)) e s air lost g
    (stepCheck h 0 (0, 0) st).2 (note hist (opened h 0 (0, 0) st)) = _
  rw [swapLeafs_log]
  have lg : (strip (stepCheck h 0 (0, 0) st).2).log =
      .inr (.checked 0 (0, 0) (stepCheck h 0 (0, 0) st).1) :: (strip st).log := rfl
  rw [lg]
  unfold readHeld
  rw [below_sent, handed_sent]
  show (if OkSel NS t (sel (strip st).log) then
      feed (pickHeld (flags (st.log.map stripEv))
        ((shownI h NS ys s (stepCheck h 0 (0, 0) st).2).reverse ++ []).reverse
        (sel (strip st).log)) (G (strip st).log) (R (strip st).log)
    else R (strip st).log) * _ = _
  rw [List.append_nil, List.reverse_reverse, flags_strip]
  by_cases ok : OkSel NS t (sel (strip st).log)
  · rw [pickHeld_shownI h (flags st.log) s st (fun n => heldFlag_inv n st hI) NS ys
      (stepCheck h 0 (0, 0) st).2 hl nd (fun n _ => heldKey_stepCheck h 0 n (0, 0) st)
      (sel (strip st).log) ok.2.2]
  · rw [ite_eq_right ok, ite_eq_right ok]

theorem markHeld_ideal_sum (h : BitVec d → BitVec v) (NS : List Nat) (nd : NS.Nodup)
    (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (hI : Inv st) :
    cellsSum (fun _ : Nat => words d) NS (fun ys =>
        markLeaf h (swapLeafs h NS ys (payLeaf (readHeld NS t sel G R))) e s air lost g st
          hist) =
      (if OkSel NS t (sel (strip st).log) then
        feed (takeHeld (sel (strip st).log) s st)
          (fun _ => cellsSum (fun _ : Nat => words d) NS
            (fun ys => G (strip st).log ((sel (strip st).log).map (valOf NS ys))))
          (cellsSize (fun _ : Nat => words d) NS * R (strip st).log)
      else cellsSize (fun _ : Nat => words d) NS * R (strip st).log) *
        (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  refine (cellsSum_len _ NS (fun ys hl =>
    markHeld_ideal h NS nd t sel G R e s air lost g st hist hI ys hl)).trans ?_
  by_cases ok : OkSel NS t (sel (strip st).log)
  · rw [ite_eq_left ok]
    have inner : ∀ ys : List (BitVec d),
        (if OkSel NS t (sel (strip st).log) then
          feed ((takeHeld (sel (strip st).log) s st).map
              (fun _ => (sel (strip st).log).map (valOf NS ys)))
            (G (strip st).log) (R (strip st).log)
        else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e =
          feed ((takeHeld (sel (strip st).log) s st).map
              (fun _ => (sel (strip st).log).map (valOf NS ys)))
            (G (strip st).log) (R (strip st).log) *
            (veilSize (((d + v) + c) + (w + w)) w m)^e := fun ys => by rw [ite_eq_left ok]
    rw [cellsSum_congr _ NS inner]
    cases takeHeld (sel (strip st).log) s st with
    | none =>
      show cellsSum (fun _ : Nat => words d) NS (fun _ => R (strip st).log * _) = _
      rw [Confirm.Loss.cellsSum_const]
      exact (Nat.mul_assoc _ _ _).symm
    | some zs =>
      show cellsSum (fun _ : Nat => words d) NS (fun ys =>
        G (strip st).log ((sel (strip st).log).map (valOf NS ys)) * _) = _
      rw [Confirm.Loss.cellsSum_scale]
      rfl
  · rw [ite_eq_right ok]
    have inner : ∀ ys : List (BitVec d),
        (if OkSel NS t (sel (strip st).log) then
          feed ((takeHeld (sel (strip st).log) s st).map
              (fun _ => (sel (strip st).log).map (valOf NS ys)))
            (G (strip st).log) (R (strip st).log)
        else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e =
          R (strip st).log * (veilSize (((d + v) + c) + (w + w)) w m)^e :=
      fun ys => by rw [ite_eq_right ok]
    rw [cellsSum_congr _ NS inner, Confirm.Loss.cellsSum_const]
    exact (Nat.mul_assoc _ _ _).symm

end Held

/-! ## Two-stage game with keys by the sender's copy -/

section Game

variable {K KD : Type} {d v w c m : Nat}

/-- The two-stage game with the leaf `heldLeaf` is the two-stage game `Stage.realCount` whose
second stage reads the log (`readHeld`). The conditions are as in `Chain.real_chain`. -/
theorem realHeld (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (NS : List Nat) (nd : NS.Nodup) (t : Nat) (sel : List (Event d v w c m) → List Nat)
    (G : List (Event d v w c m) → List (BitVec d) → Nat) (R : List (Event d v w c m) → Nat)
    (N : Nat) (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (sk : SkipsFrom codes.length P) :
    realCount dkeys dhash keys hash codes NS codes.length (readHeld NS t sel G R) N C p
        (thenMark P) =
      chainCount dkeys dhash keys hash codes NS (fun _ => heldLeaf NS t sel G R) N C p P := by
  unfold realCount chainCount stageSum
  refine mass_congr _ (fun kd => ?_)
  refine mass_congr _ (fun k => ?_)
  refine cellsSum_congr _ _ (fun pool => ?_)
  rw [veilG_thenSends hash (dhash kd) k NS (zeros d NS.length) (by simp [zeros]) codes
    (thenMark P) (fun i hi => thenMark_skips i P (sk i hi)), veilG_thenMark]
  exact veilG_inv hash (dhash kd) codes Inv (inv_send (dhash kd)) (inv_check (dhash kd))
    inv_grow _ _ _
    (fun e s air lost g st hist hI =>
      markHeld_real (dhash kd) NS nd t sel G R e s air lost g st hist hI)
    k P _ _ _ _ _ _ _ _ _ inv_start

/-- The second stage on ideally supplied keys taken by the sender's copy: like `Chain.ideal_tilt`,
for the payoff `readHeld`. -/
theorem idealHeld_tilt (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (NS : List Nat) (nd : NS.Nodup) (t u : Nat) (hNS : NS.length = t + u)
    (sel : List (Event d v w c m) → List Nat) (ns0 : List Nat) (h0 : ns0.length = t)
    (G0 G1 : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) (N : Nat) (C : KD → Nat → Cont K d v w c m) (p : Nat)
    {e r q : Nat} (P : VPlan d v w c m e r q) (W E : Nat)
    (hG : ∀ ℓ, W * cellsSum (fun _ : Nat => words d) ns0 (G0 ℓ) ≤
      W * cellsSum (fun _ : Nat => words d) ns0 (G1 ℓ) + E) :
    W * idealCount dkeys dhash keys hash codes NS codes.length (readHeld NS t sel G0 R) N C p
        (thenMark P) ≤
      W * idealCount dkeys dhash keys hash codes NS codes.length (readHeld NS t sel G1 R) N C
          p (thenMark P) +
        dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
          ((2^d)^u * E * (veilSize (((d + v) + c) + (w + w)) w m)^e))) := by
  rw [ideal_form, ideal_form]
  refine mass_affine dkeys W W _ _ _ (fun kd => ?_)
  refine mass_affine keys W W _ _ _ (fun k => ?_)
  refine Retry.Await.cells_affine (mconc w) (start p) W W _ _ _ (fun pool => ?_)
  refine veilG_tilt hash (dhash kd) codes Inv (inv_send (dhash kd)) (inv_check (dhash kd))
    inv_grow W ((2^d)^u * E) _ _ _ (fun e s air lost g st hist hI => ?_) k P _ _ _ _ _ _ _ _ _
    inv_start
  show W * cellsSum (fun _ : Nat => words d) NS (fun ys =>
      markLeaf (dhash kd) (swapLeafs (dhash kd) NS ys (payLeaf (readHeld NS t sel G0 R)))
        e s air lost g st hist) ≤
    W * cellsSum (fun _ : Nat => words d) NS (fun ys =>
      markLeaf (dhash kd) (swapLeafs (dhash kd) NS ys (payLeaf (readHeld NS t sel G1 R)))
        e s air lost g st hist) + _
  rw [markHeld_ideal_sum (dhash kd) NS nd t sel G0 R e s air lost g st hist hI,
    markHeld_ideal_sum (dhash kd) NS nd t sel G1 R e s air lost g st hist hI]
  by_cases ok : OkSel NS t (sel (strip st).log)
  · rw [ite_eq_left ok, ite_eq_left ok]
    cases takeHeld (sel (strip st).log) s st with
    | none => exact Nat.le_add_right _ _
    | some zs =>
      show W * (cellsSum (fun _ : Nat => words d) NS (fun ys =>
          G0 (strip st).log ((sel (strip st).log).map (valOf NS ys))) * _) ≤
        W * (cellsSum (fun _ : Nat => words d) NS (fun ys =>
          G1 (strip st).log ((sel (strip st).log).map (valOf NS ys))) * _) +
          (2^d)^u * E * _
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
      refine Nat.mul_le_mul_right _ ?_
      have same := cellsSum_same (d := d) (sel (strip st).log) ns0 (ok.2.1.trans h0.symm)
      have p0 := pick_uniform NS (sel (strip st).log) (G0 (strip st).log) ok.1 ok.2.2
      have p1 := pick_uniform NS (sel (strip st).log) (G1 (strip st).log) ok.1 ok.2.2
      rw [ok.2.1, hNS, Nat.pow_add, same] at p0 p1
      exact pick_tilt ((2^d)^t) ((2^d)^u) W _ _ _ _ E (Nat.pow_pos (Nat.two_pow_pos d)) p0 p1
        (hG (strip st).log)
  · rw [ite_eq_right ok, ite_eq_right ok]
    exact Nat.le_add_right _ _

end Game

section Core

variable {s w m : Nat}

/-- Core of the theorem about two stages with keys by the sender's copy: like `Chain.chain_core`,
but the leaf is `heldLeaf`, that is, the payoff `G0` or `G1` receives the pad parts of the named
pieces also when the receiver has used up his copies. Which of the receiver's copies are in place
is visible from the log; the payoff may take this into account itself. -/
theorem held_core (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (NS : List Nat) (nd : NS.Nodup) (t u : Nat)
    (hNS : NS.length = t + u) (sel : Log s w m → List Nat) (ns0 : List Nat)
    (h0 : ns0.length = t) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes1.length P)
    (G0 G1 : Log s w m → List (BitVec (8 * (s+1))) → Nat) (R : Log s w m → Nat) (N : Nat)
    (g0 : ∀ ℓ ys, G0 ℓ ys ≤ N) (g1 : ∀ ℓ ys, G1 ℓ ys ≤ N) (hR : ∀ ℓ, R ℓ ≤ N)
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) (E : Nat)
    (hG : ∀ ℓ, 2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns0 (G0 ℓ) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns0 (G1 ℓ) + E) :
    2^(w+1) * ((2^(8 * (s+1)))^NS.length *
        chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
          (Toeplitz.hash (w+1)) codes0 NS (fun _ => heldLeaf NS t sel G0 R) N C0 p P) ≤
      2^(w+1) * ((2^(8 * (s+1)))^NS.length *
          chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
            (Toeplitz.hash (w+1)) codes1 NS (fun _ => heldLeaf NS t sel G1 R) N C1 p P) +
        (2 * ((19 * r + 3 * q) * ((2^(8 * (s+1)))^NS.length * (N * stageTotal s w m p e))) +
          (2^(8 * (s+1)))^u * E * stageTotal s w m p e) := by
  have sk0 : SkipsFrom codes0.length P := by
    rw [hlen]
    exact sk
  have nb : ∀ (_ : List Bool) (_ : Nat), Bounded 1
      (noCont (K := List Bool) (d := 8 * (s+1)) (v := w+1) (w := w+1) (c := w+1) (m := m)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have second := idealHeld_tilt (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 NS nd t u hNS sel ns0 h0 G0 G1 R N
    (fun _ _ => noCont) p P (2^(w+1)) E hG
  have eD : (pubDataKeys s (w+1)).length * ((pubKeys s (w+1) w (w+1)).length *
      (cellsSize (mconc (w+1)) (start p) * ((2^(8 * (s+1)))^u * E *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))) =
      (2^(8 * (s+1)))^u * E * stageTotal s w m p e := by
    unfold stageTotal
    ac_rfl
  rw [eD] at second
  have ts := two_stage codes0 codes1 hlen NS p (thenMark P) (thenMark_incomplete P inc)
    (fun i hi => thenMark_skips i P (sk i hi)) (readHeld NS t sel G0 R)
    (readHeld NS t sel G1 R) N (readHeld_le NS t sel G0 R N g0 hR)
    (readHeld_le NS t sel G1 R N g1 hR)
    C0 (fun _ _ => noCont) (fun _ _ => noCont) C1 b0 nb nb b1
    ((2^(8 * (s+1)))^u * E * stageTotal s w m p e) second
  have r0 := realHeld (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
    (Toeplitz.hash (w+1)) codes0 NS nd t sel G0 R N C0 p P sk0
  rw [hlen] at r0
  have r1 := realHeld (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
    (Toeplitz.hash (w+1)) codes1 NS nd t sel G1 R N C1 p P sk
  rw [r0, r1] at ts
  exact ts

end Core

/-! ## The secret and the receipt are uniform together -/

section Bits

/-- Addition modulo two with a given list permutes the lists of the same length. -/
theorem lists_xor : ∀ (k : Nat) (u : List Bool), u.length = k → ∀ (g : List Bool → Nat),
    mass (Toeplitz.lists k) (fun y => g (Toeplitz.xorL u y)) = mass (Toeplitz.lists k) g
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => nomatch h
  | _+1, [], h, _ => nomatch h
  | k+1, a :: u, h, g => by
    rw [Toeplitz.lists_split, Toeplitz.lists_split]
    show mass (Toeplitz.lists k) (fun y =>
      g ((a ^^ false) :: Toeplitz.xorL u y) + g ((a ^^ true) :: Toeplitz.xorL u y)) = _
    rw [lists_xor k u (Nat.succ.inj h) (fun z => g ((a ^^ false) :: z) + g ((a ^^ true) :: z))]
    refine mass_congr _ (fun z => ?_)
    cases a
    · rfl
    · exact Nat.add_comm _ _

theorem maskBE_take : ∀ (w n : Nat) (z : List Bool), w ≤ n →
    maskBE w (z.take n) = ((maskBE w z).1, (maskBE w z).2.take (n - w))
  | 0, _, _, _ => rfl
  | w+1, n, [], _ => by
    rw [List.take_nil]
    show ((0 : BitVec (w+1)), ([] : List Bool)) = (0, ([] : List Bool).take (n - (w+1)))
    rw [List.take_nil]
  | _+1, 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | w+1, n+1, b :: z, h => by
    show (BitVec.cons b (maskBE w (z.take n)).1, (maskBE w (z.take n)).2) = _
    rw [maskBE_take w n z (Nat.le_of_succ_le_succ h), Nat.succ_sub_succ]
    rfl

/-- The pool of masks reads only the first `p · w` bits. -/
theorem poolBE_take (w : Nat) : ∀ (p n : Nat) (z : List Bool), p * w ≤ n →
    poolBE w p (z.take n) = poolBE w p z
  | 0, _, _, _ => rfl
  | p+1, n, z, h => by
    have hw : w ≤ n := Nat.le_trans (Nat.le_mul_of_pos_left w (Nat.succ_pos p)) h
    have hp : p * w ≤ n - w := by
      rw [Nat.succ_mul] at h
      omega
    show (some (maskBE w (z.take n)).1, some (maskBE w (z.take n)).1) ::
      poolBE w p (maskBE w (z.take n)).2 = _
    rw [maskBE_take w n z hw]
    show (some (maskBE w z).1, some (maskBE w z).1) ::
      poolBE w p ((maskBE w z).2.take (n - w)) = _
    rw [poolBE_take w p (n - w) (maskBE w z).2 hp]
    rfl

/-- The bench layout on a list of bits: the sum over lists of length
`a + 1 + b + 1 + p·w + rest` of a function of the data-tag hash key, the round hash key, and the
masks is `2^(rest + 2)` sums over secrets. This is `Transfer.cut_uniform_bench` before the
passage from keys to bits. -/
theorem cut_lists (w a b p rest : Nat) (F : List Bool → List Bool → List (MCell w) → Nat) :
    mass (Toeplitz.lists (a + (1 + (b + (1 + (p * w + rest))))))
        (fun l => F (l.take a) (((l.drop a).drop 1).take b)
          (poolBE w p ((((l.drop a).drop 1).drop b).drop 1))) =
      2^(rest + 2) * mass (Toeplitz.lists a) (fun kd => mass (Toeplitz.lists b) (fun k =>
        cellsSum (mconc w) (start p) (fun pool => F kd k pool))) := by
  rw [lists_take a (1 + (b + (1 + (p * w + rest))))
      (fun x y => F x ((y.drop 1).take b) (poolBE w p (((y.drop 1).drop b).drop 1))),
    ← mass_scale_left]
  refine mass_congr _ (fun x => ?_)
  rw [lists_skip (b + (1 + (p * w + rest)))
      (fun z => F x (z.take b) (poolBE w p ((z.drop b).drop 1))),
    lists_take b (1 + (p * w + rest)) (fun k z => F x k (poolBE w p (z.drop 1))),
    ← mass_scale_left, ← mass_scale_left]
  refine mass_congr _ (fun k => ?_)
  rw [lists_skip (p * w + rest) (fun u => F x k (poolBE w p u)),
    lists_poolBE w rest p (fun pool => F x k pool), Nat.pow_add,
    show (2 : Nat)^2 = 2 * 2 from rfl]
  ac_rfl

/-- The bench layout reads only the first `a + 1 + b + 1 + p·w + rest` bits. -/
theorem cut_prefix (w a b p rest : Nat) (l : List Bool) :
    (l.take (a + (1 + (b + (1 + (p * w + rest)))))).take a = l.take a ∧
    (((l.take (a + (1 + (b + (1 + (p * w + rest)))))).drop a).drop 1).take b =
      ((l.drop a).drop 1).take b ∧
    poolBE w p (((((l.take (a + (1 + (b + (1 + (p * w + rest)))))).drop a).drop 1).drop b).drop
        1) = poolBE w p ((((l.drop a).drop 1).drop b).drop 1) := by
  generalize hpw : p * w = pw
  have e1 : a + (1 + (b + (1 + (pw + rest)))) - a = 1 + (b + (1 + (pw + rest))) := by omega
  have e2 : 1 + (b + (1 + (pw + rest))) - 1 = b + (1 + (pw + rest)) := by omega
  have e3 : b + (1 + (pw + rest)) - b = 1 + (pw + rest) := by omega
  have e4 : 1 + (pw + rest) - 1 = pw + rest := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.take_take, Nat.min_eq_left (by omega)]
  · rw [List.drop_take, e1, List.drop_take, e2, List.take_take, Nat.min_eq_left (by omega)]
  · rw [List.drop_take, e1, List.drop_take, e2, List.drop_take, e3, List.drop_take, e4]
    exact poolBE_take w p (pw + rest) _ (by rw [hpw]; exact Nat.le_add_right _ _)

end Bits

section Joint

variable {d w : Nat}

/-- The slicing of the secret and the receipt are uniform together. The slicing `cutD`, `cutK`,
`cutP` and the function `rho` of the same keys are such that each pair "secret, value of `κ`
bits" is obtained from the same number `cnt` of tuples of keys. Then the sum over tuples of keys
of any function of the secret and of the value `rho` is `cnt` sums over secrets and over lists of
`κ` bits: the value `rho` does not depend on the secret and is uniform. -/
def UniformR (ns : List Nat) (a b p κ : Nat) (cutD cutK : List (BitVec d) → List Bool)
    (cutP : List (BitVec d) → List (MCell w)) (rho : List (BitVec d) → List Bool)
    (cnt : Nat) : Prop :=
  ∀ F : List Bool → List Bool → List (MCell w) → List Bool → Nat,
    cellsSum (fun _ : Nat => words d) ns (fun ys => F (cutD ys) (cutK ys) (cutP ys) (rho ys)) =
      cnt * mass (Toeplitz.lists κ) (fun z => mass (Toeplitz.lists a) (fun kd =>
        mass (Toeplitz.lists b) (fun k =>
          cellsSum (mconc w) (start p) (fun pool => F kd k pool z))))

/-- The bench layout together with the receipt is uniform. The bits of the keys go in the order of
the bench: the secret by the layout `Transfer.cut_uniform_bench`, then `rest` bits, then `κ`
bits. The receipt `Ticket.maskedRho` is any function of all bits except the last `κ`, added
modulo two to the last `κ` bits. Each pair "secret, value of the receipt" is obtained from exactly
`2^(rest + 2)` tuples of keys: the last bits are a one-time mask, and they do not enter the
secret. -/
theorem cut_uniformR (ns : List Nat) (a b p rest κ : Nat)
    (fit : ns.length * d = (a + (1 + (b + (1 + (p * w + rest))))) + κ)
    (F : List Bool → List Bool) (hF : ∀ x, (F x).length = κ) :
    UniformR ns a b p κ (cutDB (d := d) a) (cutKB a b) (cutPB (w := w) a b p)
      (maskedRho (a + (1 + (b + (1 + (p * w + rest))))) F) (2^(rest + 2)) := by
  intro Φ
  show cellsSum (fun _ : Nat => words d) ns (fun ys =>
    (fun l => Φ (l.take a) (((l.drop a).drop 1).take b)
      (poolBE w p ((((l.drop a).drop 1).drop b).drop 1))
      (Toeplitz.xorL (F (l.take (a + (1 + (b + (1 + (p * w + rest)))))))
        (l.drop (a + (1 + (b + (1 + (p * w + rest)))))))) (bitsBE ys)) = _
  rw [keys_bitsBE ns (fun l => Φ (l.take a) (((l.drop a).drop 1).take b)
      (poolBE w p ((((l.drop a).drop 1).drop b).drop 1))
      (Toeplitz.xorL (F (l.take (a + (1 + (b + (1 + (p * w + rest)))))))
        (l.drop (a + (1 + (b + (1 + (p * w + rest)))))))), fit]
  have e : ∀ l : List Bool, Φ (l.take a) (((l.drop a).drop 1).take b)
      (poolBE w p ((((l.drop a).drop 1).drop b).drop 1))
      (Toeplitz.xorL (F (l.take (a + (1 + (b + (1 + (p * w + rest)))))))
        (l.drop (a + (1 + (b + (1 + (p * w + rest))))))) =
      (fun x y => Φ (x.take a) (((x.drop a).drop 1).take b)
        (poolBE w p ((((x.drop a).drop 1).drop b).drop 1)) (Toeplitz.xorL (F x) y))
        (l.take (a + (1 + (b + (1 + (p * w + rest))))))
        (l.drop (a + (1 + (b + (1 + (p * w + rest)))))) := fun l => by
    have pre := cut_prefix w a b p rest l
    show _ = Φ ((l.take (a + (1 + (b + (1 + (p * w + rest)))))).take a)
      ((((l.take (a + (1 + (b + (1 + (p * w + rest)))))).drop a).drop 1).take b)
      (poolBE w p (((((l.take (a + (1 + (b + (1 + (p * w + rest)))))).drop a).drop 1).drop
        b).drop 1)) _
    rw [pre.1, pre.2.1, pre.2.2]
  rw [mass_congr _ e,
    lists_take (a + (1 + (b + (1 + (p * w + rest))))) κ
      (fun x y => Φ (x.take a) (((x.drop a).drop 1).take b)
        (poolBE w p ((((x.drop a).drop 1).drop b).drop 1)) (Toeplitz.xorL (F x) y)),
    mass_congr _ (fun x => lists_xor κ (F x) (hF x)
      (fun z => Φ (x.take a) (((x.drop a).drop 1).take b)
        (poolBE w p ((((x.drop a).drop 1).drop b).drop 1)) z)),
    mass_swap,
    mass_congr _ (fun z => cut_lists w a b p rest (fun kd k pool => Φ kd k pool z)),
    mass_scale_left]

/-- The number of tuples of keys equals `cnt` times the number of values of the receipt times the
number of secrets. -/
theorem uniformR_size (ns : List Nat) (a b p κ : Nat) (cutD cutK : List (BitVec d) → List Bool)
    (cutP : List (BitVec d) → List (MCell w)) (rho : List (BitVec d) → List Bool) (cnt : Nat)
    (U : UniformR ns a b p κ cutD cutK cutP rho cnt) :
    (2^d)^ns.length = cnt * (2^κ * ((Toeplitz.lists a).length * ((Toeplitz.lists b).length *
      cellsSize (mconc w) (start p)))) := by
  have e := U (fun _ _ _ _ => 1)
  rw [Confirm.Loss.cellsSum_const, texts_size, Nat.mul_one] at e
  rw [e]
  have i3 : ∀ (_ : List Bool) (_ : List Bool), cellsSum (mconc w) (start p) (fun _ => 1) =
      cellsSize (mconc w) (start p) := fun _ _ => by
    rw [Confirm.Loss.cellsSum_const, Nat.mul_one]
  rw [mass_congr _ (fun z => mass_congr _ (fun kd => mass_congr _ (fun k => i3 kd k))),
    mass_congr _ (fun z => mass_congr _ (fun kd => mass_const _ _)),
    mass_congr _ (fun z => mass_const _ _), mass_const, Toeplitz.lists_length]

end Joint

/-! ## Payoff of the second stage: ticket, receipt, next session -/

section Pay

variable {Λ : Type} {d : Nat}

/-- Payoff of the second stage at a rollover. `rho ℓ ys` is the receipt: a function of the log of
the first session and of the pad parts of the named pieces from the sender's copies. `gs ℓ` are
the values that the adversary names by the log before the receipt is issued. If one of them
equals the receipt, the sender would have started the next session before the receiver finished
this one; the sequential game does not express such a move, and the payoff is then any `H`.
Otherwise, if by the log the receiver opened the ticket and his copies of the named pieces are
in place (`seen`), the payoff is `S`: the next session. Otherwise it is `R` of the log: there is
no rollover. -/
def rollPay (seen : Λ → Bool) (rho : Λ → List (BitVec d) → List Bool)
    (gs : Λ → List (List Bool)) (H S : Λ → List (BitVec d) → Nat) (R : Λ → Nat) :
    Λ → List (BitVec d) → Nat :=
  fun ℓ ys => if rho ℓ ys ∈ gs ℓ then H ℓ ys else if seen ℓ = true then S ℓ ys else R ℓ

theorem rollPay_le (seen : Λ → Bool) (rho : Λ → List (BitVec d) → List Bool)
    (gs : Λ → List (List Bool)) (H S : Λ → List (BitVec d) → Nat) (R : Λ → Nat) (N : Nat)
    (hH : ∀ ℓ ys, H ℓ ys ≤ N) (hS : ∀ ℓ ys, S ℓ ys ≤ N) (hR : ∀ ℓ, R ℓ ≤ N) (ℓ : Λ)
    (ys : List (BitVec d)) : rollPay seen rho gs H S R ℓ ys ≤ N := by
  unfold rollPay
  split
  · exact hH ℓ ys
  · split
    · exact hS ℓ ys
    · exact hR ℓ

theorem roll_arith (W A B x0 x1 N I ac E : Nat) (h1 : A ≤ x0 + N * I) (h2 : x1 ≤ B + N * I)
    (h3 : W * x0 ≤ W * x1 + E) (h4 : I ≤ ac) : W * A ≤ W * B + (E + 2 * (W * (N * ac))) := by
  have m1 := Nat.mul_le_mul_left W h1
  have m2 := Nat.mul_le_mul_left W h2
  have t : W * (N * I) ≤ W * (N * ac) := Nat.mul_le_mul_left W (Nat.mul_le_mul_left N h4)
  rw [Nat.mul_add] at m1 m2
  omega

/-- Bound for the payoff `rollPay` on uniform keys. If the next session has a bound (`hS`), the
receipt takes each value on at most `cap` tuples of keys (`bal`), and the adversary names at most
`a` values, then the sum of the payoffs of the first world, multiplied by `W`, is at most the
same for the second world plus the bound of the next session and twice the number of tuples on
which the adversary guessed, multiplied by `W · N`. -/
theorem rollPay_tilt (ns : List Nat) (seen : Λ → Bool)
    (rho : Λ → List (BitVec d) → List Bool) (gs : Λ → List (List Bool))
    (H0 H1 S0 S1 : Λ → List (BitVec d) → Nat) (R : Λ → Nat) (N a cap W E : Nat)
    (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (bal : ∀ ℓ g, cellsSum (fun _ : Nat => words d) ns
      (fun ys => if rho ℓ ys = g then 1 else 0) ≤ cap)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (s1 : ∀ ℓ ys, S1 ℓ ys ≤ N) (hR : ∀ ℓ, R ℓ ≤ N)
    (hS : ∀ ℓ, W * cellsSum (fun _ : Nat => words d) ns (S0 ℓ) ≤
      W * cellsSum (fun _ : Nat => words d) ns (S1 ℓ) + E) (ℓ : Λ) :
    W * cellsSum (fun _ : Nat => words d) ns (rollPay seen rho gs H0 S0 R ℓ) ≤
      W * cellsSum (fun _ : Nat => words d) ns (rollPay seen rho gs H1 S1 R ℓ) +
        (E + 2 * (W * (N * (a * cap)))) := by
  have hits : cellsSum (fun _ : Nat => words d) ns
      (fun ys => if rho ℓ ys ∈ gs ℓ then 1 else 0) ≤ a * cap :=
    Nat.le_trans (hit_uniform ns (rho ℓ) cap (bal ℓ) (gs ℓ)) (Nat.mul_le_mul_right cap (len ℓ))
  have up : cellsSum (fun _ : Nat => words d) ns (rollPay seen rho gs H0 S0 R ℓ) ≤
      cellsSum (fun _ : Nat => words d) ns
          (fun ys => if seen ℓ = true then S0 ℓ ys else R ℓ) +
        N * cellsSum (fun _ : Nat => words d) ns
          (fun ys => if rho ℓ ys ∈ gs ℓ then 1 else 0) := by
    rw [← Confirm.Loss.cellsSum_scale_left, ← Confirm.Loss.cellsSum_add]
    refine Confirm.Loss.cellsSum_mono _ _ (fun ys => ?_)
    show (if rho ℓ ys ∈ gs ℓ then H0 ℓ ys else if seen ℓ = true then S0 ℓ ys else R ℓ) ≤ _
    by_cases hit : rho ℓ ys ∈ gs ℓ
    · rw [ite_eq_left hit, ite_eq_left hit, Nat.mul_one]
      exact Nat.le_trans (h0 ℓ ys) (Nat.le_add_left _ _)
    · rw [ite_eq_right hit, ite_eq_right hit, Nat.mul_zero]
      exact Nat.le_refl _
  have dn : cellsSum (fun _ : Nat => words d) ns
        (fun ys => if seen ℓ = true then S1 ℓ ys else R ℓ) ≤
      cellsSum (fun _ : Nat => words d) ns (rollPay seen rho gs H1 S1 R ℓ) +
        N * cellsSum (fun _ : Nat => words d) ns
          (fun ys => if rho ℓ ys ∈ gs ℓ then 1 else 0) := by
    rw [← Confirm.Loss.cellsSum_scale_left, ← Confirm.Loss.cellsSum_add]
    refine Confirm.Loss.cellsSum_mono _ _ (fun ys => ?_)
    show _ ≤ (if rho ℓ ys ∈ gs ℓ then H1 ℓ ys else if seen ℓ = true then S1 ℓ ys else R ℓ) + _
    by_cases hit : rho ℓ ys ∈ gs ℓ
    · rw [ite_eq_left hit, ite_eq_left hit, Nat.mul_one]
      refine Nat.le_trans ?_ (Nat.le_add_left _ _)
      split
      · exact s1 ℓ ys
      · exact hR ℓ
    · rw [ite_eq_right hit, ite_eq_right hit, Nat.mul_zero]
      exact Nat.le_refl _
  have mid : W * cellsSum (fun _ : Nat => words d) ns
        (fun ys => if seen ℓ = true then S0 ℓ ys else R ℓ) ≤
      W * cellsSum (fun _ : Nat => words d) ns
        (fun ys => if seen ℓ = true then S1 ℓ ys else R ℓ) + E := by
    cases hs : seen ℓ with
    | false => exact Nat.le_add_right _ _
    | true => exact hS ℓ
  exact roll_arith W _ _ _ _ N _ (a * cap) E up dn mid hits

end Pay

/-! ## The game from a secret and its bound -/

section Secret

variable {s w : Nat}

/-- The game from the secret of a session of the profile: the count for a given data-tag hash
key, round hash key, and pool of shared masks. -/
abbrev FromSecret (w : Nat) : Type := List Bool → List Bool → List (MCell (w+1)) → Nat

/-- The sum of the counts of the game over all secrets of a session of the profile with `p` shared
masks. -/
def secSum (s w p : Nat) (Γ : FromSecret w) : Nat :=
  mass (pubDataKeys s (w+1)) (fun kd => mass (pubKeys s (w+1) w (w+1)) (fun k =>
    cellsSum (mconc (w+1)) (start p) (fun pool => Γ kd k pool)))

/-- The number of secrets of a session of the profile with `p` shared masks. -/
def secCount (s w p : Nat) : Nat :=
  (pubDataKeys s (w+1)).length * ((pubKeys s (w+1) w (w+1)).length *
    cellsSize (mconc (w+1)) (start p))

/-- Bound for a pair of games from a secret, one per world. The count of each game at each secret
is at most `N`, the number of its variants. The sum of the counts of the first game over all
secrets, multiplied by `2^(w+1)`, is at most the same for the second plus `β · N`, multiplied by
the number of secrets. As fractions: the fraction of "yes" in the first world is at most the
fraction in the second plus `β / 2^(w+1)`. -/
structure SecTilt (s w p : Nat) (Γ0 Γ1 : FromSecret w) (N β : Nat) : Prop where
  le0 : ∀ kd k pool, Γ0 kd k pool ≤ N
  le1 : ∀ kd k pool, Γ1 kd k pool ≤ N
  tilt : 2^(w+1) * secSum s w p Γ0 ≤ 2^(w+1) * secSum s w p Γ1 + β * (N * secCount s w p)

/-- The last session of the chain is the game `Carry.carryGame`: its bound `(19r + 3q) / 2^(w+1)`
(`Carry.toeplitz_carry`) in the form `SecTilt`. -/
theorem carry_sec {m : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    SecTilt s w p
      (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes0 M T
        (C0 kd) k p P pool)
      (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes1 M T
        (C1 kd) k p P pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q) := by
  refine ⟨fun kd k pool => carryGame_le _ _ _ _ _ _ (b0 kd) _ _ _ _,
    fun kd k pool => carryGame_le _ _ _ _ _ _ (b1 kd) _ _ _ _, ?_⟩
  have h := (toeplitz_carry codes0 codes1 same p P inc T M C0 C1 b0 b1).1
  have e : (19 * r + 3 * q) * (M * ((pubDataKeys s (w+1)).length *
      ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)))) =
      (19 * r + 3 * q) *
        (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
          secCount s w p) := by
    unfold secCount
    ac_rfl
  rw [e] at h
  exact h

/-- The next session from a sliced secret. The games from the secret `Γ0 z`, `Γ1 z` depend on the
value of the receipt `z`; the secret is sliced from the keys, and the receipt `rho` is a function
of the same keys. If the slicing and the receipt are uniform together (`UniformR`), and the pair
of games has a bound at every value of the receipt, then the sum over tuples of keys has the same
bound: that the strategy of the next session sees the receipt does not change the bound. -/
theorem cut_tilt (ns : List Nat) (p2 κ : Nat)
    (cutD cutK : List (BitVec (8 * (s+1))) → List Bool)
    (cutP : List (BitVec (8 * (s+1))) → List (MCell (w+1)))
    (rho : List (BitVec (8 * (s+1))) → List Bool) (cnt : Nat)
    (U : UniformR ns (tagKeyBits s w) (roundKeyBits s w) p2 κ cutD cutK cutP rho cnt)
    (Γ0 Γ1 : List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ z, SecTilt s w p2 (Γ0 z) (Γ1 z) N β) :
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns
        (fun ys => Γ0 (rho ys) (cutD ys) (cutK ys) (cutP ys)) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns
          (fun ys => Γ1 (rho ys) (cutD ys) (cutK ys) (cutP ys)) +
        β * (N * (2^(8 * (s+1)))^ns.length) := by
  have e0 : cellsSum (fun _ : Nat => words (8 * (s+1))) ns
        (fun ys => Γ0 (rho ys) (cutD ys) (cutK ys) (cutP ys)) =
      cnt * mass (Toeplitz.lists κ) (fun z => secSum s w p2 (Γ0 z)) :=
    U (fun kd k pool z => Γ0 z kd k pool)
  have e1 : cellsSum (fun _ : Nat => words (8 * (s+1))) ns
        (fun ys => Γ1 (rho ys) (cutD ys) (cutK ys) (cutP ys)) =
      cnt * mass (Toeplitz.lists κ) (fun z => secSum s w p2 (Γ1 z)) :=
    U (fun kd k pool z => Γ1 z kd k pool)
  have sz : (2^(8 * (s+1)))^ns.length = cnt * (2^κ * secCount s w p2) :=
    uniformR_size ns _ _ p2 κ cutD cutK cutP rho cnt U
  have af := mass_affine (Toeplitz.lists κ) (2^(w+1)) (2^(w+1))
    (β * (N * secCount s w p2)) (fun z => secSum s w p2 (Γ0 z))
    (fun z => secSum s w p2 (Γ1 z)) (fun z => (hΓ z).tilt)
  rw [Toeplitz.lists_length] at af
  have sc := scale_tilt cnt (2^(w+1)) _ _ _ af
  have eb : cnt * (2^κ * (β * (N * secCount s w p2))) =
      β * (N * (cnt * (2^κ * secCount s w p2))) := by ac_rfl
  rw [e0, e1, sz, ← eb]
  exact sc

end Secret

/-! ## Leaf of a session with a rollover, as the devices see it -/

section Leaf

variable {K KD : Type} {d v w c m : Nat}

/-- The pad parts of the pieces of the list from the sender's copies, in the order of the list;
in the place of a piece that the sender does not have, zero. -/
def heldPads (L : List Nat) (st : State d v w c m) : List (BitVec d) :=
  L.map (fun n => padOr (heldKey n st))

/-- The receiver's copies of all pieces of the list are in place: the receiver has the piece and
it is unused. -/
def rcvAll (L : List Nat) (st : State d v w c m) : Bool :=
  L.all (fun n => (rcvKey n st).isSome)

/-- Selection rule by the log: the `t` pieces with the smallest bench names among those whose keys
Alice's device holds unused (`Transfer.benchList`), if there are enough of them. This is
`Ticket.selTicket` without the condition about the ticket: whether the ticket is open is read by
the payoff (`seenLog`). -/
def selHeld (p N t : Nat) (log : List (Event d v w c m)) : List Nat :=
  if t ≤ (benchList p N log).length then (benchList p N log).take t else []

/-- By the log: the receiver accepted a packet under the piece under which Alice sealed the
control block, and his copies of all pieces named by the rule `selHeld` are in place. -/
def seenLog (p N t : Nat) (log : List (Event d v w c m)) : Bool :=
  ticketSeen N log && (selHeld p N t log).all (fun n => rcvFlag n (flags log))

theorem heldRule_key (p t : Nat) (s : Sys) (st : State d v w c m) (n : Nat)
    (hn : n ∈ heldRule p t s st) : holdsA s n = true ∧ (heldKey n st).isSome = true := by
  unfold heldRule at hn
  split at hn
  · have hk := (benchOrder_mem _ _ _ n (List.mem_of_mem_take hn)).2
    exact ⟨((Bool.and_eq_true _ _).mp hk).2, ((Bool.and_eq_true _ _).mp hk).1⟩
  · exact nomatch hn

/-- Under the pieces whose keys Alice's device holds unused, `takeHeld` always gives their pad
parts. -/
theorem takeHeld_pads (s : Sys) (st : State d v w c m) : ∀ L : List Nat,
    (∀ n, n ∈ L → holdsA s n = true ∧ (heldKey n st).isSome = true) →
    takeHeld L s st = some (heldPads L st)
  | [], _ => rfl
  | n :: L, hL => by
    have hn := hL n List.mem_cons_self
    have ih := takeHeld_pads s st L (fun k hk => hL k (List.mem_cons_of_mem _ hk))
    show (if (!holdsA s n && aliceSends toBob s n) = true then none
      else (heldKey n st).bind (fun a => (takeHeld L s st).map (fun ys => outOf a :: ys))) =
      some (padOr (heldKey n st) :: heldPads L st)
    rw [hn.1, ih]
    have hk := hn.2
    cases hx : heldKey n st with
    | none =>
      rw [hx] at hk
      exact Bool.noConfusion hk
    | some a => rfl

/-- Payoff of the leaf of a session with a rollover by ticket and receipt, as the devices see it.

Alice's device names the `t` pieces with the smallest bench names among those whose keys it
holds unused (`Ticket.heldRule`). If there are not enough of them, there is no rollover: the
payoff is `R` of the log. Otherwise the new secret and the receipt `rho` are computed from the
pad parts of these pieces (Alice's copies, `heldPads`).

* If one of the values `gs` named by the adversary by the log equals the receipt, the payoff is
  `H`. These are the leaves in which Alice's device could have opened the next session by the
  named value before the receiver issued the receipt; the leaves in which the receiver opened
  the ticket and the named value matched the receipt also fall here.
* Otherwise, if the receiver opened the control block (his history contains a text for which
  `ctl` holds) and his copies of all named pieces are in place (`rcvAll`), the payoff is `S`:
  the next session.
* Otherwise it is `R` of the log: there is no rollover. -/
def rollLeaf (ctl : BitVec d → Bool) (NS : List Nat) (p t : Nat)
    (rho : List (Event d v w c m) → List (BitVec d) → List Bool)
    (gs : List (Event d v w c m) → List (List Bool))
    (H S : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) : LeafPay d v w c m :=
  fun e s _ _ _ st hist =>
    (if OkSel NS t (heldRule p t s st) then
      (if rho (strip st).log (heldPads (heldRule p t s st) st) ∈ gs (strip st).log then
        H (strip st).log (heldPads (heldRule p t s st) st)
      else if (hist.any ctl && rcvAll (heldRule p t s st) st) = true then
        S (strip st).log (heldPads (heldRule p t s st) st)
      else R (strip st).log)
    else R (strip st).log) * (veilSize (((d + v) + c) + (w + w)) w m)^e

theorem rollLeaf_le (ctl : BitVec d → Bool) (NS : List Nat) (p t : Nat)
    (rho : List (Event d v w c m) → List (BitVec d) → List Bool)
    (gs : List (Event d v w c m) → List (List Bool))
    (H S : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) (N : Nat) (hH : ∀ ℓ ys, H ℓ ys ≤ N)
    (hS : ∀ ℓ ys, S ℓ ys ≤ N) (hR : ∀ ℓ, R ℓ ≤ N) (e : Nat) (s : Sys) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) :
    rollLeaf ctl NS p t rho gs H S R e s air lost g st hist ≤
      N * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  refine Nat.mul_le_mul_right _ ?_
  split
  · split
    · exact hH _ _
    · split
      · exact hS _ _
      · exact hR _
  · exact hR _

/-- In a leaf with the three properties `Ticket.All` and without forgery, the payoff with a rule
and conditions that read the log equals the payoff as the devices see it. -/
theorem leaf_eq_roll (ctl : BitVec d → Bool) (NS : List Nat) (p N R r t : Nat)
    (rho : List (Event d v w c m) → List (BitVec d) → List Bool)
    (gs : List (Event d v w c m) → List (List Bool))
    (H S : List (Event d v w c m) → List (BitVec d) → Nat)
    (Rf : List (Event d v w c m) → Nat) (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (hA : All p N R ctl r s st hist)
    (hb : st.bad = false) :
    heldLeaf NS t (selHeld p N t) (rollPay (seenLog p N t) rho gs H S Rf) Rf e s air lost g st
        hist =
      rollLeaf ctl NS p t rho gs H S Rf e s air lost g st hist := by
  have es : ticketSeen N (strip st).log = hist.any ctl := seen_eq N ctl st hist hA.2.1 hb
  have eb : benchList p N (strip st).log = deviceList p s st := benchList_eq p N R r s st hA.1
  have e1 : selHeld p N t (strip st).log = heldRule p t s st := by
    unfold selHeld heldRule
    rw [eb]
  have ef : flags (strip st).log = flags st.log := flags_strip st.log
  have fe : (fun n => rcvFlag n (flags st.log)) = (fun n => (rcvKey n st).isSome) :=
    funext (fun n => rcvFlag_inv n st hA.1.inv)
  have er : seenLog p N t (strip st).log = (hist.any ctl && rcvAll (heldRule p t s st) st) := by
    unfold seenLog rcvAll
    rw [es, e1, ef, fe]
  have ek : takeHeld (heldRule p t s st) s st = some (heldPads (heldRule p t s st) st) :=
    takeHeld_pads s st _ (fun n hn => heldRule_key p t s st n hn)
  show (if OkSel NS t (selHeld p N t (strip st).log) then
      feed (takeHeld (selHeld p N t (strip st).log) s st)
        (rollPay (seenLog p N t) rho gs H S Rf (strip st).log) (Rf (strip st).log)
    else Rf (strip st).log) * _ = _
  rw [e1, ek]
  show (if OkSel NS t (heldRule p t s st) then
      (if rho (strip st).log (heldPads (heldRule p t s st) st) ∈ gs (strip st).log then
        H (strip st).log (heldPads (heldRule p t s st) st)
      else if seenLog p N t (strip st).log = true then
        S (strip st).log (heldPads (heldRule p t s st) st)
      else Rf (strip st).log)
    else Rf (strip st).log) * _ = _
  rw [er]
  rfl

/-- The count of the game of a session with a strategy with labels does not change if, under the
provisos about forgery and divergence of copies, the leaf with a rule that reads the log is
replaced by the leaf as the devices see it. -/
theorem chainCount_roll (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (NS : List Nat) (p N R t : Nat) (hw : p + 2 * R ≤ 2^d) (tk : Nat → Bool)
    (ctl : BitVec d → Bool) (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    (A B : KD → LeafPay d v w c m)
    (rho : List (Event d v w c m) → List (BitVec d) → List Bool)
    (gs : List (Event d v w c m) → List (List Bool))
    (H S : List (Event d v w c m) → List (BitVec d) → Nat)
    (Rf : List (Event d v w c m) → Nat) (Nn : Nat) (C : KD → Nat → Cont K d v w c m)
    {e r q : Nat} (hr : r ≤ R) (P : VPlan d v w c m e r q) (res : Reserved N P) :
    chainCount dkeys dhash keys hash codes NS
        (fun kd => badLeaf (B kd) (splitLeaf (A kd)
          (heldLeaf NS t (selHeld p N t) (rollPay (seenLog p N t) rho gs H S Rf) Rf)))
        Nn C p (annotate N tk P) =
      chainCount dkeys dhash keys hash codes NS
        (fun kd => badLeaf (B kd) (splitLeaf (A kd) (rollLeaf ctl NS p t rho gs H S Rf))) Nn C
        p (annotate N tk P) := by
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
    rw [leaf_eq_roll ctl NS p N R r' t rho gs H S Rf e' s air lost g st hist hA hb]

end Leaf

/-! ## Provisos about forgery and divergence of copies on top of any pair of leaves -/

section Wrap

variable {s w m : Nat}

theorem wrap_arith (W Y0 Z0 X0 X1 Z1 Y1 N s0 s1 b0 b1 cc ks kb ST : Nat)
    (g0 : Y0 ≤ Z0 + N * b0) (f0 : Z0 ≤ X0 + N * s0)
    (core : W * X0 ≤ W * X1 + cc * (N * ST))
    (f1 : X1 ≤ Z1 + N * s1) (g1 : Z1 ≤ Y1 + N * b1)
    (hs0 : W * (N * s0) ≤ ks * (N * ST)) (hs1 : W * (N * s1) ≤ ks * (N * ST))
    (hb0 : W * b0 ≤ kb * ST) (hb1 : W * b1 ≤ kb * ST) :
    W * Y0 ≤ W * Y1 + (cc + 2 * ks + 2 * kb) * (N * ST) := by
  have m1 := Nat.mul_le_mul_left W g0
  have m2 := Nat.mul_le_mul_left W f0
  have m3 := Nat.mul_le_mul_left W f1
  have m4 := Nat.mul_le_mul_left W g1
  have n0 := Nat.mul_le_mul_left N hb0
  have n1 := Nat.mul_le_mul_left N hb1
  rw [Nat.mul_add] at m1 m2 m3 m4
  have c0 : W * (N * b0) = N * (W * b0) := Nat.mul_left_comm _ _ _
  have c1 : W * (N * b1) = N * (W * b1) := Nat.mul_left_comm _ _ _
  have c2 : N * (kb * ST) = kb * (N * ST) := Nat.mul_left_comm _ _ _
  have ex : (cc + 2 * ks + 2 * kb) * (N * ST) =
      cc * (N * ST) + (ks * (N * ST) + ks * (N * ST)) + (kb * (N * ST) + kb * (N * ST)) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.two_mul, Nat.add_mul, Nat.add_mul]
  rw [c0] at m1
  rw [c1] at m4
  rw [c2] at n0 n1
  rw [ex]
  omega

/-- Provisos on top of a pair of leaves. Suppose that for the leaves `L0`, `L1` the count of the
first world, multiplied by `2^(w+1)`, is at most the count of the second plus `cc` multiplied by
the number of all variants. Then for the leaves in which, under forgery of data, the payoff is
any bounded `B`, and under divergence of copies any bounded `A`, the same holds with an addition
of `2 · (5r + q)` (`Agree.toeplitz_agree`, one fraction per world) and `2 · (6r + q)`
(`Ticket.toeplitz_bad`). -/
theorem wrap_gap (codes0 codes1 : List (BitVec (8 * (s+1)))) (NS : List Nat) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (L0 L1 A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N cc : Nat)
    (l0 : ∀ kd e' sy air lost g st hist, L0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (l1 : ∀ kd e' sy air lost g st hist, L1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (core : 2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes0 NS L0 N C0 p P ≤
        2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
            (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 NS L1 N C1 p P +
          cc * (N * stageTotal s w m p e)) :
    2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
        (Toeplitz.hash (w+1)) codes0 NS
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd) (L0 kd))) N C0 p P ≤
      2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 NS
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd) (L1 kd))) N C1 p P +
        (cc + 2 * (5 * r + q) + 2 * (6 * r + q)) * (N * stageTotal s w m p e) := by
  have g0 := verdict_gap (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes0 NS badH
    (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd) (L0 kd)))
    (fun kd => splitLeaf (A0 kd) (L0 kd)) N C0 p P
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
        · exact l0 kd e sy air lost g st hist)
  have f0 := split_gap (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
    (Toeplitz.hash (w+1)) codes0 NS (fun kd => splitLeaf (A0 kd) (L0 kd)) L0 N C0 p P
    (fun kd e sy air lost g st hist hs => by
      show (if Agree.splitV st then _ else _) = _
      rw [hs]
      rfl)
    (fun kd e sy air lost g st hist => by
      show (if Agree.splitV st then _ else _) ≤ _
      split
      · exact a0 kd e sy air lost g st hist
      · exact l0 kd e sy air lost g st hist)
  have f1 := split_gap (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
    (Toeplitz.hash (w+1)) codes1 NS L1 (fun kd => splitLeaf (A1 kd) (L1 kd)) N C1 p P
    (fun kd e sy air lost g st hist hs => by
      show _ = (if Agree.splitV st then _ else _)
      rw [hs]
      rfl)
    l1
  have g1 := verdict_gap (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 NS badH
    (fun kd => splitLeaf (A1 kd) (L1 kd))
    (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd) (L1 kd))) N C1 p P
    (fun kd e sy air lost g st hist hs => by
      show _ = (if st.bad then _ else _)
      have hs' : st.bad = false := hs
      rw [hs']
      rfl)
    (fun kd e sy air lost g st hist => by
      show (if Agree.splitV st then _ else _) ≤ _
      split
      · exact a1 kd e sy air lost g st hist
      · exact l1 kd e sy air lost g st hist)
  exact wrap_arith _ _ _ _ _ _ _ _ _ _ _ _ cc (5 * r + q) (6 * r + q) _ g0 f0 core f1 g1
    (agree_sum codes0 p P inc N) (agree_sum codes1 p P inc N)
    (toeplitz_bad codes0 p P inc) (toeplitz_bad codes1 p P inc)

end Wrap

/-! ## Step of the chain: a session with a rollover on top of any next stage that has a bound -/

section Step

variable {s w m : Nat}

/-- Step of the chain. A session of the Toeplitz profile with a rollover by ticket and receipt;
the next stage is any pair of payoffs `S0`, `S1` of the log of this session and of the pad parts
of the named pieces, about which one thing is known: its bound `β` on uniform keys (`hS`).

The game. The session is `Carry.veilG` on the stream `codes0` or `codes1` of the same length with
control blocks at the places `tk`. The leaf of the strategy is the end of the session, and the
payoff in it is `rollLeaf`: Alice's device names `t` pieces, the receipt `rho` is computed from
their pad parts (Alice's copies); the adversary names by the log at most `a` values `gs`. If it
guessed the receipt, the payoff is any bounded one (`H`); otherwise, if the receiver opened the
ticket and his copies of the named pieces are in place, it is the next stage `S`; otherwise
there is no rollover. In the leaves with forgery of data and with divergence of copies the payoff
is any bounded one (`B`, `A`).

Statement. The fraction of "yes" in the first world is at most the fraction in the second plus
`(2 · (19r + 3q) + β + γ + 2 · (5r + q) + 2 · (6r + q)) / 2^(w+1)`, that is,
`(60r + 10q + γ + β) / 2^(w+1)`. Here `γ` covers the guessed receipt: the condition `hγ` says
that `2 · 2^(w+1) · a · cap` is at most `γ` times the number of tuples of keys, where `cap` is the
number of tuples on which the receipt takes one value (`bal`). The inequality is one-sided; the
reverse one is the same theorem with the worlds swapped.

The conditions are as in `Ticket.toeplitz_ticket`; the payoffs `H`, `S`, `Rf`, `A0`, `A1`, `B0`
are bounded by the number of variants of the next stage `N` (`B1` is arbitrary). This is a bound
for the model. -/
theorem roll_step (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (res : Reserved R P0)
    (rho : Log s w m → List (BitVec (8 * (s+1))) → List Bool)
    (gs : Log s w m → List (List Bool)) (a cap γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (bal : ∀ ℓ g, cellsSum (fun _ : Nat => words (8 * (s+1))) (List.range t)
      (fun ys => if rho ℓ ys = g then 1 else 0) ≤ cap)
    (hγ : 2 * (2^(w+1) * (a * cap)) ≤ γ * (2^(8 * (s+1)))^t)
    (S0 S1 H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat) (N β : Nat)
    (s0 : ∀ ℓ ys, S0 ℓ ys ≤ N) (s1 : ∀ ℓ ys, S1 ℓ ys ≤ N)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
    (hS : ∀ ℓ, 2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.range t) (S0 ℓ) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.range t) (S1 ℓ) +
        β * (N * (2^(8 * (s+1)))^t))
    (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ N)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
        (Toeplitz.hash (w+1)) codes0 (List.range R)
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p t rho gs H0 S0 Rf))) N C0 p (annotate R tk P0) ≤
      2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p t rho gs H1 S1 Rf))) N C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) *
          (N * stageTotal s w m p e) := by
  have tkIn0 : ∀ j, tk j = true → j < codes0.length := fun j hj => by
    rw [hlen]
    exact tkIn j hj
  have E0 := chainCount_roll (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes0 (List.range R) p R R t hw tk
    ctl link0 tkIn0 A0 B0 rho gs H0 S0 Rf N C0 hr P0 res
  have E1 := chainCount_roll (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
    (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 (List.range R) p R R t hw tk
    ctl link1 tkIn A1 B1 rho gs H1 S1 Rf N C1 hr P0 res
  rw [← E0, ← E1]
  have hNS : (List.range R).length = t + (R - t) := by
    rw [List.length_range]
    omega
  have core := held_core codes0 codes1 hlen (List.range R) List.nodup_range t (R - t) hNS
    (selHeld p R t) (List.range t) List.length_range p (annotate R tk P0)
    (annotate_incomplete R tk P0 inc) (annotate_skipsFrom R tk codes1.length P0 sk)
    (rollPay (seenLog p R t) rho gs H0 S0 Rf) (rollPay (seenLog p R t) rho gs H1 S1 Rf) Rf N
    (rollPay_le _ _ _ _ _ _ N h0 s0 hR) (rollPay_le _ _ _ _ _ _ N h1 s1 hR) hR C0 C1 b0 b1
    ((β + γ) * (N * (2^(8 * (s+1)))^t))
    (fun ℓ => by
      have tl := rollPay_tilt (List.range t) (seenLog p R t) rho gs H0 H1 S0 S1 Rf N a cap
        (2^(w+1)) (β * (N * (2^(8 * (s+1)))^t)) len bal h0 s1 hR hS ℓ
      have g2 : 2 * (2^(w+1) * (N * (a * cap))) ≤ γ * (N * (2^(8 * (s+1)))^t) := by
        have mm := Nat.mul_le_mul_left N hγ
        have ea : N * (2 * (2^(w+1) * (a * cap))) = 2 * (2^(w+1) * (N * (a * cap))) := by
          ac_rfl
        have eb : N * (γ * (2^(8 * (s+1)))^t) = γ * (N * (2^(8 * (s+1)))^t) :=
          Nat.mul_left_comm _ _ _
        rw [ea, eb] at mm
        exact mm
      rw [Nat.add_mul]
      omega)
  have norm : 2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
        (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes0 (List.range R)
        (fun _ => heldLeaf (List.range R) t (selHeld p R t)
          (rollPay (seenLog p R t) rho gs H0 S0 Rf) Rf) N C0 p (annotate R tk P0) ≤
      2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 (List.range R)
          (fun _ => heldLeaf (List.range R) t (selHeld p R t)
            (rollPay (seenLog p R t) rho gs H1 S1 Rf) Rf) N C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + (β + γ)) * (N * stageTotal s w m p e) := by
    refine chain_arith _ _ _ _ _ (β + γ) _ _ _ (Nat.pow_pos (Nat.two_pow_pos _)) core ?_
    rw [hNS, Nat.pow_add]
    ac_rfl
  exact wrap_gap codes0 codes1 (List.range R) p (annotate R tk P0)
    (annotate_incomplete R tk P0 inc)
    (fun _ => heldLeaf (List.range R) t (selHeld p R t)
      (rollPay (seenLog p R t) rho gs H0 S0 Rf) Rf)
    (fun _ => heldLeaf (List.range R) t (selHeld p R t)
      (rollPay (seenLog p R t) rho gs H1 S1 Rf) Rf) A0 A1 B0 B1 N _
    (fun _ e' sy air lost g st hist => heldLeaf_le _ t _ _ Rf N
      (rollPay_le _ _ _ _ _ _ N h0 s0 hR) hR e' sy air lost g st hist)
    (fun _ e' sy air lost g st hist => heldLeaf_le _ t _ _ Rf N
      (rollPay_le _ _ _ _ _ _ N h1 s1 hR) hR e' sy air lost g st hist)
    a0 a1 bb0 C0 C1 norm

/-- The game of a session with a rollover from its secret: the term `Chain.chainCount` for a
given data-tag hash key, round hash key, and pool of masks. -/
def chainGame (codes : List (BitVec (8 * (s+1)))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => veilG (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes (L kd)
    (afterMark (afters NS codes.length (sumCont (List.range N) (C kd)))) k (init p) [] [] []
    Watch.start State.start [] P pool (fun _ => none)

theorem chainGame_sum (codes : List (BitVec (8 * (s+1)))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) :
    secSum s w p (chainGame codes NS L N C p P) =
      chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
        (Toeplitz.hash (w+1)) codes NS L N C p P := rfl

theorem chainGame_le (codes : List (BitVec (8 * (s+1)))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (hL : ∀ kd e' sy air lost g st hist, L kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hC : ∀ kd i, Bounded 1 (C kd i)) (kd k : List Bool) (pool : List (MCell (w+1))) :
    chainGame codes NS L N C p P kd k pool ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e :=
  veilG_le (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes N (L kd)
    (afterMark (afters NS codes.length (sumCont (List.range N) (C kd)))) (hL kd)
    (fun e r q stop k s mm air lost g st hist next pool fl =>
      afters_bounded N _ (fun e r q stop k s mm air lost g st hist next pool fl => by
        show mass (List.range N)
          (fun i => C kd i e stop k s mm air lost g st hist next pool fl) ≤ _
        have each := mass_mono (List.range N)
          (fun i => hC kd i e r q stop k s mm air lost g st hist next pool fl)
        rw [mass_const, List.length_range, Nat.one_mul] at each
        exact each) NS codes.length e r q stop k s mm air lost g st hist (thenMark next) pool
        fl)
    k P (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)

/-- The step of the chain as a bound on a game from a secret: the conditions of `roll_step` and
also boundedness of `B1`. -/
theorem roll_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (res : Reserved R P0)
    (rho : Log s w m → List (BitVec (8 * (s+1))) → List Bool)
    (gs : Log s w m → List (List Bool)) (a cap γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (bal : ∀ ℓ g, cellsSum (fun _ : Nat => words (8 * (s+1))) (List.range t)
      (fun ys => if rho ℓ ys = g then 1 else 0) ≤ cap)
    (hγ : 2 * (2^(w+1) * (a * cap)) ≤ γ * (2^(8 * (s+1)))^t)
    (S0 S1 H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat) (N β : Nat)
    (s0 : ∀ ℓ ys, S0 ℓ ys ≤ N) (s1 : ∀ ℓ ys, S1 ℓ ys ≤ N)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
    (hS : ∀ ℓ, 2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.range t) (S0 ℓ) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.range t) (S1 ℓ) +
        β * (N * (2^(8 * (s+1)))^t))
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
        (rollLeaf ctl (List.range R) p t rho gs H0 S0 Rf))) N C0 p (annotate R tk P0))
      (chainGame codes1 (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t rho gs H1 S1 Rf))) N C1 p (annotate R tk P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have lf : ∀ (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (H S : Log s w m → List (BitVec (8 * (s+1))) → Nat),
      (∀ kd e' sy air lost g st hist, A kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e') →
      (∀ kd e' sy air lost g st hist, B kd e' sy air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e') →
      (∀ ℓ ys, H ℓ ys ≤ N) → (∀ ℓ ys, S ℓ ys ≤ N) →
      ∀ kd e' sy air lost g st hist,
        badLeaf (B kd) (splitLeaf (A kd) (rollLeaf ctl (List.range R) p t rho gs H S Rf)) e' sy
          air lost g st hist ≤
          N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e' :=
    fun A B H S hA hB hH hSb kd e' sy air lost g st hist => by
      show (if st.bad then _ else (if Agree.splitV st then _ else _)) ≤ _
      split
      · exact hB kd e' sy air lost g st hist
      · split
        · exact hA kd e' sy air lost g st hist
        · exact rollLeaf_le ctl _ p t rho gs H S Rf N hH hSb hR e' sy air lost g st hist
  refine ⟨fun kd k pool => chainGame_le codes0 _ _ N C0 p _ (lf A0 B0 H0 S0 a0 bb0 h0 s0) b0
      kd k pool,
    fun kd k pool => chainGame_le codes1 _ _ N C1 p _ (lf A1 B1 H1 S1 a1 bb1 h1 s1) b1
      kd k pool, ?_⟩
  have step := roll_step codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr P0 inc sk
    res rho gs a cap γ len bal hγ S0 S1 H0 H1 N β s0 s1 h0 h1 hS Rf hR A0 A1 B0 B1 a0 a1 bb0
    C0 C1 b0 b1
  have et : N * stageTotal s w m p e =
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
        secCount s w p := by
    unfold stageTotal secCount
    ac_rfl
  rw [et] at step
  exact step

end Step

/-! ## Bench layout and chain of sessions -/

section Sessions

variable {s w : Nat}

/-- How many bits of the keys are occupied by the bench secret and the remainder after it: all but
the last bits, from which the mask of the receipt is taken. -/
abbrev benchBits (s w p2 rest : Nat) : Nat :=
  tagKeyBits s w + (1 + (roundKeyBits s w + (1 + (p2 * (w+1) + rest))))

/-- The next stage from a secret sliced from the keys by the bench layout. The game of the next
stage `Γ ℓ z` depends on the log of this session `ℓ` and on the value of the receipt `z`: the
adversary sees the receipt. The receipt is `Ticket.maskedRho`: any function `F ℓ` of the first
`A` bits of the keys, added modulo two to the remaining bits. -/
def nextPay {m : Nat} (p2 A : Nat) (F : Log s w m → List Bool → List Bool)
    (Γ : Log s w m → List Bool → FromSecret w) :
    Log s w m → List (BitVec (8 * (s+1))) → Nat :=
  fun ℓ ys => Γ ℓ (maskedRho A (F ℓ) ys) (cutDB (tagKeyBits s w) ys)
    (cutKB (tagKeyBits s w) (roundKeyBits s w) ys)
    (cutPB (tagKeyBits s w) (roundKeyBits s w) p2 ys)

/-- Bound of the next stage on uniform keys: `cut_tilt` for the bench layout. -/
theorem next_tilt {m : Nat} (t p2 rest κ : Nat)
    (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (Γ0 Γ1 : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecTilt s w p2 (Γ0 ℓ z) (Γ1 ℓ z) N β) (ℓ : Log s w m) :
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.range t)
        (nextPay p2 (benchBits s w p2 rest) F Γ0 ℓ) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.range t)
          (nextPay p2 (benchBits s w p2 rest) F Γ1 ℓ) +
        β * (N * (2^(8 * (s+1)))^t) := by
  have U := cut_uniformR (d := 8 * (s+1)) (w := w+1) (List.range t) (tagKeyBits s w)
    (roundKeyBits s w) p2 rest κ (by rw [List.length_range]; exact fit) (F ℓ) (hF ℓ)
  have ct := cut_tilt (List.range t) p2 κ _ _ _ _ _ U (Γ0 ℓ) (Γ1 ℓ) N β (fun z => hΓ ℓ z)
  rw [List.length_range] at ct
  exact ct

/-- The condition on the number of guesses in the form needed by the step of the chain: if
`2 · a · 2^(w+1) ≤ γ · 2^κ`, where `κ` is the length of the receipt mask, then twice the number
of tuples of keys on which the adversary can guess, multiplied by `2^(w+1)`, is at most `γ`
multiplied by the number of all tuples. -/
theorem fit_gamma (t A κ a γ : Nat) (fit : t * (8 * (s+1)) = A + κ)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ) :
    2 * (2^(w+1) * (a * 2^A)) ≤ γ * (2^(8 * (s+1)))^t := by
  have e : (2^(8 * (s+1)))^t = 2^A * 2^κ := by
    rw [← Nat.pow_mul, Nat.mul_comm, fit, Nat.pow_add]
  have mm := Nat.mul_le_mul_right (2^A) hγ
  have e1 : 2 * (a * 2^(w+1)) * 2^A = 2 * (2^(w+1) * (a * 2^A)) := by ac_rfl
  have e2 : γ * 2^κ * 2^A = γ * (2^A * 2^κ) := by ac_rfl
  rw [e1, e2] at mm
  rw [e]
  exact mm

/-- Step of the chain for the bench layout. A session with a rollover by ticket and receipt; the
secret of the next stage is sliced from the pad parts of the named pieces by the bench layout,
the receipt is any function of all their bits except the last `κ`, added to the last `κ` bits;
the next stage is any family of games from a secret `Γ0`, `Γ1`, depending on the log of this
session and on the value of the receipt, with bound `β` (`hΓ`). Then the game of this session
from its secret has the bound `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`, that is,
`60r + 10q + γ + β`. The bounds add up: `β` is the bound of everything that follows this
session. -/
theorem roll_next {m : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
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
      (chainGame codes0 (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 p (annotate R tk P0))
      (chainGame codes1 (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 p (annotate R tk P0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) :=
  roll_sec codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr P0 inc sk res
    (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs a (2^(benchBits s w p2 rest)) γ len
    (fun ℓ g => masked_balanced (List.range t) (benchBits s w p2 rest) κ
      (by rw [List.length_range]; exact fit) (F ℓ) (hF ℓ) g)
    (fit_gamma t (benchBits s w p2 rest) κ a γ fit hγ)
    (nextPay p2 (benchBits s w p2 rest) F Γ0) (nextPay p2 (benchBits s w p2 rest) F Γ1) H0 H1
    N β (fun ℓ _ => (hΓ ℓ _).le0 _ _ _) (fun ℓ _ => (hΓ ℓ _).le1 _ _ _) h0 h1
    (next_tilt t p2 rest κ fit F hF Γ0 Γ1 N β hΓ) Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

/-- A chain of sessions of the Toeplitz profile: a pair of games from a secret, one per world, the
number of sessions `n`, the number of variants `N`, and the bound `β`.

* `last` is the last session: the game `Carry.carryGame` on the stream `codes0` or `codes1` of the
  same shape; bound `19r + 3q`.
* `roll` is a session with a rollover by ticket and receipt, followed by a chain of `n` sessions:
  for every log of this session and every value of the receipt, its own (`next`). All these
  chains share the same data: the number of sessions `n`, the number of routes of the first of
  them `m'`, the number of initial masks `p2`, the number of variants `N`, and the bound `β`;
  the block and the tag (`s`, `w`) are the same for the whole chain. The conditions are as in
  `roll_next`. The bound is
  `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`.

The number of routes may differ between sessions of different levels (`m`, `m'`). The requirement
of one length does not prevent chains of different lengths: a session with a rollover in which no
ticket is issued is also a session of the chain. -/
inductive Sessions (s w : Nat) :
    Nat → Nat → Nat → FromSecret w → FromSecret w → Nat → Nat → Prop
  | last {m : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
      (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
      (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
      (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
      Sessions s w 1 m p
        (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes0 M T
          (C0 kd) k p P pool)
        (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes1 M T
          (C1 kd) k p P pool)
        (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (19 * r + 3 * q)
  | roll {m m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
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
      (Γ0 Γ1 : Log s w m → List Bool → FromSecret w) (N β : Nat)
      (next : ∀ ℓ z, Sessions s w n m' p2 (Γ0 ℓ z) (Γ1 ℓ z) N β)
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
      Sessions s w (n+1) m p
        (chainGame codes0 (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
            (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 p (annotate R tk P0))
        (chainGame codes1 (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
            (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 p (annotate R tk P0))
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q))

/-- Theorem about a chain of any number of sessions. For every chain `Sessions`, the sum of the
counts of the first world over all secrets of the first session, multiplied by `2^(w+1)`, is at
most the same for the second world plus `β · N` multiplied by the number of secrets: the fraction
of "yes" in the first world is at most the fraction in the second plus `β / 2^(w+1)`, where `β`
is a sum over the sessions: `19r + 3q` for the last one and `60r + 10q + γ` for each session with
a rollover. -/
theorem sessions_tilt : ∀ {n m p : Nat} {Γ0 Γ1 : FromSecret w} {N β : Nat},
    Sessions s w n m p Γ0 Γ1 N β → SecTilt s w p Γ0 Γ1 N β
  | _, _, _, _, _, _, _, .last codes0 codes1 same p P inc T M C0 C1 b0 b1 =>
    carry_sec codes0 codes1 same p P inc T M C0 C1 b0 b1
  | _, _, _, _, _, _, _, .roll codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr P0
      inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 N β next H0 H1 h0 h1 Rf hR A0 A1 B0 B1
      a0 a1 bb0 bb1 C0 C1 b0 b1 =>
    roll_next codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr P0 inc sk res p2 rest
      κ fit F hF gs a γ len hγ Γ0 Γ1 N β (fun ℓ z => sessions_tilt (next ℓ z)) H0 H1 h0 h1 Rf
      hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

/-- Averaging lemma. If the game from a secret `Γ0` has a bound against the game `Γ1 x` for every
`x`, then it has a bound against the sum over the list `xs`: its count, multiplied by the length
of the list, is at most the sum of the counts of the games `Γ1 x` plus the same bound multiplied
by the length of the list. As fractions: the fraction of "yes" in `Γ0` is at most the average
fraction over `Γ1 x` plus `β / 2^(w+1)`.

The lemma itself says nothing about the key supply: it is a property of sums. How it is read for
the key supply to another cipher is said at `sessions_spare`. -/
theorem spare_tilt {X : Type} (xs : List X) (p : Nat) (Γ0 : FromSecret w)
    (Γ1 : X → FromSecret w) (N β : Nat) (h : ∀ x, SecTilt s w p Γ0 (Γ1 x) N β) :
    2^(w+1) * (xs.length * secSum s w p Γ0) ≤
      2^(w+1) * mass xs (fun x => secSum s w p (Γ1 x)) +
        xs.length * (β * (N * secCount s w p)) := by
  have af := mass_affine xs (2^(w+1)) (2^(w+1)) (β * (N * secCount s w p))
    (fun _ => secSum s w p Γ0) (fun x => secSum s w p (Γ1 x)) (fun x => (h x).tilt)
  rw [mass_const] at af
  exact af

/-- Averaging for a family of chains with a common first world. If for every `x` the pair of games
`Γ0`, `Γ1 x` is a chain `Sessions` with the same number of variants and the same bound, then the
fraction of "yes" in `Γ0` is at most the average over `xs` of the fraction in `Γ1 x` plus
`β / 2^(w+1)`.

How this is read for keys issued to another cipher. The first world of the chain is built
only from the streams `codes0` of its sessions. Suppose that in them the spare blocks are zero:
the packet under such a block shows the pad part of the piece, that is, everything from which the
issued keys are sliced. In the second world, at the places of the spare blocks the values `x`
stand. Then the statement compares the world in which the issued keys are shown to the adversary
with the average over the values of the spare blocks. That a family with such streams satisfies
the conditions of the constructors of `Sessions` for every `x` is a premise (`h`) and is not
derived here; for valid tuples of values it is derived by `Spare.spare_valid`. The comparison
world is given by the average, not by an explicit game as in `Supply.toeplitz_spare`. -/
theorem sessions_spare {X : Type} (xs : List X) {n m p : Nat} {Γ0 : FromSecret w}
    {Γ1 : X → FromSecret w} {N β : Nat} (h : ∀ x, Sessions s w n m p Γ0 (Γ1 x) N β) :
    2^(w+1) * (xs.length * secSum s w p Γ0) ≤
      2^(w+1) * mass xs (fun x => secSum s w p (Γ1 x)) +
        xs.length * (β * (N * secCount s w p)) :=
  spare_tilt xs p Γ0 Γ1 N β (fun x => sessions_tilt (h x))

end Sessions

/-! ## Two sessions with a receipt explicitly; bench profiles -/

section Two

variable {s w m m2 : Nat}

/-- The last session as a family of games from a secret: `Carry.carryGame`, whose strategy, check,
and continuations depend on the log of the previous session and on the value of the receipt. -/
def carryNext (codes : List (BitVec (8 * (s+1)))) (M : Nat)
    (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) (p2 : Nat) {e r q : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e r q) :
    Log s w m → List Bool → FromSecret w :=
  fun ℓ z kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes M (T ℓ z)
    (D ℓ z kd) k p2 (P2 ℓ z) pool

/-- Theorem about two sessions with a rollover by ticket and receipt for the Toeplitz profile with
a block of `s + 1` bytes and a tag of `w + 1` bits.

The game. The first session is as in `Ticket.toeplitz_ticket`: `Carry.veilG` on the stream
`codes0` or `codes1` of the same length with control blocks at the places `tk`; the ticket is a
control block under one of Alice's pieces. In the leaf of the strategy Alice's device names `t`
pieces with the smallest bench names among those whose keys it holds unused. The bits of their
pad parts (Alice's copies), in the bench order, are divided into three parts with no common bits:
the secret of the second session by the bench layout, `rest` bits, and the last `κ` bits. The
receipt is any function `F` of the log and of all bits except the last `κ`, added modulo two to
the last `κ` bits (`Ticket.maskedRho`); on the bench `F` is the Toeplitz tags of the new secret
under a key of `rest` bits.

Payoff of the leaf (`rollLeaf`):

* the adversary names by the log at most `a` values (`gs`); if one of them equals the receipt,
  the payoff is any bounded one (`H`): Alice's device would have opened the second session before
  the receiver finished the first;
* otherwise, if the receiver opened the ticket and his copies of the named pieces are in place,
  the second session follows: `Carry.carryGame` with the secret by the bench layout on the
  stream `codesB0` or `codesB1`; its strategy, check, and continuations are functions of the log
  of the first session and of the value of the receipt: the adversary sees the receipt;
* otherwise there is no second session.

In the leaves with forgery of data (including the ticket) and with divergence of copies the payoff
is any bounded one.

Statement. The fraction of "yes" in the first world is at most the fraction in the second plus
`(60r + 10q + 19r₂ + 3q₂ + γ) / 2^(w+1)`, where `γ` is any number with
`2 · a · 2^(w+1) ≤ γ · 2^κ`. The inequality is one-sided; the reverse one is the same theorem
with the worlds swapped.

What is not here: that the program of the bench executes these rules; sessions with data in both
directions; round observations of the first session in the arguments of the second (as in
`Chain.lean`). -/
theorem toeplitz_rollover (codes0 codes1 : List (BitVec (8 * (s+1))))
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
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log s w m → List Bool → Log s w m2 → Bool)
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
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
        (Toeplitz.hash (w+1)) codes0 (List.range R)
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
            (nextPay p2 (benchBits s w p2 rest) F (carryNext codesB0 M T D0 p2 P2)) Rf)))
        (secondSize s w m2 M e2) C0 p (annotate R tk P0) ≤
      2^(w+1) * chainCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p t
              (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
              (nextPay p2 (benchBits s w p2 rest) F (carryNext codesB1 M T D1 p2 P2)) Rf)))
          (secondSize s w m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) +
            2 * (6 * r + q)) *
          (secondSize s w m2 M e2 * stageTotal s w m p e) := by
  have hΓ : ∀ (ℓ : Log s w m) (z : List Bool), SecTilt s w p2
      (carryNext codesB0 M T D0 p2 P2 ℓ z) (carryNext codesB1 M T D1 p2 P2 ℓ z)
      (secondSize s w m2 M e2) (19 * r2 + 3 * q2) := fun ℓ z =>
    carry_sec codesB0 codesB1 same p2 (P2 ℓ z) (inc2 ℓ z) (T ℓ z) M (D0 ℓ z) (D1 ℓ z)
      (d0 ℓ z) (d1 ℓ z)
  exact roll_step codes0 codes1 hlen R t ht p hw tk ctl link0 link1 tkIn hr P0 inc sk res
    (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs a (2^(benchBits s w p2 rest)) γ len
    (fun ℓ g => masked_balanced (List.range t) (benchBits s w p2 rest) κ
      (by rw [List.length_range]; exact fit) (F ℓ) (hF ℓ) g)
    (fit_gamma t (benchBits s w p2 rest) κ a γ fit hγ)
    (nextPay p2 (benchBits s w p2 rest) F (carryNext codesB0 M T D0 p2 P2))
    (nextPay p2 (benchBits s w p2 rest) F (carryNext codesB1 M T D1 p2 P2)) H0 H1
    (secondSize s w m2 M e2) (19 * r2 + 3 * q2)
    (fun ℓ _ => (hΓ ℓ _).le0 _ _ _) (fun ℓ _ => (hΓ ℓ _).le1 _ _ _) h0 h1
    (next_tilt t p2 rest κ fit F hF _ _ (secondSize s w m2 M e2) (19 * r2 + 3 * q2) hΓ)
    Rf hR A0 A1 B0 B1 a0 a1 bb0 C0 C1 b0 b1

end Two

/-! ## Bench profiles -/

section Profiles

variable {m m2 : Nat}

/-- The layout of `IC-PILOT-3` with a receipt: in three pieces of 8192 bits each, the secret of
the second session (2160 bytes), 7104 bits of the receipt key, and 192 bits of its masks. -/
theorem pilot3_roll_fit : 3 * (8 * (1023+1)) = benchBits 1023 63 8 7104 + 192 := by decide

/-- The layout of `IC-PILOT-5` with a receipt: the secret (2272 bytes), 5888 bits of the receipt
key, and 512 bits of its masks. -/
theorem pilot5_roll_fit : 3 * (8 * (1023+1)) = benchBits 1023 127 8 5888 + 512 := by decide

/-- The condition on guesses with eight attempts and `γ = 1`: the receipt mask is longer than the
tag by at least four bits. -/
theorem gamma_one (w κ : Nat) (h : w + 5 ≤ κ) : 2 * (8 * 2^(w+1)) ≤ 1 * 2^κ := by
  have e4 : (2 : Nat)^4 = 16 := rfl
  have e : 2^(w + 1 + 4) = 2^(w+1) * 2^4 := Nat.pow_add 2 (w+1) 4
  have le : 2^(w + 1 + 4) ≤ 2^κ := Nat.pow_le_pow_right (by decide) h
  rw [e, e4] at le
  omega

/-- Theorem about two sessions with a rollover by ticket and receipt for `IC-PILOT-3` (and for
`IC-PILOT-4`: the number of routes `m + 1` is arbitrary, and these profiles have one layout).
A special case of `toeplitz_rollover`: a block of 1024 bytes, tags of 64 bits, three named
pieces, eight masks of the second session, a receipt of 192 bits with a mask taken from the last
192 bits of the named pieces, eight guesses of the adversary. The fraction of "yes" in the first
world is at most the fraction in the second plus `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64`; with all
four limits at `10^6` it is at most `4.99·10^-12`. The one in the numerator covers the guessed
receipt: `2 · 8 · 2^64 ≤ 2^192`. -/
theorem pilot3_rollover (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (res : Reserved R P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log 1023 63 m → List Bool → Log 1023 63 m2 → Bool)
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
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
        (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes0 (List.range R)
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p 3
            (fun ℓ => maskedRho (benchBits 1023 63 8 7104) (F ℓ)) gs H0
            (nextPay 8 (benchBits 1023 63 8 7104) F (carryNext codesB0 M T D0 8 P2)) Rf)))
        (secondSize 1023 63 m2 M e2) C0 p (annotate R tk P0) ≤
      2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
          (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes1 (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p 3
              (fun ℓ => maskedRho (benchBits 1023 63 8 7104) (F ℓ)) gs H1
              (nextPay 8 (benchBits 1023 63 8 7104) F (carryNext codesB1 M T D1 8 P2)) Rf)))
          (secondSize 1023 63 m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
            2 * (6 * r + q)) *
          (secondSize 1023 63 m2 M e2 * stageTotal 1023 63 m p e) :=
  toeplitz_rollover (s := 1023) (w := 63) codes0 codes1 hlen R 3 hR3 p hw tk ctl link0 link1
    tkIn hr P0 inc sk res 8 7104 192 pilot3_roll_fit F hF gs 8 1 len
    (gamma_one 63 192 (by decide)) codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1
    Rf hR A0 A1 B0 B1 a0 a1 bb0 C0 C1 b0 b1

/-- Theorem about two sessions with a rollover by ticket and receipt for `IC-PILOT-5`: the tags,
masks, and confirmation strings are 128 bits each, the receipt is 512 bits. The fraction of "yes"
in the first world is at most the fraction in the second plus
`(60r + 10q + 19r₂ + 3q₂ + 1) / 2^128`. -/
theorem pilot5_rollover (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R)
    (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (res : Reserved R P0)
    (F : Log 1023 127 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 512)
    (gs : Log 1023 127 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log 1023 127 m → List Bool → Log 1023 127 m2 → Bool)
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
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^128 * chainCount (pubDataKeys 1023 (127+1)) (Toeplitz.hash (127+1))
        (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1)) codes0 (List.range R)
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p 3
            (fun ℓ => maskedRho (benchBits 1023 127 8 5888) (F ℓ)) gs H0
            (nextPay 8 (benchBits 1023 127 8 5888) F (carryNext codesB0 M T D0 8 P2)) Rf)))
        (secondSize 1023 127 m2 M e2) C0 p (annotate R tk P0) ≤
      2^128 * chainCount (pubDataKeys 1023 (127+1)) (Toeplitz.hash (127+1))
          (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1)) codes1 (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p 3
              (fun ℓ => maskedRho (benchBits 1023 127 8 5888) (F ℓ)) gs H1
              (nextPay 8 (benchBits 1023 127 8 5888) F (carryNext codesB1 M T D1 8 P2)) Rf)))
          (secondSize 1023 127 m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
            2 * (6 * r + q)) *
          (secondSize 1023 127 m2 M e2 * stageTotal 1023 127 m p e) :=
  toeplitz_rollover (s := 1023) (w := 127) codes0 codes1 hlen R 3 hR3 p hw tk ctl link0 link1
    tkIn hr P0 inc sk res 8 5888 512 pilot5_roll_fit F hF gs 8 1 len
    (gamma_one 127 512 (by decide)) codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1
    Rf hR A0 A1 B0 B1 a0 a1 bb0 C0 C1 b0 b1

end Profiles

/-! ## Sanity check of the definitions on small parameters -/

section Small

/-- The count of the two-stage game on the small parameters of `Chain.chain0`, but with the leaf
`heldLeaf`: the keys are taken by the sender's copy. Candidates `NS`; the rule `sel` names two
numbers; the second stage is the payoff `G`; on refusal the payoff is zero. -/
def held0 {e r q : Nat} (NS : List Nat) (sel : List (Event 1 0 0 1 0) → List Nat)
    (G : List (Event 1 0 0 1 0) → List (BitVec 1) → Nat) (P : VPlan 1 0 0 1 0 e r q) : Nat :=
  chainCount [()] (fun (_ : Unit) (_ : BitVec 1) => (0 : BitVec 0)) [()]
    (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (0 + 0))) => (0 : BitVec 0)) [] NS
    (fun _ => heldLeaf NS 2 sel G (fun _ => 0)) 2 (fun _ _ => mute) 1 P

/-- The receipt of the example: the bits of the two keys taken. -/
def pairBits (ys : List (BitVec 1)) : List Bool := ys.map (fun y => y == 1)

/-- A piece of the example with value `k`, both copies of which are in place. -/
def bothC (k : BitVec 1) : Cell 1 0 := ⟨some k, some k, none⟩

/-- A piece of the example whose receiver's copy has been used up. -/
def heldC (k : BitVec 1) : Cell 1 0 := ⟨some k, none, none⟩

/-- The state of the example: four pieces, both copies of each in place. -/
def st4 : State 1 0 0 1 0 := ⟨[bothC 1, bothC 0, bothC 1, bothC 1], false, []⟩

/-- The same state, but the receiver's copy of piece 0 has been used up. -/
def st4b : State 1 0 0 1 0 := ⟨[heldC 1, bothC 0, bothC 1, bothC 1], false, []⟩

/-- The leaf `rollLeaf` on the example `Rule.evsAll`: four attempts under masks at the places 1, 0,
2, 4 with two initial masks, the keys of all supplied; the names of the pieces are 3, 2, 6, 4. The
ticket is the block equal to one; `t` pieces are named; the receipt is the bits of the keys taken;
guesses `gs`; payoffs: 7 for a guessed receipt, 5 for the next stage, 3 on refusal. -/
def leaf0 (t : Nat) (gs : List (List Bool)) (st : State 1 0 0 1 0) (hist : List (BitVec 1)) :
    Nat :=
  rollLeaf (fun x => x == 1) [0, 1, 2, 3] 2 t (fun _ => pairBits) (fun _ => gs) (fun _ _ => 7)
    (fun _ _ => 5) (fun _ => 3) 0 (run (init 2) evsAll) [] [] Watch.start st hist

/-- The definitions are non-empty. The small parameters are as in `Chain.chain_counts`: the block
is one bit, the tags have length zero, 16 variants, the strategy is two honest attempts.

* Keys by the sender's copy: the second stage counts the ones among the two keys taken; the sum
  is 16, as in `Chain.chain_counts`.
* After the strategy, a packet under piece 0 was brought to the receiver and his copy is used up:
  by the sender's copy the keys are taken, the sum is 16; the leaf `Chain.chainLeaf`, which
  requires both copies, gives 0. This is how the two leaves differ.
* The payoff `rollPay`, the receipt is the bits of the two keys. The adversary names the value
  `11`: it guessed in 4 variants out of 16. It names `11` and `00`: in 8. It names nothing, the
  ticket is open: the next stage follows, the sum is 16. The ticket is not open: the refusal
  payoff 3 in all 16 variants.
* Joint uniformity on one key of four bits: the secret is the first bit, two bits are not read,
  the mask is the last bit, `F` is the first bit. Each of the four pairs "secret, receipt" is
  obtained from four keys.
* A piece that only the sender has: `Chain.takeKeys` gives no keys, `takeHeld` does.

Only the numbers are proved; the explanations are a reading. The theorems of the module are not
applied to the example: they are stated for the Toeplitz profile with blocks of a whole number of
bytes. -/
theorem rollover_counts :
    held0 [0, 1] (fun _ => [0, 1]) (fun _ ys => onesOf ys) twoRounds = 16 ∧
      held0 [0, 1] (fun _ => [0, 1]) (fun _ ys => onesOf ys) (thenMark twoRounds) = 16 ∧
      chain0 [0, 1] (fun _ => [0, 1]) (thenMark twoRounds) = 0 ∧
      held0 [0, 1] (fun _ => [0, 1]) (rollPay (fun _ => true) (fun _ => pairBits)
        (fun _ => [[true, true]]) (fun _ _ => 1) (fun _ _ => 0) (fun _ => 0)) twoRounds = 4 ∧
      held0 [0, 1] (fun _ => [0, 1]) (rollPay (fun _ => true) (fun _ => pairBits)
        (fun _ => [[true, true], [false, false]]) (fun _ _ => 1) (fun _ _ => 0) (fun _ => 0))
        twoRounds = 8 ∧
      held0 [0, 1] (fun _ => [0, 1]) (rollPay (fun _ => true) (fun _ => pairBits)
        (fun _ => []) (fun _ _ => 1) (fun _ ys => onesOf ys) (fun _ => 0)) twoRounds = 16 ∧
      held0 [0, 1] (fun _ => [0, 1]) (rollPay (fun _ => false) (fun _ => pairBits)
        (fun _ => []) (fun _ _ => 1) (fun _ ys => onesOf ys) (fun _ => 3)) twoRounds = 48 ∧
      cellsSum (fun _ : Nat => words 4) [0] (fun ys =>
        if cutDB 1 ys = [true] ∧ maskedRho 3 (fun x => x.take 1) ys = [false] then 1 else 0) =
        4 ∧
      cellsSum (fun _ : Nat => words 4) [0] (fun ys =>
        if cutDB 1 ys = [false] ∧ maskedRho 3 (fun x => x.take 1) ys = [false] then 1 else 0) =
        4 ∧
      cellsSum (fun _ : Nat => words 4) [0] (fun ys =>
        if cutDB 1 ys = [true] ∧ maskedRho 3 (fun x => x.take 1) ys = [true] then 1 else 0) =
        4 ∧
      cellsSum (fun _ : Nat => words 4) [0] (fun ys =>
        if cutDB 1 ys = [false] ∧ maskedRho 3 (fun x => x.take 1) ys = [true] then 1 else 0) =
        4 ∧
      (takeKeys [0] (init 1) (⟨[⟨some 1, none, none⟩], false, []⟩ : State 1 0 0 1 0)).isSome =
        false ∧
      takeHeld [0] (init 1) (⟨[⟨some 1, none, none⟩], false, []⟩ : State 1 0 0 1 0) =
        some [1#1] := by
  decide +kernel

/-- The leaf as the devices see it, the rule and the conditions by the log, the next stage:
values on small parameters.

* The state `st4`, the ledger `Rule.evsAll`: Alice's device names the pieces 1 and 0 (names 2 and
  3), their pad parts are `0` and `1`; the receiver's copies are in place in `st4` and not all in
  place in `st4b`.
* `rollLeaf` by branches. The adversary named the receipt `01`: payoff 7. It did not name it, the
  receiver opened the ticket, the copies are in place: 5, the next stage. The ticket is not open:
  3. The ticket is open, but the receiver's copy is used up: 3. It named the receipt, while the
  ticket is not open and the receiver's copy is used up: 7; a guessed receipt is counted in such
  a leaf too. Not enough pieces (five are needed): 3.
* By the log `Ticket.logSent`: the rule `selHeld` names piece 0; while the receiver has accepted
  nothing, `seenLog` is false; once he accepted a packet under the ticket piece, it is true; once
  he also accepted a packet under piece 0, using up his copy, it is false.
* `nextPay` and `carryNext` on the smallest Toeplitz profile (a block of one byte, tags of one bit
  each, no keys): the last session without steps with the check "yes" and `M = 3` gives the count
  3. The value of the receipt is passed to the next stage: for the key `10100101`, with `F` the
  first two bits and the mask the last two, it equals `11`.

Only the values are proved; the explanations are a reading. -/
theorem leaf_counts :
    heldRule 2 2 (run (init 2) evsAll) st4 = [1, 0] ∧
      heldPads (heldRule 2 2 (run (init 2) evsAll) st4) st4 = [0#1, 1#1] ∧
      rcvAll [1, 0] st4 = true ∧ rcvAll [1, 0] st4b = false ∧
      leaf0 2 [[false, true]] st4 [1] = 7 ∧ leaf0 2 [] st4 [1] = 5 ∧ leaf0 2 [] st4 [] = 3 ∧
      leaf0 2 [] st4b [1] = 3 ∧ leaf0 2 [[false, true]] st4b [] = 7 ∧
      leaf0 5 [] st4 [1] = 3 ∧
      selHeld 8 9 1 logSent = [0] ∧ seenLog 8 9 1 logSent = false ∧
      seenLog 8 9 1 (tookT 1 :: logSent) = true ∧
      seenLog 8 9 1 (tookT 1 :: tookT 0 :: logSent) = false ∧
      nextPay (s := 0) (w := 0) (m := 0) 0 0 (fun _ _ => [])
        (carryNext (m2 := 0) [] 3 (fun _ _ _ => true) (fun _ _ _ => noCont) 0
          (fun _ _ => (.done : VPlan (8 * (0+1)) (0+1) (0+1) (0+1) 0 0 0 0))) [] [] = 3 ∧
      nextPay (s := 0) (w := 0) (m := 0) 0 6 (fun _ x => x.take 2)
        (fun _ z _ _ _ => if z = [true, true] then 1 else 0) [] [0xA5#8] = 1 := by
  decide +kernel

/-- Eight initial masks and three candidates fit into a block of any profile. -/
theorem pow_room (s : Nat) : 8 + 2 * 3 ≤ 2^(8 * (s+1)) :=
  Nat.le_trans (by decide : 8 + 2 * 3 ≤ 2^4) (Nat.pow_le_pow_right (by decide) (by omega))

/-- The definition of the chain is non-empty: the conditions of the constructors of `Sessions`
are satisfiable for three sessions with the parameters of `IC-PILOT-3` on three routes: three
named pieces, eight masks of the next session, a receipt mask of 192 bits, at most eight guesses.
The streams are empty, the strategies have no steps, there are no tickets or guesses, so no
rollover happens in this example: it shows only that the definition has elements and that the
bounds add up. The bound here is `2 / 2^64`: one for `γ` for each of the two sessions with a
rollover. -/
theorem sessions_three : ∃ (Γ0 Γ1 : FromSecret 63) (N β : Nat),
    Sessions 1023 63 3 2 8 Γ0 Γ1 N β ∧ β = 2 := by
  have nb : ∀ M : Nat, Bounded M
      (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1) (c := 63+1)
        (m := 2)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    Sessions.last (s := 1023) (w := 63) (m := 2) [] [] (fun _ => rfl) 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial (fun _ => true) 1
      (fun _ => noCont) (fun _ => noCont) (fun _ => nb 1) (fun _ => nb 1)
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    Sessions.roll (s := 1023) (w := 63) (m := 2) [] [] rfl 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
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
    Sessions.roll (s := 1023) (w := 63) (m := 2) [] [] rfl 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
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

end Rollover
end Retry
