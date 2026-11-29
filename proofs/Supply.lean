import Carry

set_option autoImplicit false

/-!
# Supplied keys and independent random strings (stages M33, M35 and M36, corollaries of T31)

The bench can leave a block unsealed with a data key and hand this key to another
cipher. The buyer's question: what does the adversary know about such a key?
`Carry.pilot3_keys` answers for each stream separately: the world in which the adversary is
shown the pad parts of the keys cannot be distinguished from the world of any other stream. The
reading "a supplied key is indistinguishable from an independent random string" required
averaging over streams, and it was not formulated in `Carry.lean`. Here it is formulated for
pieces shown after all the steps of the strategy: first for one (`toeplitz_key`), then for any
list named in advance (`toeplitz_many`). For a strategy that names the pieces itself, receives
them at any moment and continues the game, the averaging is formulated as the theorem
`toeplitz_spare`; the comparison world in it is given by an average over the spare blocks, not
by an explicit game.

## Two worlds

The stream `codes`, the strategy `P`, the check `T` on the log and the steps of the game
`Carry.carryGame` up to the stop are the same in both worlds. In each leaf of the strategy a
packet under the number of piece `n` is appended to the log that the check reads (`handLeaf`).
The number `n` is named before the game.

* The real world: the first part of the packet is the pad part of the sender's piece `n`. The
  bench cuts the keys for another cipher from exactly this.
* The ideal world: the first part of the packet is a string `y`. The string itself occurs
  nowhere else in the game, and the count is summed over all `y`: it is uniform and does not
  depend on the course of the game.

The second part of the packet in both worlds is the tag of the first part, computed by the data
tag hash under the tag mask of the real piece `n`. The bench does not supply it: the model
shows the check more. In the ideal world the check therefore sees not a single string `y` but
the string `y` and its tag under the real mask; a check that does not read the second part sees
the pad part or `y` and nothing else new. The theorem asserts nothing about the tag mask of the
piece. The check `T` is any function of the log, so the statement concerns the key together
with everything that is in the log.

The packet carries the pad part or the string `y` only if the sender has an unused piece `n`;
otherwise a zero packet is appended in both worlds, or nothing is appended, and for such leaves
the statement says nothing. In the game, Alice sends under each piece; her copy of the piece is
shown.

For a list of pieces `ns` (`toeplitz_many`) the worlds are the same but written differently.
The real world is the game `Carry.carrySum` itself: zero blocks are appended to the stream, and
in each leaf the strategy tells the sender to seal them with the pieces `ns` in order
(`thenSends`); the packet of a zero block carries the pad part of the piece. The ideal world
(`swapSum`): in the leaf, under each piece a string shifted by its pad part is sealed, so that
the string itself gets into the log; the count is summed over all sets of strings. The
reservations are the same as for one piece: the second part of each packet is a tag under the
tag mask of the real piece; a piece that the sender does not have, or that is used or named
again, gives a zero packet in both worlds.

## What is proved

* `veilG_thenSend`: the game on a stream with an appended block and a strategy that seals this
  block with piece `n` at the end coincides with the game on the old stream in which the leaf
  payoff is computed after the sender's step.
* `veilG_mass`: the count of the game is linear in the payoff rules: the sum of the counts of
  the games equals the count of the game with the summed payoffs.
* `sumLeaf_hand`: in a leaf, the sum over all texts of the appended block equals the sum over
  all strings shown: shifting the text by the pad part of the piece permutes the summands.
* `shown_eq`, `spare_average`: the real world is the game `Carry.carrySum` with an appended zero
  block; the sum of such games over all values of the appended block is the ideal world.
* `toeplitz_key`, `pilot3_key`: the fraction of "yes" in the real world and the average over
  `y` of the fraction in the ideal world differ by at most `(19r + 3q) / 2^(w+1)`; for
  `IC-PILOT-3` this is `2^64` in the denominator.
* `hand_counts`: the definitions are not empty; an example with small parameters in which the
  only channel is read and the two worlds are distinguishable.
* `veilG_thenSends`, `veilG_cells`, `sumLeafs_swap`, `spares_average`: the same steps for a list
  of pieces: at the end the strategy seals several appended blocks, and the sums are taken over
  sets of values.
* `heldKey_stepSend`, `zero_log`, `swap_log`: what happens at one supply step: the piece is used
  up independently of the sealed text; a zero text appends the pad part of the piece to the log,
  a shifted text appends the string `y`.
* `toeplitz_many`, `pilot3_many`: several pieces at once: the fraction of "yes" in the world
  where the pad parts of the pieces of the list are shown, and the average over sets of strings
  of the fraction in the world where independent uniform strings are shown instead (each with
  its tag under the tag mask of the real piece), differ by at most `(19r + 3q) / 2^(w+1)`. The
  bound does not depend on the number of pieces.
* `many_counts`: the definitions for a list are not empty; an example with two pieces and small
  parameters.
* `toeplitz_spare`, `pilot3_spare`: any strategy: spare blocks are appended to the stream, and a
  request for a zero spare block under a named piece hands the strategy and the log the pad part
  of this piece, if the sender has the piece, it is unused, and the ledger allows the sending;
  otherwise the strategy receives a zero packet. The fraction of "yes" in this world and the
  average fraction over all sets of spare blocks differ by at most `(19r + 3q) / 2^(w+1)`.
* `seal_uniform`, `veilG_skip`, `ask_average`: how to read the comparison world at one step: for
  the last appended block, from the node where it is requested, the average over its values is a
  game in which the strategy receives a uniform string and its tag under the tag mask of the
  real piece and continues. This reading is not carried through the whole game from its start
  here; for strategies with the condition `Ask.Once` it is carried out in `Ask.lean`
  (`Ask.ask_spares`, `Ask.toeplitz_ask`).
* `asked_counts`: an example of a key request in the middle of the game, with small parameters.

## What is not here

* An explicit game of the ideal world for a choice made during the game. In `toeplitz_key` and
  `toeplitz_many` the number `n` and the list `ns` are parameters, and the ideal world is
  written as a game. In `toeplitz_spare` the strategy names the pieces itself, but the
  comparison world is an average over the spare blocks; as a game in which the strategy receives
  independent strings it is written only for one step (`ask_average`) and only while each spare
  block is requested at most once. Since V5.29 the comparison world of `toeplitz_spare` is
  written as a game from the beginning to the end in the module `Ask.lean`
  (`Ask.toeplitz_ask`, `Ask.pilot3_ask`) for strategies that request each spare block at most
  once and request no blocks beyond the spare ones (`Ask.Once`).
* A lemma that the strategy can compute the bench rule, "supply the smallest unused piece",
  itself. The rule depends on which keys the sender has received and which it has used up. The
  argument that the strategy knows this (the outcomes of the steps `confirm`, its own requests,
  restarts) is not checked in Lean.
* Games of two sessions. `toeplitz_many` is about pieces with numbers named in advance in one
  session. The next session, whose secret the bench assembles from pieces, is not part of the
  game. The addition of the bounds of two stages under a condition on the second is in the
  module `Stage.lean`; the game of two sessions and the theorem about it are in the module
  `Chain.lean`.
* Statements about the branches where the game broke off. There the key is not shown to the
  check: the count is given to the continuation, a separate one in each world, and it receives
  the state of the game together with the pieces.
* For `toeplitz_key` and `toeplitz_many`: a strategy that continues the session after the
  supply: there the key is shown in the leaf, and the steps of the strategy do not depend on it.
  Such a strategy is covered by `toeplitz_spare`: it receives the pad part of the piece and
  continues. There it is compared with an average over the spare blocks. That knowledge of the
  pad part covers everything that another cipher could reveal about the key is an
  argument, not a lemma: there is no model of another cipher.
* Statements that the two parties hold the same piece. This is proved separately:
  `Agree.toeplitz_agree`.
* A model of another cipher. What it does with the key is not part of the game.
* The condition `Skips`: the strategy does not request the block with the number
  `codes.length`. In the game there is no such block and a request for it changes nothing; there
  is no lemma here that would remove such requests from an arbitrary strategy. For a list of
  pieces the condition is stronger (`SkipsFrom`): the strategy requests no block with a number
  from `codes.length` on.
* Everything that is named in the section "What is not here" of the module `Carry.lean`: the
  steps up to the stop are steps of the model, `r` and `q` are bounds of the strategy in the
  model, and the devices after the stop are not modeled.

The bounds refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Supply

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize cellsSum_congr
  cellsSum_mass cellsSum_len)
open Retry.Data
open Retry.Resume (Sys Memo Slot Hold Ev look step init memoFind gives holdsA aliceSends)
open Retry.Defer (takeA takeFly)
open Retry.Publish
open Retry.Fidelity (Watch Common)
open Retry.LateAck (without)
open Retry.Await (mayStart inAir awaits confTest onHist)
open Retry.Veil
open Retry.Conceal
open Retry.Carry

/-! ## A strategy with a supply at the end -/

section Plans

variable {d v w c m : Nat}

/-- A strategy `P` in each leaf of which the sender finally seals block number `j` with piece
`n`. The packet is not reported to the strategy: a leaf follows it. -/
def thenSend (n j : Nat) : {e r q : Nat} → VPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, .done => .send n j (fun _ => .done)
  | _, _, _, .send n' j' next => .send n' j' (fun p => thenSend n j (next p))
  | _, _, _, .deliver n' p next => .deliver n' p (fun ok => thenSend n j (next ok))
  | _, _, _, .start i taps next refused =>
    .start i taps (fun ko to => thenSend n j (next ko to)) (thenSend n j refused)
  | _, _, _, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo (fun acc rp => thenSend n j (next acc rp))
      (thenSend n j absent)
  | _, _, _, .early i z next => .early i z (thenSend n j next)
  | _, _, _, .confirm i next => .confirm i (fun b => thenSend n j (next b))
  | _, _, _, .restartA next => .restartA (thenSend n j next)
  | _, _, _, .restartB next => .restartB (thenSend n j next)
  | _, _, _, .solo i key tg next => .solo i key tg (thenSend n j next)

/-- The strategy requests sealing of block number `j` in no step. -/
def Skips (j : Nat) : {e r q : Nat} → VPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ j' next => j' ≠ j ∧ ∀ p, Skips j (next p)
  | _, _, _, .deliver _ _ next => ∀ ok, Skips j (next ok)
  | _, _, _, .start _ _ next refused => (∀ ko to, Skips j (next ko to)) ∧ Skips j refused
  | _, _, _, .land _ _ _ _ next absent => (∀ acc rp, Skips j (next acc rp)) ∧ Skips j absent
  | _, _, _, .early _ _ next => Skips j next
  | _, _, _, .confirm _ next => ∀ b, Skips j (next b)
  | _, _, _, .restartA next => Skips j next
  | _, _, _, .restartB next => Skips j next
  | _, _, _, .solo _ _ _ next => Skips j next

/-- The supply at the end does not change how many channels the strategy reads in each
sending. -/
theorem thenSend_incomplete (n j : Nat) : ∀ {e r q : Nat} (P : VPlan d v w c m e r q),
    P.Incomplete → (thenSend n j P).Incomplete
  | _, _, _, .done, _ => fun _ => trivial
  | _, _, _, .send _ _ next, h => fun p => thenSend_incomplete n j (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => thenSend_incomplete n j (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨h.1, fun ko to => thenSend_incomplete n j (next ko to) (h.2.1 ko to),
      thenSend_incomplete n j refused h.2.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => thenSend_incomplete n j (next acc rp) (h.1 acc rp),
      thenSend_incomplete n j absent h.2⟩
  | _, _, _, .early _ _ next, h => thenSend_incomplete n j next h
  | _, _, _, .confirm _ next, h => fun b => thenSend_incomplete n j (next b) (h b)
  | _, _, _, .restartA next, h => thenSend_incomplete n j next h
  | _, _, _, .restartB next, h => thenSend_incomplete n j next h
  | _, _, _, .solo _ _ _ next, h => thenSend_incomplete n j next h

end Plans

/-! ## Auxiliary lemmas -/

section Helpers

/-- A block appended at the end of the stream does not change the blocks with other numbers. -/
theorem getElem?_spare {α : Type} (l : List α) (x : α) (j : Nat) (hj : j ≠ l.length) :
    (l ++ [x])[j]? = l[j]? := by
  rcases Nat.lt_or_gt_of_ne hj with lt | gt
  · exact List.getElem?_append_left lt
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- The appended block stands under the number equal to the old length of the stream. -/
theorem getElem?_spare_self {α : Type} (l : List α) (x : α) : (l ++ [x])[l.length]? = some x := by
  simp

theorem feed_congr {α : Type} (o : Option α) {f g : α → Nat} {a b : Nat}
    (hf : ∀ x, f x = g x) (ha : a = b) : feed o f a = feed o g b := by
  cases o with
  | none => exact ha
  | some x => exact hf x

theorem trySolo_congr {g w : Nat} {a b : Nat} {f f1 : List (MCell w) → Nat}
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : a = b) (hc : ∀ rs, f rs = f1 rs) :
    trySolo a f hf key tg ob rest = trySolo b f1 hf key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some bb =>
    show (if tag hf bb key = tg then a else f rest) = (if tag hf bb key = tg then b else f1 rest)
    split
    · exact ha
    · exact hc rest

theorem mass_zero {X : Type} (xs : List X) : mass xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show 0 + mass xs (fun _ => 0) = 0
    rw [ih]

theorem mass_feed {X α : Type} (xs : List X) (o : Option α) (f : X → α → Nat) (a : X → Nat) :
    mass xs (fun x => feed o (f x) (a x)) =
      feed o (fun y => mass xs (fun x => f x y)) (mass xs a) := by
  cases o <;> rfl

theorem mass_ite {X : Type} (xs : List X) (b : Prop) [Decidable b] (f g : X → Nat) :
    mass xs (fun x => if b then f x else g x) = if b then mass xs f else mass xs g := by
  by_cases hb : b
  · rw [ite_eq_left hb]
    exact mass_congr xs (fun x => ite_eq_left hb)
  · rw [ite_eq_right hb]
    exact mass_congr xs (fun x => ite_eq_right hb)

theorem mass_trySolo {X : Type} {g w : Nat} (xs : List X) (a : X → Nat)
    (f : X → List (MCell w) → Nat) (hf : BitVec (g + (w + w)) → BitVec w)
    (key : BitVec (g + (w + w))) (tg : BitVec w) (ob : Option (BitVec w))
    (rest : List (MCell w)) :
    mass xs (fun x => trySolo (a x) (f x) hf key tg ob rest) =
      trySolo (mass xs a) (fun rs => mass xs (fun x => f x rs)) hf key tg ob rest := by
  cases ob with
  | none => rfl
  | some bb => exact mass_ite xs (tag hf bb key = tg) a (fun x => f x rest)

end Helpers

/-! ## A game with a strategy that supplies at the end -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- The payoff of a leaf after the sender has sealed text `x` with piece `n`: what the `send`
step of the game does, followed by a leaf. -/
def sealLeaf (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d) (Lf : LeafPay d v w c m) :
    LeafPay d v w c m :=
  fun e s air lost g st hist =>
    if !holdsA s n && aliceSends toBob s n then Lf e s air lost g st hist
    else Lf e s air lost g (stepSend h n x st).2 hist

/-- A continuation to which the rest of the strategy is passed together with the supply at the
end. -/
def after (n j : Nat) (Cf : Cont K d v w c m) : Cont K d v w c m :=
  fun e _ _ stop k s mm air lost g st hist next pool fl =>
    Cf e stop k s mm air lost g st hist (thenSend n j next) pool fl

/-- The game on a stream with an appended block `x` and a strategy that seals this block with
piece `n` at the end is the game on the old stream with the old strategy, in which the leaf
payoff is computed after the sealing of `x`, and the continuation at the stop point receives
the rest of the strategy together with the supply at the end (`after`). Assumption: the strategy
itself does not request the appended block. -/
theorem veilG_thenSend (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (x : BitVec d) (n : Nat)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Skips codes.length P →
      ∀ (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
        (hist : List (BitVec d)) (pool : List (MCell w))
        (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilG hash h (codes ++ [x]) Lf Cf k s mm air lost g st hist
          (thenSend n codes.length P) pool fl =
        veilG hash h codes (sealLeaf h n x Lf) (after n codes.length Cf) k s mm air lost g st
          hist P pool fl
  | _, _, _, .done, _, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenSend, veilG]
    rw [getElem?_spare_self]
    rfl
  | _, _, _, .send n' j' next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenSend, veilG]
    rw [getElem?_spare codes x j' sk.1]
    refine feed_congr _ (fun x' => ?_)
      (veilG_thenSend hash h codes x n Lf Cf k (next (0, 0)) (sk.2 _) s mm air lost g st hist
        pool fl)
    split
    · exact veilG_thenSend hash h codes x n Lf Cf k (next (0, 0)) (sk.2 _) s mm air lost g st
        hist pool fl
    · exact veilG_thenSend hash h codes x n Lf Cf k _ (sk.2 _) s mm air lost g _ hist pool fl
  | _, _, _, .deliver n' p next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenSend, veilG]
    exact veilG_thenSend hash h codes x n Lf Cf k _ (sk _) s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenSend, veilG]
    split
    · refine feed_congr _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact veilG_thenSend hash h codes x n Lf Cf k _ (sk.1 _ _) s mm (i :: air) lost g st
        hist _ _
    · exact veilG_thenSend hash h codes x n Lf Cf k refused sk.2 s mm air lost g st hist pool
        fl
  | _, _, _, .land i edits tagEdits echo next absent, sk, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [thenSend, veilG]
    split
    · refine feed_congr _ (fun f => ?_) rfl
      exact veilG_thenSend hash h codes x n Lf Cf k _ (sk.1 _ _) _ _ _ _ _ _ hist _ _
    · exact veilG_thenSend hash h codes x n Lf Cf k absent sk.2 s mm air lost g st hist pool
        fl
  | _, _, _, .early i z next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenSend, veilG]
    split
    · refine feed_congr _ (fun f => ?_)
        (veilG_thenSend hash h codes x n Lf Cf k next sk s mm air (i :: lost) g st hist pool
          fl)
      split
      · rfl
      · exact veilG_thenSend hash h codes x n Lf Cf k next sk s mm air (i :: lost) g st hist
          pool fl
    · exact veilG_thenSend hash h codes x n Lf Cf k next sk s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenSend, veilG]
    exact feed_congr _
      (fun ok => veilG_thenSend hash h codes x n Lf Cf k _ (sk _) _ mm air lost _ st hist
        pool fl)
      (veilG_thenSend hash h codes x n Lf Cf k (next false) (sk _) s mm air lost g st hist
        pool fl)
  | _, _, _, .restartA next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenSend, veilG]
    exact veilG_thenSend hash h codes x n Lf Cf k next sk _ mm air air g st hist pool fl
  | _, _, _, .restartB next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenSend, veilG]
    exact veilG_thenSend hash h codes x n Lf Cf k next sk _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [thenSend, veilG]
    exact trySolo_congr _ _ _ _ _ rfl
      (fun rest => veilG_thenSend hash h codes x n Lf Cf k next sk _ mm air lost g st hist
        rest fl)

/-- A leaf payoff summed over a list of rules. -/
def sumLeaf {X : Type} (xs : List X) (L : X → LeafPay d v w c m) : LeafPay d v w c m :=
  fun e s air lost g st hist => mass xs (fun x => L x e s air lost g st hist)

/-- A payoff at the stop point summed over a list of rules. -/
def sumCont {X : Type} (xs : List X) (C : X → Cont K d v w c m) : Cont K d v w c m :=
  fun e _ _ stop k s mm air lost g st hist next pool fl =>
    mass xs (fun x => C x e stop k s mm air lost g st hist next pool fl)

/-- The sum of the counts of games with different payoff rules is the count of one game with
the summed rules: the steps of the games are the same, and the count is linear in the
payoffs. -/
theorem veilG_mass {X : Type} (xs : List X)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (L : X → LeafPay d v w c m) (C : X → Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      mass xs (fun x => veilG hash h codes (L x) (C x) k s mm air lost g st hist P pool fl) =
        veilG hash h codes (sumLeaf xs L) (sumCont xs C) k s mm air lost g st hist P pool fl
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    refine (mass_feed xs _ _ _).trans ?_
    refine feed_congr _ (fun x' => ?_)
      (veilG_mass xs hash h codes L C k (next (0, 0)) s mm air lost g st hist pool fl)
    refine (mass_ite xs _ _ _).trans ?_
    split
    · exact veilG_mass xs hash h codes L C k (next (0, 0)) s mm air lost g st hist pool fl
    · exact veilG_mass xs hash h codes L C k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_mass xs hash h codes L C k _ s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    refine (mass_ite xs _ _ _).trans ?_
    split
    · refine (mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun a => ?_) (mass_zero xs)
      refine (mass_swap xs _ _).trans ?_
      refine mass_congr _ (fun P => ?_)
      refine (mass_swap xs _ _).trans ?_
      refine mass_congr _ (fun sm => ?_)
      exact veilG_mass xs hash h codes L C k _ s mm (i :: air) lost g st hist _ _
    · exact veilG_mass xs hash h codes L C k refused s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilG]
    refine (mass_ite xs _ _ _).trans ?_
    split
    · refine (mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun f => ?_) (mass_zero xs)
      exact veilG_mass xs hash h codes L C k _ _ _ _ _ _ _ hist _ _
    · exact veilG_mass xs hash h codes L C k absent s mm air lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    refine (mass_ite xs _ _ _).trans ?_
    split
    · refine (mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun f => ?_)
        (veilG_mass xs hash h codes L C k next s mm air (i :: lost) g st hist pool fl)
      refine (mass_ite xs _ _ _).trans ?_
      split
      · rfl
      · exact veilG_mass xs hash h codes L C k next s mm air (i :: lost) g st hist pool fl
    · exact veilG_mass xs hash h codes L C k next s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    refine (mass_feed xs _ _ _).trans ?_
    exact feed_congr _
      (fun ok => veilG_mass xs hash h codes L C k _ _ mm air lost _ st hist pool fl)
      (veilG_mass xs hash h codes L C k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_mass xs hash h codes L C k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_mass xs hash h codes L C k next _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    refine (mass_trySolo xs _ _ _ _ _ _ _).trans ?_
    exact trySolo_congr _ _ _ _ _ rfl
      (fun rest => veilG_mass xs hash h codes L C k next _ mm air lost g st hist rest fl)

end Game

/-! ## What is shown to the check in the leaf -/

section Hand

variable {K : Type} {d v w c m : Nat}

/-- The packet shown to the check in the leaf: the first part is `pick` of the piece, the second
is its tag under the tag mask of the same piece. If there is no piece, the packet is zero. -/
def handPacket (h : BitVec d → BitVec v) (pick : BitVec (d + v) → BitVec d) :
    Option (BitVec (d + v)) → Packet d v
  | some s => (pick s, tag h (padOf s) (pick s))
  | none => (0, 0)

/-- The pad part of the piece if there is a piece; otherwise zero. -/
def padOr : Option (BitVec (d + v)) → BitVec d
  | some s => outOf s
  | none => 0

/-- The sender's piece under number `n`, if the sender has it and it is not yet used. -/
def heldKey (n : Nat) (st : State d v w c m) : Option (BitVec (d + v)) :=
  (look (⟨none, none, none⟩ : Cell d v) n st.cells).snd

/-- The packet that the sender emits when sealing text `x` with a piece. -/
theorem sendCell_fst (h : BitVec d → BitVec v) (x : BitVec d) (cell : Cell d v) :
    (sendCell h x cell).1 = handPacket h (fun s => x ^^^ outOf s) cell.snd := by
  rcases cell with ⟨snd, rcv, msg⟩
  cases snd <;> rfl

/-- The log after the sender's step: the emitted packet is appended to the old log. -/
theorem stepSend_log (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d)
    (st : State d v w c m) :
    (stepSend h n x st).2.log =
      .inr (.sent n (handPacket h (fun s => x ^^^ outOf s) (heldKey n st))) :: st.log := by
  show (.inr (.sent n (modifyAt (sendCell h x) (0, 0) n st.cells).1) :: st.log :
    List (Event d v w c m)) = _
  rw [Fidelity.modifyAt_fst (sendCell h x) (0, 0) ⟨none, none, none⟩ rfl n st.cells,
    sendCell_fst]
  rfl

/-- The payoff of a leaf with a check on the log depends on the state of the data game only
through the log. -/
theorem leafX_log (M : Nat) (T : List (Event d v w c m) → Bool) (e : Nat) (s : Sys)
    (air lost : List Nat) (g : Watch) (st1 st2 : State d v w c m) (hist : List (BitVec d))
    (hl : st1.log = st2.log) :
    leafX M (onHist (seenV T)) e s air lost g st1 hist =
      leafX M (onHist (seenV T)) e s air lost g st2 hist := by
  show M * ((if T (st1.log.map stripEv) then 1 else 0) * _) =
    M * ((if T (st2.log.map stripEv) then 1 else 0) * _)
  rw [hl]

/-- The payoff of a leaf in which a packet under number `n` is finally shown to the check on the
log: the first part of the packet is `pick` of the sender's piece, the second is its tag under
the tag mask of the same piece; if the sender has no piece or it is used, the packet is zero. If
by the ledger of the devices the piece `n` is listed (in this game Alice sends under each
piece), but she has no key by the ledger, the log is not appended to, as in the `send` step of
the game. The count is as for a leaf of the game with a continuation: `M` times the number of
variants of the remaining sendings, if the check said "yes". -/
def handLeaf (h : BitVec d → BitVec v) (n : Nat) (pick : BitVec (d + v) → BitVec d) (M : Nat)
    (T : List (Event d v w c m) → Bool) : LeafPay d v w c m :=
  fun e s air lost g st hist =>
    if !holdsA s n && aliceSends toBob s n then
      leafX M (onHist (seenV T)) e s air lost g st hist
    else leafX M (onHist (seenV T)) e s air lost g
      ⟨st.cells, st.bad, .inr (.sent n (handPacket h pick (heldKey n st))) :: st.log⟩ hist

/-- The leaf after the sender's step is a leaf with the packet shown. -/
theorem sealLeaf_hand (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d) (M : Nat)
    (T : List (Event d v w c m) → Bool) (e : Nat) (s : Sys) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) :
    sealLeaf h n x (leafX M (onHist (seenV T))) e s air lost g st hist =
      handLeaf h n (fun s => x ^^^ outOf s) M T e s air lost g st hist := by
  unfold sealLeaf handLeaf
  split
  · rfl
  · exact leafX_log M T e s air lost g _ _ hist (stepSend_log h n x st)

/-- A zero text under a piece shows the pad part of the piece itself. -/
theorem handPacket_zero (h : BitVec d → BitVec v) (o : Option (BitVec (d + v))) :
    handPacket h (fun s => (0 : BitVec d) ^^^ outOf s) o = handPacket h outOf o := by
  cases o with
  | none => rfl
  | some s =>
    show ((0 : BitVec d) ^^^ outOf s, tag h (padOf s) ((0 : BitVec d) ^^^ outOf s)) =
      (outOf s, tag h (padOf s) (outOf s))
    have z : (0 : BitVec d) ^^^ outOf s = outOf s := BitVec.zero_xor
    rw [z]

/-- A text shifted by the pad part of the piece shows the shift itself. -/
theorem handPacket_swap (h : BitVec d → BitVec v) (y : BitVec d)
    (o : Option (BitVec (d + v))) :
    handPacket h (fun s => (padOr o ^^^ y) ^^^ outOf s) o = handPacket h (fun _ => y) o := by
  cases o with
  | none => rfl
  | some s =>
    have e : (outOf s ^^^ y) ^^^ outOf s = y := by
      rw [BitVec.xor_comm (outOf s) y]
      exact xor_cancel_right y (outOf s)
    show ((outOf s ^^^ y) ^^^ outOf s, tag h (padOf s) ((outOf s ^^^ y) ^^^ outOf s)) =
      (y, tag h (padOf s) y)
    rw [e]

/-- The leaf after sealing a zero block is the leaf in which the pad part of the piece is
shown. -/
theorem sealLeaf_zero (h : BitVec d → BitVec v) (n : Nat) (M : Nat)
    (T : List (Event d v w c m) → Bool) :
    sealLeaf h n 0 (leafX M (onHist (seenV T))) = handLeaf h n outOf M T := by
  funext e s air lost g st hist
  rw [sealLeaf_hand]
  unfold handLeaf
  rw [handPacket_zero]

/-- The sum over all texts of the leaf after the sender's step is the sum over all strings `y`
of the leaf in which the string `y` is shown: shifting the text by the pad part of the piece
permutes the summands. -/
theorem sumLeaf_hand (h : BitVec d → BitVec v) (n : Nat) (M : Nat)
    (T : List (Event d v w c m) → Bool) :
    sumLeaf (words d) (fun x => sealLeaf h n x (leafX M (onHist (seenV T)))) =
      sumLeaf (words d) (fun y => handLeaf h n (fun _ => y) M T) := by
  funext e s air lost g st hist
  show mass (words d)
      (fun x => sealLeaf h n x (leafX M (onHist (seenV T))) e s air lost g st hist) =
    mass (words d) (fun y => handLeaf h n (fun _ => y) M T e s air lost g st hist)
  refine (xor_mass (padOr (heldKey n st))
    (fun x => sealLeaf h n x (leafX M (onHist (seenV T))) e s air lost g st hist)).symm.trans ?_
  refine mass_congr _ (fun y => ?_)
  rw [sealLeaf_hand]
  unfold handLeaf
  rw [handPacket_swap]

/-- The count of the game in whose leaves the packet under number `n` is shown to the check
(`handLeaf`), under a uniform hash key of the rounds and a supply of `p` common masks. The steps
and stop points are as in `Carry.carrySum`. -/
def handSum (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (n : Nat)
    (pick : BitVec (d + v) → BitVec d) (M : Nat) (T : List (Event d v w c m) → Bool)
    (Cf : Cont K d v w c m) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) : Nat :=
  mass keys fun k => cellsSum (mconc w) (start p) fun pool =>
    veilG hash h codes (handLeaf h n pick M T) Cf k (init p) [] [] [] Watch.start State.start []
      P pool (fun _ => none)

/-- The game with a continuation on a stream with an appended zero block and a strategy that
seals it with piece `n` at the end is the game on the old stream in whose leaves the pad part of
piece `n` is shown to the check, and the continuation at the stop point receives the rest of
the strategy together with the supply at the end (`after`). -/
theorem shown_eq (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (n : Nat) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (sk : Skips codes.length P) :
    carrySum keys hash h (codes ++ [0]) M T Cf p (thenSend n codes.length P) =
      handSum keys hash h codes n outOf M T (after n codes.length Cf) p P := by
  unfold carrySum carryGame handSum
  refine mass_congr _ (fun k => ?_)
  refine cellsSum_congr _ _ (fun pool => ?_)
  rw [veilG_thenSend hash h codes 0 n _ Cf k P sk, sealLeaf_zero]

/-- Averaging over the appended block. The sum, over all values `x` of the appended block, of
the counts of the game with a strategy that seals it with piece `n` at the end equals the sum,
over all strings `y`, of the counts of the game on the old stream in whose leaves the string `y`
is shown to the check in place of the pad part of the piece, and the continuation receives the
rest of the strategy together with the supply (`after`). Assumption: the strategy does not
request the appended block. -/
theorem spare_average (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (n : Nat) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (sk : Skips codes.length P) :
    mass (words d) (fun x =>
        carrySum keys hash h (codes ++ [x]) M T Cf p (thenSend n codes.length P)) =
      mass (words d) (fun y =>
        handSum keys hash h codes n (fun _ => y) M T (after n codes.length Cf) p P) := by
  unfold carrySum carryGame handSum
  refine (mass_swap (words d) keys _).trans ?_
  refine Eq.trans ?_ (mass_swap keys (words d) _)
  refine mass_congr _ (fun k => ?_)
  refine (cellsSum_mass _ (words d) _ _).symm.trans ?_
  refine Eq.trans ?_ (cellsSum_mass _ (words d) _ _)
  refine cellsSum_congr _ _ (fun pool => ?_)
  refine (mass_congr _ (fun x =>
    veilG_thenSend hash h codes x n _ Cf k P sk _ _ _ _ _ _ _ _ _)).trans ?_
  refine (veilG_mass (words d) hash h codes _ (fun _ => after n codes.length Cf) k P
    _ _ _ _ _ _ _ _ _).trans ?_
  rw [sumLeaf_hand]
  exact (veilG_mass (words d) hash h codes _ _ k P _ _ _ _ _ _ _ _ _).symm

end Hand

/-! ## A key shown at the end and an independent random string -/

section Profile

/-- Addition of bounds over a list: if for each `x` the numbers `c · A` and `c · B x` differ by
at most `E` in both directions, then `c · A` times the length of the list and `c` times the sum
of `B x` differ by at most `E` times the length of the list. -/
theorem sum_bounds {X : Type} (xs : List X) (c A E : Nat) (B : X → Nat)
    (h : ∀ x, c * A ≤ c * B x + E ∧ c * B x ≤ c * A + E) :
    c * (xs.length * A) ≤ c * mass xs B + xs.length * E ∧
      c * mass xs B ≤ c * (xs.length * A) + xs.length * E := by
  have left : mass xs (fun _ => c * A) = c * (xs.length * A) := by
    rw [mass_const xs (c * A)]
    exact Nat.mul_left_comm _ _ _
  have mid : mass xs (fun x => c * B x) = c * mass xs B := mass_scale_left xs B c
  constructor
  · have h1 := mass_mono xs (fun x => (h x).1)
    rw [left, mass_add xs (fun x => c * B x) (fun _ => E), mid, mass_const xs E] at h1
    exact h1
  · have h2 := mass_mono xs (fun x => (h x).2)
    rw [mid, mass_add xs (fun _ => c * A) (fun _ => E), left, mass_const xs E] at h2
    exact h2

variable {s w m : Nat}

/-- A key shown at the end of the strategy and an independent random string: the Toeplitz
profile with equal tag lengths `w + 1`, a block of `s + 1` bytes, a game with a continuation
(`Carry.carryGame`).

Two worlds. In both, the stream `codes`, the strategy `P`, the check `T` on the log, the steps
of the game and the stop points are the same. There is one difference, and it is in the leaves
of the strategy: a packet under the number of piece `n` is appended to the log that the check
reads (`handLeaf`).

* The real world (`pick = outOf`): the first part of the packet is the pad part of the sender's
  piece `n`, that is, everything from which the bench cuts keys for another cipher.
* The ideal world (`pick = fun _ => y`): the first part of the packet is a string `y`. It occurs
  nowhere else in the game; the count is summed over all `y`, that is, `y` is uniform and does
  not depend on the course of the game.

The second part of the packet in both worlds is the tag of the first part under the tag mask of
the real piece `n`: in the ideal world the check sees `y` and its tag under this mask. If the
sender has no piece or it is already used, the packet is zero in both worlds. If the piece is
listed by the ledger but Alice has no key by the ledger, the log is not appended to in either
world. For such leaves the statement says nothing.

The statement: the count of the event "the distinguisher said yes" in the real world, multiplied
by `2^(w+1)` and by the number of strings `2^(8(s+1))`, is at most the sum of the counts of the
ideal world over all `y`, multiplied by `2^(w+1)`, plus `(19r + 3q)` times `2^(8(s+1))` and the
number of all variants of the game; and conversely. That is, the fraction of "yes" in the real
world and the average over `y` of the fraction of "yes" in the ideal world differ by at most
`(19r + 3q) / 2^(w+1)`.

Assumptions and bounds.

* Both hash keys are uniform and unknown to the adversary; at the start there are `p` common
  masks; in each sending the strategy reads at most `m` channels out of `m + 1` (`inc`).
* `sk`: the strategy does not request sealing of the block with the number `codes.length`. There
  is no such block in the stream, and a request for it changes nothing in the game; the
  condition is needed by the proof, in which the stream is extended by one more block.
* The key is shown in the leaf, after all the steps of the strategy. The steps of the strategy
  do not depend on what is shown: a strategy that continues the session using what
  another cipher revealed about the key is not covered by this theorem; it is covered by
  the theorem `toeplitz_spare`.
* One piece is shown, and its number `n` is named before the game. Several pieces at once is
  the theorem `toeplitz_many`; pieces that the strategy names itself during the game are
  `toeplitz_spare`.
* After a stop (a matched early answer, an accepted own sending of the adversary) the count is
  given to the continuations `after n codes.length (C0 kd)` and `after n codes.length (C1 kd)`:
  `C0`, `C1` are any bounded continuations, different in the two worlds, and they receive the
  rest of the strategy together with the supply at the end. What the devices do after a stop is
  not modeled.
* The theorem does not say that the two parties hold the same piece. This is a bound for the
  model, not for the code of the bench; `r` and `q` are bounds of the strategy in the model. -/
theorem toeplitz_key (codes : List (BitVec (8 * (s+1)))) (n p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : Skips codes.length P)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^(w+1) * (2^(8 * (s+1)) * mass (pubDataKeys s (w+1)) (fun kd =>
        handSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes
          n outOf M T (after n codes.length (C0 kd)) p P)) ≤
      2^(w+1) * mass (words (8 * (s+1))) (fun y => mass (pubDataKeys s (w+1)) (fun kd =>
          handSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes n (fun _ => y) M T (after n codes.length (C1 kd)) p P)) +
        (19 * r + 3 * q) * (2^(8 * (s+1)) * (M * ((pubDataKeys s (w+1)).length *
          ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) ∧
    2^(w+1) * mass (words (8 * (s+1))) (fun y => mass (pubDataKeys s (w+1)) (fun kd =>
        handSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          codes n (fun _ => y) M T (after n codes.length (C1 kd)) p P)) ≤
      2^(w+1) * (2^(8 * (s+1)) * mass (pubDataKeys s (w+1)) (fun kd =>
          handSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes
            n outOf M T (after n codes.length (C0 kd)) p P)) +
        (19 * r + 3 * q) * (2^(8 * (s+1)) * (M * ((pubDataKeys s (w+1)).length *
          ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) := by
  have each := fun x : BitVec (8 * (s+1)) =>
    toeplitz_carry (m := m) (codes ++ [0]) (codes ++ [x])
      (sameShape_of_length _ _ (by simp)) p (thenSend n codes.length P)
      (thenSend_incomplete n codes.length P inc) T M C0 C1 b0 b1
  have key := sum_bounds (words (8 * (s+1))) (2^(w+1)) _ _ _ each
  have real : mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes ++ [0]) M T (C0 kd) p (thenSend n codes.length P)) =
      mass (pubDataKeys s (w+1)) (fun kd =>
        handSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes
          n outOf M T (after n codes.length (C0 kd)) p P) :=
    mass_congr _ (fun kd => shown_eq _ _ _ codes n M T (C0 kd) p P sk)
  have ideal : mass (words (8 * (s+1))) (fun x => mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes ++ [x]) M T (C1 kd) p (thenSend n codes.length P))) =
      mass (words (8 * (s+1))) (fun y => mass (pubDataKeys s (w+1)) (fun kd =>
        handSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          codes n (fun _ => y) M T (after n codes.length (C1 kd)) p P)) := by
    refine (mass_swap _ _ _).trans ?_
    refine Eq.trans ?_ (mass_swap _ _ _)
    exact mass_congr _ (fun kd => spare_average _ _ _ codes n M T (C1 kd) p P sk)
  rw [WC.words_length, real, ideal, Nat.mul_left_comm (2^(8 * (s+1))) (19 * r + 3 * q)] at key
  exact key

set_option exponentiation.threshold 8192 in
/-- The form for the profile `IC-PILOT-3`: a block of 1024 bytes, tags and confirmation string
of 64 bits each. The fraction of the event "the distinguisher said yes" in the world where the
pad part of piece `n` is finally shown to the check, and the average over strings `y` of the
fraction in the world where an independent uniform string `y` is shown instead, differ by at
most `(19r + 3q) / 2^64`. The assumptions and bounds are those of `toeplitz_key`, of which this
is the special case `s = 1023`, `w = 63`. -/
theorem pilot3_key {m : Nat} (codes : List (BitVec (8 * (1023+1)))) (n p : Nat) {e r q : Nat}
    (P : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : P.Incomplete)
    (sk : Skips codes.length P)
    (T : List (Event (8 * (1023+1)) (63+1) (63+1) (63+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^64 * (2^(8 * (1023+1)) * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        handSum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) codes n outOf M T (after n codes.length (C0 kd)) p P)) ≤
      2^64 * mass (words (8 * (1023+1))) (fun y => mass (pubDataKeys 1023 (63+1)) (fun kd =>
          handSum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) codes n (fun _ => y) M T (after n codes.length (C1 kd))
            p P)) +
        (19 * r + 3 * q) * (2^(8 * (1023+1)) * (M * ((pubDataKeys 1023 (63+1)).length *
          ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
              m)^e))))) ∧
    2^64 * mass (words (8 * (1023+1))) (fun y => mass (pubDataKeys 1023 (63+1)) (fun kd =>
        handSum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) codes n (fun _ => y) M T (after n codes.length (C1 kd))
          p P)) ≤
      2^64 * (2^(8 * (1023+1)) * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          handSum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) codes n outOf M T (after n codes.length (C0 kd)) p P)) +
        (19 * r + 3 * q) * (2^(8 * (1023+1)) * (M * ((pubDataKeys 1023 (63+1)).length *
          ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
              m)^e))))) :=
  toeplitz_key (s := 1023) (w := 63) codes n p P inc sk T M C0 C1 b0 b1

end Profile

/-! ## Checking the definitions on small parameters -/

section Small

/-- An honest attempt under mask 0 without a read in flight: Bob accepts, Alice receives the
confirmation, and the sender obtains piece number 0. -/
def roundRun : VPlan 1 0 1 1 0 1 1 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ => .done)) .done) .done

/-- The only packet of the attempt, if it was read. -/
def seenOne {L : Nat} : Tape (Option (BitVec L)) 1 → BitVec L
  | .cons (some x) _ => x
  | .cons none _ => 0

/-- The same attempt, but the only channel is read in flight: the condition "at most `m`
channels out of `m + 1`" is violated. The strategy announces the high bit of the packet that was
read, which is the pad part of the piece. -/
def spyRun : VPlan 1 0 1 1 0 1 1 0 :=
  .start 0 (.cons true .nil) (fun ko _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ => say 5 ((seenOne ko).getMsbD 0))) .done) .done

/-- The check: the first part of the packet shown is equal to one. -/
def shownOne : List (Event 1 0 1 1 0) → Bool
  | .inr (.sent _ p) :: _ => decide (p.1 = 1)
  | _ => false

/-- The check: the first part of the packet shown matched the bit announced by the
strategy. -/
def agrees : List (Event 1 0 1 1 0) → Bool
  | .inr (.sent _ p) :: .inr (.checked n _ _) :: _ => decide (p.1 = 1) == decide (n = 6)
  | _ => false

/-- The count of the game with piece 0 shown at the end, under a constant round hash, one hash
key, one common mask and an empty stream. -/
def hand0 {e r q : Nat} (pick : BitVec (1 + 0) → BitVec 1)
    (T : List (Event 1 0 1 1 0) → Bool) (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  handSum [()] (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) [] 0 pick 1 T (after 0 0 (leak false)) 1 P

/-- A strategy without sender steps has no request for any block. -/
theorem roundRun_skips (j : Nat) : Skips j roundRun :=
  ⟨fun _ _ => ⟨fun _ _ _ => trivial, trivial⟩, trivial⟩

set_option maxRecDepth 100000 in
/-- The definitions are not empty. Small parameters: a block and a confirmation string of one
bit each, a constant round hash, one common mask, one channel; 32 variants in all. The theorems
of the module are not applied to the example: they are formulated for blocks of a whole number
of bytes and a Toeplitz hash, while here the block is one bit and the hash is constant; with a
one-bit tag and `r = 1` their bound would exceed one. The data tag here has length zero, so the
second part of the packet shown is empty. The example checks the definitions and shows what each
of the two worlds counts.

* An honest attempt without a read (`roundRun`), the check "one is shown". Real world: "yes" in
  16 variants of 32, the pad part of the piece is uniform. Ideal world: for `y = 1` in all 32,
  for `y = 0` in none. The fractions agree: `2 · 16 = 32 + 0`.
* The only channel is read (`spyRun`), the check "what is shown matches what is announced". Real
  world: "yes" in all 32 variants, the strategy knows the piece. Ideal world: 16 for each `y`.
  The fractions are `1` and `1/2`: when all channels of the attempt are read, the two worlds are
  distinguishable in this model. The example says nothing about how tight the bound of
  `toeplitz_key` is. -/
theorem hand_counts :
    hand0 outOf shownOne roundRun = 16 ∧ hand0 (fun _ => 1) shownOne roundRun = 32 ∧
      hand0 (fun _ => 0) shownOne roundRun = 0 ∧
      hand0 outOf agrees spyRun = 32 ∧ hand0 (fun _ => 1) agrees spyRun = 16 ∧
      hand0 (fun _ => 0) agrees spyRun = 16 := by
  decide

end Small

/-! ## Several pieces shown at the end -/

section ManyPlans

variable {d v w c m : Nat}

/-- A strategy `P` in each leaf of which the sender finally seals the blocks with numbers `j`,
`j + 1`, … with the pieces of the list `ns`, in the order of the list. The packets are not
reported to the strategy. -/
def thenSends : List Nat → Nat → {e r q : Nat} → VPlan d v w c m e r q → VPlan d v w c m e r q
  | [], _, _, _, _, P => P
  | n :: ns, j, _, _, _, P => thenSends ns (j + 1) (thenSend n j P)

/-- The strategy requests no block with a number from `j` on. -/
def SkipsFrom (j : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) : Prop :=
  ∀ i, j ≤ i → Skips i P

/-- The supply at the end adds no requests for blocks with other numbers. -/
theorem thenSend_skips (n j i : Nat) (hi : i ≠ j) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Skips i P → Skips i (thenSend n j P)
  | _, _, _, .done, _ => ⟨fun e => hi e.symm, fun _ => trivial⟩
  | _, _, _, .send _ _ next, h => ⟨h.1, fun p => thenSend_skips n j i hi (next p) (h.2 p)⟩
  | _, _, _, .deliver _ _ next, h => fun ok => thenSend_skips n j i hi (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => thenSend_skips n j i hi (next ko to) (h.1 ko to),
      thenSend_skips n j i hi refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => thenSend_skips n j i hi (next acc rp) (h.1 acc rp),
      thenSend_skips n j i hi absent h.2⟩
  | _, _, _, .early _ _ next, h => thenSend_skips n j i hi next h
  | _, _, _, .confirm _ next, h => fun b => thenSend_skips n j i hi (next b) (h b)
  | _, _, _, .restartA next, h => thenSend_skips n j i hi next h
  | _, _, _, .restartB next, h => thenSend_skips n j i hi next h
  | _, _, _, .solo _ _ _ next, h => thenSend_skips n j i hi next h

/-- After the supply of block `j` the strategy still requests no blocks from `j + 1` on. -/
theorem thenSend_skipsFrom (n j : Nat) {e r q : Nat} (P : VPlan d v w c m e r q)
    (h : SkipsFrom j P) : SkipsFrom (j + 1) (thenSend n j P) :=
  fun i hi => thenSend_skips n j i (by omega) P (h i (by omega))

/-- The supply of several pieces at the end does not change how many channels the strategy reads
in each sending. -/
theorem thenSends_incomplete : ∀ (ns : List Nat) (j : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q), P.Incomplete → (thenSends ns j P).Incomplete
  | [], _, _, _, _, _, h => h
  | n :: ns, j, _, _, _, P, h =>
    thenSends_incomplete ns (j + 1) (thenSend n j P) (thenSend_incomplete n j P h)

end ManyPlans

section ManyGame

variable {K : Type} {d v w c m : Nat}

/-- The payoff of a leaf after the sender has sealed, in order, the texts `xs` with the pieces
`ns`: the first text with the first piece, and so on. If the lists have different lengths, the
extra tail of either is not used; in all statements of the module the lengths are equal. -/
def sealLeafs (h : BitVec d → BitVec v) :
    List Nat → List (BitVec d) → LeafPay d v w c m → LeafPay d v w c m
  | n :: ns, x :: xs, Lf => sealLeaf h n x (sealLeafs h ns xs Lf)
  | _, _, Lf => Lf

/-- A continuation to which the rest of the strategy is passed together with the supply of all
the pieces at the end. -/
def afters : List Nat → Nat → Cont K d v w c m → Cont K d v w c m
  | [], _, Cf => Cf
  | n :: ns, j, Cf => after n j (afters ns (j + 1) Cf)

/-- The game on a stream with appended blocks `xs` and a strategy that seals them with the
pieces `ns` at the end is the game on the old stream with the old strategy, in which the leaf
payoff is computed after these sender steps, and the continuation receives the rest of the
strategy together with the supply (`afters`). Assumptions: there are as many blocks as pieces;
the strategy itself requests no block with a number from `codes.length` on (`SkipsFrom`). -/
theorem veilG_thenSends (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (k : K) :
    ∀ (ns : List Nat) (xs : List (BitVec d)), xs.length = ns.length →
      ∀ (codes : List (BitVec d)) {e r q : Nat} (P : VPlan d v w c m e r q),
        SkipsFrom codes.length P →
      ∀ (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (s : Sys) (mm : Memo)
        (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
        (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilG hash h (codes ++ xs) Lf Cf k s mm air lost g st hist
          (thenSends ns codes.length P) pool fl =
        veilG hash h codes (sealLeafs h ns xs Lf) (afters ns codes.length Cf) k s mm air lost g
          st hist P pool fl
  | [], [], _, codes, _, _, _, P, _, Lf, Cf, s, mm, air, lost, g, st, hist, pool, fl => by
    rw [List.append_nil]
    rfl
  | [], _ :: _, hl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => nomatch hl
  | _ :: _, [], hl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => nomatch hl
  | n :: ns, x :: xs, hl, codes, _, _, _, P, sk, Lf, Cf, s, mm, air, lost, g, st, hist, pool,
      fl => by
    have hl' : xs.length = ns.length := Nat.succ.inj hl
    have len : (codes ++ [x]).length = codes.length + 1 := by simp
    have step := veilG_thenSends hash h k ns xs hl' (codes ++ [x]) (thenSend n codes.length P)
      (by rw [len]; exact thenSend_skipsFrom n codes.length P sk) Lf Cf s mm air lost g st hist
      pool fl
    rw [len] at step
    rw [List.append_cons]
    refine step.trans ?_
    exact veilG_thenSend hash h codes x n (sealLeafs h ns xs Lf) (afters ns (codes.length + 1) Cf)
      k P (sk codes.length (Nat.le_refl _)) s mm air lost g st hist pool fl

end ManyGame

section ManySums

variable {K : Type} {d v w c m : Nat}

/-- The sums over sets of values of two independent lists of symbols can be interchanged. -/
theorem cellsSum_swap {S1 C1 S2 C2 : Type} (conc1 : S1 → List C1) (conc2 : S2 → List C2)
    (ss2 : List S2) : ∀ (ss1 : List S1) (F : List C1 → List C2 → Nat),
    cellsSum conc1 ss1 (fun a => cellsSum conc2 ss2 (fun b => F a b)) =
      cellsSum conc2 ss2 (fun b => cellsSum conc1 ss1 (fun a => F a b))
  | [], _ => rfl
  | c0 :: cs, F => by
    show mass (conc1 c0) (fun x => cellsSum conc1 cs
        (fun as => cellsSum conc2 ss2 (fun b => F (x :: as) b))) =
      cellsSum conc2 ss2 (fun b => mass (conc1 c0) (fun x =>
        cellsSum conc1 cs (fun as => F (x :: as) b)))
    refine (mass_congr _ (fun x =>
      cellsSum_swap conc1 conc2 ss2 cs (fun as b => F (x :: as) b))).trans ?_
    exact (cellsSum_mass conc2 (conc1 c0) ss2
      (fun x b => cellsSum conc1 cs (fun as => F (x :: as) b))).symm

/-- A choice that does not depend on the set is taken out of the sum over sets. -/
theorem cellsSum_ite {S C : Type} (conc : S → List C) (ss : List S) (b : Prop) [Decidable b]
    (F G : List C → Nat) :
    cellsSum conc ss (fun xs => if b then F xs else G xs) =
      if b then cellsSum conc ss F else cellsSum conc ss G := by
  by_cases hb : b
  · rw [ite_eq_left hb]
    exact cellsSum_congr conc ss (fun xs => ite_eq_left hb)
  · rw [ite_eq_right hb]
    exact cellsSum_congr conc ss (fun xs => ite_eq_right hb)

/-- A leaf payoff summed over all sets of values. -/
def cellsLeaf {S C : Type} (conc : S → List C) (ss : List S)
    (L : List C → LeafPay d v w c m) : LeafPay d v w c m :=
  fun e s air lost g st hist => cellsSum conc ss (fun xs => L xs e s air lost g st hist)

/-- A payoff at the stop point summed over all sets of values. -/
def cellsCont {S C : Type} (conc : S → List C) (ss : List S)
    (Cn : List C → Cont K d v w c m) : Cont K d v w c m :=
  fun e _ _ stop k s mm air lost g st hist next pool fl =>
    cellsSum conc ss (fun xs => Cn xs e stop k s mm air lost g st hist next pool fl)

/-- Linearity of the count of the game in the payoffs for a sum over sets of values
(`veilG_mass` for each symbol of the list). -/
theorem veilG_cells {S C : Type} (conc : S → List C)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (k : K) :
    ∀ (ss : List S) (L : List C → LeafPay d v w c m) (Cn : List C → Cont K d v w c m)
      {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      cellsSum conc ss (fun xs =>
          veilG hash h codes (L xs) (Cn xs) k s mm air lost g st hist P pool fl) =
        veilG hash h codes (cellsLeaf conc ss L) (cellsCont conc ss Cn) k s mm air lost g st
          hist P pool fl
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | c0 :: cs, L, Cn, _, _, _, P, s, mm, air, lost, g, st, hist, pool, fl => by
    show mass (conc c0) (fun x => cellsSum conc cs (fun xs =>
      veilG hash h codes (L (x :: xs)) (Cn (x :: xs)) k s mm air lost g st hist P pool fl)) = _
    refine (mass_congr _ (fun x => veilG_cells conc hash h codes k cs (fun xs => L (x :: xs))
      (fun xs => Cn (x :: xs)) P s mm air lost g st hist pool fl)).trans ?_
    exact veilG_mass (conc c0) hash h codes (fun x => cellsLeaf conc cs (fun xs => L (x :: xs)))
      (fun x => cellsCont conc cs (fun xs => Cn (x :: xs))) k P s mm air lost g st hist pool fl

/-- After the sender's step, its piece under this number is used up. -/
theorem sendCell_snd (h : BitVec d → BitVec v) (x : BitVec d) (cell : Cell d v) :
    (sendCell h x cell).2.snd = none := by
  rcases cell with ⟨snd, rcv, msg⟩
  cases snd <;> rfl

/-- Which pieces remain with the sender after a step does not depend on the sealed text: the
piece under the number of the step is used up, the others are untouched. -/
theorem heldKey_stepSend (h : BitVec d → BitVec v) (n n' : Nat) (x : BitVec d)
    (st : State d v w c m) :
    heldKey n' (stepSend h n x st).2 = if n' = n then none else heldKey n' st := by
  show (look (⟨none, none, none⟩ : Cell d v) n'
    (modifyAt (sendCell h x) (0, 0) n st.cells).2).snd = _
  rw [Fidelity.modifyAt_snd, Resume.look_upd _ _ rfl]
  by_cases e : n' = n
  · rw [ite_eq_left e, ite_eq_left e]
    exact sendCell_snd h x _
  · rw [ite_eq_right e, ite_eq_right e]
    rfl

/-- A zero text under a piece appends to the log a packet with the pad part of the piece; if the
sender has no piece or it is used, a zero packet. This is about the sender's step; the game step
`send` is not made at all when it disagrees with the ledger (`sealLeaf`). -/
theorem zero_log (h : BitVec d → BitVec v) (n : Nat) (st : State d v w c m) :
    (stepSend h n 0 st).2.log =
      .inr (.sent n (handPacket h outOf (heldKey n st))) :: st.log := by
  rw [stepSend_log, handPacket_zero]

/-- A text shifted by the pad part of the piece appends to the log a packet with the string `y`;
if the sender has no piece or it is used, a zero packet, and the string `y` is not in the log. -/
theorem swap_log (h : BitVec d → BitVec v) (n : Nat) (y : BitVec d) (st : State d v w c m) :
    (stepSend h n (padOr (heldKey n st) ^^^ y) st).2.log =
      .inr (.sent n (handPacket h (fun _ => y) (heldKey n st))) :: st.log := by
  rw [stepSend_log, handPacket_swap]

/-- The leaf payoff of the ideal world for several pieces. The sender seals, in order, with the
pieces `ns`, texts each of which is a string from `ys` shifted by the pad part of its piece at
that moment. If the sender has the piece and it is unused, the string itself gets into the log
(`swap_log`); if not, a zero packet; if the step is not made by the ledger, nothing gets into
the log. Which pieces remain with the sender does not depend on the sealed texts
(`heldKey_stepSend`); the record of the sealed text in the piece does depend on the text, but
the leaf payoffs do not read it. If the lists have different lengths, the extra tail is not
used. -/
def swapLeafs (h : BitVec d → BitVec v) :
    List Nat → List (BitVec d) → LeafPay d v w c m → LeafPay d v w c m
  | n :: ns, y :: ys, Lf => fun e s air lost g st hist =>
    sealLeaf h n (padOr (heldKey n st) ^^^ y) (swapLeafs h ns ys Lf) e s air lost g st hist
  | _, _, Lf => Lf

/-- In a leaf, the sum over all sets of texts of the appended blocks equals the sum over all sets
of strings shown: at each step the shift of the text by the pad part of the piece permutes the
summands. -/
theorem sumLeafs_swap (h : BitVec d → BitVec v) :
    ∀ (ns : List Nat) (Lf : LeafPay d v w c m) (e : Nat) (s : Sys) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)),
      cellsSum (fun _ : Nat => words d) ns
          (fun xs => sealLeafs h ns xs Lf e s air lost g st hist) =
        cellsSum (fun _ : Nat => words d) ns
          (fun ys => swapLeafs h ns ys Lf e s air lost g st hist)
  | [], _, _, _, _, _, _, _, _ => rfl
  | n :: ns, Lf, e, s, air, lost, g, st, hist => by
    have inner : ∀ x : BitVec d,
        cellsSum (fun _ : Nat => words d) ns
            (fun xs => sealLeaf h n x (sealLeafs h ns xs Lf) e s air lost g st hist) =
          cellsSum (fun _ : Nat => words d) ns
            (fun ys => sealLeaf h n x (swapLeafs h ns ys Lf) e s air lost g st hist) := by
      intro x
      show cellsSum (fun _ : Nat => words d) ns (fun xs =>
          if !holdsA s n && aliceSends toBob s n then
            sealLeafs h ns xs Lf e s air lost g st hist
          else sealLeafs h ns xs Lf e s air lost g (stepSend h n x st).2 hist) =
        cellsSum (fun _ : Nat => words d) ns (fun ys =>
          if !holdsA s n && aliceSends toBob s n then
            swapLeafs h ns ys Lf e s air lost g st hist
          else swapLeafs h ns ys Lf e s air lost g (stepSend h n x st).2 hist)
      refine (cellsSum_ite _ ns _ _ _).trans ?_
      refine Eq.trans ?_ (cellsSum_ite _ ns _ _ _).symm
      rw [sumLeafs_swap h ns Lf e s air lost g st hist,
        sumLeafs_swap h ns Lf e s air lost g (stepSend h n x st).2 hist]
    show mass (words d) (fun x => cellsSum (fun _ : Nat => words d) ns
        (fun xs => sealLeaf h n x (sealLeafs h ns xs Lf) e s air lost g st hist)) =
      mass (words d) (fun y => cellsSum (fun _ : Nat => words d) ns
        (fun ys => sealLeaf h n (padOr (heldKey n st) ^^^ y) (swapLeafs h ns ys Lf)
          e s air lost g st hist))
    refine (mass_congr _ inner).trans ?_
    exact (xor_mass (padOr (heldKey n st)) (fun x => cellsSum (fun _ : Nat => words d) ns
      (fun ys => sealLeaf h n x (swapLeafs h ns ys Lf) e s air lost g st hist))).symm

/-- The count of the game of the ideal world for several pieces (`swapLeafs`) under a uniform
hash key of the rounds and a supply of `p` common masks. The steps and stop points are as in
`Carry.carrySum`. -/
def swapSum (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (ns : List Nat)
    (ys : List (BitVec d)) (M : Nat) (T : List (Event d v w c m) → Bool)
    (Cf : Cont K d v w c m) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) : Nat :=
  mass keys fun k => cellsSum (mconc w) (start p) fun pool =>
    veilG hash h codes (swapLeafs h ns ys (leafX M (onHist (seenV T)))) Cf k (init p) [] [] []
      Watch.start State.start [] P pool (fun _ => none)

/-- Averaging over the appended blocks. The sum, over all sets of values of the appended blocks,
of the counts of the game with a strategy that seals them at the end with the pieces `ns` equals
the sum, over all sets of strings, of the counts of the game of the ideal world, in which the
continuation receives the rest of the strategy together with the supply (`afters`). Assumption:
the strategy requests no blocks with numbers from `codes.length` on (`SkipsFrom`). -/
theorem spares_average (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (ns : List Nat) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (sk : SkipsFrom codes.length P) :
    cellsSum (fun _ : Nat => words d) ns (fun xs =>
        carrySum keys hash h (codes ++ xs) M T Cf p (thenSends ns codes.length P)) =
      cellsSum (fun _ : Nat => words d) ns (fun ys =>
        swapSum keys hash h codes ns ys M T (afters ns codes.length Cf) p P) := by
  unfold carrySum carryGame swapSum
  refine (cellsSum_mass _ keys ns _).trans ?_
  refine Eq.trans ?_ (cellsSum_mass _ keys ns _).symm
  refine mass_congr _ (fun k => ?_)
  refine (cellsSum_swap _ _ (start p) ns _).trans ?_
  refine Eq.trans ?_ (cellsSum_swap _ _ (start p) ns _).symm
  refine cellsSum_congr _ _ (fun pool => ?_)
  refine (cellsSum_len _ ns (fun xs hl =>
    veilG_thenSends hash h k ns xs hl codes P sk _ Cf _ _ _ _ _ _ _ _ _)).trans ?_
  refine (veilG_cells _ hash h codes k ns _ (fun _ => afters ns codes.length Cf) P
    _ _ _ _ _ _ _ _ _).trans ?_
  have leaves : cellsLeaf (fun _ : Nat => words d) ns
        (fun xs => sealLeafs h ns xs (leafX M (onHist (seenV T)))) =
      cellsLeaf (fun _ : Nat => words d) ns
        (fun ys => swapLeafs h ns ys (leafX M (onHist (seenV T)))) := by
    funext e s air lost g st hist
    exact sumLeafs_swap h ns _ e s air lost g st hist
  rw [leaves]
  exact (veilG_cells _ hash h codes k ns _ _ P _ _ _ _ _ _ _ _ _).symm

end ManySums

section ManyProfile

/-- Addition of bounds over sets of values: if for each set `xs` of the required length the
numbers `c · A` and `c · B xs` differ by at most `E` in both directions, then `c · A` times the
number of sets and `c` times the sum of `B xs` differ by at most `E` times the number of
sets. -/
theorem cells_bounds {S C : Type} (conc : S → List C) (c A E : Nat) :
    ∀ (ss : List S) (B : List C → Nat),
      (∀ xs, xs.length = ss.length → c * A ≤ c * B xs + E ∧ c * B xs ≤ c * A + E) →
      c * (cellsSize conc ss * A) ≤ c * cellsSum conc ss B + cellsSize conc ss * E ∧
        c * cellsSum conc ss B ≤ c * (cellsSize conc ss * A) + cellsSize conc ss * E
  | [], B, h => by
    show c * (1 * A) ≤ c * B [] + 1 * E ∧ c * B [] ≤ c * (1 * A) + 1 * E
    rw [Nat.one_mul, Nat.one_mul]
    exact h [] rfl
  | s0 :: ss, B, h => by
    have inner := fun x : C => cells_bounds conc c A E ss (fun xs => B (x :: xs))
      (fun xs hl => h (x :: xs) (congrArg (· + 1) hl))
    have outer := sum_bounds (conc s0) c (cellsSize conc ss * A) (cellsSize conc ss * E)
      (fun x => cellsSum conc ss (fun xs => B (x :: xs))) inner
    have e1 : (conc s0).length * cellsSize conc ss * A =
        (conc s0).length * (cellsSize conc ss * A) := Nat.mul_assoc _ _ _
    have e2 : (conc s0).length * cellsSize conc ss * E =
        (conc s0).length * (cellsSize conc ss * E) := Nat.mul_assoc _ _ _
    show c * ((conc s0).length * cellsSize conc ss * A) ≤
        c * mass (conc s0) (fun x => cellsSum conc ss (fun xs => B (x :: xs))) +
          (conc s0).length * cellsSize conc ss * E ∧
      c * mass (conc s0) (fun x => cellsSum conc ss (fun xs => B (x :: xs))) ≤
        c * ((conc s0).length * cellsSize conc ss * A) +
          (conc s0).length * cellsSize conc ss * E
    rw [e1, e2]
    exact outer

/-- The number of sets of strings of `d` bits each, one for each piece number. -/
theorem texts_size (d : Nat) : ∀ ns : List Nat,
    cellsSize (fun _ : Nat => words d) ns = (2^d)^ns.length
  | [] => rfl
  | _ :: ns => by
    show (words d).length * cellsSize (fun _ : Nat => words d) ns = (2^d)^(ns.length + 1)
    rw [WC.words_length, texts_size d ns, Nat.pow_succ, Nat.mul_comm]

variable {s w m : Nat}

/-- Several pieces shown at the end of the strategy and independent random strings: the Toeplitz
profile with equal tag lengths `w + 1`, a block of `s + 1` bytes, a game with a continuation.

The real world is the game `Carry.carrySum` itself: as many zero blocks are appended to the
stream `codes` as there are numbers in the list `ns`, and the strategy `P` in each of its leaves
tells the sender to seal them with the pieces `ns` in order (`thenSends`). The packet of a zero
block shows the pad part of the piece (`zero_log`), so the check `T` sees in the log the pad
parts of those pieces of `ns` that the sender has and that are unused.

The ideal world (`swapSum`) has the same stream `codes` and the same strategy `P`, but in the
leaf, in place of the pad part of each piece, its own string from the set `ys` gets into the log
(`swap_log`); the count is summed over all sets `ys`, that is, the strings are uniform,
independent of each other and of the course of the game. The second part of each packet in both
worlds is the tag of the first under the tag mask of the real piece. A piece is shown once:
after the step it is used up (`heldKey_stepSend`), and a repeated number in the list, like a
missing or already used piece, gives a zero packet in both worlds. If the piece is listed by the
ledger but Alice has no key by the ledger, the step is not made in either world: nothing gets
into the log and the piece is not used up.

The statement: the count of the event "the distinguisher said yes" in the real world, multiplied
by `2^(w+1)` and by the number of sets of strings `(2^(8(s+1)))^|ns|`, is at most the sum of the
counts of the ideal world over all sets, multiplied by `2^(w+1)`, plus `(19r + 3q)` times the
number of sets and the number of all variants of the game; and conversely. That is, the fraction
of "yes" in the real world and the average over sets of the fraction in the ideal world differ by
at most `(19r + 3q) / 2^(w+1)`. The bound does not depend on the number of pieces shown.

The assumptions and bounds are those of `toeplitz_key`, with two differences. The list of
numbers `ns` is named in full before the game. The strategy requests no block with a number from
`codes.length` on (`SkipsFrom`). The rest is the same: the pieces are shown in the leaf, after
all the steps of the strategy. After a stop the count is given to the continuations: in the
real world `C0 kd`, which receives the rest of the strategy already with the supply at the end;
in the ideal world `afters ns codes.length (C1 kd)`, that is, `C1 kd` to which the rest of the
strategy is passed together with the supply. `C0`, `C1` are any bounded continuations. The
theorem does not say that the two parties hold the same pieces. This is a bound for the
model. -/
theorem toeplitz_many (codes : List (BitVec (8 * (s+1)))) (ns : List Nat) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes.length P)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^(w+1) * ((2^(8 * (s+1)))^ns.length * mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes ++ zeros (8 * (s+1)) ns.length) M T (C0 kd) p
          (thenSends ns codes.length P))) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns (fun ys =>
          mass (pubDataKeys s (w+1)) (fun kd =>
            swapSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
              codes ns ys M T (afters ns codes.length (C1 kd)) p P)) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^ns.length *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) ∧
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns (fun ys =>
        mass (pubDataKeys s (w+1)) (fun kd =>
          swapSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes ns ys M T (afters ns codes.length (C1 kd)) p P)) ≤
      2^(w+1) * ((2^(8 * (s+1)))^ns.length * mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (codes ++ zeros (8 * (s+1)) ns.length) M T (C0 kd) p
            (thenSends ns codes.length P))) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^ns.length *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) := by
  have each : ∀ xs : List (BitVec (8 * (s+1))), xs.length = ns.length → _ := fun xs hl =>
    toeplitz_carry (m := m) (codes ++ zeros (8 * (s+1)) ns.length) (codes ++ xs)
      (sameShape_of_length _ _ (by simp [zeros, hl])) p (thenSends ns codes.length P)
      (thenSends_incomplete ns codes.length P inc) T M C0 C1 b0 b1
  have key := cells_bounds (fun _ : Nat => words (8 * (s+1))) (2^(w+1)) _ _ ns _ each
  have ideal : cellsSum (fun _ : Nat => words (8 * (s+1))) ns (fun xs =>
        mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (codes ++ xs) M T (C1 kd) p (thenSends ns codes.length P))) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) ns (fun ys =>
        mass (pubDataKeys s (w+1)) (fun kd =>
          swapSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes ns ys M T (afters ns codes.length (C1 kd)) p P)) := by
    refine (cellsSum_mass _ _ ns _).trans ?_
    refine Eq.trans ?_ (cellsSum_mass _ _ ns _).symm
    exact mass_congr _ (fun kd => spares_average _ _ _ codes ns M T (C1 kd) p P sk)
  rw [texts_size, ideal,
    Nat.mul_left_comm ((2^(8 * (s+1)))^ns.length) (19 * r + 3 * q)] at key
  exact key

set_option exponentiation.threshold 8192 in
/-- The form for the profile `IC-PILOT-3`: a block of 1024 bytes, tags and confirmation string
of 64 bits each. The fraction of the event "the distinguisher said yes" in the world where the
pad parts of the pieces of the list `ns` are finally shown to the check, and the average over
sets of strings of the fraction in the world where independent uniform strings are shown
instead, differ by at most `(19r + 3q) / 2^64`, however many pieces there are in the list. The
second part of each packet shown in both worlds is the tag of the first under the tag mask of
the real piece. The assumptions and bounds are those of `toeplitz_many`, of which this is the
special case `s = 1023`, `w = 63`. -/
theorem pilot3_many {m : Nat} (codes : List (BitVec (8 * (1023+1)))) (ns : List Nat) (p : Nat)
    {e r q : Nat} (P : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes.length P)
    (T : List (Event (8 * (1023+1)) (63+1) (63+1) (63+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^64 * ((2^(8 * (1023+1)))^ns.length * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) (codes ++ zeros (8 * (1023+1)) ns.length) M T (C0 kd) p
          (thenSends ns codes.length P))) ≤
      2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) ns (fun ys =>
          mass (pubDataKeys 1023 (63+1)) (fun kd =>
            swapSum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
              (Toeplitz.hash (63+1) kd) codes ns ys M T (afters ns codes.length (C1 kd))
              p P)) +
        (19 * r + 3 * q) * ((2^(8 * (1023+1)))^ns.length *
          (M * ((pubDataKeys 1023 (63+1)).length *
            ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
              (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
                m)^e))))) ∧
    2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) ns (fun ys =>
        mass (pubDataKeys 1023 (63+1)) (fun kd =>
          swapSum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) codes ns ys M T (afters ns codes.length (C1 kd))
            p P)) ≤
      2^64 * ((2^(8 * (1023+1)))^ns.length * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) (codes ++ zeros (8 * (1023+1)) ns.length) M T (C0 kd) p
            (thenSends ns codes.length P))) +
        (19 * r + 3 * q) * ((2^(8 * (1023+1)))^ns.length *
          (M * ((pubDataKeys 1023 (63+1)).length *
            ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
              (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
                m)^e))))) :=
  toeplitz_many (s := 1023) (w := 63) codes ns p P inc sk T M C0 C1 b0 b1

end ManyProfile

/-! ## Several pieces: checking the definitions on small parameters -/

section ManySmall

/-- A continuation that after a stop gives no variant at all. -/
def mute : Cont Unit 1 0 0 1 0 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => 0

/-- Two honest attempts in a row, under masks 0 and 1, without a read in flight: the sender
obtains pieces 0 and 1. The round tag and the masks here have length zero. -/
def twoRounds : VPlan 1 0 0 1 0 2 2 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((1 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .start 1 (.cons false .nil) (fun _ _ =>
          .land 1 (untouched (((1 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
            (fun _ _ => .confirm 1 (fun _ => .done)) .done) .done)) .done) .done

/-- The same two attempts, but the only channel of the first is read in flight: the condition
"at most `m` channels out of `m + 1`" is violated. At the end the strategy announces the high
bit of the packet that was read, the pad part of piece 0. -/
def spyFirst : VPlan 1 0 0 1 0 2 2 0 :=
  .start 0 (.cons true .nil) (fun ko _ =>
    .land 0 (untouched (((1 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .start 1 (.cons false .nil) (fun _ _ =>
          .land 1 (untouched (((1 + 0) + 1) + (0 + 0)) 1) (untouched 0 1) (fun _ rp => rp)
            (fun _ _ => .confirm 1 (fun _ => say 5 ((seenOne ko).getMsbD 0))) .done) .done))
      .done) .done

/-- The check: the first parts of the last two packets shown are equal to one. -/
def bothOne : List (Event 1 0 0 1 0) → Bool
  | .inr (.sent _ p2) :: .inr (.sent _ p1) :: _ => decide (p1.1 = 1) && decide (p2.1 = 1)
  | _ => false

/-- The check: the first parts of the two packets shown are equal to each other. -/
def sameBits : List (Event 1 0 0 1 0) → Bool
  | .inr (.sent _ p2) :: .inr (.sent _ p1) :: _ => decide (p1.1 = p2.1)
  | _ => false

/-- The check: the first part of the first of the two packets shown matched the bit announced by
the strategy. -/
def agreesFirst : List (Event 1 0 0 1 0) → Bool
  | .inr (.sent _ _) :: .inr (.sent _ p1) :: .inr (.checked n _ _) :: _ =>
    decide (p1.1 = 1) == decide (n = 6)
  | _ => false

/-- The real world with small parameters: at the end the strategy seals zero blocks with the
pieces `ns`. A constant round hash, one hash key, one common mask, an empty original
stream. -/
def real0 {e r q : Nat} (ns : List Nat) (T : List (Event 1 0 0 1 0) → Bool)
    (P : VPlan 1 0 0 1 0 e r q) : Nat :=
  carrySum [()] (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
    (fun _ => (0 : BitVec 0)) ([] ++ zeros 1 ns.length) 1 T mute 1 (thenSends ns 0 P)

/-- The ideal world with the same parameters: the strings `ys` are shown in place of the pad
parts. -/
def ideal0 {e r q : Nat} (ns : List Nat) (ys : List (BitVec 1))
    (T : List (Event 1 0 0 1 0) → Bool) (P : VPlan 1 0 0 1 0 e r q) : Nat :=
  swapSum [()] (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
    (fun _ => (0 : BitVec 0)) [] ns ys 1 T (afters ns 0 mute) 1 P

end ManySmall

section ManyCounts

set_option maxRecDepth 100000 in
/-- The definitions for several pieces are not empty. Small parameters: a block and a
confirmation string of one bit each, the round tag, the masks and the data tag of length zero, a
constant hash, one channel, two attempts; 16 variants in all. The theorems of the module are not
applied to the example: they are formulated for blocks of a whole number of bytes and tags of at
least one bit. The second part of the packets shown is empty here. The example checks the
definitions and shows what each of the two worlds counts.

* Two honest attempts (`twoRounds`), pieces 0 and 1 shown, the check "both first parts shown are
  equal to one". Real world: 4 of 16. Ideal world: 16 for the strings `1, 1` and 0 for the other
  three sets. The fractions agree: `4 · 4 = 16`.
* The same strategy, the check "the two first parts shown are equal to each other": real world 8,
  ideal world 16 for `1, 1` and for `0, 0`, otherwise 0. The fractions agree: `4 · 8 = 32`.
* The same piece named twice: the second packet shown is zero in both worlds, and the check
  "both ones" says "no" in all variants of the real world and for each of the four sets of
  strings of the ideal world.
* The only channel of the first attempt is read (`spyFirst`), the check "the first part shown
  matched the one announced": real world all 16, ideal world 8 for each set. The fractions are
  `1` and `1/2`: when all channels of the attempt are read, the two worlds are distinguishable in
  this model. The example says nothing about how tight the bound of `toeplitz_many` is. -/
theorem many_counts :
    real0 [0, 1] bothOne twoRounds = 4 ∧ ideal0 [0, 1] [1, 1] bothOne twoRounds = 16 ∧
      ideal0 [0, 1] [1, 0] bothOne twoRounds = 0 ∧ ideal0 [0, 1] [0, 1] bothOne twoRounds = 0 ∧
      ideal0 [0, 1] [0, 0] bothOne twoRounds = 0 ∧
      real0 [0, 1] sameBits twoRounds = 8 ∧ ideal0 [0, 1] [1, 1] sameBits twoRounds = 16 ∧
      ideal0 [0, 1] [1, 0] sameBits twoRounds = 0 ∧ ideal0 [0, 1] [0, 1] sameBits twoRounds = 0 ∧
      ideal0 [0, 1] [0, 0] sameBits twoRounds = 16 ∧
      real0 [0, 0] bothOne twoRounds = 0 ∧ ideal0 [0, 0] [1, 1] bothOne twoRounds = 0 ∧
      ideal0 [0, 0] [1, 0] bothOne twoRounds = 0 ∧ ideal0 [0, 0] [0, 1] bothOne twoRounds = 0 ∧
      ideal0 [0, 0] [0, 0] bothOne twoRounds = 0 ∧
      real0 [0, 1] agreesFirst spyFirst = 16 ∧ ideal0 [0, 1] [1, 1] agreesFirst spyFirst = 8 ∧
      ideal0 [0, 1] [1, 0] agreesFirst spyFirst = 8 ∧
      ideal0 [0, 1] [0, 1] agreesFirst spyFirst = 8 ∧
      ideal0 [0, 1] [0, 0] agreesFirst spyFirst = 8 := by
  decide +kernel

end ManyCounts

/-! ## A key supplied at the request of the strategy at any moment -/

section Asked

variable {K : Type} {d v w c m : Nat}

/-- The packet of a uniform text under a piece: the first part of the packet runs over all
strings, the second is its tag under the tag mask of the piece. The sum does not depend on the
pad part of the piece. -/
theorem seal_uniform (h : BitVec d → BitVec v) (s : BitVec (d + v)) (F : Packet d v → Nat) :
    mass (words d) (fun x => F (sealPacket h s x)) =
      mass (words d) (fun y => F (y, tag h (padOf s) y)) := by
  refine (xor_mass (outOf s) (fun x => F (sealPacket h s x))).symm.trans ?_
  refine mass_congr _ (fun y => ?_)
  have e : (outOf s ^^^ y) ^^^ outOf s = y := by
    rw [BitVec.xor_comm (outOf s) y]
    exact xor_cancel_right y (outOf s)
  show F ((outOf s ^^^ y) ^^^ outOf s, tag h (padOf s) ((outOf s ^^^ y) ^^^ outOf s)) =
    F (y, tag h (padOf s) y)
  rw [e]

/-- The packet that the strategy receives at the sender's step. -/
theorem stepSend_fst (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d)
    (st : State d v w c m) :
    (stepSend h n x st).1 = handPacket h (fun s => x ^^^ outOf s) (heldKey n st) := by
  show (modifyAt (sendCell h x) (0, 0) n st.cells).1 = _
  rw [Fidelity.modifyAt_fst (sendCell h x) (0, 0) ⟨none, none, none⟩ rfl n st.cells,
    sendCell_fst]
  rfl

/-- A block appended at the end of the stream does not change the game of a strategy that does
not request it. -/
theorem veilG_skip (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (x : BitVec d)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Skips codes.length P →
      ∀ (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
        (hist : List (BitVec d)) (pool : List (MCell w))
        (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilG hash h (codes ++ [x]) Lf Cf k s mm air lost g st hist P pool fl =
        veilG hash h codes Lf Cf k s mm air lost g st hist P pool fl
  | _, _, _, .done, _, s, mm, air, lost, g, st, hist, pool, fl => rfl
  | _, _, _, .send n' j' next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    rw [getElem?_spare codes x j' sk.1]
    refine feed_congr _ (fun x' => ?_)
      (veilG_skip hash h codes x Lf Cf k (next (0, 0)) (sk.2 _) s mm air lost g st hist pool fl)
    split
    · exact veilG_skip hash h codes x Lf Cf k (next (0, 0)) (sk.2 _) s mm air lost g st hist
        pool fl
    · exact veilG_skip hash h codes x Lf Cf k _ (sk.2 _) s mm air lost g _ hist pool fl
  | _, _, _, .deliver n' p next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_skip hash h codes x Lf Cf k _ (sk _) s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    split
    · refine feed_congr _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact veilG_skip hash h codes x Lf Cf k _ (sk.1 _ _) s mm (i :: air) lost g st hist _ _
    · exact veilG_skip hash h codes x Lf Cf k refused sk.2 s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, sk, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilG]
    split
    · refine feed_congr _ (fun f => ?_) rfl
      exact veilG_skip hash h codes x Lf Cf k _ (sk.1 _ _) _ _ _ _ _ _ hist _ _
    · exact veilG_skip hash h codes x Lf Cf k absent sk.2 s mm air lost g st hist pool fl
  | _, _, _, .early i z next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    split
    · refine feed_congr _ (fun f => ?_)
        (veilG_skip hash h codes x Lf Cf k next sk s mm air (i :: lost) g st hist pool fl)
      split
      · rfl
      · exact veilG_skip hash h codes x Lf Cf k next sk s mm air (i :: lost) g st hist pool fl
    · exact veilG_skip hash h codes x Lf Cf k next sk s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact feed_congr _
      (fun ok => veilG_skip hash h codes x Lf Cf k _ (sk _) _ mm air lost _ st hist pool fl)
      (veilG_skip hash h codes x Lf Cf k (next false) (sk _) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_skip hash h codes x Lf Cf k next sk _ mm air air g st hist pool fl
  | _, _, _, .restartB next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_skip hash h codes x Lf Cf k next sk _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, sk, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact trySolo_congr _ _ _ _ _ rfl
      (fun rest => veilG_skip hash h codes x Lf Cf k next sk _ mm air lost g st hist rest fl)

/-- The step at which the strategy requests a spare block. The strategy asks the sender to seal
the appended block with piece `n` and does not request this block afterwards. The sum of the
counts over all values of the block equals the sum, over all strings `y`, of the counts of the
game on the old stream in which at this step the sender sealed the text `y` shifted by the pad
part of the piece: the strategy receives the packet `handPacket h (fun _ => y)`
(`stepSend_fst`, `handPacket_swap`), that is, the string `y` and its tag under the tag mask of
the real piece if the sender has the piece and it is unused, and a zero packet otherwise, and
continues the game arbitrarily. If by the ledger Alice has no key, the step is not made at all:
the strategy receives a zero packet, and the count does not depend on `y`. -/
theorem ask_average (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (n : Nat)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) {e r q : Nat}
    (next : Packet d v → VPlan d v w c m e r q) (sk : ∀ pkt, Skips codes.length (next pkt))
    (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    mass (words d) (fun x =>
        veilG hash h (codes ++ [x]) Lf Cf k s mm air lost g st hist
          (.send n codes.length next) pool fl) =
      mass (words d) (fun y =>
        if !holdsA s n && aliceSends toBob s n then
          veilG hash h codes Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl
        else
          veilG hash h codes Lf Cf k s mm air lost g
            (stepSend h n (padOr (heldKey n st) ^^^ y) st).2 hist
            (next (stepSend h n (padOr (heldKey n st) ^^^ y) st).1) pool fl) := by
  have unfolded : ∀ x : BitVec d,
      veilG hash h (codes ++ [x]) Lf Cf k s mm air lost g st hist
          (.send n codes.length next) pool fl =
        (if !holdsA s n && aliceSends toBob s n then
          veilG hash h codes Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl
        else
          veilG hash h codes Lf Cf k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl) := by
    intro x
    simp only [veilG]
    rw [getElem?_spare_self]
    show (if !holdsA s n && aliceSends toBob s n then
        veilG hash h (codes ++ [x]) Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl
      else
        veilG hash h (codes ++ [x]) Lf Cf k s mm air lost g (stepSend h n x st).2 hist
          (next (stepSend h n x st).1) pool fl) = _
    split
    · exact veilG_skip hash h codes x Lf Cf k _ (sk _) s mm air lost g st hist pool fl
    · exact veilG_skip hash h codes x Lf Cf k _ (sk _) s mm air lost g _ hist pool fl
  refine (mass_congr _ unfolded).trans ?_
  exact (xor_mass (padOr (heldKey n st)) (fun x =>
    if !holdsA s n && aliceSends toBob s n then
      veilG hash h codes Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl
    else
      veilG hash h codes Lf Cf k s mm air lost g (stepSend h n x st).2 hist
        (next (stepSend h n x st).1) pool fl)).symm

end Asked

section AskedProfile

variable {s w m : Nat}

/-- Keys supplied at the request of the strategy at any moment: the Toeplitz profile with equal
tag lengths `w + 1`, a block of `s + 1` bytes, a game with a continuation (`Carry.carrySum`), any
strategy.

`t` spare blocks are appended to the stream `codes`. The strategy `P` is arbitrary: it may ask
the sender to seal a spare block with any piece, at any moment, receive the packet and act
arbitrarily afterwards, including asking for more.

* The real world: the spare blocks are zero. The packet of a zero block shows the strategy and
  the log the pad part of the named piece (`Carry.seal_zero`): a request for a spare block is a
  supply of a key to the strategy. This happens if the sender has the piece, it is unused and
  the ledger allows the sending. If there is no piece or it is used, the strategy receives a
  zero packet, and the same is written to the log; if by the ledger Alice has no key, the
  strategy receives a zero packet and nothing is written to the log.
* The comparison world: the spare blocks are arbitrary strings; the count is summed over all
  sets, that is, the blocks are uniform, independent of each other and of everything else in the
  game.

The statement: the count of the event "the distinguisher said yes" in the real world, multiplied
by `2^(w+1)` and by the number of sets `(2^(8(s+1)))^t`, is at most the sum of the counts over
all sets of spare blocks, multiplied by `2^(w+1)`, plus `(19r + 3q)` times the number of sets
and the number of all variants of the game; and conversely. That is, the fraction of "yes" in
the real world and the average over sets of the fraction differ by at most
`(19r + 3q) / 2^(w+1)`.

How to read the comparison world. If a spare block is requested once, then at the step of the
request the average over the values of the block is a game in which the strategy receives a
uniform string `y` and its tag under the tag mask of the piece and continues (`ask_average`,
`seal_uniform`). The lemma `ask_average` is proved for one step: for the last appended block and
from the node where it is requested; this reading is not carried through the whole game and for
several spare blocks here, and for strategies with the condition `Ask.Once` it is carried out in
`Ask.lean` (`Ask.ask_spares`, `Ask.toeplitz_ask`). If the strategy requests one spare block
twice under different pieces, in the comparison world it receives two strings whose sum equals
the sum of the pad parts of these pieces: the comparison world is still defined, but it can no
longer be described by independent strings. There is no explicit game "the strategy receives
the strings `ys`" for an arbitrary strategy here: there is one for the supply in the leaf
(`toeplitz_many`), and for a request in the middle of the game there is the lemma about one step
(`ask_average`).

Assumptions: both hash keys are uniform and unknown to the adversary; at the start there are `p`
common masks; in each sending the strategy reads at most `m` channels out of `m + 1`; the
continuations after a stop `C0`, `C1` are any bounded ones, separate in each world. The strategy
chooses the piece numbers and the moments of the requests itself, by everything that it has
received in the game. The theorem does not say that the two parties hold the same piece
(`Agree.toeplitz_agree`). This is a bound for the model. -/
theorem toeplitz_spare (codes : List (BitVec (8 * (s+1)))) (t p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^(w+1) * ((2^(8 * (s+1)))^t * mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes ++ zeros (8 * (s+1)) t) M T (C0 kd) p P)) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun xs =>
          mass (pubDataKeys s (w+1)) (fun kd =>
            carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
              (codes ++ xs) M T (C1 kd) p P)) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^t *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) ∧
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun xs =>
        mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (codes ++ xs) M T (C1 kd) p P)) ≤
      2^(w+1) * ((2^(8 * (s+1)))^t * mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (codes ++ zeros (8 * (s+1)) t) M T (C0 kd) p P)) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^t *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) := by
  have each : ∀ xs : List (BitVec (8 * (s+1))),
      xs.length = (List.replicate t (0 : Nat)).length → _ := fun xs hl =>
    toeplitz_carry (m := m) (codes ++ zeros (8 * (s+1)) t) (codes ++ xs)
      (sameShape_of_length _ _ (by
        rw [List.length_replicate] at hl
        simp [zeros, hl])) p P inc T M C0 C1 b0 b1
  have key := cells_bounds (fun _ : Nat => words (8 * (s+1))) (2^(w+1)) _ _
    (List.replicate t 0) _ each
  rw [texts_size, List.length_replicate,
    Nat.mul_left_comm ((2^(8 * (s+1)))^t) (19 * r + 3 * q)] at key
  exact key

set_option exponentiation.threshold 8192 in
/-- The form for the profile `IC-PILOT-3`: a block of 1024 bytes, tags and confirmation string
of 64 bits each. For any strategy, the fraction of the event "the distinguisher said yes" in the
world where a request for a spare block hands it the pad part of the named piece, and the
average fraction in the world where the spare blocks are uniform and independent, differ by at
most `(19r + 3q) / 2^64`. The assumptions, the reading of the comparison world and the bounds
are those of `toeplitz_spare`, of which this is the special case `s = 1023`, `w = 63`. -/
theorem pilot3_spare {m : Nat} (codes : List (BitVec (8 * (1023+1)))) (t p : Nat) {e r q : Nat}
    (P : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (1023+1)) (63+1) (63+1) (63+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^64 * ((2^(8 * (1023+1)))^t * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) (codes ++ zeros (8 * (1023+1)) t) M T (C0 kd) p P)) ≤
      2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t 0) (fun xs =>
          mass (pubDataKeys 1023 (63+1)) (fun kd =>
            carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
              (Toeplitz.hash (63+1) kd) (codes ++ xs) M T (C1 kd) p P)) +
        (19 * r + 3 * q) * ((2^(8 * (1023+1)))^t *
          (M * ((pubDataKeys 1023 (63+1)).length *
            ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
              (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
                m)^e))))) ∧
    2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t 0) (fun xs =>
        mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) (codes ++ xs) M T (C1 kd) p P)) ≤
      2^64 * ((2^(8 * (1023+1)))^t * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) (codes ++ zeros (8 * (1023+1)) t) M T (C0 kd) p P)) +
        (19 * r + 3 * q) * ((2^(8 * (1023+1)))^t *
          (M * ((pubDataKeys 1023 (63+1)).length *
            ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
              (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
                m)^e))))) :=
  toeplitz_spare (s := 1023) (w := 63) codes t p P inc T M C0 C1 b0 b1

end AskedProfile

/-! ## A key request in the middle of the game: checking the definitions on small parameters -/

section AskedSmall

/-- An honest attempt, then the strategy requests a spare block under piece 0, receives the
packet and announces its first part. -/
def askKey : VPlan 1 0 1 1 0 1 1 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ => .send 0 0 (fun pkt => say 5 (decide (pkt.1 = 1)))))
      .done) .done

/-- The same, but the only channel of the attempt is read in flight: the condition on the
channels is violated. The strategy announces whether the first part of the packet received
matched the high bit of what was read. -/
def spyKey : VPlan 1 0 1 1 0 1 1 0 :=
  .start 0 (.cons true .nil) (fun ko _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .send 0 0 (fun pkt => say 5 (decide (pkt.1.getMsbD 0 = (seenOne ko).getMsbD 0)))))
      .done) .done

/-- The count of the game with a continuation on the stream `xs` under a constant round hash,
one hash key and one common mask; the check reads the announced bit. -/
def asked0 {e r q : Nat} (xs : List (BitVec 1)) (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  carrySum [()] (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) xs 1 (heard 5) (leak false) 1 P

set_option maxRecDepth 100000 in
/-- The definitions are not empty. Small parameters: a block and a confirmation string of one
bit each, a constant round hash, one common mask, one channel; 32 variants in all, one spare
block. The theorems of the module are not applied to the example: they are formulated for blocks
of a whole number of bytes and a Toeplitz hash.

* `askKey`: the strategy receives the packet of the spare block under piece 0 and announces its
  first part. The zero block (the key is supplied): "yes" in 16 variants of 32. The block `1`:
  also 16. The fractions of the real world and of the average agree: `2 · 16 = 16 + 16`.
* `spyKey`: the only channel is read, the strategy compares what it received with what it read.
  The zero block: a match in all 32 variants. The block `1`: in none. The fractions are `1` and
  `1/2`: when all channels of the attempt are read, the two worlds are distinguishable in this
  model. The example says nothing about the tightness of the bound of `toeplitz_spare`. -/
theorem asked_counts :
    asked0 [0] askKey = 16 ∧ asked0 [1] askKey = 16 ∧
      asked0 [0] spyKey = 32 ∧ asked0 [1] spyKey = 0 := by
  decide

end AskedSmall

end Supply
end Retry
