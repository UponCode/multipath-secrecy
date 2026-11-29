import Conceal

set_option autoImplicit false

/-!
# Game with a continuation after a stop, and bounds as fractions (stage M28, statement T31)

`Conceal.lean` bounds the game `Veil.veilX`, which is stopped in two cases: an early answer
matches Alice's string; Bob accepts the adversary's own sending. For "any continuation" there is
only the conditional theorem `Conceal.veil_secrecy_any`: two inequalities between the counts of
the continuing game and of the stopped game stand in its hypotheses, and a one-sided bound is
derived from them. Here the game with a continuation is defined, the relation of its count to the
counts of the stopped game is proved for each stream in both directions, the bound is obtained in
both directions, and the division of the count by the denominator is carried out as a theorem.

## The game

`veilG` is the game `Veil.veilX` in which two places have become parameters: the count of a
strategy leaf and the count at the stop point. With the payoffs of `veilX` itself it yields its
count multiplied by `M` (`veilG_stop`). The steps, the ledger, the mask pool and the randomness of
the attempts are the same.

`carryGame` is the game with a continuation. Up to the stop it goes as `Veil.veilX`. At a strategy
leaf the verdict is given by a test `T` on the log without the round observations, as in
`Conceal.veil_secrecy`. If an early answer matches or Bob accepts the adversary's own sending, the
count is handed to the continuation.

A continuation (`Cont`) is an arbitrary function of the stop step and of the state of the game
before that step. The stop step (`StopAt`) is an early answer with a mask number and a string, or
an adversary's own sending with a mask number, a key and a tag. The state consists of the round
hash key, the ledger of the devices, the memo, the lists of attempts, the mask pool, the attempts
in flight together with their shares, the state of the game with data (pieces, forgery flag, log),
the receiver's history and the rest of the strategy. What the stop step changes in the state (for
example, the key and the masks that Bob derives from the accepted own sending) is computed by the
continuation itself: all the data for this are passed to it. The continuations of the two worlds
are different, so the continuation depends on the stream in any way whatever.

What the continuation does not receive. What the adversary read in flight on attempts that are
already delivered: it is not in the state, it remained only in the choice of the strategy branch,
that is, in the rest of the strategy, which is passed to the continuation. The randomness of the
attempts that are already delivered, beyond what entered the pieces and the masks.

There is one condition on the continuation (`Bounded`): its count is at most `M · veilSize^e`, the
number of variants remaining at the stop point. Here `veilSize^e` is the randomness of the sendings
that have not yet taken place, and `M` is the number of equiprobable variants of the new
randomness that the continuation takes. The count of a leaf is multiplied by `M`, so the weight
of each variant before the stop is preserved. The number `M` is one for the leaf, for both stop
points and for both worlds; different numbers are brought to a common multiple, but this is not
formalized here. For `M = 0` the statements are empty.

Two examples show that the class of bounded continuations is not empty and does not reduce to
constant ones. The constant continuation `leak` gives all variants or none. The continuation
`goOn` plays the same strategy on by the rules of `Veil.veilX` from the state before the stop
step; it is bounded (`goOn_bounded`) because the count of `veilX` from any state is at most the
number of all variants (`veilX_le`).

How this covers the devices. The devices do not know that a stop occurred and go on working by
their own rules. For each variant of the randomness of the game and of the new randomness, the
distinguisher at the end says "yes" or "no". If the behavior of the devices and of the adversary
after the stop is determined by the stop step, the state before it, the rest of the strategy and a
finite number of equiprobable variants of the new randomness, then the number of variants with
the answer "yes" is the count of some bounded continuation, and the theorem applies to it. This is
an argument about how to read the definition; it is not backed in Lean by a separate model of the
devices after the stop.

## What is proved

* `veilG_sub`: if each payoff of one game is at most the sum of the payoffs of two others, then
  the count is at most the sum of the counts. `veilG_le`, `veilX_le`: the count is at most the
  number of all variants for any state.
* `carry_up`, `carry_low`: bridges between the game with a continuation and the stopped game, for
  each stream in both directions: the count of the game with a continuation differs from the count
  of the stopped game "yes or the early answer matched", multiplied by `M`, by at most the count
  of the stopped game "bad outcome or the early answer matched", multiplied by `M`. These are
  lemmas about the definition `carryGame`. They give the conditions `up` and `low` of the theorem
  `Conceal.veil_secrecy_any` literally only for `M = 1`; `carry_secrecy` does not go through that
  theorem and derives the bound anew.
* `carry_secrecy`: secrecy of the content in the game with a continuation, in both directions, as
  a count.
* `secTol_closed`, `badTol_closed`, `veil_fraction`, `carry_fraction`: the same bounds as
  fractions: the statements have no left factor, and on the right stands a coefficient multiplied
  by the number of all variants. The conversion from counts to fractions, formerly done by hand,
  is a theorem here.
* `toeplitz_fraction`, `toeplitz_carry`, `pilot3_carry`: the Toeplitz profile with equal tag
  lengths: the difference of the fractions is at most `(9r + q) / 2^(w+1)` for the stopped game
  and `(19r + 3q) / 2^(w+1)` for the game with a continuation; for `IC-PILOT-3` the denominator is
  `2^64`.
* `carry_total`: the number of all variants of the game with a continuation, the denominator of the
  fractions.
* `carry_counts`: the definitions are not empty; an example in which the whole difference of the
  two counts is created by the continuation.

## What is not here

* The steps before the stop are the steps of the model `Veil.veilX` with all its assumptions: one
  session with a pre-loaded shared secret, one direction, uniform independent randomness, the set
  of channels read is named when the attempt is sent and is at most `m` of `m + 1`, an attempt is
  delivered in one step. The full list is in `Veil.lean` and `Conceal.lean`.
* The distinguisher at the strategy leaf is one and the same deterministic test `T` on the log
  without round observations in both worlds; it does not see the hash key of the data tag or the
  new randomness. What the strategy has received beyond the log, it declares as a leaf
  `Conceal.say`.
* The numbers `r` and `q` are bounds of the strategy in the model, indices of the type
  `Veil.VPlan`. A step `solo` uses up one unit of `r`, and a step `early` one unit of `q` even
  when there is no check or comparison in fact (Bob has no mask, Alice is not waiting for an
  answer). The connection with the counters of the device is not proved here; the rule of the
  bench is described in `pilot/TRANSITIONS.md`.
* The number of published records as an observation of the strategy before the stop. It is not in
  the game; on the bench it corresponds to a session without statuses. After the stop the
  continuation may output anything.
* A continuation with an infinite number of variants of the new randomness or with unequal weights:
  `M` is finite, the variants are equiprobable. Rational weights reduce to this by the choice of
  `M`.
* A model of the devices after the stop and a proof that their behavior is a bounded
  continuation.
* Time, frame sizes and an incomplete set of frames as steps of the game.

The bounds refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Carry

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize)
open Retry.Data
open Retry.Resume (Sys Memo Slot Hold Ev look step init memoFind gives holdsA aliceSends)
open Retry.Defer (takeA takeFly)
open Retry.Publish
open Retry.Fidelity (Watch Common)
open Retry.LateAck (without)
open Retry.Await (mayStart inAir awaits confTest onHist)
open Retry.Veil
open Retry.Conceal

/-! ## The game with payoff rules -/

section Game

variable {d v w c m : Nat}

/-- The payoff rule at a strategy leaf: the count of the leaf given the number of remaining sendings
`e`, the ledger, the lists of attempts, the observer's records, the state of the game with data and
the receiver's history. -/
abbrev LeafPay (d v w c m : Nat) : Type :=
  Nat → Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Nat

/-- The step at which the game `Veil.veilX` is stopped, together with what the adversary named in
it. `early i z` is an early answer with the string `z` to an attempt under mask `i`, and the string
matched. `solo i key tg` is an adversary's own sending to Bob under mask `i` with key `key` and tag
`tg`, and Bob accepted it. -/
inductive StopAt (d v w c : Nat) : Type where
  | early (i : Nat) (z : BitVec c) : StopAt d v w c
  | solo (i : Nat) (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w) : StopAt d v w c

/-- The payoff rule at the point where the game `Veil.veilX` is stopped: the count given the stop
step and the whole state of the game before this step: the number of remaining sendings `e`, the
round hash key, the ledger, the memo, the lists of attempts, the observer's records, the state of
the game with data, the receiver's history, the rest of the strategy, the mask pool and the attempts
in flight. The state is passed as it was before the step: what the step changes in it, the rule
computes itself from the data of the step. -/
abbrev Cont (K : Type) (d v w c m : Nat) : Type :=
  (e : Nat) → {r q : Nat} → StopAt d v w c → K → Sys → Memo → List Nat → List Nat → Watch →
    State d v w c m →
    List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
    VFlights (((d + v) + c) + (w + w)) w m → Nat

/-- The game with reading of an attempt in flight and with payoff rules. The steps are the same as
in `Veil.veilX`; three places differ. At a leaf the count is `Lf`. If an early answer matched
Alice's string or Bob accepted the adversary's own sending, the count is `Cf`; `Cf` receives as its
first argument which of the two steps occurred and what the adversary named in it. The game
`Veil.veilX` is a special case with the multiplier `M` (`veilG_stop`). -/
def veilG {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Nat
  | e, _, _, s, _, air, lost, g, st, hist, .done, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl =>
    feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          veilG hash h codes Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl
        else
          veilG hash h codes Lf Cf k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl)
      (veilG hash h codes Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl =>
    veilG hash h codes Lf Cf k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            veilG hash h codes Lf Cf k s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)))
        0
    else veilG hash h codes Lf Cf k s mm air lost g st hist refused pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl =>
    if inAir s air i then
      feed (fl i) (fun f =>
        veilG hash h codes Lf Cf k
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
    else veilG hash h codes Lf Cf k s mm air lost g st hist absent pool fl
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist next pool fl
          else veilG hash h codes Lf Cf k s mm air (i :: lost) g st hist next pool fl)
        (veilG hash h codes Lf Cf k s mm air (i :: lost) g st hist next pool fl)
    else veilG hash h codes Lf Cf k s mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl =>
    feed (memoFind i mm)
      (fun ok => veilG hash h codes Lf Cf k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl)
      (veilG hash h codes Lf Cf k s mm air lost g st hist (next false) pool fl)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl =>
    veilG hash h codes Lf Cf k (step s .restartA) mm air air g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl =>
    veilG hash h codes Lf Cf k (step s .restartB) mm air lost g st hist next pool fl
  | e, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest =>
        veilG hash h codes Lf Cf k (step s (.stray i)) mm air lost g st hist next rest fl)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The payoff at a leaf of the game `Veil.veilX` with the verdict `W`, multiplied by `M`. -/
def leafX (M : Nat)
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool) :
    LeafPay d v w c m :=
  fun e s air lost g st hist =>
    M * ((if W s air lost g st hist then 1 else 0) * (veilSize (((d + v) + c) + (w + w)) w m)^e)

/-- The payoff of the game `Veil.veilX` at the stop point, multiplied by `M`. For a matched early
answer: all variants. For an accepted adversary's own sending: the verdict on the state with the
forgery flag set. -/
def stopX {K : Type} (M : Nat)
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool) :
    Cont K d v w c m :=
  fun e _ _ stop _ s _ air lost g st hist _ _ _ =>
    match stop with
    | .early _ _ => M * (veilSize (((d + v) + c) + (w + w)) w m)^e
    | .solo _ _ _ =>
      M * ((if W s air lost g ⟨st.cells, true, st.log⟩ hist then 1 else 0) *
        (veilSize (((d + v) + c) + (w + w)) w m)^e)

end Game

/-! ## Auxiliary lemmas about sums -/

section Helpers

/-- The inequality `f ≤ g + h` passes through a choice by presence of a value. -/
theorem feed_le_add {α : Type} (o : Option α) (f g h : α → Nat) (a b c : Nat)
    (hf : ∀ x, f x ≤ g x + h x) (ha : a ≤ b + c) : feed o f a ≤ feed o g b + feed o h c := by
  cases o with
  | none => exact ha
  | some x => exact hf x

/-- The inequality `f ≤ g + h` at each point gives an inequality for sums over a list. -/
theorem mass_le_add {X : Type} (xs : List X) (f g h : X → Nat) (hf : ∀ x, f x ≤ g x + h x) :
    mass xs f ≤ mass xs g + mass xs h := by
  rw [← mass_add]
  exact mass_mono xs hf

/-- The inequality `f ≤ g + h` passes through a single check by Bob. -/
theorem trySolo_le_add {g w : Nat} (a b c : Nat) (f f1 f2 : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : a ≤ b + c)
    (hc : ∀ rs, f rs ≤ f1 rs + f2 rs) :
    trySolo a f hf key tg ob rest ≤
      trySolo b f1 hf key tg ob rest + trySolo c f2 hf key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some bb =>
    show (if tag hf bb key = tg then a else f rest) ≤
      (if tag hf bb key = tg then b else f1 rest) + (if tag hf bb key = tg then c else f2 rest)
    split
    · exact ha
    · exact hc rest

/-- A multiplier passes through a choice by presence of a value. -/
theorem feed_scale_eq {α : Type} (M : Nat) (o : Option α) (f g : α → Nat) (a b : Nat)
    (hf : ∀ x, f x = M * g x) (ha : a = M * b) : feed o f a = M * feed o g b := by
  cases o with
  | none => exact ha
  | some x => exact hf x

/-- A multiplier passes through a sum over a list. -/
theorem mass_scale_eq {X : Type} (M : Nat) (xs : List X) (f g : X → Nat)
    (hf : ∀ x, f x = M * g x) : mass xs f = M * mass xs g := by
  rw [← mass_scale_left]
  exact mass_congr xs hf

/-- A multiplier passes through a single check by Bob. -/
theorem trySolo_scale_eq {g w : Nat} (M a b : Nat) (f f1 : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : a = M * b)
    (hc : ∀ rs, f rs = M * f1 rs) :
    trySolo a f hf key tg ob rest = M * trySolo b f1 hf key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some bb =>
    show (if tag hf bb key = tg then a else f rest) =
      M * (if tag hf bb key = tg then b else f1 rest)
    split
    · exact ha
    · exact hc rest

end Helpers

/-! ## Two basic lemmas about the game with payoffs -/

section Laws

variable {K : Type} {d v w c m : Nat}

/-- The game `Veil.veilX` is the game with payoffs `leafX` and `stopX`: with these payoffs the count
equals the count of `veilX` multiplied by `M`. This holds for any state, pool and attempts in
flight. -/
theorem veilG_stop (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat)
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilG hash h codes (leafX M W) (stopX M W) k s mm air lost g st hist P pool fl =
        M * veilX hash h codes W k s mm air lost g st hist P pool fl
  | _, _, _, .done, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, veilX]
    refine feed_scale_eq M _ _ _ _ _ (fun x => ?_)
      (veilG_stop hash h codes M W k (next (0, 0)) s mm air lost g st hist pool fl)
    split
    · exact veilG_stop hash h codes M W k (next (0, 0)) s mm air lost g st hist pool fl
    · exact veilG_stop hash h codes M W k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, veilX]
    exact veilG_stop hash h codes M W k _ s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, veilX]
    split
    · refine feed_scale_eq M _ _ _ _ _ (fun a => ?_) (Nat.mul_zero M).symm
      refine mass_scale_eq M _ _ _ (fun P => ?_)
      refine mass_scale_eq M _ _ _ (fun sm => ?_)
      exact veilG_stop hash h codes M W k _ s mm (i :: air) lost g st hist _ _
    · exact veilG_stop hash h codes M W k refused s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilG, veilX]
    split
    · refine feed_scale_eq M _ _ _ _ _ (fun f => ?_) (Nat.mul_zero M).symm
      exact veilG_stop hash h codes M W k _ _ _ _ _ _ _ hist _ _
    · exact veilG_stop hash h codes M W k absent s mm air lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, veilX]
    split
    · refine feed_scale_eq M _ _ _ _ _ (fun f => ?_)
        (veilG_stop hash h codes M W k next s mm air (i :: lost) g st hist pool fl)
      split
      · rfl
      · exact veilG_stop hash h codes M W k next s mm air (i :: lost) g st hist pool fl
    · exact veilG_stop hash h codes M W k next s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, veilX]
    exact feed_scale_eq M _ _ _ _ _
      (fun ok => veilG_stop hash h codes M W k _ _ mm air lost _ st hist pool fl)
      (veilG_stop hash h codes M W k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, veilX]
    exact veilG_stop hash h codes M W k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, veilX]
    exact veilG_stop hash h codes M W k next _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, veilX]
    exact trySolo_scale_eq M _ _ _ _ _ _ _ _ _ rfl
      (fun rest => veilG_stop hash h codes M W k next _ mm air lost g st hist rest fl)

/-- If each payoff of the first game is at most the sum of the payoffs of the second and the third,
then the count of the first game is at most the sum of the counts of the second and the third. The
steps of the three games are the same, so the inequality passes through all the sums over the
randomness. This holds for any state, pool and attempts in flight. -/
theorem veilG_sub (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (La Lb Lc : LeafPay d v w c m) (Ca Cb Cc : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist,
      La e s air lost g st hist ≤ Lb e s air lost g st hist + Lc e s air lost g st hist)
    (hC : ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g st hist
        (next : VPlan d v w c m e r q) pool fl,
      Ca e stop k s mm air lost g st hist next pool fl ≤
        Cb e stop k s mm air lost g st hist next pool fl +
          Cc e stop k s mm air lost g st hist next pool fl)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilG hash h codes La Ca k s mm air lost g st hist P pool fl ≤
        veilG hash h codes Lb Cb k s mm air lost g st hist P pool fl +
          veilG hash h codes Lc Cc k s mm air lost g st hist P pool fl
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _ => hL _ s air lost g st hist
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    refine feed_le_add _ _ _ _ _ _ _ (fun x => ?_)
      (veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k (next (0, 0)) s mm air
        lost g st hist pool fl)
    split
    · exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k (next (0, 0)) s mm
        air lost g st hist pool fl
    · exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k _ s mm air lost g _
        hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k _ s mm air lost g _ _
      pool fl
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k _ s mm (i :: air)
        lost g st hist _ _
    · exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k refused s mm air
        lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k _ _ _ _ _ _ _ hist
        _ _
    · exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k absent s mm air
        lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k next s mm air
          (i :: lost) g st hist pool fl)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k next s mm air
          (i :: lost) g st hist pool fl
    · exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k next s mm air lost
        g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k _ _ mm air
        lost _ st hist pool fl)
      (veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k (next false) s mm air
        lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k next _ mm air air g
      st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k next _ mm air lost g
      st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest => veilG_sub hash h codes La Lb Lc Ca Cb Cc hL hC k next _ mm
        air lost g st hist rest fl)

/-- A count bounded in each branch is bounded also after a choice by presence of a value. -/
theorem feed_le {α : Type} (o : Option α) (f : α → Nat) (a n : Nat) (hf : ∀ x, f x ≤ n)
    (ha : a ≤ n) : feed o f a ≤ n := by
  cases o with
  | none => exact ha
  | some x => exact hf x

/-- A count bounded in both branches is bounded also after a single check by Bob. -/
theorem trySolo_le {g w : Nat} (a n : Nat) (f : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : a ≤ n) (hc : ∀ rs, f rs ≤ n) :
    trySolo a f hf key tg ob rest ≤ n := by
  cases ob with
  | none => exact hc rest
  | some bb =>
    show (if tag hf bb key = tg then a else f rest) ≤ n
    split
    · exact ha
    · exact hc rest

/-- A verdict selects at most all the variants. -/
theorem verdict_le (b : Bool) (n : Nat) : (if b then 1 else 0) * n ≤ n := by
  cases b with
  | false =>
    show 0 * n ≤ n
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | true =>
    show 1 * n ≤ n
    rw [Nat.one_mul]
    exact Nat.le_refl _

/-- The payoff of the stopped game at the stop point is at most the number of all variants. -/
theorem stopX_le (M e : Nat) {r q : Nat}
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (next : VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    stopX (K := K) M W e stop k s mm air lost g st hist next pool fl ≤
      M * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  cases stop with
  | early i z => exact Nat.le_refl _
  | solo i key tg => exact Nat.mul_le_mul_left M (verdict_le _ _)

/-- The count of a game with payoffs is at most the number of all variants if each payoff is at most
the number of variants remaining at its point, multiplied by `B`. This holds for any state, mask
pool and attempts in flight: unlike `Veil.veil_total`, this is an upper bound, not an equality. -/
theorem veilG_le (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (B : Nat) (Lf : LeafPay d v w c m)
    (Cf : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist,
      Lf e s air lost g st hist ≤ B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
    (hC : ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g st hist
        (next : VPlan d v w c m e r q) pool fl,
      Cf e stop k s mm air lost g st hist next pool fl ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilG hash h codes Lf Cf k s mm air lost g st hist P pool fl ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _ => hL _ s air lost g st hist
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    refine feed_le _ _ _ _ (fun x => ?_)
      (veilG_le hash h codes B Lf Cf hL hC k (next (0, 0)) s mm air lost g st hist pool fl)
    split
    · exact veilG_le hash h codes B Lf Cf hL hC k (next (0, 0)) s mm air lost g st hist pool fl
    · exact veilG_le hash h codes B Lf Cf hL hC k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_le hash h codes B Lf Cf hL hC k _ s mm air lost g _ _ pool fl
  | _, _, _, .start (e := e) i taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    split
    · refine feed_le _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine Nat.le_trans (mass_mono _ (fun P => mass_mono _ (fun sm =>
        veilG_le hash h codes B Lf Cf hL hC k _ s mm (i :: air) lost g st hist _ _))) ?_
      rw [mass_const, mass_const, WC.tapes_length, WC.tapes_length, WC.words_length,
        WC.words_length]
      show (2^(((d + v) + c) + (w + w)))^(m+1) * ((2^w)^m *
          (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)) ≤
        B * ((veilSize (((d + v) + c) + (w + w)) w m)^e *
          ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^m))
      exact Nat.le_of_eq (by ac_rfl)
    · exact veilG_le hash h codes B Lf Cf hL hC k refused s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilG]
    split
    · refine feed_le _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact veilG_le hash h codes B Lf Cf hL hC k _ _ _ _ _ _ _ hist _ _
    · exact veilG_le hash h codes B Lf Cf hL hC k absent s mm air lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    split
    · refine feed_le _ _ _ _ (fun f => ?_)
        (veilG_le hash h codes B Lf Cf hL hC k next s mm air (i :: lost) g st hist pool fl)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilG_le hash h codes B Lf Cf hL hC k next s mm air (i :: lost) g st hist pool
          fl
    · exact veilG_le hash h codes B Lf Cf hL hC k next s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact feed_le _ _ _ _
      (fun ok => veilG_le hash h codes B Lf Cf hL hC k _ _ mm air lost _ st hist pool fl)
      (veilG_le hash h codes B Lf Cf hL hC k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_le hash h codes B Lf Cf hL hC k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact veilG_le hash h codes B Lf Cf hL hC k next _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG]
    exact trySolo_le _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest => veilG_le hash h codes B Lf Cf hL hC k next _ mm air lost g st hist rest fl)

/-- The count of the stopped game `Veil.veilX` is at most the number of all variants, for any
verdict, state, mask pool and attempts in flight. -/
theorem veilX_le (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool)
    (k : K) {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    veilX hash h codes W k s mm air lost g st hist P pool fl ≤
      (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  have le := veilG_le hash h codes 1 (leafX 1 W) (stopX 1 W)
    (fun e s air lost g st hist => Nat.mul_le_mul_left 1 (verdict_le _ _))
    (fun e r q stop k s mm air lost g st hist next pool fl =>
      stopX_le 1 e W stop k s mm air lost g st hist next pool fl)
    k P s mm air lost g st hist pool fl
  rw [veilG_stop, Nat.one_mul, Nat.one_mul] at le
  exact le

/-- An example of a continuation that depends on the whole state: after the stop the same strategy
is played out by the rules of `Veil.veilX` from the state before the stop step, with the verdict
`W`; the stop step itself is considered not to have taken place. This is not a description of the
devices but an example showing that the class of bounded continuations does not reduce to constant
ones. -/
def goOn (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool) :
    Cont K d v w c m :=
  fun _ _ _ _ k s mm air lost g st hist next pool fl =>
    veilX hash h codes W k s mm air lost g st hist next pool fl

end Laws

/-! ## The game with a continuation after a stop -/

section Carry

variable {K KD : Type} {d v w c m : Nat}

/-- The continuation is bounded: its count is at most the number of all variants remaining at the
stop point. This is `M · veilSize^e`: the randomness of the `e` sendings that have not yet taken
place and `M` equiprobable variants of the new randomness that the continuation takes. There is no
other condition on the continuation. -/
def Bounded (M : Nat) (F : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (next : VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m),
    F e stop k s mm air lost g st hist next pool fl ≤
      M * (veilSize (((d + v) + c) + (w + w)) w m)^e

/-- The game with a continuation, from the start. The steps are as in `Veil.veilX`; the ledger
starts with `p` spare masks for each party; the mask pool of the game is the parameter `pool`. The
differences from `Veil.veilGame`: * At a strategy leaf the count is `M` times the number of variants
of the remaining sendings if the test `T` on the log without round observations said "yes", and zero
otherwise. * If an early answer matched Alice's string, the game does not count "yes" but hands the
count to the continuation `Cf` with the step `StopAt.early`. * If Bob accepted the adversary's
own sending, the game hands the count to the continuation `Cf` with the step `StopAt.solo`; the
state is passed as it was before Bob's step. The continuation is an arbitrary function of the stop
step and of the state of the game before it: the hash key, the ledger, the memo, the mask pool, the
attempts in flight, the state of the game with data, the receiver's history and the rest of the
strategy. It depends on the stream in any way whatever: for each stream the continuation is its own.
The number `M` is the number of equiprobable variants of the new randomness of the continuation; the
count of a variant without a stop is multiplied by `M`, so the weights of the variants before the
stop are preserved. -/
def carryGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (k : K) (p : Nat)
    {e r q : Nat} (P : VPlan d v w c m e r q) (pool : List (MCell w)) : Nat :=
  veilG hash h codes (leafX M (onHist (seenV T))) Cf k (init p) [] [] [] Watch.start
    State.start [] P pool (fun _ => none)

/-- The same game with a uniform round hash key and a pool of `p` shared masks. -/
def carrySum (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) : Nat :=
  mass keys fun k => cellsSum (mconc w) (start p) fun pool =>
    carryGame hash h codes M T Cf k p P pool

/-- The inequality `F ≤ M · G + M · H` at each point gives an inequality for sums over hash keys and
pools. -/
theorem sums_up (keys : List K) (syms : List MSym) (M : Nat)
    (F G H : K → List (MCell w) → Nat)
    (hp : ∀ k pool, F k pool ≤ M * G k pool + M * H k pool) :
    mass keys (fun k => cellsSum (mconc w) syms (fun pool => F k pool)) ≤
      M * mass keys (fun k => cellsSum (mconc w) syms (fun pool => G k pool)) +
        M * mass keys (fun k => cellsSum (mconc w) syms (fun pool => H k pool)) := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_add]
  refine mass_mono keys (fun k => ?_)
  show cellsSum (mconc w) syms (fun pool => F k pool) ≤
    M * cellsSum (mconc w) syms (fun pool => G k pool) +
      M * cellsSum (mconc w) syms (fun pool => H k pool)
  rw [← Confirm.Loss.cellsSum_scale_left, ← Confirm.Loss.cellsSum_scale_left,
    ← Confirm.Loss.cellsSum_add]
  exact Confirm.Loss.cellsSum_mono _ _ (fun pool => hp k pool)

/-- The inequality `M · G ≤ F + M · H` at each point gives an inequality for sums over hash keys and
pools. -/
theorem sums_low (keys : List K) (syms : List MSym) (M : Nat)
    (F G H : K → List (MCell w) → Nat)
    (hp : ∀ k pool, M * G k pool ≤ F k pool + M * H k pool) :
    M * mass keys (fun k => cellsSum (mconc w) syms (fun pool => G k pool)) ≤
      mass keys (fun k => cellsSum (mconc w) syms (fun pool => F k pool)) +
        M * mass keys (fun k => cellsSum (mconc w) syms (fun pool => H k pool)) := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_add]
  refine mass_mono keys (fun k => ?_)
  show M * cellsSum (mconc w) syms (fun pool => G k pool) ≤
    cellsSum (mconc w) syms (fun pool => F k pool) +
      M * cellsSum (mconc w) syms (fun pool => H k pool)
  rw [← Confirm.Loss.cellsSum_scale_left, ← Confirm.Loss.cellsSum_scale_left,
    ← Confirm.Loss.cellsSum_add]
  exact Confirm.Loss.cellsSum_mono _ _ (fun pool => hp k pool)

/-- The payoff of the stopped game with the verdict "bad outcome" at either of the two stop points
is all variants. -/
theorem stopX_bad (M e : Nat) {r q : Nat} (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    (next : VPlan d v w c m e r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    stopX (K := K) M (onHist badH) e stop k s mm air lost g st hist next pool fl =
      M * (veilSize (((d + v) + c) + (w + w)) w m)^e := by
  cases stop with
  | early i z => rfl
  | solo i key tg =>
    show M * (1 * (veilSize (((d + v) + c) + (w + w)) w m)^e) = _
    rw [Nat.one_mul]

/-- The continuation `goOn` is bounded: playing the same strategy on by the rules of the stopped
game counts no more variants than remain. -/
theorem goOn_bounded (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool) :
    Bounded 1 (goOn hash h codes W) := by
  intro e r q stop k s mm air lost g st hist next pool fl
  rw [Nat.one_mul]
  exact veilX_le hash h codes W k next s mm air lost g st hist pool fl

/-- The upper bridge, derived from the definition of the game: the count of the game with a
continuation is at most the count of the stopped game "yes or the early answer matched" plus the
count of the stopped game "bad outcome or the early answer matched", both multiplied by `M`. The
condition is that the continuations are bounded. The hashes, the stream, the strategy and the test
are arbitrary. -/
theorem carry_up (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (bC : Bounded M Cf)
    (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) :
    carrySum keys hash h codes M T Cf p P ≤
      M * veilSum keys hash h codes (seenV T) p P + M * veilSum keys hash h codes badH p P := by
  refine sums_up keys (start p) M _ _ _ (fun k pool => ?_)
  have sub := veilG_sub hash h codes (leafX M (onHist (seenV T)))
    (leafX M (onHist (seenV T))) (leafX M (onHist badH)) Cf
    (stopX M (onHist (seenV T))) (stopX M (onHist badH))
    (fun _ _ _ _ _ _ _ => Nat.le_add_right _ _)
    (fun e r q stop k s mm air lost g st hist next pool fl => by
      rw [stopX_bad]
      exact Nat.le_trans (bC e r q stop k s mm air lost g st hist next pool fl)
        (Nat.le_add_left _ _))
    k P (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)
  rw [veilG_stop, veilG_stop] at sub
  exact sub

/-- The lower bridge, derived from the definition of the game: the count of the stopped game "yes or
the early answer matched", multiplied by `M`, is at most the count of the game with a continuation
plus the count of the stopped game "bad outcome or the early answer matched", multiplied by `M`.
There are no conditions on the continuations. -/
theorem carry_low (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) :
    M * veilSum keys hash h codes (seenV T) p P ≤
      carrySum keys hash h codes M T Cf p P + M * veilSum keys hash h codes badH p P := by
  refine sums_low keys (start p) M _ _ _ (fun k pool => ?_)
  have sub := veilG_sub hash h codes (leafX M (onHist (seenV T)))
    (leafX M (onHist (seenV T))) (leafX M (onHist badH)) (stopX M (onHist (seenV T))) Cf
    (stopX M (onHist badH))
    (fun _ _ _ _ _ _ _ => Nat.le_add_right _ _)
    (fun e r q stop k s mm air lost g st hist next pool fl => by
      rw [stopX_bad]
      exact Nat.le_trans (stopX_le M e _ stop k s mm air lost g st hist next pool fl)
        (Nat.le_add_left _ _))
    k P (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)
  rw [veilG_stop, veilG_stop] at sub
  exact sub

/-- The full count of the game with a continuation: if the test always says "yes" and both
continuations give all variants, the count is `M` times the number of hash keys, the number of pools
and `veilSize^e`. This is the denominator of the fractions in the bounds for the game with a
continuation. -/
theorem carry_total (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) :
    mass keys (fun k => cellsSum (mconc w) (start p) (fun pool =>
      veilG hash h codes (leafX M (fun _ _ _ _ _ _ => true))
        (stopX M (fun _ _ _ _ _ _ => true)) k (init p) [] [] [] Watch.start State.start []
        P pool (fun _ => none))) =
      M * (keys.length * (cellsSize (mconc w) (start p) *
        (veilSize (((d + v) + c) + (w + w)) w m)^e)) := by
  rw [← veil_total_sum keys hash h codes p P inc]
  show _ = M * mass keys (fun k => cellsSum (mconc w) (start p) (fun pool =>
    veilGame hash h codes (fun _ _ => true) k p P pool))
  rw [← mass_scale_left]
  refine mass_congr keys (fun k => ?_)
  rw [← Confirm.Loss.cellsSum_scale_left]
  exact Confirm.Loss.cellsSum_congr _ _ (fun pool => veilG_stop hash h codes M _ k P _ _ _ _
    _ _ _ pool _)

/-- The addition on the right-hand side of `Conceal.veil_secrecy`, as a count: the term for key
secrecy and the term for early answers. As a fraction this is `8r · (1 / 2^(d+v+c+2w) + share /
keys.length) + q / 2^c` (`secTol_closed`). -/
def secTol (keys : List K) (share dk d v w c m p e r q : Nat) : Nat :=
  ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
    (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
        (dk * (2 * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)))) +
      (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        (dk * (keys.length * (cellsSize (mconc w) (start p) *
          (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))))))

/-- The right-hand side of `Conceal.veil_bad_bound`, as a count. As a fraction it is `r · bound / dk
+ 4r · (1 / 2^(d+v+c+2w) + share / keys.length) + q / 2^c` (`badTol_closed`). -/
def badTol (keys : List K) (share bound dk d v w c m p e r q : Nat) : Nat :=
  ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
    (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
      ((keys.length * 2^(((d + v) + c) + (w + w)))^r *
          (keys.length * (cellsSize (mconc w) (start p) * (r * bound * vol d v w c m r))) +
        dk * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r))) +
      (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        (dk * (keys.length * (cellsSize (mconc w) (start p) *
          (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))))))

/-- The arithmetic of the two-sided bound: the bridges of one world from above and of the other from
below, the bound for the stopped game and the bounds on the fractions of stops give a bound for the
game with a continuation. -/
theorem carry_arith (a A C M K0 K1 W0 W1 B0 B1 Z D : Nat) (up : K0 ≤ M * W0 + M * B0)
    (low : M * W1 ≤ K1 + M * B1) (main : a * (A * (C * W0)) ≤ a * (A * (C * W1)) + Z)
    (bad0 : a * (A * (C * B0)) ≤ D) (bad1 : a * (A * (C * B1)) ≤ D) :
    a * (A * (C * K0)) ≤ a * (A * (C * K1)) + M * (Z + (D + D)) := by
  have u := Nat.mul_le_mul_left a (Nat.mul_le_mul_left A (Nat.mul_le_mul_left C up))
  have l := Nat.mul_le_mul_left a (Nat.mul_le_mul_left A (Nat.mul_le_mul_left C low))
  have mm := Nat.mul_le_mul_left M main
  have m0 := Nat.mul_le_mul_left M bad0
  have m1 := Nat.mul_le_mul_left M bad1
  have sc : ∀ X : Nat, a * (A * (C * (M * X))) = M * (a * (A * (C * X))) := fun X => by
    ac_rfl
  have e0 : a * (A * (C * (M * W0 + M * B0))) =
      M * (a * (A * (C * W0))) + M * (a * (A * (C * B0))) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, sc, sc]
  have e1 : a * (A * (C * (K1 + M * B1))) =
      a * (A * (C * K1)) + M * (a * (A * (C * B1))) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, sc]
  have e2 : M * (a * (A * (C * W1)) + Z) = M * (a * (A * (C * W1))) + M * Z :=
    Nat.mul_add _ _ _
  have e3 : M * (Z + (D + D)) = M * Z + (M * D + M * D) := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [e0] at u
  rw [sc, e1] at l
  rw [e2] at mm
  rw [e3]
  omega

/-- Secrecy of the content in the game with a continuation after a stop, in both directions. One
session with a ready shared secret of `p` shared masks; the attempt tag is split across channels
together with the key; the round hash is an exact XOR-universal family; the data tag hash is a
family with the bound `bound`, `dkeys.length ≤ bound · 2^v`; the hash keys, the mask pool and the
randomness of the attempts are uniform and independent. Two streams of one shape (`SameShape`), the
same strategy `P` which in each sending reads at most `m` channels of `m + 1`, the same test `T` on
the log without round observations. The game is `carryGame`: up to the stop it goes as `Veil.veilX`,
and after a matched early answer or an adversary's own sending accepted by Bob the count is handed
to the continuation. The continuations in the two worlds are arbitrary and different (`C0` and `C1`;
they may depend on the key of the data tag hash and implicitly on the stream); there is one
condition, boundedness (`Bounded`): the count of the continuation is at most the number of variants
remaining at the stop point, taking into account the `M` variants of the new randomness. The
strategy `P`, the test `T` and the number `M` are the same in the two worlds; `T` does not depend on
the key of the data tag hash. For `M = 0` the statement is empty. The statement. The count of the
event "the distinguisher said 'yes'" in the first world is at most the count in the second plus `M ·
(secTol + 2 · badTol)`, and vice versa. As a fraction this is `8r · (1 / 2^(d+v+c+2w) + share /
keys.length) + q / 2^c + 2 · (r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share /
keys.length) + q / 2^c)`; the division by the denominator is carried out in `carry_fraction`. The
bridges between the game with a continuation and the stopped game are here not conditions but the
lemmas `carry_up` and `carry_low`. What the statement does not say. The steps before the stop are
the steps of the model `Veil.veilX` with all its assumptions. What exactly the devices do after the
stop is not defined: the statement holds for any bounded continuation of type `Cont`. That the
behavior of the devices is written as such a continuation is not proved here; this is a reading of
the definition, discussed in the module header. -/
theorem carry_secrecy {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (codes0 codes1 : List (BitVec d)) (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) (T : List (Event d v w c m) → Bool)
    (M : Nat) (C0 C1 : KD → Cont K d v w c m) (b0 : ∀ kd, Bounded M (C0 kd))
    (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r *
          mass dkeys (fun kd =>
            carrySum keys hash (dhash kd) codes0 M T (C0 kd) p P))) ≤
      2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r *
          mass dkeys (fun kd =>
            carrySum keys hash (dhash kd) codes1 M T (C1 kd) p P))) +
        M * (secTol keys share dkeys.length d v w c m p e r q +
          (badTol keys share bound dkeys.length d v w c m p e r q +
            badTol keys share bound dkeys.length d v w c m p e r q)) ∧
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r *
          mass dkeys (fun kd =>
            carrySum keys hash (dhash kd) codes1 M T (C1 kd) p P))) ≤
      2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r *
          mass dkeys (fun kd =>
            carrySum keys hash (dhash kd) codes0 M T (C0 kd) p P))) +
        M * (secTol keys share dkeys.length d v w c m p e r q +
          (badTol keys share bound dkeys.length d v w c m p e r q +
            badTol keys share bound dkeys.length d v w c m p e r q)) := by
  have one : ∀ (cA cB : List (BitVec d)) (_ : SameShape cA cB)
      (CA CB : KD → Cont K d v w c m) (_ : ∀ kd, Bounded M (CA kd)),
      2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
            (roundSize (((d + v) + c) + (w + w)) m)^r *
            mass dkeys (fun kd =>
              carrySum keys hash (dhash kd) cA M T (CA kd) p P))) ≤
        2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
            (roundSize (((d + v) + c) + (w + w)) m)^r *
            mass dkeys (fun kd =>
              carrySum keys hash (dhash kd) cB M T (CB kd) p P))) +
          M * (secTol keys share dkeys.length d v w c m p e r q +
            (badTol keys share bound dkeys.length d v w c m p e r q +
              badTol keys share bound dkeys.length d v w c m p e r q)) := by
    intro cA cB sameAB CA CB bA
    have main := veil_secrecy dkeys dhash xu cA cB sameAB p P inc T
    have badA := veil_bad_bound xu axu big cA p P inc
    have badB := veil_bad_bound xu axu big cB p P inc
    have upA : mass dkeys (fun kd =>
          carrySum keys hash (dhash kd) cA M T (CA kd) p P) ≤
        M * mass dkeys (fun kd => veilSum keys hash (dhash kd) cA (seenV T) p P) +
          M * mass dkeys (fun kd => veilSum keys hash (dhash kd) cA badH p P) := by
      rw [← mass_scale_left, ← mass_scale_left, ← mass_add]
      exact mass_mono dkeys (fun kd =>
        carry_up keys hash (dhash kd) cA M T (CA kd) (bA kd) p P)
    have lowB : M * mass dkeys (fun kd => veilSum keys hash (dhash kd) cB (seenV T) p P) ≤
        mass dkeys (fun kd => carrySum keys hash (dhash kd) cB M T (CB kd) p P) +
          M * mass dkeys (fun kd => veilSum keys hash (dhash kd) cB badH p P) := by
      rw [← mass_scale_left, ← mass_scale_left, ← mass_add]
      exact mass_mono dkeys (fun kd =>
        carry_low keys hash (dhash kd) cB M T (CB kd) p P)
    exact carry_arith _ _ _ M _ _ _ _ _ _ _ _ upA lowB main badA badB
  exact ⟨one codes0 codes1 same C0 C1 b0, one codes1 codes0 (fun j => (same j).symm) C1 C0 b1⟩

end Carry

/-! ## Normalization: from counts to fractions -/

section Normal

/-- Expanding brackets: a sum under two factors. -/
theorem dist2 (N X Y Q : Nat) : N * (X + Y) * Q = N * X * Q + N * Y * Q := by
  simp only [Nat.mul_add, Nat.add_mul]

/-- Expanding brackets: a sum under four factors and one more summand. -/
theorem dist3 (N a b U V Y Q : Nat) :
    N * (a * (b * (U + V)) + Y) * Q =
      N * (a * (b * U)) * Q + N * (a * (b * V)) * Q + N * Y * Q := by
  simp only [Nat.mul_add, Nat.add_mul]

/-- The left factor of the bounds, multiplied by the number of all variants, as a single product. -/
theorem den_arith (Ne Ve We WRe Re Rr c2 D1r Gr dk kl cs : Nat) (hN : Ne = Ve * We)
    (hC : WRe = We * Re) :
    c2 * (D1r * Gr * (WRe * Rr)) * (dk * (kl * (cs * Ve))) =
      Ne * c2 * Re * dk * cs * D1r * kl * Rr * Gr := by
  subst hN hC
  ac_rfl

/-- The arithmetic of the closed form of the secrecy addition. -/
theorem sec_arith (Ne c2 Re Rr Gr dk cs sl D1r kl q r D1 ks vl Rer : Nat)
    (hs : sl * D1 = 4 * (r * (ks * (D1r * (kl * vl))))) (hv : vl = Rr * Gr)
    (hR : Rer = Re * Rr) :
    Ne * (c2 * (Re * (dk * (2 * (cs * sl)))) + D1r * Gr * (dk * (kl * (cs * (q * Rer))))) *
        (D1 * c2) =
      (8 * r * ks * c2 + q * D1) * (Ne * c2 * Re * dk * cs * D1r * kl * Rr * Gr) := by
  subst hv hR
  have a1 : Ne * (c2 * (Re * (dk * (2 * (cs * sl))))) * (D1 * c2) =
      Ne * c2 * Re * dk * 2 * cs * c2 * (sl * D1) := by ac_rfl
  have a2 : Ne * c2 * Re * dk * 2 * cs * c2 * (4 * (r * (ks * (D1r * (kl * (Rr * Gr)))))) =
      8 * r * ks * c2 * (Ne * c2 * Re * dk * cs * D1r * kl * Rr * Gr) := by
    show _ = 2 * 4 * r * ks * c2 * (Ne * c2 * Re * dk * cs * D1r * kl * Rr * Gr)
    ac_rfl
  have a3 : Ne * (D1r * Gr * (dk * (kl * (cs * (q * (Re * Rr)))))) * (D1 * c2) =
      q * D1 * (Ne * c2 * Re * dk * cs * D1r * kl * Rr * Gr) := by ac_rfl
  rw [dist2, a1, hs, a2, a3, Nat.add_mul]

/-- The arithmetic of the closed form of the bound on bad outcomes. -/
theorem bad_arith (Ne c2 Re Rr Gr dk cs sl D1r kl q r bound D1 ks vl Rer : Nat)
    (hs : sl * D1 = 4 * (r * (ks * (D1r * (kl * vl))))) (hv : vl = Rr * Gr)
    (hR : Rer = Re * Rr) :
    Ne * (c2 * (Re * (D1r * (kl * (cs * (r * bound * vl))) + dk * (cs * sl))) +
        D1r * Gr * (dk * (kl * (cs * (q * Rer))))) * (D1 * c2 * dk) =
      (r * bound * D1 * c2 + 4 * r * ks * c2 * dk + q * D1 * dk) *
        (Ne * c2 * Re * dk * cs * D1r * kl * Rr * Gr) := by
  subst hv hR
  have b1 : Ne * (c2 * (Re * (D1r * (kl * (cs * (r * bound * (Rr * Gr))))))) * (D1 * c2 * dk) =
      r * bound * D1 * c2 * (Ne * c2 * Re * dk * cs * D1r * kl * Rr * Gr) := by ac_rfl
  have b2 : Ne * (c2 * (Re * (dk * (cs * sl)))) * (D1 * c2 * dk) =
      Ne * c2 * Re * dk * cs * c2 * dk * (sl * D1) := by ac_rfl
  have b3 : Ne * c2 * Re * dk * cs * c2 * dk * (4 * (r * (ks * (D1r * (kl * (Rr * Gr)))))) =
      4 * r * ks * c2 * dk * (Ne * c2 * Re * dk * cs * D1r * kl * Rr * Gr) := by ac_rfl
  have b4 : Ne * (D1r * Gr * (dk * (kl * (cs * (q * (Re * Rr)))))) * (D1 * c2 * dk) =
      q * D1 * dk * (Ne * c2 * Re * dk * cs * D1r * kl * Rr * Gr) := by ac_rfl
  rw [dist3, b1, b2, hs, b3, b4, Nat.add_mul, Nat.add_mul]

/-- Cancelling the left factor: from a bound as a count and the closed form of the addition one
obtains the bound without the left factor. -/
theorem cancel_arith (a A C X0 X1 Z Q coef Tot : Nat)
    (h : a * (A * (C * X0)) ≤ a * (A * (C * X1)) + Z)
    (hZ : Z * Q = coef * (a * (A * C) * Tot)) (pos : 0 < a * (A * C)) :
    Q * X0 ≤ Q * X1 + coef * Tot := by
  have h1 := Nat.mul_le_mul_right Q h
  rw [Nat.add_mul, hZ] at h1
  have e0 : a * (A * (C * X0)) * Q = a * (A * C) * (Q * X0) := by ac_rfl
  have e1 : a * (A * (C * X1)) * Q = a * (A * C) * (Q * X1) := by ac_rfl
  have e2 : coef * (a * (A * C) * Tot) = a * (A * C) * (coef * Tot) := by ac_rfl
  rw [e0, e1, e2, ← Nat.mul_add] at h1
  exact Nat.le_of_mul_le_mul_left h1 pos

/-- The addition of the game with a continuation, multiplied by the common denominator. -/
theorem tol_arith (M sT bT Qs dk coefS coefB DT : Nat) (hS : sT * Qs = coefS * DT)
    (hB : bT * (Qs * dk) = coefB * DT) :
    M * (sT + (bT + bT)) * (Qs * dk) = (coefS * dk + (coefB + coefB)) * (M * DT) := by
  have x1 : M * (sT + (bT + bT)) * (Qs * dk) =
      M * (sT * Qs * dk) + (M * (bT * (Qs * dk)) + M * (bT * (Qs * dk))) := by
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  rw [x1, hS, hB]
  simp only [Nat.add_mul]
  ac_rfl

variable {K KD : Type} {d v w c m : Nat}

/-- The number of variants of one sealed attempt, multiplied by `2^w`, is the number of guesses
about it. -/
theorem guess_size (L w m : Nat) : (2^L)^(m+1) * (2^w)^(m+1) = veilSize L w m * 2^w := by
  show _ = (2^L)^(m+1) * (2^w)^m * 2^w
  rw [Nat.pow_succ (2^w) m, Nat.mul_assoc]

/-- The left factor of the bounds is positive if the list of hash keys is not empty. -/
theorem scale_pos (kl g L w m e r c : Nat) (hk : 0 < kl) :
    0 < 2^c * ((kl * 2^L)^r * (2^g)^r * ((2^w * roundSize L m)^e * (roundSize L m)^r)) := by
  have hR : 0 < roundSize L m :=
    Nat.mul_pos (Nat.two_pow_pos L) (Nat.pow_pos (Nat.two_pow_pos L))
  exact Nat.mul_pos (Nat.two_pow_pos c)
    (Nat.mul_pos
      (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hk (Nat.two_pow_pos L)))
        (Nat.pow_pos (Nat.two_pow_pos g)))
      (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos w) hR)) (Nat.pow_pos hR)))

/-- The secrecy addition in closed form. Multiplied by `keys.length · 2^L · 2^c`, it equals `(8r ·
(keys.length + 2^L · share) · 2^c + q · keys.length · 2^L)`, multiplied by the left factor of the
bounds and by the number of all variants `dk · keys.length · cellsSize · veilSize^e`. That is, as a
fraction the addition equals `8r · (1 / 2^L + share / keys.length) + q / 2^c`, where `L =
d+v+c+2w`. -/
theorem secTol_closed (keys : List K) (share dk d v w c m p e r q : Nat) :
    secTol keys share dk d v w c m p e r q *
        (keys.length * 2^(((d + v) + c) + (w + w)) * 2^c) =
      (8 * r * (keys.length + 2^(((d + v) + c) + (w + w)) * share) * 2^c +
          q * (keys.length * 2^(((d + v) + c) + (w + w)))) *
        (2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
            ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
              (roundSize (((d + v) + c) + (w + w)) m)^r)) *
          (dk * (keys.length * (cellsSize (mconc w) (start p) *
            (veilSize (((d + v) + c) + (w + w)) w m)^e)))) := by
  have hN : ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e =
      (veilSize (((d + v) + c) + (w + w)) w m)^e * (2^w)^e := by
    rw [guess_size, Nat.mul_pow]
  rw [den_arith _ _ _ _ _ _ _ _ _ _ _ _ hN (Nat.mul_pow _ _ _)]
  exact sec_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Retry.slack_closed keys share ((d + v) + c) w m r) (Nat.mul_pow _ _ _)
    (Nat.pow_add _ _ _)

/-- The bound on bad outcomes in closed form. Multiplied by `keys.length · 2^L · 2^c · dk`, it
equals `(r · bound · keys.length · 2^L · 2^c + 4r · (keys.length + 2^L · share) · 2^c · dk + q ·
keys.length · 2^L · dk)`, multiplied by the left factor of the bounds and by the number of all
variants. As a fraction: `r · bound / dk + 4r · (1 / 2^L + share / keys.length) + q / 2^c`. -/
theorem badTol_closed (keys : List K) (share bound dk d v w c m p e r q : Nat) :
    badTol keys share bound dk d v w c m p e r q *
        (keys.length * 2^(((d + v) + c) + (w + w)) * 2^c * dk) =
      (r * bound * (keys.length * 2^(((d + v) + c) + (w + w))) * 2^c +
          4 * r * (keys.length + 2^(((d + v) + c) + (w + w)) * share) * 2^c * dk +
          q * (keys.length * 2^(((d + v) + c) + (w + w))) * dk) *
        (2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
            ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
              (roundSize (((d + v) + c) + (w + w)) m)^r)) *
          (dk * (keys.length * (cellsSize (mconc w) (start p) *
            (veilSize (((d + v) + c) + (w + w)) w m)^e)))) := by
  have hN : ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e =
      (veilSize (((d + v) + c) + (w + w)) w m)^e * (2^w)^e := by
    rw [guess_size, Nat.mul_pow]
  rw [den_arith _ _ _ _ _ _ _ _ _ _ _ _ hN (Nat.mul_pow _ _ _)]
  exact bad_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Retry.slack_closed keys share ((d + v) + c) w m r) (Nat.mul_pow _ _ _)
    (Nat.pow_add _ _ _)

/-- The sum of counts over an empty list of hash keys is zero. -/
theorem mass_nil_inner {X : Type} (dkeys : List KD) (F : KD → X → Nat) :
    mass dkeys (fun kd => mass ([] : List X) (F kd)) = 0 := by
  show mass dkeys (fun _ => 0) = 0
  rw [mass_const, Nat.mul_zero]

/-- Secrecy of the stopped game as fractions. The conditions of `Conceal.veil_secrecy`. The count of
the event "the test said 'yes' or the early answer matched" in the first world, multiplied by
`keys.length · 2^L · 2^c`, is at most the same for the second world plus `(8r · (keys.length + 2^L ·
share) · 2^c + q · keys.length · 2^L)`, multiplied by the number of all variants `dkeys.length ·
keys.length · cellsSize · veilSize^e` (`Veil.veil_total_sum` for each key of the data tag). Dividing
by both factors: the fraction in the first world is at most the fraction in the second plus `8r · (1
/ 2^L + share / keys.length) + q / 2^c`, `L = d+v+c+2w`. The division is carried out here by a
theorem: the statement has no left factor of the bound. The worlds can be swapped. -/
theorem veil_fraction {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    (dhash : KD → BitVec d → BitVec v) (xu : ExactXU keys hash share)
    (codes0 codes1 : List (BitVec d)) (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) (T : List (Event d v w c m) → Bool) :
    keys.length * 2^(((d + v) + c) + (w + w)) * 2^c *
        mass dkeys (fun kd => veilSum keys hash (dhash kd) codes0 (seenV T) p P) ≤
      keys.length * 2^(((d + v) + c) + (w + w)) * 2^c *
          mass dkeys (fun kd => veilSum keys hash (dhash kd) codes1 (seenV T) p P) +
        (8 * r * (keys.length + 2^(((d + v) + c) + (w + w)) * share) * 2^c +
            q * (keys.length * 2^(((d + v) + c) + (w + w)))) *
          (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
            (veilSize (((d + v) + c) + (w + w)) w m)^e))) := by
  cases keys with
  | nil =>
    show 0 * 2^(((d + v) + c) + (w + w)) * 2^c * _ ≤ _
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _
  | cons k0 ks =>
    exact cancel_arith _ _ _ _ _ _ _ _ _ (veil_secrecy dkeys dhash xu codes0 codes1 same p P inc T)
      (secTol_closed (k0 :: ks) share dkeys.length d v w c m p e r q)
      (scale_pos _ _ _ _ _ _ _ _ (Nat.succ_pos _))

/-- Secrecy of the content in the game with a continuation after a stop, as fractions and in both
directions. The conditions of `carry_secrecy`. The count of the event "the distinguisher said 'yes'"
in one world, multiplied by `keys.length · 2^L · 2^c · dkeys.length`, is at most the same for the
other world plus a coefficient multiplied by the number of all variants of the game with a
continuation `M · dkeys.length · keys.length · cellsSize · veilSize^e` (`carry_total`). The
coefficient is `(8r · (keys.length + 2^L · share) · 2^c + q · keys.length · 2^L) · dkeys.length + 2
· (r · bound · keys.length · 2^L · 2^c + 4r · (keys.length + 2^L · share) · 2^c · dkeys.length + q ·
keys.length · 2^L · dkeys.length)`. Dividing by both factors: the difference of the fractions of the
two worlds is at most, in absolute value, `8r · (1 / 2^L + share / keys.length) + q / 2^c + 2 · (r ·
bound / dkeys.length + 4r · (1 / 2^L + share / keys.length) + q / 2^c)`, `L = d+v+c+2w`. The
division is carried out by a theorem. -/
theorem carry_fraction {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (codes0 codes1 : List (BitVec d)) (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) (T : List (Event d v w c m) → Bool)
    (M : Nat) (C0 C1 : KD → Cont K d v w c m) (b0 : ∀ kd, Bounded M (C0 kd))
    (b1 : ∀ kd, Bounded M (C1 kd)) :
    keys.length * 2^(((d + v) + c) + (w + w)) * 2^c * dkeys.length *
        mass dkeys (fun kd => carrySum keys hash (dhash kd) codes0 M T (C0 kd) p P) ≤
      keys.length * 2^(((d + v) + c) + (w + w)) * 2^c * dkeys.length *
          mass dkeys (fun kd =>
            carrySum keys hash (dhash kd) codes1 M T (C1 kd) p P) +
        ((8 * r * (keys.length + 2^(((d + v) + c) + (w + w)) * share) * 2^c +
              q * (keys.length * 2^(((d + v) + c) + (w + w)))) * dkeys.length +
            2 * (r * bound * (keys.length * 2^(((d + v) + c) + (w + w))) * 2^c +
              4 * r * (keys.length + 2^(((d + v) + c) + (w + w)) * share) * 2^c *
                dkeys.length +
              q * (keys.length * 2^(((d + v) + c) + (w + w))) * dkeys.length)) *
          (M * (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
            (veilSize (((d + v) + c) + (w + w)) w m)^e)))) ∧
    keys.length * 2^(((d + v) + c) + (w + w)) * 2^c * dkeys.length *
        mass dkeys (fun kd => carrySum keys hash (dhash kd) codes1 M T (C1 kd) p P) ≤
      keys.length * 2^(((d + v) + c) + (w + w)) * 2^c * dkeys.length *
          mass dkeys (fun kd =>
            carrySum keys hash (dhash kd) codes0 M T (C0 kd) p P) +
        ((8 * r * (keys.length + 2^(((d + v) + c) + (w + w)) * share) * 2^c +
              q * (keys.length * 2^(((d + v) + c) + (w + w)))) * dkeys.length +
            2 * (r * bound * (keys.length * 2^(((d + v) + c) + (w + w))) * 2^c +
              4 * r * (keys.length + 2^(((d + v) + c) + (w + w)) * share) * 2^c *
                dkeys.length +
              q * (keys.length * 2^(((d + v) + c) + (w + w))) * dkeys.length)) *
          (M * (dkeys.length * (keys.length * (cellsSize (mconc w) (start p) *
            (veilSize (((d + v) + c) + (w + w)) w m)^e)))) := by
  have both := carry_secrecy xu axu big codes0 codes1 same p P inc T M C0 C1 b0 b1
  cases keys with
  | nil =>
    constructor
    · show 0 * 2^(((d + v) + c) + (w + w)) * 2^c * dkeys.length * _ ≤ _
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
      exact Nat.zero_le _
    · show 0 * 2^(((d + v) + c) + (w + w)) * 2^c * dkeys.length * _ ≤ _
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
      exact Nat.zero_le _
  | cons k0 ks =>
    have hZ := tol_arith M _ _ _ dkeys.length _ _ _
      (secTol_closed (k0 :: ks) share dkeys.length d v w c m p e r q)
      (badTol_closed (k0 :: ks) share bound dkeys.length d v w c m p e r q)
    have pos := scale_pos (k0 :: ks).length ((d + v) + c) (((d + v) + c) + (w + w)) w m e r c
      (Nat.succ_pos _)
    rw [Nat.two_mul]
    have tot : ∀ (Dn Tn : Nat), M * (Dn * Tn) = Dn * (M * Tn) := fun Dn Tn => by ac_rfl
    rw [tot] at hZ
    exact ⟨cancel_arith _ _ _ _ _ _ _ _ _ both.1 hZ pos,
      cancel_arith _ _ _ _ _ _ _ _ _ both.2 hZ pos⟩

end Normal

/-! ## The Toeplitz profile with equal tag lengths -/

section Profile

/-- The arithmetic of the profile for the stopped game: for `8 · W ≤ T` the coefficient is at most
`(9r + q)` multiplied by the common factor, and the factor cancels. -/
theorem frac9 (S W T kl c2 share r q X0 X1 Tot : Nat) (hk : kl = S * W) (hc : W = c2)
    (hsh : S = share) (hT : 8 * W ≤ T) (pos : 0 < S * W * T)
    (h : kl * T * c2 * X0 ≤ kl * T * c2 * X1 +
      (8 * r * (kl + T * share) * c2 + q * (kl * T)) * Tot) :
    c2 * X0 ≤ c2 * X1 + (9 * r + q) * Tot := by
  subst hk hc hsh
  have small : r * (S * W) * (8 * W) ≤ r * (S * W) * T := Nat.mul_le_mul_left _ hT
  have s1 : r * (S * W) * (8 * W) = 8 * (r * (S * W * W)) := by ac_rfl
  have s2 : r * (S * W) * T = r * (S * W * T) := by ac_rfl
  have c1 : 8 * r * (S * W + T * S) * W = 8 * (r * (S * W * W)) + 8 * (r * (S * W * T)) := by
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have c2' : (9 * r + q) * (S * W * T) = 9 * (r * (S * W * T)) + q * (S * W * T) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have coef : 8 * r * (S * W + T * S) * W + q * (S * W * T) ≤ (9 * r + q) * (S * W * T) := by
    rw [c1, c2']
    rw [s1, s2] at small
    omega
  have h2 := Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right Tot coef) _)
  have e0 : S * W * T * W * X0 = S * W * T * (W * X0) := by ac_rfl
  have e1 : S * W * T * W * X1 = S * W * T * (W * X1) := by ac_rfl
  have e2 : (9 * r + q) * (S * W * T) * Tot = S * W * T * ((9 * r + q) * Tot) := by ac_rfl
  rw [e0, e1, e2, ← Nat.mul_add] at h2
  exact Nat.le_of_mul_le_mul_left h2 pos

/-- The arithmetic of the profile for the game with a continuation: for `16 · W ≤ T` the coefficient
is at most `(19r + 3q)` multiplied by the common factor, and the factor cancels. -/
theorem frac19 (S W T b kl dl c2 share bound r q X0 X1 MT : Nat) (hk : kl = S * W)
    (hd : dl = b * W) (hc : W = c2) (hsh : S = share) (hb : b = bound) (hT : 16 * W ≤ T)
    (pos : 0 < S * W * T * (b * W))
    (h : kl * T * c2 * dl * X0 ≤ kl * T * c2 * dl * X1 +
      ((8 * r * (kl + T * share) * c2 + q * (kl * T)) * dl +
        2 * (r * bound * (kl * T) * c2 + 4 * r * (kl + T * share) * c2 * dl +
          q * (kl * T) * dl)) * MT) :
    c2 * X0 ≤ c2 * X1 + (19 * r + 3 * q) * MT := by
  subst hk hd hc hsh hb
  have small : r * (S * W * (b * W)) * (16 * W) ≤ r * (S * W * (b * W)) * T :=
    Nat.mul_le_mul_left _ hT
  have s1 : r * (S * W * (b * W)) * (16 * W) = 16 * (r * (S * W * W * (b * W))) := by ac_rfl
  have s2 : r * (S * W * (b * W)) * T = r * (S * W * T * (b * W)) := by ac_rfl
  have c1 : (8 * r * (S * W + T * S) * W + q * (S * W * T)) * (b * W) +
        2 * (r * b * (S * W * T) * W + 4 * r * (S * W + T * S) * W * (b * W) +
          q * (S * W * T) * (b * W)) =
      8 * (r * (S * W * W * (b * W))) + 8 * (r * (S * W * T * (b * W))) +
          q * (S * W * T * (b * W)) +
        (2 * (r * (S * W * T * (b * W))) +
          (2 * (4 * (r * (S * W * W * (b * W)))) + 2 * (4 * (r * (S * W * T * (b * W))))) +
          2 * (q * (S * W * T * (b * W)))) := by
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have c2' : (19 * r + 3 * q) * (S * W * T * (b * W)) =
      19 * (r * (S * W * T * (b * W))) + 3 * (q * (S * W * T * (b * W))) := by
    rw [Nat.add_mul]
    ac_rfl
  have coef : (8 * r * (S * W + T * S) * W + q * (S * W * T)) * (b * W) +
        2 * (r * b * (S * W * T) * W + 4 * r * (S * W + T * S) * W * (b * W) +
          q * (S * W * T) * (b * W)) ≤
      (19 * r + 3 * q) * (S * W * T * (b * W)) := by
    rw [c1, c2']
    rw [s1, s2] at small
    omega
  have h2 := Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right MT coef) _)
  have e0 : S * W * T * W * (b * W) * X0 = S * W * T * (b * W) * (W * X0) := by ac_rfl
  have e1 : S * W * T * W * (b * W) * X1 = S * W * T * (b * W) * (W * X1) := by ac_rfl
  have e2 : (19 * r + 3 * q) * (S * W * T * (b * W)) * MT =
      S * W * T * (b * W) * ((19 * r + 3 * q) * MT) := by ac_rfl
  rw [e0, e1, e2, ← Nat.mul_add] at h2
  exact Nat.le_of_mul_le_mul_left h2 pos

variable {s w m : Nat}

/-- The number of round hash keys of the profile is a product of two powers of two. -/
theorem pubKeys_split (s w : Nat) :
    (pubKeys s (w+1) w (w+1)).length = 2^(pubBits s (w+1) w (w+1)) * 2^(w+1) := by
  rw [Toeplitz.lists_length]
  exact Nat.pow_add 2 (pubBits s (w+1) w (w+1)) (w+1)

/-- The number of data tag hash keys of the profile is a product of two powers of two. -/
theorem pubDataKeys_split (s w : Nat) :
    (pubDataKeys s (w+1)).length = 2^(8 * s + 7) * 2^(w+1) := by
  rw [Toeplitz.lists_length]
  exact Nat.pow_add 2 (8 * s + 7) (w+1)

/-- The input length of the round hash of the profile is much greater than the tag length. -/
theorem wide (s w : Nat) :
    16 * 2^(w+1) ≤ 2^(((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) := by
  show 2^4 * 2^(w+1) ≤ _
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Secrecy of the stopped game for the Toeplitz profile with equal tag lengths, as fractions. A
block of `s + 1` bytes; the data tag, the round tag and the confirmation string of `w + 1` bits
each; both hashes are Toeplitz, the keys are uniform and unknown to the adversary; `p` shared masks
at the start; the attempt tag is split across channels together with the key. For any two streams of
one shape, any strategy that in each sending reads at most `m` channels of `m + 1`, and any test `T`
on the log without round observations: the count of the event "the test said 'yes' or the early
answer matched" in the first world, multiplied by `2^(w+1)`, is at most the same for the second
world plus `(9r + q)` multiplied by the number of all variants. That is, the fraction in the first
world is at most the fraction in the second plus `(9r + q) / 2^(w+1)`; for `IC-PILOT-3` (`s + 1 =
1024`, `w + 1 = 64`) this is `(9r + q) / 2^64`. The normalization is carried out by a theorem. This
is a bound for the model, not for the code of the bench. -/
theorem toeplitz_fraction (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) :
    2^(w+1) * mass (pubDataKeys s (w+1)) (fun kd =>
        veilSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          codes0 (seenV T) p P) ≤
      2^(w+1) * mass (pubDataKeys s (w+1)) (fun kd =>
          veilSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes1 (seenV T) p P) +
        (9 * r + q) * ((pubDataKeys s (w+1)).length * ((pubKeys s (w+1) w (w+1)).length *
          (cellsSize (mconc (w+1)) (start p) *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))) :=
  frac9 (2^(pubBits s (w+1) w (w+1))) (2^(w+1))
    (2^(((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1)))) _ _ _ r q _ _ _
    (pubKeys_split s w) rfl rfl
    (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 16)) (wide s w))
    (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
    (veil_fraction (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
      (Toeplitz.exact_xu (w+1) (pubBits s (w+1) w (w+1))) codes0 codes1 same p P inc T)

/-- Secrecy of the content in the game with a continuation after a stop for the Toeplitz profile
with equal tag lengths, as fractions and in both directions. The conditions of `toeplitz_fraction`;
the game is `carryGame`: after a matched early answer and after an adversary's own sending accepted
by Bob the count is handed to the continuation, the continuations in the two worlds are arbitrary
and different, and there is one condition on them, boundedness (`Bounded`). The count of the event
"the distinguisher said 'yes'" in one world, multiplied by `2^(w+1)`, is at most the same for the
other world plus `(19r + 3q)` multiplied by the number of all variants of the game `M · |dkeys| ·
|keys| · cellsSize · veilSize^e` (`carry_total`). That is, the difference of the fractions of the
two worlds is at most, in absolute value, `(19r + 3q) / 2^(w+1)`. The normalization is carried out
by a theorem. This is a bound for the model, not for the code of the bench; `r` and `q` are bounds
of the strategy in the model. -/
theorem toeplitz_carry (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^(w+1) * mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          codes0 M T (C0 kd) p P) ≤
      2^(w+1) * mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes1 M T (C1 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys s (w+1)).length *
          ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)))) ∧
    2^(w+1) * mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          codes1 M T (C1 kd) p P) ≤
      2^(w+1) * mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes0 M T (C0 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys s (w+1)).length *
          ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)))) := by
  have both := carry_fraction (Toeplitz.exact_xu (w+1) (pubBits s (w+1) w (w+1)))
    (Toeplitz.axu (w+1) (8 * s + 7))
    (by rw [Toeplitz.lists_length, Nat.pow_add]; exact Nat.le_refl _)
    codes0 codes1 same p P inc T M C0 C1 b0 b1
  have pos : 0 < 2^(pubBits s (w+1) w (w+1)) * 2^(w+1) *
      2^(((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) * (2^(8 * s + 7) * 2^(w+1)) :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  exact ⟨frac19 _ _ _ _ _ _ _ _ _ r q _ _ _ (pubKeys_split s w) (pubDataKeys_split s w) rfl
      rfl rfl (wide s w) pos both.1,
    frac19 _ _ _ _ _ _ _ _ _ r q _ _ _ (pubKeys_split s w) (pubDataKeys_split s w) rfl rfl
      rfl (wide s w) pos both.2⟩

/-- The form for the profile `IC-PILOT-3`: a block of 1024 bytes, tags and the confirmation string
of 64 bits each. For any two streams of one shape, any strategy that in each sending reads at most
`m` channels of `m + 1`, any test on the log and any bounded continuations after the stop, the
difference of the fractions of the event "the distinguisher said 'yes'" in the two worlds is at
most, in absolute value, `(19r + 3q) / 2^64`: the count in one world, multiplied by `2^64`, is at
most the count in the other, multiplied by `2^64`, plus `(19r + 3q)` multiplied by the number of all
variants of the game. A special case of `toeplitz_carry` for `s = 1023`, `w = 63`; `r` and `q` are
bounds of the strategy in the model. -/
theorem pilot3_carry {m : Nat} (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (1023+1)) (63+1) (63+1) (63+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) codes0 M T (C0 kd) p P) ≤
      2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) codes1 M T (C1 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys 1023 (63+1)).length *
          ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
              m)^e)))) ∧
    2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) codes1 M T (C1 kd) p P) ≤
      2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) codes0 M T (C0 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys 1023 (63+1)).length *
          ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
              m)^e)))) :=
  toeplitz_carry (s := 1023) (w := 63) codes0 codes1 same p P inc T M C0 C1 b0 b1

/-- The form for the profile `IC-PILOT-4`: two routes, a block of 1024 bytes, tags and the
confirmation string of 64 bits each. A special case of `pilot3_carry` for `m = 1`: in each sending
the strategy names at most one channel to be read out of two (`P.Incomplete`). For any two streams
of one shape, any such strategy, any test on the log and any bounded continuations after the stop,
the difference of the fractions of the event "the distinguisher said 'yes'" in the two worlds is at
most, in absolute value, `(19r + 3q) / 2^64`. If both channels of one sending are read, the
condition is violated and the theorem asserts nothing; `r` and `q` are bounds of the strategy in the
model. -/
theorem pilot4_carry (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 1 e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (1023+1)) (63+1) (63+1) (63+1) 1) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) 1)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) codes0 M T (C0 kd) p P) ≤
      2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) codes1 M T (C1 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys 1023 (63+1)).length *
          ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
              1)^e)))) ∧
    2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) codes1 M T (C1 kd) p P) ≤
      2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) codes0 M T (C0 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys 1023 (63+1)).length *
          ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
              1)^e)))) :=
  pilot3_carry (m := 1) codes0 codes1 same p P inc T M C0 C1 b0 b1

/-- The form for the profile `IC-PILOT-5`: a block of 1024 bytes, tags, masks and the confirmation
string of 128 bits each. For any two streams of one shape, any strategy that in each sending reads
at most `m` channels of `m + 1`, any test on the log and any bounded continuations after the stop,
the difference of the fractions of the event "the distinguisher said 'yes'" in the two worlds is at
most, in absolute value, `(19r + 3q) / 2^128`: the count in one world, multiplied by `2^128`, is at
most the count in the other, multiplied by `2^128`, plus `(19r + 3q)` multiplied by the number of
all variants of the game. A special case of `toeplitz_carry` for `s = 1023`, `w = 127`; `r` and `q`
are bounds of the strategy in the model. -/
theorem pilot5_carry {m : Nat} (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (1023+1)) (127+1) (127+1) (127+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^128 * mass (pubDataKeys 1023 (127+1)) (fun kd =>
        carrySum (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1))
          (Toeplitz.hash (127+1) kd) codes0 M T (C0 kd) p P) ≤
      2^128 * mass (pubDataKeys 1023 (127+1)) (fun kd =>
          carrySum (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1))
            (Toeplitz.hash (127+1) kd) codes1 M T (C1 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys 1023 (127+1)).length *
          ((pubKeys 1023 (127+1) 127 (127+1)).length * (cellsSize (mconc (127+1)) (start p) *
            (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1)
              m)^e)))) ∧
    2^128 * mass (pubDataKeys 1023 (127+1)) (fun kd =>
        carrySum (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1))
          (Toeplitz.hash (127+1) kd) codes1 M T (C1 kd) p P) ≤
      2^128 * mass (pubDataKeys 1023 (127+1)) (fun kd =>
          carrySum (pubKeys 1023 (127+1) 127 (127+1)) (Toeplitz.hash (127+1))
            (Toeplitz.hash (127+1) kd) codes0 M T (C0 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys 1023 (127+1)).length *
          ((pubKeys 1023 (127+1) 127 (127+1)).length * (cellsSize (mconc (127+1)) (start p) *
            (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1)
              m)^e)))) :=
  toeplitz_carry (s := 1023) (w := 127) codes0 codes1 same p P inc T M C0 C1 b0 b1

end Profile

/-! ## Checking the definitions on small parameters -/

section Small

/-- A continuation that after the stop gives all the remaining variants if `yes`, and none
otherwise. It takes no new randomness: `M = 1`. -/
def leak (yes : Bool) : Cont Unit 1 0 1 1 0 :=
  fun e _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    if yes then (veilSize (((1 + 0) + 1) + (1 + 1)) 1 0)^e else 0

/-- The continuation `leak` is bounded. -/
theorem leak_bounded (yes : Bool) : Bounded 1 (leak yes) := by
  intro e r q stop k s mm air lost g st hist next pool fl
  show (if yes then (veilSize (((1 + 0) + 1) + (1 + 1)) 1 0)^e else 0) ≤
    1 * (veilSize (((1 + 0) + 1) + (1 + 1)) 1 0)^e
  rw [Nat.one_mul]
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- Sending an attempt and an early answer with the string `0`; the distinguisher at the leaf says
"no". -/
def guessRun : VPlan 1 0 1 1 0 1 0 1 :=
  .start 0 (.cons false .nil) (fun _ _ => .early 0 0 (say 5 false)) (say 5 false)

/-- The adversary's own sending to Bob under mask 0 with the tag `0`; the distinguisher at the leaf
says "no". -/
def forgeRun : VPlan 1 0 1 1 0 0 1 0 := .solo 0 0 0 (say 5 false)

/-- The count of the game with a continuation for a constant round hash, one hash key and one shared
mask, as a sum over the values of the mask. -/
def carry0 {e r q : Nat} (yes : Bool) (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  carrySum [()] (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) [0] 1 (heard 5) (leak yes) 1 P

set_option maxRecDepth 100000 in
/-- The definitions are not empty, and the continuation really receives the count at both stop
points. Small parameters: the block and the confirmation string of one bit each, a constant round
hash, one shared mask; the stream is the same, only the continuations differ. The theorems of the
module do not apply to the example (constant hash); the example checks the definitions. * Early
answer (`guessRun`): the string matches in 16 variants out of 32. If the continuation says "yes"
after the match, the count is 16; if "no", it is 0. In this example the difference of the fractions
of the two counts is `1/2`, that is, `q / 2^c` with `q = 1`, `c = 1`. * Adversary's own sending
(`forgeRun`): Bob accepts it at one value of the mask out of two. If the continuation says "yes",
the count is 1 out of 2; if "no", it is 0. * Without a stop the leaf of the strategy says "no", so
the whole count in both cases is the count of the continuation. What the example does not prove.
That the term for early answers cannot be removed from the bounds: there is a single strategy in the
example, the hash does not satisfy the conditions of the theorems, and the two counts differ only by
the continuations, chosen differently. The example shows that after the stop the theorems promise
nothing beyond `Bounded`: the continuation may give all the remaining variants. -/
theorem carry_counts :
    carry0 true guessRun = 16 ∧ carry0 false guessRun = 0 ∧
      carry0 true forgeRun = 1 ∧ carry0 false forgeRun = 0 ∧
      2 * (veilSize (((1 + 0) + 1) + (1 + 1)) 1 0)^1 = 32 := by
  decide

end Small

/-! ## A key supplied to another cipher -/

section Supply

/-- A stream of `n` zero blocks. A block sealed under such a stream shows the key itself on the
wire: `seal_zero`. -/
def zeros (d n : Nat) : List (BitVec d) := List.replicate n 0

/-- A stream of zero blocks of the same length has the same shape. -/
theorem zeros_shape {d : Nat} (codes : List (BitVec d)) :
    SameShape (zeros d codes.length) codes :=
  sameShape_of_length _ _ List.length_replicate

/-- The packet of a zero block shows the pad part of the data key: its ciphertext equals it. -/
theorem seal_zero {d v : Nat} (h : BitVec d → BitVec v) (chunk : BitVec (d + v)) :
    (sealPacket h chunk 0).1 = outOf chunk := by
  show 0 ^^^ outOf chunk = outOf chunk
  exact BitVec.zero_xor

/-- Keys supplied to another cipher, the profile `IC-PILOT-3`, the game with a continuation. A
special case of `pilot3_carry` in which the first stream is the zero one. Under the zero stream each
data packet shows the adversary the whole pad part of the data key (`seal_zero`), that is,
everything from which the bench cuts the keys for another cipher. The statement: the count of
the event "the distinguisher said 'yes'" in the world where the keys are exposed in this way and in
the world of any stream `codes` of the same length differ by at most `(19r + 3q)` multiplied by the
number of all variants and divided by `2^64`, in both directions. The conditions are as for
`pilot3_carry`. How to read this. If the blocks `codes` are chosen uniformly, independently and
unknown to the adversary, then the ciphertexts of the second world are uniform and independent of
the keys; after averaging over such streams the second world is the world in which the adversary
gets independent random strings instead of the keys. Then the theorem says: the supplied keys are
distinguishable from independent random strings by no better than `(19r + 3q) / 2^64`. The averaging
and this reading are not formalized here: the bound is proved for each stream `codes` separately.
Another, narrower case is formalized in `Supply.toeplitz_key`: one piece with a number named in
advance is shown to the test after all the steps of the strategy, so that the strategy does not see
it, and the averaging goes over one appended block. This theorem says nothing about the key being
the same at the two parties. -/
theorem pilot3_keys {m : Nat} (codes : List (BitVec (8 * (1023+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (1023+1)) (63+1) (63+1) (63+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) (zeros (8 * (1023+1)) codes.length) M T (C0 kd) p P) ≤
      2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) codes M T (C1 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys 1023 (63+1)).length *
          ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
              m)^e)))) ∧
    2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) codes M T (C1 kd) p P) ≤
      2^64 * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) (zeros (8 * (1023+1)) codes.length) M T (C0 kd) p P) +
        (19 * r + 3 * q) * (M * ((pubDataKeys 1023 (63+1)).length *
          ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
              m)^e)))) :=
  pilot3_carry (zeros (8 * (1023+1)) codes.length) codes (zeros_shape codes) p P inc T M C0 C1
    b0 b1

end Supply

end Carry
end Retry
