import Supply

set_option autoImplicit false

/-!
# Explicit comparison-world game for key supply (stage M58, row I-9 of the readiness list)

`Supply.toeplitz_spare` compares two worlds. In the real one, `t` zero spare blocks are appended
to the stream `codes`, and a request for a spare block under a piece gives the strategy the pad
part of the piece. The comparison world there is given by an average: the sum over all sets of
values of the spare blocks. For a single step, the reading "the strategy receives a uniform
string" was a lemma (`Supply.ask_average`). Here the same world is written as a game from start
to finish for strategies with the condition `Once` (below): on each request for a spare block
the game takes a fresh string; the strategy receives it together with the tag under the tag mask
of the real piece, if the sender has the piece, it is unused, and the ledger permits the
sending, and the zero packet otherwise. This closes reading C-1 of the readiness list ("the
comparison world is given by an average") for such strategies in one session of the game
`Carry.carrySum`. Reading C-9 ("the supply block is a stream block, one value per spare block")
does not change.

## The game

`askG` is the game `Carry.veilG` on the stream `codes` without spare blocks, with a list of
strings `ys`. All steps but one are the same. At the step `send n j`, if block `j` is not in the
stream (`j ≥ codes.length`):

* if strings remain, the game takes the first string `y` of `ys`. If the ledger says that Alice
  has no key, the strategy receives the zero packet and the sender step is not made, as in
  `veilG`. Otherwise the sender seals with piece `n` the text `y` shifted by the pad part of the
  piece (`askStep`): the strategy and the log receive the packet, which is the string `y` and
  its tag under the tag mask of the real piece (`askStep_fst`, `askStep_log`); the piece is
  consumed, and the sender's record of the sealed text is this shifted text. If the sender has
  no piece or it is used, the packet is zero. The string is consumed in each of these cases;
* if no strings remain, the strategy receives the zero packet, as for a request for a block
  beyond the stream in `veilG`.

The game does not read the number `j` of the spare block: the `k`-th request for a spare block
on a path receives the `k`-th string. The count is summed over all lists `ys` of `t` strings,
that is, the strings are uniform, independent of each other and of everything else in the game.
Strings not consumed on a path multiply its count in the same way as, in the average over spare
blocks, the blocks not requested on that path.

The second part of the packet, the tag of the string under the tag mask of the real piece, is
also present in the explicit game, as in the ideal world `Supply.toeplitz_many`. The bench does
not supply it: the model shows the check more.

What in the explicit game still depends on the piece. The strings `ys` themselves are
independent of everything else, and what the strategy and the log receive at the supply step
does not depend on the pad part of the piece (`askStep_fst`, `askStep_log`). But the game is not
free of the key. The sender's record of the sealed text is the string shifted by the pad part,
and the receiver's copy of the piece stays in the state. If the strategy delivers the supplied
packet to the receiver, and the receiver has a copy of the piece that is unused and equal to
the sender's piece, the receiver opens the packet with its copy: the shifted text enters its
history, and the forgery flag compares the opened text with the sender's record. The state and
the history are received by the leaf payoff and by the continuation after a stop; in `askSum`
the leaf payoff reads only the log (`Supply.leafX_log`). The average over spare blocks is built
the same way: there these places hold a block value.

## Condition

`Once L U P`: the strategy requests stream blocks (numbers below `L`) freely, and spare blocks
only from the list `U`, each as many times as it occurs in `U`: a requested number is struck
out. The theorems below take `U` without repeats, so each spare block is requested at most once
on every path. For the comparison world of `toeplitz_spare` the list is
`List.range' codes.length t`, all spare blocks. The condition forbids two kinds of requests: a
second request for the same spare block, including after a request that supplied nothing (the
ledger did not permit the sending, or there was no piece); and a request for a block beyond the
spare ones, with a number from `codes.length + t`, which in `toeplitz_spare` is allowed and
gives the zero packet, while in the explicit game it would consume a string, if strings remain.
A strategy that requests one spare block twice under different pieces receives, in the average
over blocks, two packets whose first parts sum to the sum of the pad parts of these pieces, if
both pieces exist, are unused, and the ledger permits the sending. The game `askG` does not
record such a world: for the strategy `twice` the sums are 4 096 and 2 048 (`ask_edges`). For
all strategies that do not satisfy the condition, `Supply.toeplitz_spare` with the average
remains.

## What is proved

* `ask_exact`: the main equality for any list of places `U` without repeats beyond the stream,
  inside a list of values `S` that coincides with the stream `codes` on numbers below
  `codes.length`: the sum, over values on these places, of the counts of `veilG` on the stream
  `S` equals the sum, over lists of strings of the same length, of the counts of `askG`, if the
  strategy satisfies `Once` for `U`.
* `ask_spares`: for `t` consecutive spare blocks behind the stream, under the condition
  `Once codes.length (List.range' codes.length t)`: the sum, over sets of blocks, of the counts
  of `veilG` on the stream `codes ++ xs` equals the sum, over sets of strings, of the counts of
  `askG`. The equality is exact: for any hashes, leaf payoffs and continuations, hash key and
  game state; the payoffs and continuations are the same for all sets. Besides `Once`, it has no
  conditions: none on channels, none on boundedness of payoffs.
* `ask_sum`, `ask_world`: the same for `Carry.carrySum` from the start of the game and with an
  average over the key of the outer data hash.
* `toeplitz_ask`, `pilot3_ask`: the estimate `Supply.toeplitz_spare`, `pilot3_spare` with the
  comparison world written as an explicit game: the fraction of "yes" in the world where a
  request for a spare block gives the strategy the pad part of the piece, and the average, over
  lists of strings, of that fraction in the explicit game differ by at most `(19r + 3q) / 2^(w+1)`;
  for `IC-PILOT-3`, `2^64` in the denominator. The conditions are those of `toeplitz_spare` and
  `Once`. The numbers are the same.
* `ask_counts`, `ask_edges`, `ask_once`, `twice_not_once`, `setAll_example`: the definitions are
  non-empty; the explicit game on small parameters; without the condition `Once` the equality
  fails.

## What is not here

* An explicit game for a strategy that requests one spare block twice.
* Chains of sessions (`Spare.spare_chain`) and the game of a device that composes tickets and
  grants itself (`Handout.lean`). In a session with a rollover, the values of the comparison
  world there are blocks that are not tickets, not arbitrary strings. The comparison with values
  on all blocks (`Spare.pilot3_spare_all`) is also an average. It is not written as an explicit
  game here; for two sessions with values on all blocks, including in the device game, it is
  written in the modules `FreshTwo.lean` and `FreshMade.lean` (stage M59).
* An explicit game for the joint game `Joint.veilJ` and for games with a late answer. Before
  stage M59 the comparison of supplied keys with random strings did not exist for them even as
  an average; for the last session of the joint game it is in the module `Fresh.lean`, as an
  average and as an explicit game.
* An explicit game for the comparison of supplied keys with the adversary's memory between
  sessions (`Recall.recall_spare`, `recall_spare_last`): there the comparison world is also
  given by an average. For one session in the form `toeplitz_ask` the explicit game is
  `Fresh.recall_ask`; an explicit version of the link `recall_spare_last` does not exist.
  `Routes.lean` has no comparison of supplied keys.
* Checks of the second part of the packet on small parameters: in the examples the tag length
  is zero.
* Everything named in the sections "What is not here" of the modules `Supply.lean` and
  `Carry.lean`, except the first item of `Supply.lean`: an explicit game for a choice made
  during the play exists here for strategies with the condition `Once`.

The estimates refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Ask

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize cellsSum_congr
  cellsSum_mass cellsSum_len cellsSum_append cellsSum_at cellsSum_const)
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
open Retry.Supply

/-! ## The explicit game -/

section Game

variable {d v w c m : Nat}

/-- The ideal supply step: the sender seals with piece `n` the text `y` shifted by the pad part
of the piece, so that the packet carries the string `y` (`askStep_fst`). If the sender has no
piece or it is used, the packet is zero and the pieces do not change, as for any sender step. -/
def askStep (h : BitVec d → BitVec v) (n : Nat) (y : BitVec d) (st : State d v w c m) :
    Packet d v × State d v w c m :=
  stepSend h n (padOr (heldKey n st) ^^^ y) st

/-- The explicit game of the comparison world. The steps, the ledger, the stock of masks, the
randomness of the attempts and the payoff rules are those of `Carry.veilG` on the stream
`codes`. One step differs: the request for a block `j` that is not in the stream. Then the game
takes the first string `y` of the list `ys`, and the sender seals with piece `n` this string
shifted by the pad part of the piece (`askStep`): the strategy receives the string `y` and its
tag under the tag mask of the piece, or the zero packet if there is no piece or it is used. If
the ledger says that Alice has no key, the sender step is not made, but the string is consumed
all the same. If there are no strings, the strategy receives the zero packet. The number `j` is
not read. -/
def askG {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → List (BitVec d) → Sys → Memo → List Nat → List Nat → Watch →
      State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Nat
  | e, _, _, _, s, _, air, lost, g, st, hist, .done, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .send n j next, pool, fl =>
    feed codes[j]?
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          askG hash h codes Lf Cf k ys s mm air lost g st hist (next (0, 0)) pool fl
        else
          askG hash h codes Lf Cf k ys s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl)
      (feed ys.head?
        (fun y =>
          if !holdsA s n && aliceSends toBob s n then
            askG hash h codes Lf Cf k ys.tail s mm air lost g st hist (next (0, 0)) pool fl
          else
            askG hash h codes Lf Cf k ys.tail s mm air lost g (askStep h n y st).2 hist
              (next (askStep h n y st).1) pool fl)
        (askG hash h codes Lf Cf k ys s mm air lost g st hist (next (0, 0)) pool fl))
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl =>
    askG hash h codes Lf Cf k ys s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            askG hash h codes Lf Cf k ys s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)))
        0
    else askG hash h codes Lf Cf k ys s mm air lost g st hist refused pool fl
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl =>
    if inAir s air i then
      feed (fl i) (fun f =>
        askG hash h codes Lf Cf k ys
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
    else askG hash h codes Lf Cf k ys s mm air lost g st hist absent pool fl
  | e, _, _, ys, s, mm, air, lost, g, st, hist, .early i z next, pool, fl =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist next pool fl
          else askG hash h codes Lf Cf k ys s mm air (i :: lost) g st hist next pool fl)
        (askG hash h codes Lf Cf k ys s mm air (i :: lost) g st hist next pool fl)
    else askG hash h codes Lf Cf k ys s mm air lost g st hist next pool fl
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl =>
    feed (memoFind i mm)
      (fun ok => askG hash h codes Lf Cf k ys (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl)
      (askG hash h codes Lf Cf k ys s mm air lost g st hist (next false) pool fl)
  | _, _, _, ys, s, mm, air, _, g, st, hist, .restartA next, pool, fl =>
    askG hash h codes Lf Cf k ys (step s .restartA) mm air air g st hist next pool fl
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .restartB next, pool, fl =>
    askG hash h codes Lf Cf k ys (step s .restartB) mm air lost g st hist next pool fl
  | e, _, _, ys, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest =>
        askG hash h codes Lf Cf k ys (step s (.stray i)) mm air lost g st hist next rest fl)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The strategy requests stream blocks with numbers below `L` freely, and spare blocks only
with numbers from the list `U`, each as many times as it occurs in `U`: a requested number is
struck out of the list; for `U` without repeats, at most once on every path. The number of a
request that supplied nothing is struck out too. Blocks with numbers from `L` that are not in the
list the strategy does not request. -/
def Once (L : Nat) : List Nat → {e r q : Nat} → VPlan d v w c m e r q → Prop
  | _, _, _, _, .done => True
  | U, _, _, _, .send _ j next =>
    (j < L ∨ j ∈ U) ∧ ∀ p, Once L (if j < L then U else U.erase j) (next p)
  | U, _, _, _, .deliver _ _ next => ∀ ok, Once L U (next ok)
  | U, _, _, _, .start _ _ next refused => (∀ ko to, Once L U (next ko to)) ∧ Once L U refused
  | U, _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, Once L U (next acc rp)) ∧ Once L U absent
  | U, _, _, _, .early _ _ next => Once L U next
  | U, _, _, _, .confirm _ next => ∀ b, Once L U (next b)
  | U, _, _, _, .restartA next => Once L U next
  | U, _, _, _, .restartB next => Once L U next
  | U, _, _, _, .solo _ _ _ next => Once L U next

end Game

/-! ## Values on places -/

section Places

variable {α : Type}

/-- The list `S` in which the values `zs` are put in order on the places `U`. -/
def setAll : List α → List Nat → List α → List α
  | S, [], _ => S
  | S, _ :: _, [] => S
  | S, u :: U, z :: zs => setAll (S.set u z) U zs

theorem setAll_get_ne : ∀ (S : List α) (U : List Nat) (zs : List α) (j : Nat), j ∉ U →
    (setAll S U zs)[j]? = S[j]?
  | _, [], zs, _, _ => by cases zs <;> rfl
  | _, _ :: _, [], _, _ => rfl
  | S, u :: U, z :: zs, j, hj => by
    have hu : u ≠ j := fun e => hj (e ▸ List.mem_cons_self)
    have hU : j ∉ U := fun hm => hj (List.mem_cons_of_mem u hm)
    show (setAll (S.set u z) U zs)[j]? = S[j]?
    rw [setAll_get_ne (S.set u z) U zs j hU]
    exact List.getElem?_set_ne hu

theorem setAll_length : ∀ (S : List α) (U : List Nat) (zs : List α),
    (setAll S U zs).length = S.length
  | _, [], zs => by cases zs <;> rfl
  | _, _ :: _, [] => rfl
  | S, u :: U, z :: zs => by
    show (setAll (S.set u z) U zs).length = S.length
    rw [setAll_length, List.length_set]

theorem setAll_set : ∀ (S : List α) (U : List Nat) (zs : List α) (j : Nat) (x : α), j ∉ U →
    (setAll S U zs).set j x = setAll (S.set j x) U zs
  | _, [], zs, _, _, _ => by cases zs <;> rfl
  | _, _ :: _, [], _, _, _ => rfl
  | S, u :: U, z :: zs, j, x, hj => by
    have hu : u ≠ j := fun e => hj (e ▸ List.mem_cons_self)
    have hU : j ∉ U := fun hm => hj (List.mem_cons_of_mem u hm)
    show (setAll (S.set u z) U zs).set j x = setAll ((S.set j x).set u z) U zs
    rw [setAll_set (S.set u z) U zs j x hU, List.set_comm z x hu]

theorem setAll_append : ∀ (S : List α) (U1 U2 : List Nat) (z1 z2 : List α),
    U1.length = z1.length → setAll S (U1 ++ U2) (z1 ++ z2) = setAll (setAll S U1 z1) U2 z2
  | _, [], U2, [], z2, _ => by cases U2 <;> cases z2 <;> rfl
  | _, [], _, _ :: _, _, h => absurd h (by simp)
  | _, _ :: _, _, [], _, h => absurd h (by simp)
  | S, u :: U1, U2, z :: z1, z2, h => by
    show setAll (S.set u z) (U1 ++ U2) (z1 ++ z2) = setAll (setAll (S.set u z) U1 z1) U2 z2
    exact setAll_append (S.set u z) U1 U2 z1 z2 (Nat.succ.inj h)

/-- The value on a distinguished place can be put first. -/
theorem setAll_mid (S : List α) (pre post : List Nat) (j : Nat) (a b : List α) (x : α)
    (hj : j ∉ pre) (ha : pre.length = a.length) :
    setAll S (pre ++ j :: post) (a ++ x :: b) = setAll (S.set j x) (pre ++ post) (a ++ b) := by
  rw [setAll_append S pre (j :: post) a (x :: b) ha, setAll_append (S.set j x) pre post a b ha]
  show setAll ((setAll S pre a).set j x) post b = _
  rw [setAll_set S pre a j x hj]

/-- Values on places immediately after the prefix `pre` are just a continuation of the list. -/
theorem setAll_range : ∀ (rest zs pre : List α), zs.length = rest.length →
    setAll (pre ++ rest) (List.range' pre.length rest.length) zs = pre ++ zs
  | [], [], _, _ => by simp [setAll]
  | [], _ :: _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)
  | r :: rest, z :: zs, pre, h => by
    have e1 : (pre ++ r :: rest).set pre.length z = (pre ++ [z]) ++ rest := by
      simp [List.set_append_right]
    have e2 : List.range' pre.length (r :: rest).length =
        pre.length :: List.range' (pre ++ [z]).length rest.length := by
      simp [List.range'_succ]
    rw [e2]
    show setAll ((pre ++ r :: rest).set pre.length z)
      (List.range' (pre ++ [z]).length rest.length) zs = _
    rw [e1, setAll_range rest zs (pre ++ [z]) (Nat.succ.inj h)]
    simp

end Places

section SumLemmas

variable {S C : Type}

theorem cellsSum_feed {β : Type} (conc : S → List C) (ss : List S) (o : Option β)
    (F : List C → β → Nat) (G : List C → Nat) :
    cellsSum conc ss (fun zs => feed o (F zs) (G zs)) =
      feed o (fun b => cellsSum conc ss (fun zs => F zs b)) (cellsSum conc ss G) := by
  cases o <;> rfl

end SumLemmas

/-! ## Sums over sets -/

section Congr

variable {S C : Type}

/-- Two sums over sets pass through a choice by the presence of a value in the same way. -/
theorem sum_feed {β : Type} (conc : S → List C) (ss : List S) (o : Option β)
    (F1 F2 : List C → β → Nat) (G1 G2 : List C → Nat)
    (hf : ∀ b, cellsSum conc ss (fun zs => F1 zs b) = cellsSum conc ss (fun zs => F2 zs b))
    (hg : cellsSum conc ss G1 = cellsSum conc ss G2) :
    cellsSum conc ss (fun zs => feed o (F1 zs) (G1 zs)) =
      cellsSum conc ss (fun zs => feed o (F2 zs) (G2 zs)) := by
  cases o with
  | none => exact hg
  | some b => exact hf b

/-- The same for a choice by a condition that does not depend on the set. -/
theorem sum_ite (conc : S → List C) (ss : List S) (b : Prop) [Decidable b]
    (A1 A2 B1 B2 : List C → Nat)
    (ha : b → cellsSum conc ss A1 = cellsSum conc ss A2)
    (hb : ¬b → cellsSum conc ss B1 = cellsSum conc ss B2) :
    cellsSum conc ss (fun zs => if b then A1 zs else B1 zs) =
      cellsSum conc ss (fun zs => if b then A2 zs else B2 zs) := by
  rw [cellsSum_ite, cellsSum_ite]
  by_cases hc : b
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact ha hc
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact hb hc

/-- The same for a sum over another finite list. -/
theorem sum_mass {X : Type} (conc : S → List C) (ss : List S) (xs : List X)
    (F1 F2 : List C → X → Nat)
    (hf : ∀ x, cellsSum conc ss (fun zs => F1 zs x) = cellsSum conc ss (fun zs => F2 zs x)) :
    cellsSum conc ss (fun zs => mass xs (F1 zs)) =
      cellsSum conc ss (fun zs => mass xs (F2 zs)) := by
  rw [cellsSum_mass conc xs ss (fun x zs => F1 zs x),
    cellsSum_mass conc xs ss (fun x zs => F2 zs x)]
  exact mass_congr _ hf

/-- The same for an adversary's own sending. -/
theorem sum_trySolo {g w : Nat} (conc : S → List C) (ss : List S) (A1 A2 : List C → Nat)
    (F1 F2 : List C → List (MCell w) → Nat) (hf : BitVec (g + (w + w)) → BitVec w)
    (key : BitVec (g + (w + w))) (tg : BitVec w) (ob : Option (BitVec w))
    (rest : List (MCell w))
    (ha : cellsSum conc ss A1 = cellsSum conc ss A2)
    (hc : ∀ rs, cellsSum conc ss (fun zs => F1 zs rs) = cellsSum conc ss (fun zs => F2 zs rs)) :
    cellsSum conc ss (fun zs => trySolo (A1 zs) (F1 zs) hf key tg ob rest) =
      cellsSum conc ss (fun zs => trySolo (A2 zs) (F2 zs) hf key tg ob rest) := by
  cases ob with
  | none => exact hc rest
  | some bb =>
    show cellsSum conc ss (fun zs => if tag hf bb key = tg then A1 zs else F1 zs rest) =
      cellsSum conc ss (fun zs => if tag hf bb key = tg then A2 zs else F2 zs rest)
    exact sum_ite conc ss _ A1 A2 _ _ (fun _ => ha) (fun _ => hc rest)

end Congr

/-! ## The main equality -/

section Exact

variable {K : Type} {d v w c m : Nat}

theorem feed_some {α β : Type} (x : α) (f : α → β) (g : β) : feed (some x) f g = f x := rfl

theorem feed_none {α β : Type} (f : α → β) (g : β) : feed none f g = g := rfl

theorem cellsSum_cons {S C : Type} (conc : S → List C) (a : S) (ss : List S)
    (F : List C → Nat) :
    cellsSum conc (a :: ss) F =
      mass (conc a) (fun cell => cellsSum conc ss (fun cells => F (cell :: cells))) := rfl

/-- The main equality. The places `U` are numbers beyond the stream `codes`, without repeats,
inside the list of values `S`; on numbers below `codes.length` the list `S` coincides with the
stream. The strategy satisfies `Once` for `U`. Then the sum, over all lists of values `zs` of the
same length as `U`, of the counts of the game `Carry.veilG` on the stream `S`, in which the
places `U` hold the values `zs`, equals the sum, over all lists of strings of the same length,
of the counts of the explicit game `askG` on the stream `codes`. The equality is exact: for any
hashes, leaf payoffs and continuations, hash key and game state. There are no conditions on
channels or on boundedness of payoffs. -/
theorem ask_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (U : List Nat) (S : List (BitVec d)),
      Once codes.length U P → U.Nodup → (∀ u ∈ U, codes.length ≤ u ∧ u < S.length) →
      (∀ j, j < codes.length → S[j]? = codes[j]?) →
      ∀ (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
        (hist : List (BitVec d)) (pool : List (MCell w))
        (fl : VFlights (((d + v) + c) + (w + w)) w m),
      cellsSum (fun _ : Nat => words d) (List.replicate U.length 0) (fun zs =>
          veilG hash h (setAll S U zs) Lf Cf k s mm air lost g st hist P pool fl) =
        cellsSum (fun _ : Nat => words d) (List.replicate U.length 0) (fun ys =>
          askG hash h codes Lf Cf k ys s mm air lost g st hist P pool fl)
  | _, _, _, .done, _, _, _, _, _, _, s, _, air, lost, g, st, hist, _, _ => by
    simp only [veilG, askG]
  | _, _, _, .send n j next, U, S, ho, hn, hU, hS, s, mm, air, lost, g, st, hist, pool, fl => by
    by_cases hj : j < codes.length
    · have hnot : j ∉ U := fun hm => absurd (hU j hm).1 (by omega)
      obtain ⟨x0, hx0⟩ : ∃ x0, codes[j]? = some x0 := ⟨codes[j], List.getElem?_eq_getElem hj⟩
      have e1 : ∀ zs, (setAll S U zs)[j]? = some x0 := fun zs => by
        rw [setAll_get_ne S U zs j hnot, hS j hj, hx0]
      have hn' : ∀ p, Once codes.length U (next p) := fun p => by
        have := ho.2 p
        rwa [ite_eq_left hj] at this
      simp only [veilG, askG, e1, hx0, feed_some]
      exact sum_ite _ _ _ _ _ _ _
        (fun _ => ask_exact hash h codes Lf Cf k (next (0, 0)) U S (hn' _) hn hU hS s mm air
          lost g st hist pool fl)
        (fun _ => ask_exact hash h codes Lf Cf k _ U S (hn' _) hn hU hS s mm air lost g _ hist
          pool fl)
    · have hmem : j ∈ U := ho.1.resolve_left hj
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
      have hnd := List.nodup_append.mp hn
      have hjpre : j ∉ pre := fun hm => hnd.2.2 j hm j List.mem_cons_self rfl
      have hjpost : j ∉ post := (List.nodup_cons.mp hnd.2.1).1
      have hnd' : (pre ++ post).Nodup := List.nodup_append.mpr ⟨hnd.1,
        (List.nodup_cons.mp hnd.2.1).2,
        fun a ha b hb => hnd.2.2 a ha b (List.mem_cons_of_mem j hb)⟩
      have herase : (pre ++ j :: post).erase j = pre ++ post := by
        rw [List.erase_append_right _ hjpre, List.erase_cons_head]
      have hn' : ∀ p, Once codes.length (pre ++ post) (next p) := fun p => by
        have := ho.2 p
        rwa [ite_eq_right hj, herase] at this
      have hjS : j < S.length := (hU j hmem).2
      have hU' : ∀ x : BitVec d, ∀ u ∈ pre ++ post,
          codes.length ≤ u ∧ u < (S.set j x).length := fun x u hu => by
        rw [List.length_set]
        refine hU u ?_
        rcases List.mem_append.mp hu with h1 | h1
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem j h1)
      have hS' : ∀ x : BitVec d, ∀ j', j' < codes.length → (S.set j x)[j']? = codes[j']? :=
        fun x j' hj' => by
          rw [List.getElem?_set_ne (by omega)]
          exact hS j' hj'
      have hnone : codes[j]? = none := List.getElem?_eq_none (by omega)
      have hout : j ∉ pre ++ post := fun hm => by
        rcases List.mem_append.mp hm with h1 | h1
        · exact hjpre h1
        · exact hjpost h1
      have hread : ∀ (x : BitVec d) (zs : List (BitVec d)),
          (setAll (S.set j x) (pre ++ post) zs)[j]? = some x := fun x zs => by
        rw [setAll_get_ne _ _ zs j hout, List.getElem?_set_self hjS]
      have elen : List.replicate (pre ++ j :: post).length (0 : Nat) =
          List.replicate pre.length 0 ++ 0 :: List.replicate post.length 0 := by
        rw [List.length_append, List.length_cons, ← List.replicate_succ,
          List.replicate_append_replicate]
      have elen2 : List.replicate (pre ++ j :: post).length (0 : Nat) =
          0 :: List.replicate (pre ++ post).length 0 := by
        rw [← List.replicate_succ, List.length_append, List.length_append, List.length_cons]
        congr 1
      let G : BitVec d → List (BitVec d) → Nat := fun x zs =>
        if (!holdsA s n && aliceSends toBob s n) = true then
          veilG hash h (setAll (S.set j x) (pre ++ post) zs) Lf Cf k s mm air lost g st hist
            (next (0, 0)) pool fl
        else
          veilG hash h (setAll (S.set j x) (pre ++ post) zs) Lf Cf k s mm air lost g
            (stepSend h n x st).2 hist (next (stepSend h n x st).1) pool fl
      let R0 : Nat := cellsSum (fun _ : Nat => words d) (List.replicate (pre ++ post).length 0)
        (fun ys => askG hash h codes Lf Cf k ys s mm air lost g st hist (next (0, 0)) pool fl)
      let R1 : BitVec d → Nat := fun x =>
        cellsSum (fun _ : Nat => words d) (List.replicate (pre ++ post).length 0)
          (fun ys => askG hash h codes Lf Cf k ys s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl)
      have step1 : cellsSum (fun _ : Nat => words d) (List.replicate (pre ++ j :: post).length 0)
            (fun zs => veilG hash h (setAll S (pre ++ j :: post) zs) Lf Cf k s mm air lost g st
              hist (.send n j next) pool fl) =
          mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
            (List.replicate (pre ++ post).length 0) (G x)) := by
        rw [elen, cellsSum_at]
        have inner : ∀ a : List (BitVec d),
            a.length = (List.replicate pre.length (0 : Nat)).length →
            mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
              (List.replicate post.length 0) (fun b =>
                veilG hash h (setAll S (pre ++ j :: post) (a ++ x :: b)) Lf Cf k s mm air lost g
                  st hist (.send n j next) pool fl)) =
            mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
              (List.replicate post.length 0) (fun b => G x (a ++ b))) := by
          intro a ha
          rw [List.length_replicate] at ha
          refine mass_congr _ (fun x => cellsSum_congr _ _ (fun b => ?_))
          rw [setAll_mid S pre post j a b x hjpre ha.symm]
          simp only [veilG, hread, feed_some]
          rfl
        refine (cellsSum_len _ _ inner).trans ?_
        refine (cellsSum_mass _ _ _ _).trans ?_
        refine mass_congr _ (fun x => ?_)
        rw [List.length_append, ← List.replicate_append_replicate]
        exact (cellsSum_append _ _ _ (G x)).symm
      have step2 : mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
            (List.replicate (pre ++ post).length 0) (G x)) =
          mass (words d) (fun x =>
            if (!holdsA s n && aliceSends toBob s n) = true then R0 else R1 x) := by
        refine mass_congr _ (fun x => ?_)
        change cellsSum (fun _ : Nat => words d) (List.replicate (pre ++ post).length 0)
          (fun zs => if (!holdsA s n && aliceSends toBob s n) = true then
            veilG hash h (setAll (S.set j x) (pre ++ post) zs) Lf Cf k s mm air lost g st hist
              (next (0, 0)) pool fl
          else
            veilG hash h (setAll (S.set j x) (pre ++ post) zs) Lf Cf k s mm air lost g
              (stepSend h n x st).2 hist (next (stepSend h n x st).1) pool fl) = _
        rw [cellsSum_ite]
        split
        · exact ask_exact hash h codes Lf Cf k (next (0, 0)) (pre ++ post) (S.set j x) (hn' _)
            hnd' (hU' x) (hS' x) s mm air lost g st hist pool fl
        · exact ask_exact hash h codes Lf Cf k _ (pre ++ post) (S.set j x) (hn' _) hnd' (hU' x)
            (hS' x) s mm air lost g _ hist pool fl
      have step4 : cellsSum (fun _ : Nat => words d) (List.replicate (pre ++ j :: post).length 0)
            (fun ys => askG hash h codes Lf Cf k ys s mm air lost g st hist (.send n j next) pool
              fl) =
          mass (words d) (fun y => if (!holdsA s n && aliceSends toBob s n) = true then R0
            else R1 (padOr (heldKey n st) ^^^ y)) := by
        rw [elen2, cellsSum_cons]
        refine mass_congr _ (fun y => ?_)
        simp only [askG, hnone, feed_none, List.head?_cons, feed_some, List.tail_cons]
        rw [cellsSum_ite]
        rfl
      rw [step1, step2, step4]
      exact (xor_mass (padOr (heldKey n st)) (fun x =>
        if (!holdsA s n && aliceSends toBob s n) = true then R0 else R1 x)).symm
  | _, _, _, .deliver n p next, U, S, ho, hn, hU, hS, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilG, askG]
    exact ask_exact hash h codes Lf Cf k _ U S (ho _) hn hU hS s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, U, S, ho, hn, hU, hS, s, mm, air, lost, g, st, hist,
      pool, fl => by
    simp only [veilG, askG]
    refine sum_ite _ _ _ _ _ _ _ (fun _ => ?_)
      (fun _ => ask_exact hash h codes Lf Cf k refused U S ho.2 hn hU hS s mm air lost g st hist
        pool fl)
    refine sum_feed _ _ _ _ _ _ _ (fun a => ?_) rfl
    refine sum_mass _ _ _ _ _ (fun P => ?_)
    refine sum_mass _ _ _ _ _ (fun sm => ?_)
    exact ask_exact hash h codes Lf Cf k _ U S (ho.1 _ _) hn hU hS s mm (i :: air) lost g st hist
      _ _
  | _, _, _, .land i edits tagEdits echo next absent, U, S, ho, hn, hU, hS, s, mm, air, lost, g,
      st, hist, pool, fl => by
    simp only [veilG, askG]
    refine sum_ite _ _ _ _ _ _ _ (fun _ => ?_)
      (fun _ => ask_exact hash h codes Lf Cf k absent U S ho.2 hn hU hS s mm air lost g st hist
        pool fl)
    refine sum_feed _ _ _ _ _ _ _ (fun f => ?_) rfl
    exact ask_exact hash h codes Lf Cf k _ U S (ho.1 _ _) hn hU hS _ _ _ _ _ _ hist _ _
  | _, _, _, .early i z next, U, S, ho, hn, hU, hS, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, askG]
    refine sum_ite _ _ _ _ _ _ _ (fun _ => ?_)
      (fun _ => ask_exact hash h codes Lf Cf k next U S ho hn hU hS s mm air lost g st hist pool fl)
    refine sum_feed _ _ _ _ _ _ _ (fun f => ?_)
      (ask_exact hash h codes Lf Cf k next U S ho hn hU hS s mm air (i :: lost) g st hist pool fl)
    exact sum_ite _ _ _ _ _ _ _ (fun _ => rfl)
      (fun _ => ask_exact hash h codes Lf Cf k next U S ho hn hU hS s mm air (i :: lost) g st hist
        pool fl)
  | _, _, _, .confirm i next, U, S, ho, hn, hU, hS, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, askG]
    exact sum_feed _ _ _ _ _ _ _
      (fun ok => ask_exact hash h codes Lf Cf k _ U S (ho _) hn hU hS _ mm air lost _ st hist pool
        fl)
      (ask_exact hash h codes Lf Cf k (next false) U S (ho _) hn hU hS s mm air lost g st hist pool
        fl)
  | _, _, _, .restartA next, U, S, ho, hn, hU, hS, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, askG]
    exact ask_exact hash h codes Lf Cf k next U S ho hn hU hS _ mm air air g st hist pool fl
  | _, _, _, .restartB next, U, S, ho, hn, hU, hS, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilG, askG]
    exact ask_exact hash h codes Lf Cf k next U S ho hn hU hS _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, U, S, ho, hn, hU, hS, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilG, askG]
    exact sum_trySolo _ _ _ _ _ _ _ _ _ _ _ rfl
      (fun rest => ask_exact hash h codes Lf Cf k next U S ho hn hU hS _ mm air lost g st hist rest
        fl)

end Exact

/-! ## What the strategy receives; consecutive spare blocks -/

section Step

variable {d v w c m : Nat}

/-- What the strategy receives at the ideal supply step: the string `y` and its tag under the tag
mask of the real piece `n`, if the sender has the piece and it is unused; otherwise the zero
packet. The packet does not depend on the pad part of the piece. -/
theorem askStep_fst (h : BitVec d → BitVec v) (n : Nat) (y : BitVec d) (st : State d v w c m) :
    (askStep h n y st).1 = handPacket h (fun _ => y) (heldKey n st) := by
  show (stepSend h n (padOr (heldKey n st) ^^^ y) st).1 = _
  rw [stepSend_fst, handPacket_swap]

/-- The same packet is written to the log that the check reads. -/
theorem askStep_log (h : BitVec d → BitVec v) (n : Nat) (y : BitVec d) (st : State d v w c m) :
    (askStep h n y st).2.log =
      .inr (.sent n (handPacket h (fun _ => y) (heldKey n st))) :: st.log := by
  rw [← askStep_fst]
  rfl

end Step

section Spares

variable {K : Type} {d v w c m : Nat}

/-- The sum, over all sets of `t` spare blocks appended to the stream `codes`, of the counts of
the game `Carry.veilG` equals the sum, over all sets of `t` strings, of the counts of the
explicit game `askG`, if the strategy requests each spare block at most once and requests no
other blocks beyond the stream (`Once`). The equality is exact: for any hashes, payoffs, hash
key and state. The leaf and continuation payoffs are the same functions for all sets: the set is
not passed to them as an argument, but the state and the history they receive depend on it. -/
theorem ask_spares (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) (t : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (ho : Once codes.length (List.range' codes.length t) P)
    (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun xs =>
        veilG hash h (codes ++ xs) Lf Cf k s mm air lost g st hist P pool fl) =
      cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun ys =>
        askG hash h codes Lf Cf k ys s mm air lost g st hist P pool fl) := by
  have hb : ∀ u ∈ List.range' codes.length t,
      codes.length ≤ u ∧ u < (codes ++ List.replicate t (0 : BitVec d)).length := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hu
    simp only [List.length_append, List.length_replicate]
    omega
  have hp : ∀ j, j < codes.length →
      (codes ++ List.replicate t (0 : BitVec d))[j]? = codes[j]? :=
    fun j hj => List.getElem?_append_left hj
  have key := ask_exact hash h codes Lf Cf k P (List.range' codes.length t)
    (codes ++ List.replicate t 0) ho (List.nodup_range' 1 (by decide)) hb hp s mm air lost g st
    hist pool fl
  rw [List.length_range'] at key
  refine Eq.trans ?_ key
  refine cellsSum_len _ _ (fun xs hl => ?_)
  rw [List.length_replicate] at hl
  have e : setAll (codes ++ List.replicate t (0 : BitVec d)) (List.range' codes.length t) xs =
      codes ++ xs := by
    have := setAll_range (List.replicate t (0 : BitVec d)) xs codes
      (by rw [List.length_replicate]; exact hl)
    rwa [List.length_replicate] at this
  rw [e]

end Spares

/-! ## The game from the start and the estimates -/

section Sums

variable {K : Type} {d v w c m : Nat}

/-- The explicit game from the start: the same start as `Carry.carryGame`, with strings `ys`. -/
def askGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (k : K) (p : Nat)
    {e r q : Nat} (ys : List (BitVec d)) (P : VPlan d v w c m e r q) (pool : List (MCell w)) :
    Nat :=
  askG hash h codes (leafX M (onHist (seenV T))) Cf k ys (init p) [] [] [] Watch.start
    State.start [] P pool (fun _ => none)

/-- The same game with a uniform round-hash key and a stock of `p` shared masks, as
`Carry.carrySum`. -/
def askSum (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (p : Nat) {e r q : Nat}
    (ys : List (BitVec d)) (P : VPlan d v w c m e r q) : Nat :=
  mass keys fun k => cellsSum (mconc w) (start p) fun pool =>
    askGame hash h codes M T Cf k p ys P pool

/-- The comparison world of the form `Supply.toeplitz_spare` from the start of the game: for any
keys, hashes, multiplier, check and continuation, the sum, over all sets of spare blocks, of the
counts of `Carry.carrySum` equals the sum, over all sets of strings, of the counts of the
explicit game, if the strategy satisfies `Once codes.length (List.range' codes.length t)`. -/
theorem ask_sum (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : Cont K d v w c m) (p t : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (ho : Once codes.length (List.range' codes.length t) P) :
    cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun xs =>
        carrySum keys hash h (codes ++ xs) M T Cf p P) =
      cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun ys =>
        askSum keys hash h codes M T Cf p ys P) := by
  unfold carrySum askSum
  simp only [cellsSum_mass]
  refine mass_congr _ (fun k => ?_)
  conv => lhs; rw [cellsSum_swap]
  conv => rhs; rw [cellsSum_swap]
  refine cellsSum_congr _ _ (fun pool => ?_)
  exact ask_spares hash h codes _ Cf k t P ho _ _ _ _ _ _ _ pool _

/-- The same with an average over the key of the outer data hash. -/
theorem ask_world {D : Type} (dk : List D) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : D → BitVec d → BitVec v) (codes : List (BitVec d)) (M : Nat)
    (T : List (Event d v w c m) → Bool) (Cf : D → Cont K d v w c m) (p t : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (ho : Once codes.length (List.range' codes.length t) P) :
    cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun xs =>
        mass dk (fun kd => carrySum keys hash (h kd) (codes ++ xs) M T (Cf kd) p P)) =
      cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun ys =>
        mass dk (fun kd => askSum keys hash (h kd) codes M T (Cf kd) p ys P)) := by
  rw [cellsSum_mass _ dk _ (fun kd xs => carrySum keys hash (h kd) (codes ++ xs) M T (Cf kd) p P),
    cellsSum_mass _ dk _ (fun kd ys => askSum keys hash (h kd) codes M T (Cf kd) p ys P)]
  exact mass_congr _ (fun kd => ask_sum keys hash (h kd) codes M T (Cf kd) p t P ho)

end Sums

section Profile

variable {s w m : Nat}

/-- Keys supplied at the strategy's request, against the explicit game: the Toeplitz profile with
equal tag lengths `w + 1`, a block of `s + 1` bytes, a game with a continuation.

* The real world is as in `Supply.toeplitz_spare`: `t` zero spare blocks are appended to the
  stream `codes`, and a request for a spare block gives the strategy the pad part of the named
  piece.
* The comparison world is the explicit game `askG` on the stream `codes`: the `k`-th request
  for a spare block consumes the `k`-th string of the list `ys`, and the strategy receives it
  together with the tag under the tag mask of the real piece, if the sender has the piece, it is
  unused, and the ledger permits the sending, and the zero packet otherwise; the count is
  summed over all lists of `t` strings.

The statement is that of `Supply.toeplitz_spare`, with the same number: the fraction of "yes" in
the real world and the average, over lists of strings, of that fraction in the explicit game
differ by at most `(19r + 3q) / 2^(w+1)`, in both directions. The conditions are those of
`toeplitz_spare` (the hash keys are uniform and unknown to the adversary, with `p` shared masks
at the start, in each sending at most `m` channels out of `m + 1`, the continuations are bounded
by the number `M`) and `Once`: each spare block is requested at most once on every path, and the
strategy requests no blocks beyond the spare ones. The comparison world is the same as in
`toeplitz_spare`, only written as a game (`ask_world`). -/
theorem toeplitz_ask (codes : List (BitVec (8 * (s+1)))) (t p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (ho : Once codes.length (List.range' codes.length t) P)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^(w+1) * ((2^(8 * (s+1)))^t * mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes ++ zeros (8 * (s+1)) t) M T (C0 kd) p P)) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun ys =>
          mass (pubDataKeys s (w+1)) (fun kd =>
            askSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
              codes M T (C1 kd) p ys P)) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^t *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) ∧
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun ys =>
        mass (pubDataKeys s (w+1)) (fun kd =>
          askSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes M T (C1 kd) p ys P)) ≤
      2^(w+1) * ((2^(8 * (s+1)))^t * mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (codes ++ zeros (8 * (s+1)) t) M T (C0 kd) p P)) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^t *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) := by
  rw [← ask_world (pubDataKeys s (w+1)) (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1))
    (fun kd => Toeplitz.hash (w+1) kd) codes M T C1 p t P ho]
  exact toeplitz_spare codes t p P inc T M C0 C1 b0 b1

set_option exponentiation.threshold 8192 in
/-- The form for the profile `IC-PILOT-3`: a block of 1024 bytes, tags and the confirmation
string of 64 bits each. The fraction of "yes" in the world where a request for a spare block
gives the strategy the pad part of the piece, and the average fraction in the explicit game,
where each request consumes a fresh uniform string and the strategy receives it and its tag
under the tag mask of the piece (if the piece exists, is unused, and the ledger permits the
sending; otherwise the zero packet), differ by at most `(19r + 3q) / 2^64`. The conditions are
those of `toeplitz_ask`, of which this is the special case `s = 1023`, `w = 63`. -/
theorem pilot3_ask {m : Nat} (codes : List (BitVec (8 * (1023+1)))) (t p : Nat) {e r q : Nat}
    (P : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : P.Incomplete)
    (ho : Once codes.length (List.range' codes.length t) P)
    (T : List (Event (8 * (1023+1)) (63+1) (63+1) (63+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^64 * ((2^(8 * (1023+1)))^t * mass (pubDataKeys 1023 (63+1)) (fun kd =>
        carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) (codes ++ zeros (8 * (1023+1)) t) M T (C0 kd) p P)) ≤
      2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t 0) (fun ys =>
          mass (pubDataKeys 1023 (63+1)) (fun kd =>
            askSum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
              (Toeplitz.hash (63+1) kd) codes M T (C1 kd) p ys P)) +
        (19 * r + 3 * q) * ((2^(8 * (1023+1)))^t *
          (M * ((pubDataKeys 1023 (63+1)).length *
            ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
              (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
                m)^e))))) ∧
    2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t 0) (fun ys =>
        mass (pubDataKeys 1023 (63+1)) (fun kd =>
          askSum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) codes M T (C1 kd) p ys P)) ≤
      2^64 * ((2^(8 * (1023+1)))^t * mass (pubDataKeys 1023 (63+1)) (fun kd =>
          carrySum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) (codes ++ zeros (8 * (1023+1)) t) M T (C0 kd) p P)) +
        (19 * r + 3 * q) * ((2^(8 * (1023+1)))^t *
          (M * ((pubDataKeys 1023 (63+1)).length *
            ((pubKeys 1023 (63+1) 63 (63+1)).length * (cellsSize (mconc (63+1)) (start p) *
              (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
                m)^e))))) :=
  toeplitz_ask (s := 1023) (w := 63) codes t p P inc ho T M C0 C1 b0 b1

end Profile

/-! ## Check of the definitions on small parameters -/

section Small

/-- Values are put on places in the order of the places. -/
theorem setAll_example :
    setAll [(0 : Nat), 0, 0] [2, 0] [5, 7] = [7, 0, 5] := by
  decide

/-- The count of the explicit game with one hash key, a constant round hash and one shared mask
on a stream without blocks; the check reads the announced bit. The parameters are those of
`Supply.asked0`. -/
def askd0 {e r q : Nat} (ys : List (BitVec 1)) (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  askSum [()] (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) [] 1 (heard 5) (leak false) 1 ys P

/-- Two honest attempts under masks 0 and 1, then `tail`. -/
def twoPieces (tail : VPlan 1 0 1 1 0 0 0 0) : VPlan 1 0 1 1 0 2 2 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .start 1 (.cons false .nil) (fun _ _ =>
          .land 1 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
            (fun _ _ => .confirm 1 (fun _ => tail)) .done) .done)) .done) .done

/-- Two attempts, both read in full in flight, then `tail` on the two values read. The condition
on channels is violated. -/
def twoSpied (tail : BitVec (((1 + 0) + 1) + (1 + 1)) → BitVec (((1 + 0) + 1) + (1 + 1)) →
    VPlan 1 0 1 1 0 0 0 0) : VPlan 1 0 1 1 0 2 2 0 :=
  .start 0 (.cons true .nil) (fun ko0 _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ =>
        .start 1 (.cons true .nil) (fun ko1 _ =>
          .land 1 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
            (fun _ _ => .confirm 1 (fun _ =>
              tail (Supply.seenOne ko0) (Supply.seenOne ko1))) .done) .done))
      .done) .done

/-- Requests out of the order of blocks: first spare block 1 under piece 0, then block 0 under
piece 1; the strategy announces the first part of the first packet. -/
def reversed : VPlan 1 0 1 1 0 2 2 0 :=
  twoPieces (.send 0 1 (fun p1 => .send 1 0 (fun _ => say 5 (decide (p1.1 = 1)))))

/-- One spare block 0 is requested twice, under pieces 0 and 1, with the attempts read: the
strategy announces whether the sum of the first parts of the two packets equals the high bit of
the sum of the values read. The high bit of the value read is the pad part of the piece. -/
def twice : VPlan 1 0 1 1 0 2 2 0 :=
  twoSpied (fun a b => .send 0 0 (fun p1 => .send 1 0 (fun p2 =>
    say 5 (decide ((p1.1 ^^^ p2.1).getMsbD 0 = (a ^^^ b).getMsbD 0)))))

/-- The count `Carry.carrySum` on the stream `xs` with two shared masks; the rest as in
`Supply.asked0`. -/
def real2 {e r q : Nat} (xs : List (BitVec 1)) (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  carrySum [()] (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) xs 1 (heard 5) (leak false) 2 P

/-- The count of the explicit game on a stream without blocks with two shared masks. -/
def ideal2 {e r q : Nat} (ys : List (BitVec 1)) (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  askSum [()] (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) [] 1 (heard 5) (leak false) 2 ys P

/-- The condition `Once` holds for the strategies of the examples that request each spare block
once: `Supply.askKey` (one block), `reversed` (two blocks, out of order). -/
theorem ask_once : Once 0 [0] askKey ∧ Once 0 [0, 1] reversed := by
  refine ⟨?_, ?_⟩ <;> simp [Once, askKey, reversed, twoPieces, say]

/-- The strategy `twice` does not satisfy the condition `Once`: a second request for block 0. -/
theorem twice_not_once : ¬ Once 0 [0, 1] twice := by
  simp only [Once, twice, twoSpied]
  intro hh
  have h1 := hh.1 (.cons none .nil) (.cons none .nil)
  have h2 := h1.1 true none
  have h3 := h2 true
  have h4 := h3.1 (.cons none .nil) (.cons none .nil)
  have h5 := h4.1 true none
  have h6 := h5 true
  have h7 := h6.2 (0, 0)
  simp at h7

set_option maxRecDepth 100000 in
/-- The explicit game on small parameters: the block and the confirmation string of one bit each,
a constant round hash, one channel. The theorems of the module about fractions do not apply to
the example: they are stated for blocks of a whole number of bytes and a Toeplitz hash. The
equality `ask_spares` does not depend on the parameters; here it can be seen in numbers.

* `Supply.askKey` (one spare block, one mask, 32 variants): on average over the block 16 and 16,
  in the explicit game 0 for the string `0` and 32 for the string `1`; the sums are equal, 32.
  In the explicit game the strategy receives the string itself.
* `Supply.spyKey` (the single channel is read): on average 32 and 0, in the explicit game 16 and
  16; the sums are equal. When all channels of the attempt are read, the explicit game differs
  from the real world (32 out of 32 for the zero block), and not from the average.
* `reversed` (two spare blocks requested out of order, two masks, 1 024 variants per set): on
  average 512 on each of the four sets of blocks, in the explicit game 1 024 for the lists of
  strings `1, 0` and `1, 1` and 0 for the others; the sums are equal, 2 048. The first string
  went to the first request, although it was for block 1. -/
theorem ask_counts :
    asked0 [0] askKey = 16 ∧ asked0 [1] askKey = 16 ∧
      askd0 [0] askKey = 0 ∧ askd0 [1] askKey = 32 ∧
      asked0 [0] spyKey = 32 ∧ asked0 [1] spyKey = 0 ∧
      askd0 [0] spyKey = 16 ∧ askd0 [1] spyKey = 16 ∧
      real2 [0, 0] reversed = 512 ∧ real2 [0, 1] reversed = 512 ∧
      real2 [1, 0] reversed = 512 ∧ real2 [1, 1] reversed = 512 ∧
      ideal2 [0, 0] reversed = 0 ∧ ideal2 [0, 1] reversed = 0 ∧
      ideal2 [1, 0] reversed = 1024 ∧ ideal2 [1, 1] reversed = 1024 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Without the condition `Once` the equality fails. The strategy `twice` requests spare block 0
twice, under pieces 0 and 1, and both attempts are read. On average over the two spare blocks
the sum of the first parts of the two packets always equals the sum of the pad parts of the two
pieces: 1 024 out of 1 024 on each of the four sets, total 4 096. In the explicit game the two
strings are independent: 512 on each set of strings, total 2 048. In the example the attempts
are read so that the check can compare the sum of the packets with the pad parts; the equality
`ask_exact` has no condition on channels. -/
theorem ask_edges :
    real2 [0, 0] twice = 1024 ∧ real2 [0, 1] twice = 1024 ∧
      real2 [1, 0] twice = 1024 ∧ real2 [1, 1] twice = 1024 ∧
      ideal2 [0, 0] twice = 512 ∧ ideal2 [0, 1] twice = 512 ∧
      ideal2 [1, 0] twice = 512 ∧ ideal2 [1, 1] twice = 512 := by
  decide +kernel

end Small

end Ask
end Retry
