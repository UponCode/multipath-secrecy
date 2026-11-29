import FreshTwo

set_option autoImplicit false

/-!
# Two sessions of the device game: explicit comparison-world game for supplied keys (stage M59)

The second statement of `Handout.pilot3_made_spare` compares, with values on all blocks, two
worlds for two sessions, in the first of which the tickets and data blocks are composed by the
device itself at the request places. In the real world, zero spare blocks are appended to the
streams of both sessions, and a request for a spare block gives the strategy the pad part of the
piece. The comparison world there is given by an average: the sum over all sets of values of
the spare blocks of both sessions. Here the same world is written as a game (`madeAsk`): in the
first session the requests for spare places consume the strings of the list `ys1`, in the second
those of the list `ys2`, one per request, and the strategy receives the string together with its
tag under the tag mask of the real piece. At the request places the blocks are still composed by
the device.

As in `Ask.lean` and `FreshTwo.lean`, the explicit game is not free of the key: the sender's
record of the sealed text is the string shifted by the pad part of the piece; the receiver, having
opened the delivered packet with its copy, puts the result into the history, and the rollover
rule that reads the history can fire depending on the piece. The term `t1 / 2^64` in
`pilot3_made_ask` is the same as in the average.

## The game

* `askT` is the game `Adaptive.veilT` on a text function in which the spare places (numbers
  from `L` to `L + t`) read not the text function but a list of strings. The step on a spare
  place is the step `Ask.askStep`, as in `Ask.askG`.
* `madeBase` is the block-choice rule of the device game with room for `t` spare blocks: the
  stream blocks, `t` places without blocks, the request places, and beyond them no blocks.
* `madeAsk` is the game `Handout.madeTwo` in which the first session is `askT` on the rule
  `madeBase` with strings `ys1`, and the second is the explicit game on a stream with strings
  `ys2` (`FreshTwo.askNext`).

## What is proved

* `free_annotate`: the annotation of a strategy (`Transfer.annotate`) carries over the condition
  `FreeV`.
* `askT_exact`, `askT_spares`: the sum, over values of the spare places, of the counts of
  `veilT` equals the sum, over lists of strings, of the counts of `askT`. The equality is exact.
* `veilT_mass`, `veilT_cells`: the count of `veilT` is linear in the leaf payoffs and the
  continuations.
* `made_spare`: the device rule on a stream with appended blocks (`Compose.madeText`) is the
  rule `madeBase` with spare places behind the stream.
* `made_world`: the sum, over sets of spare blocks of both sessions, of the counts of
  `Handout.madeTwo`, summed over the secrets of the first session, equals the sum, over lists of
  strings of both sessions, of the counts of `madeAsk`. The equality is exact.
* `made_tilt`: the comparison `Handout.AllTilt` with the averaged world and with the explicit
  game are equivalent for any real world and any numbers, if the conditions of `made_world`
  hold (`FreeV` for the strategy of the first session, `Ask.Once` for each strategy of the
  second).
* `pilot3_made_ask`: the estimate of `Handout.pilot3_made_spare` (the second statement) against
  the explicit game, with the same number: for `IC-PILOT-3`
  `(60r + 10q + 19r₂ + 3q₂ + 1 + t1) / 2^64`.
* `free_example`, `devOne`, `askDev`, `realT`, `askedT`, `made_counts`: the definitions are
  non-empty; an example on the boundary of the condition `FreeV`; the explicit game `askT` on
  small parameters. There is no numerical example for `madeAsk`: the games of two sessions are
  defined for blocks of a whole number of bytes and a Toeplitz hash.

## Assumptions

The assumptions of `Handout.pilot3_made_spare` and the condition on the number of tickets. In
addition, the strategy of the first session requests each of its `t1` spare places at most once
(`FreeV`; the request places of the device and the stream blocks freely), and each strategy of
the second session requests each of its spare blocks at most once and requests no blocks beyond
the spare ones (`Ask.Once`).

## What is not here

* An explicit game for the comparison with sets of values without tickets (`Handout.two_plain`):
  as in `FreshTwo.lean`, if tickets exist, the first part of the packet under a spare block there
  is uniform not over all strings but over a shift of the set of blocks without tickets, and
  depends on the piece. That there is no game with a string independent of the piece for this
  comparison is an argument, not stated as a theorem; the example in `JointChain.lean` (stage
  M62) does not confirm it for strategies of the model, the question is open.
* Chains of three or more device sessions: for them there is no comparison with values on all
  blocks, even as an average (`Handout.made_spare_mixed` bounds the fraction of the remaining
  sets as it is).
* A separate general form of the estimate: it follows from `made_tilt` and any statement
  `AllTilt` for `Handout.madeTwo`, for example the conclusion of `Handout.two_share`.
* Everything named in the sections "What is not here" of the modules `Handout.lean`,
  `Ask.lean` and `FreshTwo.lean`.

The estimates refer to the model, not to the code of the bench.
-/

namespace Retry
namespace FreshMade

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr cellsSum_mass cellsSum_len cellsSum_append cellsSum_at cellsSum_scale)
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
open Retry.Adaptive
open Retry.Compose
open Retry.Spare
open Retry.Handout
open Retry.Fresh (spareText)
open Retry.FreshTwo (twoLeaf leaf_sum cells3_swap)
open Retry.Ask (askStep setAll setAll_get_ne setAll_length setAll_set setAll_append setAll_mid
  setAll_range sum_feed sum_ite sum_mass sum_trySolo cellsSum_cons)

/-! ## The condition on the strategy and the explicit game on a text function -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- The strategy requests spare places (numbers from `L` to `L + t`) only from the list `U`
(place numbers counted from `L`), each as many times as it occurs in `U`: a requested place is
struck out, including after a request that supplied nothing. The other blocks (stream blocks,
request places at which the device composes the block, numbers beyond all blocks) the strategy
requests freely. The same as `Fresh.FreeX`, for strategies `Veil.VPlan`. -/
def FreeV (L t : Nat) : List Nat → {e r q : Nat} → VPlan d v w c m e r q → Prop
  | _, _, _, _, .done => True
  | U, _, _, _, .send _ j next =>
    (L ≤ j ∧ j < L + t → j - L ∈ U) ∧
      ∀ p, FreeV L t (if L ≤ j ∧ j < L + t then U.erase (j - L) else U) (next p)
  | U, _, _, _, .deliver _ _ next => ∀ ok, FreeV L t U (next ok)
  | U, _, _, _, .start _ _ next refused => (∀ ko to, FreeV L t U (next ko to)) ∧
    FreeV L t U refused
  | U, _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, FreeV L t U (next acc rp)) ∧ FreeV L t U absent
  | U, _, _, _, .early _ _ next => FreeV L t U next
  | U, _, _, _, .confirm _ next => ∀ b, FreeV L t U (next b)
  | U, _, _, _, .restartA next => FreeV L t U next
  | U, _, _, _, .restartB next => FreeV L t U next
  | U, _, _, _, .solo _ _ _ next => FreeV L t U next

/-- The annotation `Transfer.annotate` adds only deliveries of service packets; the condition
`FreeV` carries over to it. -/
theorem free_annotate (L t N : Nat) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (U : List Nat) (P : VPlan d v w c m e r q), FreeV L t U P →
      FreeV L t U (annotate N tk P)
  | _, _, _, _, .done, _ => trivial
  | _, _, _, U, .send n j next, h => by
    rw [annotate]
    split
    · exact fun _ => ⟨h.1, fun p => free_annotate L t N tk _ (next p) (h.2 p)⟩
    · exact ⟨h.1, fun p => free_annotate L t N tk _ (next p) (h.2 p)⟩
  | _, _, _, _, .deliver _ _ next, h => fun ok => free_annotate L t N tk _ (next ok) (h ok)
  | _, _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => free_annotate L t N tk _ (next ko to) (h.1 ko to),
      free_annotate L t N tk _ refused h.2⟩
  | _, _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => fun _ => free_annotate L t N tk _ (next acc rp) (h.1 acc rp),
      free_annotate L t N tk _ absent h.2⟩
  | _, _, _, _, .early _ _ next, h => free_annotate L t N tk _ next h
  | _, _, _, U, .confirm i next, h => by
    rw [annotate]
    intro b
    cases b with
    | true => exact fun _ => free_annotate L t N tk _ (next true) (h true)
    | false => exact free_annotate L t N tk _ (next false) (h false)
  | _, _, _, _, .restartA next, h => free_annotate L t N tk _ next h
  | _, _, _, _, .restartB next, h => free_annotate L t N tk _ next h
  | _, _, _, _, .solo _ _ _ next, h => free_annotate L t N tk _ next h

/-- The explicit game on a text function: the game `Adaptive.veilT` with the block-choice rule
`txt` in which the spare places (numbers from `L` to `L + t`) read not the rule but the list of
strings `ys`. At a sending step numbered on a spare place the game takes the first string `y` of
the list. If the ledger says that Alice has no key, the sender step is not made, but the string
is consumed all the same. Otherwise the sender seals with piece `n` the string `y` shifted by the
pad part of the piece (`Ask.askStep`): the strategy and the log receive the string `y` and its
tag under the tag mask of the real piece, if the piece exists and is unused, and the zero packet
otherwise. If there are no strings, the strategy receives the zero packet. The other steps are
the steps of `veilT`; at the request places the block is still composed by the device, if the
rule `txt` is built that way. -/
def askT {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (L t : Nat)
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → List (BitVec d) → Sys → Memo → List Nat → List Nat → Watch →
      State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Nat
  | e, _, _, _, s, _, air, lost, g, st, hist, .done, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .send n j next, pool, fl =>
    if L ≤ j ∧ j < L + t then
      feed ys.head?
        (fun y =>
          if !holdsA s n && aliceSends toBob s n then
            askT hash h txt L t Lf Cf k ys.tail s mm air lost g st hist (next (0, 0)) pool fl
          else
            askT hash h txt L t Lf Cf k ys.tail s mm air lost g (Ask.askStep h n y st).2 hist
              (next (Ask.askStep h n y st).1) pool fl)
        (askT hash h txt L t Lf Cf k ys s mm air lost g st hist (next (0, 0)) pool fl)
    else
      feed (txt j s st)
        (fun x =>
          if !holdsA s n && aliceSends toBob s n then
            askT hash h txt L t Lf Cf k ys s mm air lost g st hist (next (0, 0)) pool fl
          else
            askT hash h txt L t Lf Cf k ys s mm air lost g (stepSend h n x st).2 hist
              (next (stepSend h n x st).1) pool fl)
        (askT hash h txt L t Lf Cf k ys s mm air lost g st hist (next (0, 0)) pool fl)
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl =>
    askT hash h txt L t Lf Cf k ys s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            askT hash h txt L t Lf Cf k ys s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)))
        0
    else askT hash h txt L t Lf Cf k ys s mm air lost g st hist refused pool fl
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl =>
    if inAir s air i then
      feed (fl i) (fun f =>
        askT hash h txt L t Lf Cf k ys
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
    else askT hash h txt L t Lf Cf k ys s mm air lost g st hist absent pool fl
  | e, _, _, ys, s, mm, air, lost, g, st, hist, .early i z next, pool, fl =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist next pool fl
          else askT hash h txt L t Lf Cf k ys s mm air (i :: lost) g st hist next pool fl)
        (askT hash h txt L t Lf Cf k ys s mm air (i :: lost) g st hist next pool fl)
    else askT hash h txt L t Lf Cf k ys s mm air lost g st hist next pool fl
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl =>
    feed (memoFind i mm)
      (fun ok => askT hash h txt L t Lf Cf k ys (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl)
      (askT hash h txt L t Lf Cf k ys s mm air lost g st hist (next false) pool fl)
  | _, _, _, ys, s, mm, air, _, g, st, hist, .restartA next, pool, fl =>
    askT hash h txt L t Lf Cf k ys (step s .restartA) mm air air g st hist next pool fl
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .restartB next, pool, fl =>
    askT hash h txt L t Lf Cf k ys (step s .restartB) mm air lost g st hist next pool fl
  | e, _, _, ys, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest =>
        askT hash h txt L t Lf Cf k ys (step s (.stray i)) mm air lost g st hist next rest fl)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The main equality of the explicit game on a text function: for values `vs` on the spare
places outside the list `U`, the sum, over values on the places in `U`, of the counts of `veilT`
with the rule `spareText` equals the sum, over lists of strings, of the counts of `askT`.
Conditions: the strategy satisfies `FreeV` for `U`, the places in `U` are distinct and below `t`,
there are exactly `t` values. -/
theorem askT_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (L t : Nat) (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (U : List Nat) (vs : List (BitVec d)),
      FreeV L t U P → U.Nodup → (∀ u ∈ U, u < vs.length) → vs.length = t →
      ∀ (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
        (hist : List (BitVec d)) (pool : List (MCell w))
        (fl : VFlights (((d + v) + c) + (w + w)) w m),
      cellsSum (fun _ : Nat => words d) (List.replicate U.length 0) (fun zs =>
          veilT hash h (spareText txt L t (setAll vs U zs)) Lf Cf k s mm air lost g st hist P
            pool fl) =
        cellsSum (fun _ : Nat => words d) (List.replicate U.length 0) (fun ys =>
          askT hash h txt L t Lf Cf k ys s mm air lost g st hist P pool fl)
  | _, _, _, .done, _, _, _, _, _, _, s, _, air, lost, g, st, hist, _, _ => by
    simp only [veilT, askT]
  | _, _, _, .send n j next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl => by
    by_cases hj : L ≤ j ∧ j < L + t
    · have hmem : j - L ∈ U := ho.1 hj
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
      subst hsplit
      have hnd := List.nodup_append.mp hn
      have hjpre : j - L ∉ pre := fun hm => hnd.2.2 _ hm _ List.mem_cons_self rfl
      have hjpost : j - L ∉ post := (List.nodup_cons.mp hnd.2.1).1
      have hnd' : (pre ++ post).Nodup := List.nodup_append.mpr ⟨hnd.1,
        (List.nodup_cons.mp hnd.2.1).2,
        fun a ha b hb => hnd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
      have herase : (pre ++ (j - L) :: post).erase (j - L) = pre ++ post := by
        rw [List.erase_append_right _ hjpre, List.erase_cons_head]
      have hn' : ∀ p, FreeV L t (pre ++ post) (next p) := fun p => by
        have := ho.2 p
        rwa [ite_eq_left hj, herase] at this
      have hjS : j - L < vs.length := hU _ hmem
      have hU' : ∀ x : BitVec d, ∀ u ∈ pre ++ post, u < (vs.set (j - L) x).length :=
        fun x u hu => by
          rw [List.length_set]
          refine hU u ?_
          rcases List.mem_append.mp hu with h1 | h1
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)
      have hl' : ∀ x : BitVec d, (vs.set (j - L) x).length = t := fun x => by
        rw [List.length_set, hl]
      have hout : j - L ∉ pre ++ post := fun hm => by
        rcases List.mem_append.mp hm with h1 | h1
        · exact hjpre h1
        · exact hjpost h1
      have hread : ∀ (x : BitVec d) (zs : List (BitVec d)),
          spareText txt L t (setAll (vs.set (j - L) x) (pre ++ post) zs) j s st = some x :=
        fun x zs => by
          show (if L ≤ j ∧ j < L + t then (setAll (vs.set (j - L) x) (pre ++ post) zs)[j - L]?
            else txt j s st) = some x
          rw [ite_eq_left hj, setAll_get_ne _ _ zs _ hout, List.getElem?_set_self hjS]
      have elen : List.replicate (pre ++ (j - L) :: post).length (0 : Nat) =
          List.replicate pre.length 0 ++ 0 :: List.replicate post.length 0 := by
        rw [List.length_append, List.length_cons, ← List.replicate_succ,
          List.replicate_append_replicate]
      have elen2 : List.replicate (pre ++ (j - L) :: post).length (0 : Nat) =
          0 :: List.replicate (pre ++ post).length 0 := by
        rw [← List.replicate_succ, List.length_append, List.length_append, List.length_cons]
        congr 1
      let G : BitVec d → List (BitVec d) → Nat := fun x zs =>
        if (!holdsA s n && aliceSends toBob s n) = true then
          veilT hash h (spareText txt L t (setAll (vs.set (j - L) x) (pre ++ post) zs)) Lf Cf
            k s mm air lost g st hist (next (0, 0)) pool fl
        else
          veilT hash h (spareText txt L t (setAll (vs.set (j - L) x) (pre ++ post) zs)) Lf Cf
            k s mm air lost g (stepSend h n x st).2 hist (next (stepSend h n x st).1) pool fl
      let R0 : Nat := cellsSum (fun _ : Nat => words d) (List.replicate (pre ++ post).length 0)
        (fun ys => askT hash h txt L t Lf Cf k ys s mm air lost g st hist (next (0, 0)) pool
          fl)
      let R1 : BitVec d → Nat := fun x =>
        cellsSum (fun _ : Nat => words d) (List.replicate (pre ++ post).length 0)
          (fun ys => askT hash h txt L t Lf Cf k ys s mm air lost g (stepSend h n x st).2
            hist (next (stepSend h n x st).1) pool fl)
      have step1 : cellsSum (fun _ : Nat => words d)
            (List.replicate (pre ++ (j - L) :: post).length 0)
            (fun zs => veilT hash h (spareText txt L t (setAll vs (pre ++ (j - L) :: post) zs))
              Lf Cf k s mm air lost g st hist (.send n j next) pool fl) =
          mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
            (List.replicate (pre ++ post).length 0) (G x)) := by
        rw [elen, cellsSum_at]
        have inner : ∀ a : List (BitVec d),
            a.length = (List.replicate pre.length (0 : Nat)).length →
            mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
              (List.replicate post.length 0) (fun b =>
                veilT hash h (spareText txt L t (setAll vs (pre ++ (j - L) :: post)
                  (a ++ x :: b))) Lf Cf k s mm air lost g st hist (.send n j next) pool fl)) =
            mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
              (List.replicate post.length 0) (fun b => G x (a ++ b))) := by
          intro a ha
          rw [List.length_replicate] at ha
          refine mass_congr _ (fun x => cellsSum_congr _ _ (fun b => ?_))
          rw [setAll_mid vs pre post (j - L) a b x hjpre ha.symm]
          simp only [veilT, hread, Ask.feed_some]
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
            veilT hash h (spareText txt L t (setAll (vs.set (j - L) x) (pre ++ post) zs)) Lf Cf
              k s mm air lost g st hist (next (0, 0)) pool fl
          else
            veilT hash h (spareText txt L t (setAll (vs.set (j - L) x) (pre ++ post) zs)) Lf Cf
              k s mm air lost g (stepSend h n x st).2 hist (next (stepSend h n x st).1) pool
              fl) = _
        rw [Supply.cellsSum_ite]
        split
        · exact askT_exact hash h txt L t Lf Cf k (next (0, 0)) (pre ++ post) (vs.set (j - L) x)
            (hn' _) hnd' (hU' x) (hl' x) s mm air lost g st hist pool fl
        · exact askT_exact hash h txt L t Lf Cf k _ (pre ++ post) (vs.set (j - L) x) (hn' _)
            hnd' (hU' x) (hl' x) s mm air lost g _ hist pool fl
      have step4 : cellsSum (fun _ : Nat => words d)
            (List.replicate (pre ++ (j - L) :: post).length 0)
            (fun ys => askT hash h txt L t Lf Cf k ys s mm air lost g st hist (.send n j next)
              pool fl) =
          mass (words d) (fun y => if (!holdsA s n && aliceSends toBob s n) = true then R0
            else R1 (padOr (heldKey n st) ^^^ y)) := by
        rw [elen2, cellsSum_cons]
        refine mass_congr _ (fun y => ?_)
        simp only [askT, hj, and_self, ↓reduceIte, List.head?_cons, Ask.feed_some, List.tail_cons]
        rw [Supply.cellsSum_ite]
        rfl
      rw [step1, step2, step4]
      exact (xor_mass (padOr (heldKey n st)) (fun x =>
        if (!holdsA s n && aliceSends toBob s n) = true then R0 else R1 x)).symm
    · have hread : ∀ zs : List (BitVec d), spareText txt L t (setAll vs U zs) j s st = txt j s st :=
        fun zs => by
          show (if L ≤ j ∧ j < L + t then (setAll vs U zs)[j - L]? else txt j s st) = _
          rw [ite_eq_right hj]
      have hn' : ∀ p, FreeV L t U (next p) := fun p => by
        have := ho.2 p
        rwa [ite_eq_right hj] at this
      have hc : (L ≤ j ∧ j < L + t) = False := propext ⟨fun h' => hj h', False.elim⟩
      simp only [veilT, askT, hread, hc, ↓reduceIte]
      exact sum_feed _ _ _ _ _ _ _
        (fun x => sum_ite _ _ _ _ _ _ _
          (fun _ => askT_exact hash h txt L t Lf Cf k (next (0, 0)) U vs (hn' _) hn hU hl s mm
            air lost g st hist pool fl)
          (fun _ => askT_exact hash h txt L t Lf Cf k _ U vs (hn' _) hn hU hl s mm air lost g _
            hist pool fl))
        (askT_exact hash h txt L t Lf Cf k (next (0, 0)) U vs (hn' _) hn hU hl s mm air lost g
          st hist pool fl)
  | _, _, _, .deliver n p next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, askT]
    exact askT_exact hash h txt L t Lf Cf k _ U vs (ho _) hn hU hl s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist,
      pool, fl => by
    simp only [veilT, askT]
    refine sum_ite _ _ _ _ _ _ _ (fun _ => ?_)
      (fun _ => askT_exact hash h txt L t Lf Cf k refused U vs ho.2 hn hU hl s mm air lost g st
        hist pool fl)
    refine sum_feed _ _ _ _ _ _ _ (fun a => ?_) rfl
    refine sum_mass _ _ _ _ _ (fun P => ?_)
    refine sum_mass _ _ _ _ _ (fun sm => ?_)
    exact askT_exact hash h txt L t Lf Cf k _ U vs (ho.1 _ _) hn hU hl s mm (i :: air) lost g st
      hist _ _
  | _, _, _, .land i edits tagEdits echo next absent, U, vs, ho, hn, hU, hl, s, mm, air, lost, g,
      st, hist, pool, fl => by
    simp only [veilT, askT]
    refine sum_ite _ _ _ _ _ _ _ (fun _ => ?_)
      (fun _ => askT_exact hash h txt L t Lf Cf k absent U vs ho.2 hn hU hl s mm air lost g st
        hist pool fl)
    refine sum_feed _ _ _ _ _ _ _ (fun f => ?_) rfl
    exact askT_exact hash h txt L t Lf Cf k _ U vs (ho.1 _ _) hn hU hl _ _ _ _ _ _ hist _ _
  | _, _, _, .early i z next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, askT]
    refine sum_ite _ _ _ _ _ _ _ (fun _ => ?_)
      (fun _ => askT_exact hash h txt L t Lf Cf k next U vs ho hn hU hl s mm air lost g st hist
        pool fl)
    refine sum_feed _ _ _ _ _ _ _ (fun f => ?_)
      (askT_exact hash h txt L t Lf Cf k next U vs ho hn hU hl s mm air (i :: lost) g st hist pool
        fl)
    exact sum_ite _ _ _ _ _ _ _ (fun _ => rfl)
      (fun _ => askT_exact hash h txt L t Lf Cf k next U vs ho hn hU hl s mm air (i :: lost) g st
        hist pool fl)
  | _, _, _, .confirm i next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, askT]
    exact sum_feed _ _ _ _ _ _ _
      (fun ok => askT_exact hash h txt L t Lf Cf k _ U vs (ho _) hn hU hl _ mm air lost _ st
        hist pool fl)
      (askT_exact hash h txt L t Lf Cf k (next false) U vs (ho _) hn hU hl s mm air lost g st
        hist pool fl)
  | _, _, _, .restartA next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, askT]
    exact askT_exact hash h txt L t Lf Cf k next U vs ho hn hU hl _ mm air air g st hist pool
      fl
  | _, _, _, .restartB next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, askT]
    exact askT_exact hash h txt L t Lf Cf k next U vs ho hn hU hl _ mm air lost g st hist pool
      fl
  | _, _, _, .solo i key tg next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilT, askT]
    exact sum_trySolo _ _ _ _ _ _ _ _ _ _ _ rfl
      (fun rest => askT_exact hash h txt L t Lf Cf k next U vs ho hn hU hl _ mm air lost g st
        hist rest fl)

/-- The count of the game `veilT` is linear in the leaf payoffs and the continuations: the sum of
the counts over the list `xs` is the count of the game with the sums of payoffs (`Supply.sumLeaf`,
`sumCont`). -/
theorem veilT_mass {X : Type} (xs : List X)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (L : X → LeafPay d v w c m) (C : X → Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      mass xs (fun x => veilT hash h txt (L x) (C x) k s mm air lost g st hist P pool fl) =
        veilT hash h txt (sumLeaf xs L) (sumCont xs C) k s mm air lost g st hist P pool fl
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    refine (mass_feed xs _ _ _).trans ?_
    refine feed_congr _ (fun x' => ?_)
      (veilT_mass xs hash h txt L C k (next (0, 0)) s mm air lost g st hist pool fl)
    refine (mass_ite xs _ _ _).trans ?_
    split
    · exact veilT_mass xs hash h txt L C k (next (0, 0)) s mm air lost g st hist pool fl
    · exact veilT_mass xs hash h txt L C k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    exact veilT_mass xs hash h txt L C k _ s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    refine (mass_ite xs _ _ _).trans ?_
    split
    · refine (mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun a => ?_) (mass_zero xs)
      refine (mass_swap xs _ _).trans ?_
      refine mass_congr _ (fun P => ?_)
      refine (mass_swap xs _ _).trans ?_
      refine mass_congr _ (fun sm => ?_)
      exact veilT_mass xs hash h txt L C k _ s mm (i :: air) lost g st hist _ _
    · exact veilT_mass xs hash h txt L C k refused s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilT]
    refine (mass_ite xs _ _ _).trans ?_
    split
    · refine (mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun f => ?_) (mass_zero xs)
      exact veilT_mass xs hash h txt L C k _ _ _ _ _ _ _ hist _ _
    · exact veilT_mass xs hash h txt L C k absent s mm air lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    refine (mass_ite xs _ _ _).trans ?_
    split
    · refine (mass_feed xs _ _ _).trans ?_
      refine feed_congr _ (fun f => ?_)
        (veilT_mass xs hash h txt L C k next s mm air (i :: lost) g st hist pool fl)
      refine (mass_ite xs _ _ _).trans ?_
      split
      · rfl
      · exact veilT_mass xs hash h txt L C k next s mm air (i :: lost) g st hist pool fl
    · exact veilT_mass xs hash h txt L C k next s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    refine (mass_feed xs _ _ _).trans ?_
    exact feed_congr _
      (fun ok => veilT_mass xs hash h txt L C k _ _ mm air lost _ st hist pool fl)
      (veilT_mass xs hash h txt L C k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    exact veilT_mass xs hash h txt L C k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    exact veilT_mass xs hash h txt L C k next _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT]
    refine (mass_trySolo xs _ _ _ _ _ _ _).trans ?_
    exact trySolo_congr _ _ _ _ _ rfl
      (fun rest => veilT_mass xs hash h txt L C k next _ mm air lost g st hist rest fl)


/-- Linearity of the count of the game in the payoffs for a sum over sets of values
(`veilG_mass` for each element of the list). -/
theorem veilT_cells {S C : Type} (conc : S → List C)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (k : K) :
    ∀ (ss : List S) (L : List C → LeafPay d v w c m) (Cn : List C → Cont K d v w c m)
      {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      cellsSum conc ss (fun xs =>
          veilT hash h txt (L xs) (Cn xs) k s mm air lost g st hist P pool fl) =
        veilT hash h txt (cellsLeaf conc ss L) (cellsCont conc ss Cn) k s mm air lost g st
          hist P pool fl
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | c0 :: cs, L, Cn, _, _, _, P, s, mm, air, lost, g, st, hist, pool, fl => by
    show mass (conc c0) (fun x => cellsSum conc cs (fun xs =>
      veilT hash h txt (L (x :: xs)) (Cn (x :: xs)) k s mm air lost g st hist P pool fl)) = _
    refine (mass_congr _ (fun x => veilT_cells conc hash h txt k cs (fun xs => L (x :: xs))
      (fun xs => Cn (x :: xs)) P s mm air lost g st hist pool fl)).trans ?_
    exact veilT_mass (conc c0) hash h txt (fun x => cellsLeaf conc cs (fun xs => L (x :: xs)))
      (fun x => cellsCont conc cs (fun xs => Cn (x :: xs))) k P s mm air lost g st hist pool fl

end Game

/-! ## Consecutive spare places; the device rule with spare places -/

section Spares

variable {K : Type} {d v w c m : Nat}

/-- The sum, over all sets of `t` values on the spare places from `L`, of the counts of the game
`Adaptive.veilT` equals the sum, over all sets of `t` strings, of the counts of the explicit game
`askT`, if the strategy satisfies `FreeV` for all spare places. The equality is exact. -/
theorem askT_spares (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (L t : Nat) (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) {e r q : Nat}
    (P : VPlan d v w c m e r q) (ho : FreeV L t (List.range t) P)
    (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun xs =>
        veilT hash h (spareText txt L t xs) Lf Cf k s mm air lost g st hist P pool fl) =
      cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun ys =>
        askT hash h txt L t Lf Cf k ys s mm air lost g st hist P pool fl) := by
  have key := askT_exact hash h txt L t Lf Cf k P (List.range t) (List.replicate t 0) ho
    List.nodup_range
    (fun u hu => by rw [List.length_replicate]; exact List.mem_range.mp hu)
    (List.length_replicate) s mm air lost g st hist pool fl
  rw [List.length_range] at key
  refine Eq.trans ?_ key
  refine cellsSum_len _ _ (fun xs hl => ?_)
  rw [List.length_replicate] at hl
  have e1 : setAll (List.replicate t (0 : BitVec d)) (List.range t) xs = xs := by
    have := setAll_range (List.replicate t (0 : BitVec d)) xs []
      (by rw [List.length_replicate]; exact hl)
    rw [List.nil_append, List.length_nil, List.length_replicate, List.nil_append] at this
    rw [List.range_eq_range']
    exact this
  rw [e1]

/-- The block-choice rule of the device game with room for `t` spare blocks: the blocks of the
stream `codes`, then `t` places without blocks, then `2^d` request places at which the device
composes the block (`Compose.madeText`), and beyond them no blocks. -/
def madeBase (codes : List (BitVec d)) (t p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) (j : Nat) (s : Sys)
    (st : State d v w c m) : Option (BitVec d) :=
  if j < codes.length then codes[j]?
  else if codes.length + t ≤ j ∧ j < codes.length + t + 2^d then
    some (T (j - (codes.length + t)) (deviceList p s st) s.tries (sealed st.log))
  else none

/-- The device rule on a stream with appended blocks is the rule `madeBase` with spare places
behind the stream. -/
theorem made_spare (codes xs : List (BitVec d)) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec d) :
    madeText (v := v) (w := w) (c := c) (m := m) (codes ++ xs) p T =
      spareText (madeBase codes xs.length p T) codes.length xs.length xs := by
  funext j s st
  show (if j < (codes ++ xs).length then (codes ++ xs)[j]?
      else if j < (codes ++ xs).length + 2^d then
        some (T (j - (codes ++ xs).length) (deviceList p s st) s.tries (sealed st.log))
      else none) =
    (if codes.length ≤ j ∧ j < codes.length + xs.length then xs[j - codes.length]?
      else madeBase codes xs.length p T j s st)
  rw [List.length_append]
  by_cases h1 : j < codes.length
  · have n2 : ¬(codes.length ≤ j ∧ j < codes.length + xs.length) := fun hh => by omega
    rw [ite_eq_left (by omega : j < codes.length + xs.length), ite_eq_right n2]
    show (codes ++ xs)[j]? = (if j < codes.length then codes[j]? else _)
    rw [ite_eq_left h1]
    exact List.getElem?_append_left h1
  · by_cases h2 : j < codes.length + xs.length
    · have y2 : codes.length ≤ j ∧ j < codes.length + xs.length := ⟨by omega, h2⟩
      rw [ite_eq_left h2, ite_eq_left y2]
      exact List.getElem?_append_right y2.1
    · have n2 : ¬(codes.length ≤ j ∧ j < codes.length + xs.length) := fun hh => h2 hh.2
      rw [ite_eq_right h2, ite_eq_right n2]
      show _ = (if j < codes.length then codes[j]? else
        if codes.length + xs.length ≤ j ∧ j < codes.length + xs.length + 2^d then
          some (T (j - (codes.length + xs.length)) (deviceList p s st) s.tries (sealed st.log))
        else none)
      rw [ite_eq_right h1]
      by_cases h3 : j < codes.length + xs.length + 2^d
      · rw [ite_eq_left h3, ite_eq_left (⟨by omega, h3⟩ :
          codes.length + xs.length ≤ j ∧ j < codes.length + xs.length + 2^d)]
      · rw [ite_eq_right h3, ite_eq_right (fun hh => h3 hh.2)]

end Spares

/-! ## Two sessions of the device game: the explicit game -/

section World

variable {s w m m2 : Nat}

/-- The explicit game of two sessions, in the first of which the device composes the blocks. The
first session is the explicit game `askT` on the rule `madeBase codesA t1 p T`: at the request
places the device composes the block, and the `k`-th request for a spare place consumes the
`k`-th string of the list `ys1`. The second session is the explicit game on the stream `codesB`
with strings `ys2` (`FreshTwo.askNext`). The rest is as in `Handout.madeTwo`. -/
def madeAsk (codesA codesB : List (BitVec (8 * (s+1)))) (t1 : Nat)
    (ys1 ys2 : List (BitVec (8 * (s+1)))) (base R tr p : Nat)
    (kind : Nat → Bool) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (D : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => askT (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (madeBase codesA t1 p T)
    codesA.length t1
    (twoLeaf ctl R tr p p2 rest F gs H Rf A B (FreshTwo.askNext codesB M V D p2 ys2 P2) kd)
    (afterMark (afters (List.range R) (codesA.length + t1 + 2^(8 * (s+1)))
      (sumCont (List.range (secondSize s w m2 M e2)) (C kd)))) k ys1 (init p) [] [] []
    Watch.start State.start [] (annotate R (tkMade base (8 * (s+1)) kind tk0) P0) pool
    (fun _ => none)

/-- The comparison world of supplied keys of two sessions of the device game, written as an
explicit game: the sum, over sets of spare blocks of both sessions, of the counts of
`Handout.madeTwo`, summed over the secrets of the first session, equals the sum, over sets of
strings of both sessions, of the counts of `madeAsk`. Conditions: the strategy of the first
session requests each of the `t1` spare places at most once (`FreeV`; the request places of the
device freely), each strategy of the second session satisfies `Ask.Once` for its `t2` spare
blocks. The equality is exact. -/
theorem made_world (codesA codesB : List (BitVec (8 * (s+1)))) (t1 t2 : Nat) (base R tr p : Nat)
    (kind : Nat → Bool) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (D : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (hB : ∀ ℓ z, Ask.Once codesB.length (List.range' codesB.length t2) (P2 ℓ z))
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (hA : FreeV codesA.length t1 (List.range t1) P0) :
    cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (madeTwo codesA codesB xs ys base R tr p kind tk0 ctl T p2 rest F gs H Rf
            A B M V D P2 C P0))) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun ys1 =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys2 =>
          secSum s w p (madeAsk codesA codesB t1 ys1 ys2 base R tr p kind tk0 ctl T p2 rest F gs
            H Rf A B M V D P2 C P0))) := by
  have hA' := free_annotate codesA.length t1 R (tkMade base (8 * (s+1)) kind tk0) _ P0 hA
  unfold secSum
  simp only [cellsSum_mass]
  refine mass_congr _ (fun kd => mass_congr _ (fun k => ?_))
  conv => lhs; rw [cells3_swap]
  conv => rhs; rw [cells3_swap]
  refine cellsSum_congr _ _ (fun pool => ?_)
  let Cf : Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m :=
    afterMark (afters (List.range R) (codesA.length + t1 + 2^(8 * (s+1)))
      (sumCont (List.range (secondSize s w m2 M e2)) (C kd)))
  let L0 : List (BitVec (8 * (s+1))) → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m := fun ys =>
    twoLeaf ctl R tr p p2 rest F gs H Rf A B (carryNext (codesB ++ ys) M V D p2 P2) kd
  let L1 : List (BitVec (8 * (s+1))) → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m := fun ys =>
    twoLeaf ctl R tr p p2 rest F gs H Rf A B (FreshTwo.askNext codesB M V D p2 ys P2) kd
  have hL : cellsLeaf (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) L0 =
      cellsLeaf (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) L1 := by
    funext e sy air lost g st hist
    exact leaf_sum codesB t2 M V D p2 P2 hB ctl R tr p rest F gs H Rf A B kd e sy air lost g st
      hist
  have step : ∀ xs : List (BitVec (8 * (s+1))), xs.length = (List.replicate t1 (0 : Nat)).length →
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        madeTwo codesA codesB xs ys base R tr p kind tk0 ctl T p2 rest F gs H Rf A B M V D P2 C
          P0 kd k pool) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        veilT (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (spareText (madeBase codesA t1 p T) codesA.length t1 xs) (L1 ys) Cf k (init p)
          [] [] [] Watch.start State.start [] (annotate R (tkMade base (8 * (s+1)) kind tk0) P0)
          pool (fun _ => none)) := by
    intro xs hl
    rw [List.length_replicate] at hl
    have hlen : (codesA ++ xs).length = codesA.length + t1 := by
      rw [List.length_append, hl]
    have htxt : madeText (v := w+1) (w := w+1) (c := w+1) (m := m) (codesA ++ xs) p T =
        spareText (madeBase codesA t1 p T) codesA.length t1 xs := by
      rw [made_spare, hl]
    have e1 : cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          madeTwo codesA codesB xs ys base R tr p kind tk0 ctl T p2 rest F gs H Rf A B M V D P2 C
            P0 kd k pool) =
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          veilT (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (spareText (madeBase codesA t1 p T) codesA.length t1 xs) (L0 ys) ((fun _ => Cf) ys) k
            (init p) [] [] [] Watch.start State.start []
            (annotate R (tkMade base (8 * (s+1)) kind tk0) P0) pool (fun _ => none)) := by
      refine cellsSum_congr _ _ (fun ys => ?_)
      show veilT (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (madeText (codesA ++ xs) p T)
          (L0 ys) (afterMark (afters (List.range R) ((codesA ++ xs).length + 2^(8 * (s+1)))
            (sumCont (List.range (secondSize s w m2 M e2)) (C kd)))) k (init p) [] [] []
          Watch.start State.start [] (annotate R (tkMade base (8 * (s+1)) kind tk0) P0) pool
          (fun _ => none) = _
      rw [hlen, htxt]
    rw [e1, veilT_cells, hL, ← veilT_cells]
  rw [cellsSum_len _ _ step, Supply.cellsSum_swap]
  conv => rhs; rw [Supply.cellsSum_swap]
  refine cellsSum_congr _ _ (fun ys2 => ?_)
  exact askT_spares (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (madeBase codesA t1 p T)
    codesA.length t1 (L1 ys2) Cf k (annotate R (tkMade base (8 * (s+1)) kind tk0) P0) hA'
    (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)

end World

/-! ## The comparison with values on all blocks against the explicit game -/

section Bounds

variable {s w m m2 : Nat}

/-- The comparison with values on all blocks (`Handout.AllTilt`) for two sessions of the device
game is the same whether the comparison world is written as an average over sets of values of
the spare blocks (`Handout.madeTwo`) or as an explicit game with strings (`madeAsk`): for any
real world `Γ0` and any numbers, one statement holds if and only if the other holds. The
conditions are those of `made_world`. -/
theorem made_tilt {p : Nat} (Γ0 : FromSecret w) (N num : Nat)
    (codesA codesB : List (BitVec (8 * (s+1)))) (t1 t2 : Nat) (base R tr : Nat)
    (kind : Nat → Bool) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (V : Log s w m → List Bool → Log s w m2 → Bool)
    (D : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (hB : ∀ ℓ z, Ask.Once codesB.length (List.range' codesB.length t2) (P2 ℓ z))
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (hA : FreeV codesA.length t1 (List.range t1) P0) :
    AllTilt s w p Γ0 (fun xs ys => madeTwo codesA codesB xs ys base R tr p kind tk0 ctl T p2
        rest F gs H Rf A B M V D P2 C P0) t1 t2 N num ↔
      AllTilt s w p Γ0 (fun ys1 ys2 => madeAsk codesA codesB t1 ys1 ys2 base R tr p kind tk0
        ctl T p2 rest F gs H Rf A B M V D P2 C P0) t1 t2 N num := by
  unfold AllTilt
  rw [made_world codesA codesB t1 t2 base R tr p kind tk0 ctl T p2 rest F gs H Rf A B M V D P2
    hB C P0 hA]

set_option exponentiation.threshold 8192 in
/-- Keys of another cipher in two sessions, in the first of which the device composes the
blocks, against the explicit game of two sessions; the form for the profile `IC-PILOT-3`. The
real world is as in `Handout.pilot3_made_spare`: zero spare blocks are appended to the streams of
both sessions, and a request for a spare block gives the strategy the pad part of the piece; the
device composes the tickets and data blocks itself at the request places. The comparison world
is the explicit game `madeAsk`: in the first session the `k`-th request for a spare place
consumes the `k`-th string of the list `ys1`, in the second that of the list `ys2`; the strategy
receives the string together with its tag under the tag mask of the real piece, if the sender
has the piece, it is unused, and the ledger permits the sending, and the zero packet otherwise;
the count is summed over all lists of `t1` and of `t2` strings.

The statement is `Handout.AllTilt` with the number `60r + 10q + 19r₂ + 3q₂ + 1 + t1`: the
fractions of "yes" of the two worlds differ by at most
`(60r + 10q + 19r₂ + 3q₂ + 1 + t1) / 2^64`, in both directions. The explicit game is not free of
the key: the receiver puts into the history the string shifted by the pad part of the piece, and
the rollover rule reads it. In the average, the term `t1 / 2^64` bounds from above the fraction
of sets in which a ticket stands at the place of a spare block; that in the explicit game it
bounds the fraction of strings whose shift is a ticket is a reading, not a theorem.
The conditions are those of `Handout.pilot3_made_spare` together with the condition on the
number of tickets (`hk`) and two more: the strategy of the first session requests each of its
`t1` spare places at most once (`FreeV`), and each strategy of the second session requests each
of its spare blocks at most once and requests no blocks beyond the spare ones (`Ask.Once`). -/
theorem pilot3_made_ask {m m2 : Nat} (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk0 : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (hk : ticketCount ctl * 2^64 ≤ 2^(8 * (1023+1)))
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1 + 2^(8 * (1023+1))) P0) (res :
      Reserved R P0)
    (hA : FreeV codesA1.length t1 (List.range t1) P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (V : Log 1023 63 m → List Bool → Log 1023 63 m2 → Bool)
    (D0 D1 : Log 1023 63 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → List Bool → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (hB : ∀ ℓ z, Ask.Once codesB1.length (List.range' codesB1.length t2) (P2 ℓ z))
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
    AllTilt 1023 63 p
      (madeTwo codesA0 codesB0 (zeros (8 * (1023+1)) t1) (zeros (8 * (1023+1)) t2)
        (codesA1.length + t1) R 3 p kind tk0 ctl T 8 7104 F gs H0 Rf A0 B0 M V D0 P2 C0 P0)
      (fun ys1 ys2 => madeAsk codesA1 codesB1 t1 ys1 ys2 (codesA1.length + t1) R 3 p kind tk0
        ctl T 8 7104 F gs H1 Rf A1 B1 M V D1 P2 C1 P0)
      t1 t2
      (secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e)
      (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + t1) := by
  have h := (pilot3_made_spare codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2 R hR3 p hw tk0
    ctl hz kind T hT link0 link1 tkIn hr P0 inc sk res F hF gs len M V D0 D1 P2 inc2 d0 d1 H0
    H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1).2 hk
  exact (made_tilt _ _ _ codesA1 codesB1 t1 t2 (codesA1.length + t1) R 3 kind tk0 ctl T 8 7104 F
    gs H1 Rf A1 B1 M V D1 P2 hB C1 P0 hA).mp h

end Bounds

/-! ## Example -/

section Small

/-- The condition `FreeV` is non-empty and carries over to the annotated strategy: the strategy
`Supply.askKey` requests one spare block once. On the boundary of the condition: the strategy
`Ask.twice`, which requests one spare place twice, does not satisfy it. -/
theorem free_example :
    FreeV 0 1 [0] askKey ∧ FreeV 0 1 [0] (annotate 3 (fun _ => false) askKey) ∧
      ¬FreeV 0 1 [0] Ask.twice := by
  have h0 : FreeV 0 1 [0] askKey := by simp [FreeV, askKey, say]
  refine ⟨h0, free_annotate 0 1 3 _ _ askKey h0, ?_⟩
  simp only [FreeV, Ask.twice, Ask.twoSpied]
  intro hh
  have h1 := hh.1 (.cons none .nil) (.cons none .nil)
  have h2 := h1.1 true none
  have h3 := h2 true
  have h4 := h3.1 (.cons none .nil) (.cons none .nil)
  have h5 := h4.1 true none
  have h6 := h5 true
  have h7 := h6.2 (0, 0)
  simp at h7

/-- The block-choice rule on small parameters: blocks of one bit, place 0 is spare, place 1 is a
request place at which the "device" always composes the block `1`; there are no other blocks. -/
def devOne : Nat → Sys → State 1 0 1 1 0 → Option (BitVec 1) :=
  fun j _ _ => if j = 1 then some 1 else none

/-- As `Supply.askKey`, but the sending step requests place 1, a request place of the device. -/
def askDev : VPlan 1 0 1 1 0 1 1 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ => .send 0 1 (fun pkt => say 5 (decide (pkt.1 = 1)))))
      .done) .done

/-- The count of the game `veilT` on the rule `devOne` with values `xs` on spare place 0; the rest
as in `Supply.asked0`: a constant round hash, one shared mask, one channel, 32 variants. -/
def realT {e r q : Nat} (xs : List (BitVec 1)) (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  mass [()] fun k => cellsSum (mconc 1) (start 1) fun pool =>
    veilT (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
      (fun _ => (0 : BitVec 0)) (spareText devOne 0 1 xs) (leafX 1 (onHist (seenV (heard 5))))
      (leak false) k (init 1) [] [] [] Watch.start State.start [] P pool (fun _ => none)

/-- The count of the explicit game `askT` on the rule `devOne` with strings `ys` for spare place
0; the rest as in `realT`. -/
def askedT {e r q : Nat} (ys : List (BitVec 1)) (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  mass [()] fun k => cellsSum (mconc 1) (start 1) fun pool =>
    askT (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
      (fun _ => (0 : BitVec 0)) devOne 0 1 (leafX 1 (onHist (seenV (heard 5))))
      (leak false) k ys (init 1) [] [] [] Watch.start State.start [] P pool (fun _ => none)

set_option maxRecDepth 100000 in
/-- The definitions are non-empty; the equality `askT_spares` can be seen in numbers. The
theorems of the module about fractions do not apply to the example: they are stated for blocks
of a whole number of bytes and a Toeplitz hash.

* `Supply.askKey` requests a spare place: in `veilT` "yes" in 16 variants out of 32 for each
  value, in the explicit game in 0 for the string `0` and in 32 for the string `1`; the sums are
  equal: `32 = 32`.
* `Supply.spyKey` reads the channel of the attempt: 32 and 0 against 16 and 16; the sums are
  again equal.
* `askDev` requests a request place: the block is composed by the rule, not by a string, and
  the count is 16 everywhere.
* `madeBase [1] 1 0 T` with `T x = x`: place 0 is the stream block `1`, place 1 is spare, and
  the block rule gives nothing on it, places 2 and 3 are request places with blocks `0` and
  `1`, place 4 is empty. -/
theorem made_counts :
    realT [0] askKey = 16 ∧ realT [1] askKey = 16 ∧
      askedT [0] askKey = 0 ∧ askedT [1] askKey = 32 ∧
      realT [0] spyKey = 32 ∧ realT [1] spyKey = 0 ∧
      askedT [0] spyKey = 16 ∧ askedT [1] spyKey = 16 ∧
      realT [0] askDev = 16 ∧ realT [1] askDev = 16 ∧
      askedT [0] askDev = 16 ∧ askedT [1] askDev = 16 ∧
      (List.range 5).map (fun j => madeBase (v := 0) (w := 1) (c := 1) (m := 0) [1#1] 1 0
        (fun x _ _ _ => BitVec.ofNat 1 x) j (init 0) State.start) =
        [some 1, none, some 0, some 1, none] := by
  decide +kernel

end Small

end FreshMade
end Retry
