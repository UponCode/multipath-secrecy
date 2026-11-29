import Ask
import Mark

set_option autoImplicit false

/-!
# Supplied keys in the joint game; explicit game on spare places (stage M59)

Before this version, the comparison of supplied keys with random strings was proved only for
games without a late answer (`Supply.toeplitz_spare`; explicit game in `Ask.lean`). For games
with a late answer it did not exist even as an average. Here it is proved for the joint game
`Joint.veilJ`: the adversary chooses the routes to read from what it has already read, brings
late answers to the sender, and records what it read. This is the most general strategy of one
session in the model (`Routes.XPlan` in the game `Joint.veilJ`); chains of sessions and memory
between sessions are not here. The comparison is proved in two forms: with an average over spare
blocks (`joint_spare`) and with an explicit game in which every request for a spare place
consumes a fresh string (`joint_ask`). The number is the same as for the joint game for the last
session.

## Spare places

The explicit game `Ask.askG` treated every block beyond the stream as spare. Here the spare
places are the numbers from `L` to `L + t` in the block-choice rule `txt` (`spareText`): on
them the averaged game holds block values, and the explicit game holds strings. The other
numbers read the rule `txt` as it is: stream blocks, blocks that the device composes, numbers
beyond all blocks. Therefore the condition on the strategy is, in meaning, weaker than
`Ask.Once` (the conditions are stated on different types of strategies): for a list `U` of all
spare places, `FreeX` forbids only a second request for the same spare place, including after a
request that supplied nothing; blocks beyond the spare ones the strategy requests freely.

## The explicit joint game

`askJ` is the game `Joint.veilJ` with one step changed: the request for a block on a spare
place. The game takes the first string `y` of the list `ys`. If the ledger says that Alice has
no key, the sender step is not made, but the string is consumed all the same. Otherwise the
sender seals with the piece the string shifted by the pad part of the piece (`Ask.askStep`): the
strategy and the log receive the string `y` and its tag under the tag mask of the real piece,
if the piece exists and is unused, and the zero packet otherwise. If there are no strings, the
strategy receives the zero packet. The game does not read the number of the spare place: the
`k`-th request receives the `k`-th string. The count is summed over all lists of `t` strings.

What in the explicit game still depends on the piece is the same as in `Ask.lean`: the sender's
record of the sealed text is the shifted string, and the receiver's copy of the piece stays in
the state. The average over spare blocks is built the same way; the equality is exact.

## What is proved

* `spareText`, `stream_spare`: a stream with appended blocks is the stream rule with spare
  places behind it.
* `askJ_exact`: the main equality. The sum, over values on the spare places `U`, of the counts
  of the joint game equals the sum, over lists of strings, of the counts of the explicit joint
  game, if the strategy satisfies `FreeX`. The equality is exact: for any hashes, block-choice
  rule, payoffs, hash key and state.
* `askJ_spares`, `joint_world`: the same for `t` consecutive spare blocks behind the stream,
  from the start of the game and summed over the secrets of the session.
* `joint_spare`, `pilot3_joint_spare`: supplied keys in the joint game, last session: the
  fraction of "yes" in the world where a request for a spare block gives the adversary the pad
  part of the piece, and the average, over sets of spare blocks, of that fraction differ by at
  most `(19r + 3q + 4 · (p + 3r)) / 2^(w+1)`, for `IC-PILOT-3` with `2^64` in the denominator,
  in both directions. The conditions are those of `Mark.wait_joint_carry_sec`.
* `joint_ask`, `pilot3_joint_ask`: the same estimate against the explicit joint game; the
  condition `FreeX` is added.
* `once_record`, `recall_ask`: an adversary that remembers what it read, in one session of a
  game without a late answer: the estimate `Ask.toeplitz_ask` (one stream in both worlds) for
  the strategy `Recall.record N P`.
* `spareText_example`, `sayX`, `askAt`, `jointSmall`, `askSmall`, `fresh_free`,
  `fresh_counts`, `askTwiceX`, `fresh_twice`: the definitions are non-empty; the explicit game on
  small parameters; an example on the boundary of the condition `FreeX`.

## Assumptions

For `joint_spare`: in each sending the strategy reads at most `m` routes out of `m + 1`
(`XPlan.Incomplete`; the number itself is fixed in the step `start` before the first reading,
which is how the type `Routes.XPlan` is built); it does not place a step `confirm i` after a
step `early i`, whatever string the latter brought (`Joint.XTame`); the payoffs after a stop are
bounded by the number `M` and do not read the rest of the strategy or the attempts in flight
(`Routes.Flat`); the hash keys are uniform and unknown to the adversary, with `p` shared masks
at the start. For `joint_ask`, also `FreeX`.

## What is not here

* Sessions with a rollover for the joint game with key supply. The rollover step of the joint
  game (`Joint.joint_made`, `Mark.wait_joint_made`) applies to two streams with the same ticket
  marks, that is, to sets of values without tickets; an assembly over sets, as in
  `Handout.lean` (`two_plain`, `two_share`), is not here, and a rollover step for a game on a
  stream in the joint game does not exist at all. A comparison of supplied keys in such a
  session is not here; for two sessions, the first of which is a device game with a rollover, it
  is in the module `JointTwo.lean` (stage M60), and for a chain of any number of sessions, with
  a rollover step on a stream, in the module `JointChain.lean` (stage M62).
* A chain of any number of sessions as one theorem for games with a late answer. For the joint
  game it is in the module `JointChain.lean` (stage M62).
* An explicit game for a chain of sessions of a game without a late answer with valid tuples of
  values (`Spare.spare_chain`): in a session with a rollover the values of the comparison world
  are blocks that are not tickets, and, if tickets exist, the first part of the packet under a
  spare block depends on the pad part of the piece. A game in which each request gives the
  strategy a uniform string independent of the piece does not exist for this world (an
  argument, not stated as a theorem; the example in `JointChain.lean`, stage M62, does not
  confirm it for strategies of the model, the question is open); for two sessions with values on
  all blocks the explicit game is written in the module `FreshTwo.lean`.
* An explicit game for a chain with the adversary's memory between sessions
  (`Recall.recall_spare`): here there is only one session, in the form `Ask.toeplitz_ask`; an
  explicit version of the link `recall_spare_last` (streams `codes0`, `codes1`) is not here.
* Everything named in the sections "What is not here" of the modules `Ask.lean`, `Joint.lean`
  and `Mark.lean`.

The estimates refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Fresh

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr cellsSum_mass cellsSum_len cellsSum_append cellsSum_at cellsSum_const)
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
open Retry.Ask (askStep setAll setAll_get_ne setAll_length setAll_set setAll_append setAll_mid
  setAll_range sum_feed sum_ite sum_mass sum_trySolo cellsSum_cons)

/-! ## Spare places in the block-choice rule -/

section Text

variable {d v w c m : Nat}

/-- The block-choice rule `txt` in which the places from `L` to `L + t` hold the values `vs`:
at a sending step numbered `j` in this range the block is `vs[j - L]`, at the others it is the
block of the rule `txt`. -/
def spareText (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (L t : Nat)
    (vs : List (BitVec d)) : Nat → Sys → State d v w c m → Option (BitVec d) :=
  fun j s st => if L ≤ j ∧ j < L + t then vs[j - L]? else txt j s st

/-- A stream with appended blocks is the stream rule with spare places behind it. -/
theorem stream_spare (codes xs : List (BitVec d)) :
    streamText (d := d) (v := v) (w := w) (c := c) (m := m) (codes ++ xs) =
      spareText (streamText codes) codes.length xs.length xs := by
  funext j s st
  show (codes ++ xs)[j]? = (if codes.length ≤ j ∧ j < codes.length + xs.length then xs[j -
    codes.length]?
    else codes[j]?)
  by_cases hj : codes.length ≤ j ∧ j < codes.length + xs.length
  · rw [ite_eq_left hj, List.getElem?_append_right hj.1]
  · rw [ite_eq_right hj]
    by_cases lt : j < codes.length
    · exact List.getElem?_append_left lt
    · have ge : codes.length + xs.length ≤ j := by omega
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- The strategy of the joint game requests spare places (numbers from `L` to `L + t`) only from
the list `U` (place numbers counted from `L`), each as many times as it occurs in `U`: a
requested place is struck out, including after a request that supplied nothing. The other
blocks (stream blocks, blocks that the device composes, numbers beyond all blocks) the strategy
requests freely. -/
def FreeX (L t : Nat) : List Nat → {e r q : Nat} → XPlan d v w c m e r q → Prop
  | _, _, _, _, .done => True
  | U, _, _, _, .send _ j next =>
    (L ≤ j ∧ j < L + t → j - L ∈ U) ∧
      ∀ p, FreeX L t (if L ≤ j ∧ j < L + t then U.erase (j - L) else U) (next p)
  | U, _, _, _, .deliver _ _ next => ∀ ok, FreeX L t U (next ok)
  | U, _, _, _, .start _ _ _ next refused => (∀ vals, FreeX L t U (next vals)) ∧ FreeX L t U refused
  | U, _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, FreeX L t U (next acc rp)) ∧ FreeX L t U absent
  | U, _, _, _, .early _ _ next => FreeX L t U next
  | U, _, _, _, .confirm _ next => ∀ b, FreeX L t U (next b)
  | U, _, _, _, .restartA next => FreeX L t U next
  | U, _, _, _, .restartB next => FreeX L t U next
  | U, _, _, _, .solo _ _ _ next => FreeX L t U next

end Text

/-! ## The explicit joint game -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- The explicit joint game: the game `Joint.veilJ` with the block-choice rule `txt` in which the
spare places (numbers from `L` to `L + t`) read not the rule but the list of strings `ys`. At a
sending step numbered on a spare place the game takes the first string `y` of the list. If the
ledger says that Alice has no key, the sender step is not made, but the string is consumed all
the same. Otherwise the sender seals the string `y` with the piece `n`, shifted by the pad part
of the piece (`Ask.askStep`): the strategy and the log receive the string `y` and its tag under
the tag mask of the real piece, if the piece exists and is unused, and the zero packet
otherwise. If there are no strings, the strategy receives the zero packet. The other steps are
the steps of `veilJ`. -/
def askJ {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (L t : Nat)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → List (BitVec d) → Sys → Memo → List Nat → List Nat → Watch →
      State d v w c m →
      List (BitVec d) → XPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Pending c → List Nat → Pending c → Nat
  | e, _, _, _, s, _, air, lost, g, st, hist, .done, _, _, _, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .send n j next, pool, fl, pa, mu, pb =>
    if L ≤ j ∧ j < L + t then
      feed ys.head?
        (fun y =>
          if !holdsA s n && aliceSends toBob s n then
            askJ hash h txt L t Lf Cf Mf k ys.tail s mm air lost g st hist (next (0, 0)) pool fl
              pa mu pb
          else
            askJ hash h txt L t Lf Cf Mf k ys.tail s mm air lost g (Ask.askStep h n y st).2 hist
              (next (Ask.askStep h n y st).1) pool fl pa mu pb)
        (askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist (next (0, 0)) pool fl pa mu pb)
    else
      feed (txt j s st)
        (fun x =>
          if !holdsA s n && aliceSends toBob s n then
            askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist (next (0, 0)) pool fl pa mu pb
          else
            askJ hash h txt L t Lf Cf Mf k ys s mm air lost g (stepSend h n x st).2 hist
              (next (stepSend h n x st).1) pool fl pa mu pb)
        (askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist (next (0, 0)) pool fl pa mu pb)
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl, pa, mu, pb =>
    askJ hash h txt L t Lf Cf Mf k ys s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl pa mu pb
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .start i n rule next refused, pool, fl, pa, mu,
      pb =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            askJ hash h txt L t Lf Cf Mf k ys s mm (i :: air) lost g st hist
              (next (reads n rule P (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, marks n rule P (split (tag (hash k) a (combine P)) sm), P,
                split (tag (hash k) a (combine P)) sm⟩)) pa (without i mu) pb)
        0
    else askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist refused pool fl pa mu pb
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl,
      pa, mu, pb =>
    if inAir s air i then
      feed (fl i) (fun f =>
        askJ hash h txt L t Lf Cf Mf k ys
          (step s (.attempt i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)))
          ((i, if (vEcho (lost.contains i) (fixF f edits echo)
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                  (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))).isSome
              then some (vAck (lost.contains i) (fixF f edits echo)
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (outOf (combine f.packets))
                (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
              else none) :: mm)
          (without i air) (without i lost)
          (g.tried s i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits))
          (vGrow st
            (vAck (lost.contains i) (fixF f edits echo)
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
            (vAck (lost.contains i) (fixF f edits echo)
              (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (combine f.packets)
            (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))
          (Defer.upd fl i none)
          (paLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (lost.contains i) ((fixF f edits echo) false none).isNone (mu.contains i)
            (confOf (d := d) (v := v) (outOf (combine f.packets))) pa)
          (without i mu)
          (pbLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (swapped f.taps edits) (lost.contains i)
            ((fixF f edits echo) true (some (confOf (d := d) (v := v)
              (outOf (combine (deliver edits f.packets)))))).isNone
            (mu.contains i) (confOf (d := d) (v := v) (outOf (combine f.packets))) pb)) 0
    else askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist absent pool fl pa mu pb
  | e, _, _, ys, s, mm, air, lost, g, st, hist, .early i z next, pool, fl, pa, mu, pb =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist (tr next) pool fl
          else askJ hash h txt L t Lf Cf Mf k ys s mm air (i :: lost) g st hist next pool fl pa
            mu pb)
        (askJ hash h txt L t Lf Cf Mf k ys s mm air (i :: lost) g st hist next pool fl pa mu pb)
    else
      feed (paFind i pb)
        (fun y => if z = y then Mf e (.early i z) k s mm air lost g st hist (tr next) pool fl
          else feed (paFind i pa)
            (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist (tr next) pool fl
              else askJ hash h txt L t Lf Cf Mf k ys (step s (.confirm i false))
                mm air lost g st hist next pool fl
                (paDrop i pa) mu (paDrop i pb))
            (askJ hash h txt L t Lf Cf Mf k ys (step s (.confirm i false))
              mm air lost g st hist next pool fl pa mu
              (paDrop i pb)))
        (feed (paFind i pa)
          (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist (tr next) pool fl
            else askJ hash h txt L t Lf Cf Mf k ys (step s (.confirm i false))
              mm air lost g st hist next pool fl
              (paDrop i pa) mu pb)
          (askJ hash h txt L t Lf Cf Mf k ys (step s (.confirm i false))
            mm air lost g st hist next pool fl pa mu pb))
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl, pa, mu, pb =>
    feed (memoFind i mm)
      (fun ok => askJ hash h txt L t Lf Cf Mf k ys (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl pa mu pb)
      (askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist (next false) pool fl pa mu pb)
  | _, _, _, ys, s, mm, air, _, g, st, hist, .restartA next, pool, fl, _, mu, _ =>
    askJ hash h txt L t Lf Cf Mf k ys (step s .restartA) mm air air g st hist next pool fl [] mu []
  | _, _, _, ys, s, mm, air, lost, g, st, hist, .restartB next, pool, fl, pa, mu, pb =>
    askJ hash h txt L t Lf Cf Mf k ys (step s .restartB) mm air lost g st hist next pool fl pa mu pb
  | e, _, _, ys, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl, pa, mu, pb =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist (tr next) pool fl)
      (fun rest =>
        askJ hash h txt L t Lf Cf Mf k ys (step s (.stray i)) mm air lost g st hist next rest fl
          pa mu pb)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

end Game

/-! ## The main equality for the joint game -/

section Exact

variable {K : Type} {d v w c m : Nat}

/-- The main equality for the joint game. The places `U` are numbers of spare places counted from
`L`, without repeats, inside the list of values `vs` of length `t`. The strategy satisfies
`FreeX` for `U`. Then the sum, over all lists of values `zs` of the same length as `U`, of the
counts of the joint game `Joint.veilJ` with the rule `txt`, in which the spare places hold the
values `vs` with the values `zs` put on the places `U`, equals the sum, over all lists of strings
of the same length, of the counts of the explicit joint game `askJ`. The equality is exact: for
any hashes, rule `txt`, leaf and stop payoffs, hash key and game state. -/
theorem askJ_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (L t : Nat) (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : XPlan d v w c m e r q) (U : List Nat) (vs : List (BitVec d)),
      FreeX L t U P → U.Nodup → (∀ u ∈ U, u < vs.length) → vs.length = t →
      ∀ (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
        (hist : List (BitVec d)) (pool : List (MCell w))
        (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
        (pb : Pending c),
      cellsSum (fun _ : Nat => words d) (List.replicate U.length 0) (fun zs =>
          veilJ hash h (spareText txt L t (setAll vs U zs)) Lf Cf Mf k s mm air lost g st hist P
            pool fl pa mu pb) =
        cellsSum (fun _ : Nat => words d) (List.replicate U.length 0) (fun ys =>
          askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist P pool fl pa mu pb)
  | _, _, _, .done, _, _, _, _, _, _, s, _, air, lost, g, st, hist, _, _, _, _, _ => by
    simp only [veilJ, askJ]
  | _, _, _, .send n j next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl, pa,
      mu, pb => by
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
      have hn' : ∀ p, FreeX L t (pre ++ post) (next p) := fun p => by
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
          veilJ hash h (spareText txt L t (setAll (vs.set (j - L) x) (pre ++ post) zs)) Lf Cf Mf
            k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb
        else
          veilJ hash h (spareText txt L t (setAll (vs.set (j - L) x) (pre ++ post) zs)) Lf Cf Mf
            k s mm air lost g (stepSend h n x st).2 hist (next (stepSend h n x st).1) pool fl pa
            mu pb
      let R0 : Nat := cellsSum (fun _ : Nat => words d) (List.replicate (pre ++ post).length 0)
        (fun ys => askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist (next (0, 0)) pool
          fl pa mu pb)
      let R1 : BitVec d → Nat := fun x =>
        cellsSum (fun _ : Nat => words d) (List.replicate (pre ++ post).length 0)
          (fun ys => askJ hash h txt L t Lf Cf Mf k ys s mm air lost g (stepSend h n x st).2
            hist (next (stepSend h n x st).1) pool fl pa mu pb)
      have step1 : cellsSum (fun _ : Nat => words d)
            (List.replicate (pre ++ (j - L) :: post).length 0)
            (fun zs => veilJ hash h (spareText txt L t (setAll vs (pre ++ (j - L) :: post) zs))
              Lf Cf Mf k s mm air lost g st hist (.send n j next) pool fl pa mu pb) =
          mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
            (List.replicate (pre ++ post).length 0) (G x)) := by
        rw [elen, cellsSum_at]
        have inner : ∀ a : List (BitVec d),
            a.length = (List.replicate pre.length (0 : Nat)).length →
            mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
              (List.replicate post.length 0) (fun b =>
                veilJ hash h (spareText txt L t (setAll vs (pre ++ (j - L) :: post)
                  (a ++ x :: b))) Lf Cf Mf k s mm air lost g st hist (.send n j next) pool fl
                  pa mu pb)) =
            mass (words d) (fun x => cellsSum (fun _ : Nat => words d)
              (List.replicate post.length 0) (fun b => G x (a ++ b))) := by
          intro a ha
          rw [List.length_replicate] at ha
          refine mass_congr _ (fun x => cellsSum_congr _ _ (fun b => ?_))
          rw [setAll_mid vs pre post (j - L) a b x hjpre ha.symm]
          simp only [veilJ, hread, Ask.feed_some]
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
            veilJ hash h (spareText txt L t (setAll (vs.set (j - L) x) (pre ++ post) zs)) Lf Cf
              Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb
          else
            veilJ hash h (spareText txt L t (setAll (vs.set (j - L) x) (pre ++ post) zs)) Lf Cf
              Mf k s mm air lost g (stepSend h n x st).2 hist (next (stepSend h n x st).1) pool
              fl pa mu pb) = _
        rw [Supply.cellsSum_ite]
        split
        · exact askJ_exact hash h txt L t Lf Cf Mf k (next (0, 0)) (pre ++ post) (vs.set (j - L) x)
            (hn' _) hnd' (hU' x) (hl' x) s mm air lost g st hist pool fl pa mu pb
        · exact askJ_exact hash h txt L t Lf Cf Mf k _ (pre ++ post) (vs.set (j - L) x) (hn' _)
            hnd' (hU' x) (hl' x) s mm air lost g _ hist pool fl pa mu pb
      have step4 : cellsSum (fun _ : Nat => words d)
            (List.replicate (pre ++ (j - L) :: post).length 0)
            (fun ys => askJ hash h txt L t Lf Cf Mf k ys s mm air lost g st hist (.send n j next)
              pool fl pa mu pb) =
          mass (words d) (fun y => if (!holdsA s n && aliceSends toBob s n) = true then R0
            else R1 (padOr (heldKey n st) ^^^ y)) := by
        rw [elen2, cellsSum_cons]
        refine mass_congr _ (fun y => ?_)
        simp only [askJ, hj, and_self, ↓reduceIte, List.head?_cons, Ask.feed_some, List.tail_cons]
        rw [Supply.cellsSum_ite]
        rfl
      rw [step1, step2, step4]
      exact (xor_mass (padOr (heldKey n st)) (fun x =>
        if (!holdsA s n && aliceSends toBob s n) = true then R0 else R1 x)).symm
    · have hread : ∀ zs : List (BitVec d), spareText txt L t (setAll vs U zs) j s st = txt j s st :=
        fun zs => by
          show (if L ≤ j ∧ j < L + t then (setAll vs U zs)[j - L]? else txt j s st) = _
          rw [ite_eq_right hj]
      have hn' : ∀ p, FreeX L t U (next p) := fun p => by
        have := ho.2 p
        rwa [ite_eq_right hj] at this
      have hc : (L ≤ j ∧ j < L + t) = False := propext ⟨fun h' => hj h', False.elim⟩
      simp only [veilJ, askJ, hread, hc, ↓reduceIte]
      exact sum_feed _ _ _ _ _ _ _
        (fun x => sum_ite _ _ _ _ _ _ _
          (fun _ => askJ_exact hash h txt L t Lf Cf Mf k (next (0, 0)) U vs (hn' _) hn hU hl s mm
            air lost g st hist pool fl pa mu pb)
          (fun _ => askJ_exact hash h txt L t Lf Cf Mf k _ U vs (hn' _) hn hU hl s mm air lost g _
            hist pool fl pa mu pb))
        (askJ_exact hash h txt L t Lf Cf Mf k (next (0, 0)) U vs (hn' _) hn hU hl s mm air lost g
          st hist pool fl pa mu pb)
  | _, _, _, .deliver n p next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl,
      pa, mu, pb => by
    simp only [veilJ, askJ]
    exact askJ_exact hash h txt L t Lf Cf Mf k _ U vs (ho _) hn hU hl s mm air lost g _ _ pool fl
      pa mu pb
  | _, _, _, .start i n rule next refused, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist,
      pool, fl, pa, mu, pb => by
    simp only [veilJ, askJ]
    refine sum_ite _ _ _ _ _ _ _ (fun _ => ?_)
      (fun _ => askJ_exact hash h txt L t Lf Cf Mf k refused U vs ho.2 hn hU hl s mm air lost g st
        hist pool fl pa mu pb)
    refine sum_feed _ _ _ _ _ _ _ (fun a => ?_) rfl
    refine sum_mass _ _ _ _ _ (fun P => ?_)
    refine sum_mass _ _ _ _ _ (fun sm => ?_)
    exact askJ_exact hash h txt L t Lf Cf Mf k _ U vs (ho.1 _) hn hU hl s mm (i :: air) lost g st
      hist _ _ pa _ pb
  | _, _, _, .land i edits tagEdits echo next absent, U, vs, ho, hn, hU, hl, s, mm, air, lost, g,
      st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ, askJ]
    refine sum_ite _ _ _ _ _ _ _ (fun _ => ?_)
      (fun _ => askJ_exact hash h txt L t Lf Cf Mf k absent U vs ho.2 hn hU hl s mm air lost g st
        hist pool fl pa mu pb)
    refine sum_feed _ _ _ _ _ _ _ (fun f => ?_) rfl
    exact askJ_exact hash h txt L t Lf Cf Mf k _ U vs (ho.1 _ _) hn hU hl _ _ _ _ _ _ hist _ _ _
      _ _
  | _, _, _, .early i z next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl, pa,
      mu, pb => by
    simp only [veilJ, askJ]
    refine sum_ite _ _ _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine sum_feed _ _ _ _ _ _ _ (fun f => ?_)
        (askJ_exact hash h txt L t Lf Cf Mf k next U vs ho hn hU hl s mm air (i :: lost) g st hist
          pool fl pa mu pb)
      exact sum_ite _ _ _ _ _ _ _ (fun _ => rfl)
        (fun _ => askJ_exact hash h txt L t Lf Cf Mf k next U vs ho hn hU hl s mm air (i :: lost)
          g st hist pool fl pa mu pb)
    · refine sum_feed _ _ _ _ _ _ _ (fun y => ?_) ?_
      · refine sum_ite _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => ?_)
        exact sum_feed _ _ _ _ _ _ _
          (fun x => sum_ite _ _ _ _ _ _ _ (fun _ => rfl)
            (fun _ => askJ_exact hash h txt L t Lf Cf Mf k next U vs ho hn hU hl _ mm air lost g
              st hist pool fl _ mu _))
          (askJ_exact hash h txt L t Lf Cf Mf k next U vs ho hn hU hl _ mm air lost g st hist pool
            fl _ mu _)
      · exact sum_feed _ _ _ _ _ _ _
          (fun x => sum_ite _ _ _ _ _ _ _ (fun _ => rfl)
            (fun _ => askJ_exact hash h txt L t Lf Cf Mf k next U vs ho hn hU hl _ mm air lost g
              st hist pool fl _ mu _))
          (askJ_exact hash h txt L t Lf Cf Mf k next U vs ho hn hU hl _ mm air lost g st hist pool
            fl _ mu _)
  | _, _, _, .confirm i next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl, pa,
      mu, pb => by
    simp only [veilJ, askJ]
    exact sum_feed _ _ _ _ _ _ _
      (fun ok => askJ_exact hash h txt L t Lf Cf Mf k _ U vs (ho _) hn hU hl _ mm air lost _ st
        hist pool fl pa mu pb)
      (askJ_exact hash h txt L t Lf Cf Mf k (next false) U vs (ho _) hn hU hl s mm air lost g st
        hist pool fl pa mu pb)
  | _, _, _, .restartA next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl, pa,
      mu, pb => by
    simp only [veilJ, askJ]
    exact askJ_exact hash h txt L t Lf Cf Mf k next U vs ho hn hU hl _ mm air air g st hist pool
      fl [] mu []
  | _, _, _, .restartB next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl, pa,
      mu, pb => by
    simp only [veilJ, askJ]
    exact askJ_exact hash h txt L t Lf Cf Mf k next U vs ho hn hU hl _ mm air lost g st hist pool
      fl pa mu pb
  | _, _, _, .solo i key tg next, U, vs, ho, hn, hU, hl, s, mm, air, lost, g, st, hist, pool, fl,
      pa, mu, pb => by
    simp only [veilJ, askJ]
    exact sum_trySolo _ _ _ _ _ _ _ _ _ _ _ rfl
      (fun rest => askJ_exact hash h txt L t Lf Cf Mf k next U vs ho hn hU hl _ mm air lost g st
        hist rest fl pa mu pb)

end Exact

/-! ## Spare blocks behind the stream; the joint game from the start -/

section Spares

variable {K : Type} {d v w c m : Nat}

/-- The sum, over all sets of `t` spare blocks appended to the stream `codes`, of the counts of the
joint game equals the sum, over all sets of `t` strings, of the counts of the explicit joint game
on the stream `codes`, if the strategy requests each spare place at most once (`FreeX` for all
places). The equality is exact: for any hashes, payoffs, hash key and game state. -/
theorem askJ_spares (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (t : Nat)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) {e r q : Nat}
    (A : XPlan d v w c m e r q) (ho : FreeX codes.length t (List.range t) A)
    (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
    (pb : Pending c) :
    cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun xs =>
        veilJ hash h (streamText (codes ++ xs)) Lf Cf Mf k s mm air lost g st hist A pool fl pa
          mu pb) =
      cellsSum (fun _ : Nat => words d) (List.replicate t 0) (fun ys =>
        askJ hash h (streamText codes) codes.length t Lf Cf Mf k ys s mm air lost g st hist A
          pool fl pa mu pb) := by
  have key := askJ_exact hash h (streamText codes) codes.length t Lf Cf Mf k A (List.range t)
    (List.replicate t 0) ho List.nodup_range
    (fun u hu => by rw [List.length_replicate]; exact List.mem_range.mp hu)
    (List.length_replicate) s mm air lost g st hist pool fl pa mu pb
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
  rw [e1, stream_spare, hl]

/-- The explicit joint game from the start: the same start as `Joint.jointGame`. -/
def askGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (L t : Nat) (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) (p : Nat)
    {e r q : Nat} (ys : List (BitVec d)) (A : XPlan d v w c m e r q) (pool : List (MCell w)) :
    Nat :=
  askJ hash h txt L t Lf Cf Mf k ys (init p) [] [] [] Watch.start State.start [] A pool
    (fun _ => none) [] [] []

end Spares

section Profile

variable {s w m : Nat}

/-- The comparison world of the supplied keys of the joint game, written as an explicit game: the
sum, over sets of spare blocks, of the counts of the joint game summed over the secrets of the
session equals the sum, over sets of strings, of the counts of the explicit joint game, if the
strategy satisfies `FreeX` for all spare places. -/
theorem joint_world (codes : List (BitVec (8 * (s+1)))) (t p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (ho : FreeX codes.length t (List.range t) A)
    (Lf : LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) :
    cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun xs =>
        secSum s w p (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText (codes ++ xs)) Lf (C kd) (D kd) k p A pool)) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun ys =>
        secSum s w p (fun kd k pool => askGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText codes) codes.length t Lf (C kd) (D kd) k p ys A pool)) := by
  unfold secSum
  simp only [cellsSum_mass]
  refine mass_congr _ (fun kd => mass_congr _ (fun k => ?_))
  conv => lhs; rw [Supply.cellsSum_swap]
  conv => rhs; rw [Supply.cellsSum_swap]
  refine cellsSum_congr _ _ (fun pool => ?_)
  exact askJ_spares (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes t Lf (C kd) (D kd) k A
    ho _ _ _ _ _ _ _ pool _ _ _ _

/-- Supplied keys in the joint game: the adversary chooses the routes to read from what it has
read, brings late answers to the sender, and remembers what it read. The Toeplitz profile with
equal tag lengths `w + 1`, a block of `s + 1` bytes, the last session.

* Real world: `t` zero spare blocks are appended to the stream `codes`; a request for a spare
  block gives the strategy the pad part of the named piece, if the sender has the piece, it is
  unused, and the ledger permits the sending.
* Comparison world: the spare blocks are arbitrary strings, the count is summed over all sets.

The fraction of "yes" in the real world and the average, over sets, of that fraction differ by at
most `(19r + 3q + 4 · (p + 3r)) / 2^(w+1)`, in both directions: this is the number of the joint
game for the last session. The conditions are those of `Mark.wait_joint_carry_sec`: in each
sending the strategy reads at most `m` routes out of `m + 1` (`XPlan.Incomplete`; the number
itself is fixed in the step `start` before the first reading); it does not place a step
`confirm i` after a step `early i`, whatever string the latter brought (`Joint.XTame`); the
payoffs after a stop `C0`, `C1`, `D0`, `D1` are bounded by the number `M` and do not read the
rest of the strategy or the attempts in flight (`Routes.Flat`); the hash keys are uniform and
unknown to the adversary, with `p` shared masks at the start. This is a comparison with an
average; the same estimate against the explicit game is `joint_ask`. -/
theorem joint_spare (codes : List (BitVec (8 * (s+1)))) (t p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    2^(w+1) * ((2^(8 * (s+1)))^t * secSum s w p (fun kd k pool =>
        jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText (codes ++ Carry.zeros (8 * (s+1)) t)) (leafX M (onHist (seenV T)))
          (C0 kd) (D0 kd) k p A pool)) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun xs =>
          secSum s w p (fun kd k pool => jointGame (Toeplitz.hash (w+1))
            (Toeplitz.hash (w+1) kd) (streamText (codes ++ xs)) (leafX M (onHist (seenV T)))
            (C1 kd) (D1 kd) k p A pool)) +
        (2^(8 * (s+1)))^t * ((19 * r + 3 * q + 4 * (p + 3 * r)) *
          ((M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) *
            secCount s w p)) ∧
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun xs =>
        secSum s w p (fun kd k pool => jointGame (Toeplitz.hash (w+1))
          (Toeplitz.hash (w+1) kd) (streamText (codes ++ xs)) (leafX M (onHist (seenV T)))
          (C1 kd) (D1 kd) k p A pool)) ≤
      2^(w+1) * ((2^(8 * (s+1)))^t * secSum s w p (fun kd k pool =>
          jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (streamText (codes ++ Carry.zeros (8 * (s+1)) t)) (leafX M (onHist (seenV T)))
            (C0 kd) (D0 kd) k p A pool)) +
        (2^(8 * (s+1)))^t * ((19 * r + 3 * q + 4 * (p + 3 * r)) *
          ((M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) *
            secCount s w p)) := by
  have each : ∀ xs : List (BitVec (8 * (s+1))),
      xs.length = (List.replicate t (0 : Nat)).length →
        2^(w+1) * secSum s w p (fun kd k pool =>
            jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
              (streamText (codes ++ Carry.zeros (8 * (s+1)) t)) (leafX M (onHist (seenV T)))
              (C0 kd) (D0 kd) k p A pool) ≤
          2^(w+1) * secSum s w p (fun kd k pool => jointGame (Toeplitz.hash (w+1))
            (Toeplitz.hash (w+1) kd) (streamText (codes ++ xs)) (leafX M (onHist (seenV T)))
            (C1 kd) (D1 kd) k p A pool) +
          (19 * r + 3 * q + 4 * (p + 3 * r)) *
            ((M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) *
              secCount s w p) ∧
        2^(w+1) * secSum s w p (fun kd k pool => jointGame (Toeplitz.hash (w+1))
            (Toeplitz.hash (w+1) kd) (streamText (codes ++ xs)) (leafX M (onHist (seenV T)))
            (C1 kd) (D1 kd) k p A pool) ≤
          2^(w+1) * secSum s w p (fun kd k pool =>
            jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
              (streamText (codes ++ Carry.zeros (8 * (s+1)) t)) (leafX M (onHist (seenV T)))
              (C0 kd) (D0 kd) k p A pool) +
          (19 * r + 3 * q + 4 * (p + 3 * r)) *
            ((M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) *
              secCount s w p) := fun xs hl => by
    rw [List.length_replicate] at hl
    have same : SameShape (codes ++ Carry.zeros (8 * (s+1)) t) (codes ++ xs) :=
      sameShape_of_length _ _ (by simp [Carry.zeros, hl])
    have fwd := Mark.wait_joint_carry_sec (codes ++ Carry.zeros (8 * (s+1)) t) (codes ++ xs)
      same p A inc tm T M C0 C1 D0 D1 b0 b1 d0 d1 fc0 fc1 fd0 fd1
    have bwd := Mark.wait_joint_carry_sec (codes ++ xs) (codes ++ Carry.zeros (8 * (s+1)) t)
      (fun j => (same j).symm) p A inc tm T M C1 C0 D1 D0 b1 b0 d1 d0 fc1 fc0 fd1 fd0
    exact ⟨fwd.tilt, bwd.tilt⟩
  have key := Supply.cells_bounds (fun _ : Nat => words (8 * (s+1))) (2^(w+1)) _ _
    (List.replicate t 0) _ each
  rw [Supply.texts_size, List.length_replicate] at key
  exact key

/-- The same estimate against the explicit joint game. The comparison world is the explicit game
`askJ` on the stream `codes`: the `k`-th request for a spare place consumes the `k`-th string of
the list `ys`, and the strategy receives it together with the tag under the tag mask of the real
piece, if the sender has the piece, it is unused, and the ledger permits the sending, and the
zero packet otherwise; the count is summed over all lists of `t` strings. The fraction of "yes"
in the real world and the average, over lists of strings, of that fraction in the explicit game
differ by at most `(19r + 3q + 4 · (p + 3r)) / 2^(w+1)`, in both directions. The conditions are
those of `joint_spare` and `FreeX`: the strategy requests each spare place at most once on every
path; the other blocks it requests freely. The comparison world is the same as in
`joint_spare`, only written as a game (`joint_world`). -/
theorem joint_ask (codes : List (BitVec (8 * (s+1)))) (t p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
    (ho : FreeX codes.length t (List.range t) A)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    2^(w+1) * ((2^(8 * (s+1)))^t * secSum s w p (fun kd k pool =>
        jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (streamText (codes ++ Carry.zeros (8 * (s+1)) t)) (leafX M (onHist (seenV T)))
          (C0 kd) (D0 kd) k p A pool)) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun ys =>
          secSum s w p (fun kd k pool => askGame (Toeplitz.hash (w+1))
            (Toeplitz.hash (w+1) kd) (streamText codes) codes.length t
            (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p ys A pool)) +
        (2^(8 * (s+1)))^t * ((19 * r + 3 * q + 4 * (p + 3 * r)) *
          ((M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) *
            secCount s w p)) ∧
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun ys =>
        secSum s w p (fun kd k pool => askGame (Toeplitz.hash (w+1))
          (Toeplitz.hash (w+1) kd) (streamText codes) codes.length t
          (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p ys A pool)) ≤
      2^(w+1) * ((2^(8 * (s+1)))^t * secSum s w p (fun kd k pool =>
          jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (streamText (codes ++ Carry.zeros (8 * (s+1)) t)) (leafX M (onHist (seenV T)))
            (C0 kd) (D0 kd) k p A pool)) +
        (2^(8 * (s+1)))^t * ((19 * r + 3 * q + 4 * (p + 3 * r)) *
          ((M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) *
            secCount s w p)) := by
  rw [← joint_world codes t p A ho (leafX M (onHist (seenV T))) C1 D1]
  exact joint_spare codes t p A inc tm T M C0 C1 D0 D1 b0 b1 d0 d1 fc0 fc1 fd0 fd1

end Profile

/-! ## The profile `IC-PILOT-3`; an adversary with memory in the last session -/

section Pilot

set_option exponentiation.threshold 8192 in
/-- The form of `joint_spare` for the profile `IC-PILOT-3`: a block of 1024 bytes, tags and the
confirmation string of 64 bits each. The fraction of "yes" in the world where a request for a
spare block gives the adversary of the joint game the pad part of the piece, and the average,
over sets of spare blocks, of that fraction differ by at most
`(19r + 3q + 4 · (p + 3r)) / 2^64`. The conditions are those of `joint_spare`, of which this is
the special case `s = 1023`, `w = 63`. -/
theorem pilot3_joint_spare {m : Nat} (codes : List (BitVec (8 * (1023+1)))) (t p : Nat) {e r q :
  Nat}
    (A : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
    (T : List (Event (8 * (1023+1)) (63+1) (63+1) (63+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    2^64 * ((2^(8 * (1023+1)))^t * secSum 1023 63 p (fun kd k pool =>
        jointGame (Toeplitz.hash (63+1)) (Toeplitz.hash (63+1) kd)
          (streamText (codes ++ Carry.zeros (8 * (1023+1)) t)) (leafX M (onHist (seenV T)))
          (C0 kd) (D0 kd) k p A pool)) ≤
      2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t 0) (fun xs =>
          secSum 1023 63 p (fun kd k pool => jointGame (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) (streamText (codes ++ xs)) (leafX M (onHist (seenV T)))
            (C1 kd) (D1 kd) k p A pool)) +
        (2^(8 * (1023+1)))^t * ((19 * r + 3 * q + 4 * (p + 3 * r)) *
          ((M * (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e) *
            secCount 1023 63 p)) ∧
    2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t 0) (fun xs =>
        secSum 1023 63 p (fun kd k pool => jointGame (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) (streamText (codes ++ xs)) (leafX M (onHist (seenV T)))
          (C1 kd) (D1 kd) k p A pool)) ≤
      2^64 * ((2^(8 * (1023+1)))^t * secSum 1023 63 p (fun kd k pool =>
          jointGame (Toeplitz.hash (63+1)) (Toeplitz.hash (63+1) kd)
            (streamText (codes ++ Carry.zeros (8 * (1023+1)) t)) (leafX M (onHist (seenV T)))
            (C0 kd) (D0 kd) k p A pool)) +
        (2^(8 * (1023+1)))^t * ((19 * r + 3 * q + 4 * (p + 3 * r)) *
          ((M * (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e) *
            secCount 1023 63 p)) :=
  joint_spare (s := 1023) (w := 63) codes t p A inc tm T M C0 C1 D0 D1 b0 b1 d0 d1 fc0 fc1 fd0 fd1

set_option exponentiation.threshold 8192 in
/-- The form of `joint_ask` for the profile `IC-PILOT-3`: the same estimate
`(19r + 3q + 4 · (p + 3r)) / 2^64` against the explicit joint game in which every request for a
spare place consumes a fresh uniform string. The conditions are those of `joint_ask`, of which
this is a special case. -/
theorem pilot3_joint_ask {m : Nat} (codes : List (BitVec (8 * (1023+1)))) (t p : Nat) {e r q : Nat}
    (A : XPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
    (ho : FreeX codes.length t (List.range t) A)
    (T : List (Event (8 * (1023+1)) (63+1) (63+1) (63+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    2^64 * ((2^(8 * (1023+1)))^t * secSum 1023 63 p (fun kd k pool =>
        jointGame (Toeplitz.hash (63+1)) (Toeplitz.hash (63+1) kd)
          (streamText (codes ++ Carry.zeros (8 * (1023+1)) t)) (leafX M (onHist (seenV T)))
          (C0 kd) (D0 kd) k p A pool)) ≤
      2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t 0) (fun ys =>
          secSum 1023 63 p (fun kd k pool => askGame (Toeplitz.hash (63+1))
            (Toeplitz.hash (63+1) kd) (streamText codes) codes.length t
            (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p ys A pool)) +
        (2^(8 * (1023+1)))^t * ((19 * r + 3 * q + 4 * (p + 3 * r)) *
          ((M * (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e) *
            secCount 1023 63 p)) ∧
    2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t 0) (fun ys =>
        secSum 1023 63 p (fun kd k pool => askGame (Toeplitz.hash (63+1))
          (Toeplitz.hash (63+1) kd) (streamText codes) codes.length t
          (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p ys A pool)) ≤
      2^64 * ((2^(8 * (1023+1)))^t * secSum 1023 63 p (fun kd k pool =>
          jointGame (Toeplitz.hash (63+1)) (Toeplitz.hash (63+1) kd)
            (streamText (codes ++ Carry.zeros (8 * (1023+1)) t)) (leafX M (onHist (seenV T)))
            (C0 kd) (D0 kd) k p A pool)) +
        (2^(8 * (1023+1)))^t * ((19 * r + 3 * q + 4 * (p + 3 * r)) *
          ((M * (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e) *
            secCount 1023 63 p)) :=
  joint_ask (s := 1023) (w := 63) codes t p A inc tm ho T M C0 C1 D0 D1 b0 b1 d0 d1 fc0 fc1 fd0
    fd1

end Pilot

section Memory

variable {d v w c m : Nat}

/-- Recording what was read (`Recall.record`) only adds deliveries and does not change block
requests: the condition `Ask.Once` carries over to the strategy with a record. -/
theorem once_record (L N : Nat) :
    ∀ {e r q : Nat} (U : List Nat) (P : VPlan d v w c m e r q), Ask.Once L U P →
      Ask.Once L U (Recall.record N P)
  | _, _, _, _, .done, _ => trivial
  | _, _, _, _, .send _ _ next, h => ⟨h.1, fun p => once_record L N _ (next p) (h.2 p)⟩
  | _, _, _, _, .deliver _ _ next, h => fun ok => once_record L N _ (next ok) (h ok)
  | _, _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => fun _ => once_record L N _ (next ko to) (h.1 ko to),
      once_record L N _ refused h.2⟩
  | _, _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => once_record L N _ (next acc rp) (h.1 acc rp), once_record L N _ absent h.2⟩
  | _, _, _, _, .early _ _ next, h => once_record L N _ next h
  | _, _, _, _, .confirm _ next, h => fun b => once_record L N _ (next b) (h b)
  | _, _, _, _, .restartA next, h => once_record L N _ next h
  | _, _, _, _, .restartB next, h => once_record L N _ next h
  | _, _, _, _, .solo _ _ _ next, h => once_record L N _ next h

end Memory

section MemoryProfile

variable {s w m : Nat}

/-- An adversary that remembers what it read in flight, in one session: the strategy is
`record N P` (`Recall.lean`), the verdict reads both the log and the list of codes of what was
read. The estimate `Ask.toeplitz_ask` holds for it with the same number `(19r + 3q) / 2^(w+1)`:
the fraction of "yes" in the world where a request for a spare block gives the pad part of the
piece, and the average, over lists of strings, of that fraction in the explicit game `Ask.askG`
differ by no more. The conditions are those of `Ask.toeplitz_ask` for the strategy `P`. The
estimate itself holds for any `N`; the reading "the verdict reads the codes of what was read"
is correct when the strategy `P` itself delivers no packets under numbers from `N + 2`
(`Recall.heard`). For a chain of sessions in which the next session reads the record, there is
no explicit game here. -/
theorem recall_ask (codes : List (BitVec (8 * (s+1)))) (t p N : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (ho : Ask.Once codes.length (List.range' codes.length t) P)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → List Nat → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^(w+1) * ((2^(8 * (s+1)))^t * mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes ++ zeros (8 * (s+1)) t) M (fun ℓ => T ℓ (Recall.heard N ℓ)) (C0 kd) p
          (Recall.record N P))) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun ys =>
          mass (pubDataKeys s (w+1)) (fun kd =>
            Ask.askSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
              codes M (fun ℓ => T ℓ (Recall.heard N ℓ)) (C1 kd) p ys (Recall.record N P))) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^t *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) ∧
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t 0) (fun ys =>
        mass (pubDataKeys s (w+1)) (fun kd =>
          Ask.askSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes M (fun ℓ => T ℓ (Recall.heard N ℓ)) (C1 kd) p ys (Recall.record N P))) ≤
      2^(w+1) * ((2^(8 * (s+1)))^t * mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (codes ++ zeros (8 * (s+1)) t) M (fun ℓ => T ℓ (Recall.heard N ℓ)) (C0 kd) p
            (Recall.record N P))) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^t *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) :=
  Ask.toeplitz_ask codes t p (Recall.record N P) (Recall.record_incomplete N P inc)
    (once_record codes.length N _ P ho) (fun ℓ => T ℓ (Recall.heard N ℓ)) M C0 C1 b0 b1

end MemoryProfile

/-! ## Check of the definitions on small parameters -/

section Small

/-- The values on the spare places of the block-choice rule. -/
theorem spareText_example :
    (spareText (d := 1) (v := 0) (w := 1) (c := 1) (m := 0) (streamText [1]) 1 2 [0, 1]) 2
        (init 1) State.start = some 1 ∧
      (spareText (d := 1) (v := 0) (w := 1) (c := 1) (m := 0) (streamText [1]) 1 2 [0, 1]) 0
        (init 1) State.start = some 1 ∧
      (spareText (d := 1) (v := 0) (w := 1) (c := 1) (m := 0) (streamText [1]) 1 2 [0, 1]) 3
        (init 1) State.start = none := by
  decide

/-- Announce the bit `b`: a delivery under number `5` or `6`, then a leaf. -/
def sayX {e r q : Nat} (b : Bool) : XPlan 1 0 1 1 0 e r q :=
  .deliver (5 + (if b then 1 else 0)) (0, 0) (fun _ => .done)

/-- An honest attempt in which the adversary reads nothing; then the strategy of the joint game
requests block `j` under piece 0 and announces the first part of the packet received. -/
def askAt (j : Nat) : XPlan 1 0 1 1 0 1 1 0 :=
  .start 0 0 (fun _ => 0) (fun _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ => .send 0 j (fun pkt => sayX (decide (pkt.1 = 1)))))
      .done) .done

/-- The count of the joint game on the stream `xs` with constant hashes, one shared mask and a
check that reads the announced bit. -/
def jointSmall {e r q : Nat} (xs : List (BitVec 1)) (A : XPlan 1 0 1 1 0 e r q) : Nat :=
  cellsSum (mconc 1) (start 1) (fun pool =>
    jointGame (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
      (fun _ => (0 : BitVec 0)) (streamText xs) (leafX 1 (onHist (seenV (heard 5))))
      (leak false) (leak false) () 1 A pool)

/-- The count of the explicit joint game on the empty stream with one spare place and strings
`ys`. -/
def askSmall {e r q : Nat} (ys : List (BitVec 1)) (A : XPlan 1 0 1 1 0 e r q) : Nat :=
  cellsSum (mconc 1) (start 1) (fun pool =>
    askGame (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
      (fun _ => (0 : BitVec 0)) (streamText []) 0 1 (leafX 1 (onHist (seenV (heard 5))))
      (leak false) (leak false) () 1 ys A pool)

/-- The condition `FreeX` holds for both strategies of the example: `askAt 0` requests the spare
place once, `askAt 3` requests a block beyond the spare ones, which the condition allows. -/
theorem fresh_free : FreeX 0 1 [0] (askAt 0) ∧ FreeX 0 1 [0] (askAt 3) := by
  refine ⟨?_, ?_⟩ <;> simp [FreeX, askAt, sayX]

set_option maxRecDepth 100000 in
/-- The explicit joint game on small parameters: the block and the confirmation string of one bit
each, constant hashes, one shared mask, one channel that the adversary does not read. The
theorems of the module about fractions do not apply to the example: they are stated for blocks
of a whole number of bytes and a Toeplitz hash; the equality `askJ_spares` does not depend on the
parameters, and here it can be seen in numbers.

* `askAt 0` (the strategy requests the single spare place): on average over the spare block 16
  and 16 out of 32 variants, in the explicit game 0 for the string `0` and 32 for the string
  `1`; the sums are equal, 32.
* `askAt 3` (the strategy requests a block beyond the spare place): in both worlds the strategy
  receives the zero packet, count 0. Such a request is allowed by the condition `FreeX`. -/
theorem fresh_counts :
    jointSmall [0] (askAt 0) = 16 ∧ jointSmall [1] (askAt 0) = 16 ∧
      askSmall [0] (askAt 0) = 0 ∧ askSmall [1] (askAt 0) = 32 ∧
      jointSmall [0] (askAt 3) = 0 ∧ jointSmall [1] (askAt 3) = 0 ∧
      askSmall [0] (askAt 3) = 0 ∧ askSmall [1] (askAt 3) = 0 := by
  decide +kernel

/-- A strategy that immediately requests spare place 0 twice, under pieces 0 and 1. -/
def askTwiceX : XPlan 1 0 1 1 0 0 0 0 :=
  .send 0 0 (fun _ => .send 1 0 (fun _ => .done))

/-- On the boundary of the condition `FreeX`: a strategy that requests spare place 0 once
satisfies the condition, and `askTwiceX`, which requests it twice, does not. -/
theorem fresh_twice : FreeX 0 1 [0] (.send 0 0 (fun _ => .done) : XPlan 1 0 1 1 0 0 0 0) ∧
    ¬FreeX 0 1 [0] askTwiceX := by
  refine ⟨by simp [FreeX], ?_⟩
  intro hh
  have h := (hh.2 (0, 0)).1
  simp at h

end Small

end Fresh
end Retry
