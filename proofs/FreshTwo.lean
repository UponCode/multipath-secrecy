import Fresh

set_option autoImplicit false

/-!
# Two sessions with a rollover: the explicit game of the comparison world of issued keys (stage M59)

`Spare.spare_two_all` and `Spare.pilot3_spare_all` compare two worlds for two sessions with a
rollover. In the real world, zero spare blocks are appended to the streams of both sessions, and
a request for a spare block gives the strategy the pad part of a piece. The comparison world is
given there by an average: the sum over all tuples of values of the spare blocks of both
sessions, with arbitrary blocks in both. Here the same world is written as a game (`twoAsk`): in
the first session the spare-block requests consume the strings of the list `ys1`, in the second
those of the list `ys2`, one per request, and the strategy receives the string together with its
tag under the mask of the tag of the real piece.

As in `Ask.lean`, the explicit game is not free of the key. The sender seals with the piece a
string shifted by the pad part of the piece, and the sender's record of the sealed text is this
shifted string; the receiver, having opened the delivered packet with its copy of the piece,
puts it into the history, and the rollover rule reads the history (`Rollover.rollLeaf`). Hence
in the explicit game the rollover may depend on the piece: it may fire when the shifted string
is a ticket. In the average the same holds: in the place of a spare block there may be a ticket,
and the additive term `t1 · k / 2^d` (`k = ticketCount ctl` is the number of tickets among the
blocks, `d = 8(s+1)`; for `IC-PILOT-3` with `k · 2^64 ≤ 2^d` this is `t1 / 2^64`) bounds from
above the fraction of such tuples. That in the explicit game it bounds the fraction of strings
whose shift is a ticket is a reading, not a theorem.

## The game

`twoAsk` is the game `Spare.twoGame` in which the first session is the explicit game `Ask.askG`
on the stream `codesA` with strings `ys1` and an annotated strategy (`Transfer.annotate`), and
the second session, which starts in a leaf of the first after the rollover, is the explicit game
`Ask.askGame` on the stream `codesB` with strings `ys2` (`askNext`). The rollover rule, the
ticket, the receipt, the guesses, the leaf payoffs and the continuations are the same as in
`Spare.twoGame` (`twoLeaf`).

## What is proved

* `once_annotate` — annotating the strategy adds only deliveries of service packets; the
  condition `Ask.Once` carries over to it.
* `leaf_sum` — in a leaf of the first session, the sum over tuples of spare blocks of the second
  session of the payoff with the game `Rollover.carryNext` equals the sum over tuples of strings
  of the payoff with the explicit second session: the leaf payoff is linear in the second
  session, and `Ask.ask_spares` holds for it.
* `cells3_swap` — three sums over tuples can be reordered.
* `two_world` — the comparison world of two sessions is written as an explicit game: the sum
  over tuples of spare blocks of both sessions of the counts of `Spare.twoGame`, summed over the
  secrets of the first session, equals the sum over tuples of strings of both sessions of the
  counts of `twoAsk`. The equality is exact. The condition is `Ask.Once` for the strategy of the
  first session and for each strategy of the second.
* `spare_two_ask`, `pilot3_spare_ask` — the estimates of `Spare.spare_two_all` and
  `Spare.pilot3_spare_all` against the explicit game of two sessions, with the same numbers: for
  `IC-PILOT-3` `(60r + 10q + 19r₂ + 3q₂ + 1 + t1) / 2^64`, where `t1` is the number of spare
  blocks of the first session.
* `two_once_example` — the condition `Ask.Once` is nonempty and carries over to the annotated
  strategy. There is no numeric example for `twoAsk` at small parameters: the games of two
  sessions are defined for blocks of a whole number of bytes and the Toeplitz hash. The equality
  `two_world` reduces to `Ask.ask_spares`, which `Ask.ask_counts` shows on numbers.

## Assumptions

The assumptions of `Spare.spare_two_all` (for the profile, `Spare.pilot3_spare_all`) and
`Ask.Once`: the strategy of the first session and each strategy of the second session request
each of their spare blocks at most once on every path and do not request blocks beyond the spare
ones. For the first session the second already follows from the condition `sk` of the theorem
`Spare.spare_two_all`; what is new there is only "at most once".

## What is not here

* An explicit game for the comparison with valid tuples of values (`Spare.spare_two`,
  `Spare.spare_chain`): in a session with a rollover the values there are blocks that are not
  tickets. If there are tickets, the first part of the packet under a spare block in that world
  is uniform not on all strings but on the shift of the set of non-ticket blocks by the pad part
  of the piece, that is, it depends on the piece. A game "a fresh non-ticket block for each
  request" can be written, but the strategy's packet in it also depends on the piece; there is
  no game in which the strategy receives a uniform string independent of the piece for this
  comparison. This is an argument about the formulation, not stated as a theorem; the example in
  `JointChain.lean` (stage M62) does not confirm it for the strategies of the model, the
  question is open. Without tickets (`ticketCount ctl = 0`) the two comparisons coincide, but
  this case is degenerate: there is no rollover and no second session. The explicit game with
  fresh strings is here for the comparison with values on all blocks, whose additive term is
  `t1 / 2^64`.
* Chains of three or more sessions: for them there is no comparison with values on all blocks,
  even in the form of an average (`Spare.spare_mixed` bounds the fraction of the remaining
  tuples as is).
* The game of a device that composes tickets and grants itself: it is in the module
  `FreshMade.lean`.
* Everything named in the sections "What is not here" of the modules `Spare.lean` and
  `Ask.lean`.

The estimates refer to the model, not to the code of the bench.
-/

namespace Retry
namespace FreshTwo

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr cellsSum_mass cellsSum_len cellsSum_scale)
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
open Retry.Rollover
open Retry.Spare

/-! ## Annotating the strategy preserves the condition `Ask.Once` -/

section Annotate

variable {d v w c m : Nat}

/-- The annotation `Transfer.annotate` adds only deliveries of service packets; it does not
change block requests, and the condition `Ask.Once` carries over to the annotated strategy. -/
theorem once_annotate (L N : Nat) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (U : List Nat) (P : VPlan d v w c m e r q), Ask.Once L U P →
      Ask.Once L U (annotate N tk P)
  | _, _, _, _, .done, _ => trivial
  | _, _, _, U, .send n j next, h => by
    rw [annotate]
    split
    · exact fun _ => ⟨h.1, fun p => once_annotate L N tk _ (next p) (h.2 p)⟩
    · exact ⟨h.1, fun p => once_annotate L N tk _ (next p) (h.2 p)⟩
  | _, _, _, _, .deliver _ _ next, h => fun ok => once_annotate L N tk _ (next ok) (h ok)
  | _, _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => once_annotate L N tk _ (next ko to) (h.1 ko to),
      once_annotate L N tk _ refused h.2⟩
  | _, _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => fun _ => once_annotate L N tk _ (next acc rp) (h.1 acc rp),
      once_annotate L N tk _ absent h.2⟩
  | _, _, _, _, .early _ _ next, h => once_annotate L N tk _ next h
  | _, _, _, U, .confirm i next, h => by
    rw [annotate]
    intro b
    cases b with
    | true => exact fun _ => once_annotate L N tk _ (next true) (h true)
    | false => exact once_annotate L N tk _ (next false) (h false)
  | _, _, _, _, .restartA next, h => once_annotate L N tk _ next h
  | _, _, _, _, .restartB next, h => once_annotate L N tk _ next h
  | _, _, _, _, .solo _ _ _ next, h => once_annotate L N tk _ next h

end Annotate

/-! ## Two sessions: the explicit game -/

section Two

variable {s w m m2 : Nat}

/-- The second session in explicit form: the game `Ask.askGame` on the stream `codesB` with
strings `ys`, from the secret given by the rollover, as `Rollover.carryNext`. -/
def askNext (codesB : List (BitVec (8 * (s+1)))) (M : Nat)
    (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) (p2 : Nat) {e r q : Nat}
    (ys : List (BitVec (8 * (s+1))))
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e r q) :
    Log s w m → List Bool → FromSecret w :=
  fun ℓ z kd k pool => Ask.askGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codesB M
    (T ℓ z) (D ℓ z kd) k p2 ys (P2 ℓ z) pool

/-- The leaf payoff of the first session of the two-session game `Spare.twoGame`, with the
second session `Γ`. -/
def twoLeaf (ctl : BitVec (8 * (s+1)) → Bool) (R tr p p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (Γ : Log s w m → List Bool → FromSecret w) :
    List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m :=
  fun kd => badLeaf (B kd) (splitLeaf (A kd)
    (rollLeaf ctl (List.range R) p tr (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H
      (nextPay p2 (benchBits s w p2 rest) F Γ) Rf))

/-- The explicit game of two sessions. The first session is the explicit game `Ask.askG` on the
stream `codesA` with strings `ys1` and an annotated strategy, as in `Spare.twoGame`; in the leaf
where the next session begins, it proceeds as the explicit game on the stream `codesB` with
strings `ys2` (`askNext`). The rest is as in `Spare.twoGame`: the rollover rule, the ticket, the
receipt, the guesses, the leaf payoffs and the continuations; the number `t1` is how many spare
blocks of the first session stand in the comparison world `Spare.twoGame`; it enters the index
of the service blocks after a stop. -/
def twoAsk (codesA codesB : List (BitVec (8 * (s+1)))) (t1 : Nat)
    (ys1 ys2 : List (BitVec (8 * (s+1)))) (R tr p : Nat) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => Ask.askG (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codesA
    (twoLeaf ctl R tr p p2 rest F gs H Rf A B (askNext codesB M T D p2 ys2 P2) kd)
    (afterMark (afters (List.range R) (codesA.length + t1)
      (sumCont (List.range (secondSize s w m2 M e2)) (C kd)))) k ys1 (init p) [] [] []
    Watch.start State.start [] (annotate R tk P0) pool (fun _ => none)

end Two

/-! ## The sum over the second session inside a leaf of the first -/

section Leaf

variable {s w m m2 : Nat}

/-- In a leaf of the first session, the sum over tuples of spare blocks of the second session of
the payoff with the second session `Rollover.carryNext` on the stream `codesB ++ ys` equals the
sum over tuples of strings of the payoff with the explicit second session `askNext`, if each
strategy of the second session satisfies `Ask.Once` for all its spare blocks. -/
theorem leaf_sum (codesB : List (BitVec (8 * (s+1)))) (t2 : Nat) (M : Nat)
    (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) (p2 : Nat) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (hB : ∀ ℓ z, Ask.Once codesB.length (List.range' codesB.length t2) (P2 ℓ z))
    (ctl : BitVec (8 * (s+1)) → Bool) (R tr p rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (kd : List Bool)
    (e : Nat) (sy : Sys) (air lost : List Nat) (g : Watch)
    (st : State (8 * (s+1)) (w+1) (w+1) (w+1) m) (hist : List (BitVec (8 * (s+1)))) :
    cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        twoLeaf ctl R tr p p2 rest F gs H Rf A B (carryNext (codesB ++ ys) M T D p2 P2) kd e sy
          air lost g st hist) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        twoLeaf ctl R tr p p2 rest F gs H Rf A B (askNext codesB M T D p2 ys P2) kd e sy air
          lost g st hist) := by
  simp only [twoLeaf, badLeaf, splitLeaf, rollLeaf]
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => ?_)
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => ?_)
  rw [cellsSum_scale, cellsSum_scale]
  congr 1
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => ?_) (fun _ => rfl)
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => ?_)
  refine Ask.sum_ite _ _ _ _ _ _ _ (fun _ => ?_) (fun _ => rfl)
  simp only [nextPay, carryNext, askNext, carryGame, Ask.askGame]
  exact Ask.ask_spares _ _ codesB _ _ _ t2 _ (hB _ _) _ _ _ _ _ _ _ _ _

end Leaf

/-! ## The comparison world of two sessions, written as an explicit game -/

section World

variable {s w m m2 : Nat}

/-- Three sums over tuples can be reordered: the inner one moves outward. -/
theorem cells3_swap {S1 C1 S2 C2 S3 C3 : Type} (c1 : S1 → List C1) (c2 : S2 → List C2)
    (c3 : S3 → List C3) (ss1 : List S1) (ss2 : List S2) (ss3 : List S3)
    (F : List C1 → List C2 → List C3 → Nat) :
    cellsSum c1 ss1 (fun a => cellsSum c2 ss2 (fun b => cellsSum c3 ss3 (fun cc => F a b cc))) =
      cellsSum c3 ss3 (fun cc => cellsSum c1 ss1 (fun a => cellsSum c2 ss2
        (fun b => F a b cc))) := by
  have inner : (fun a => cellsSum c2 ss2 (fun b => cellsSum c3 ss3 (fun cc => F a b cc))) =
      (fun a => cellsSum c3 ss3 (fun cc => cellsSum c2 ss2 (fun b => F a b cc))) :=
    funext (fun a => Supply.cellsSum_swap c2 c3 ss3 ss2 (fun b cc => F a b cc))
  rw [inner]
  exact Supply.cellsSum_swap c1 c3 ss3 ss1 (fun a cc => cellsSum c2 ss2 (fun b => F a b cc))

/-- The comparison world of `Spare.spare_two_all` is written as an explicit game of two
sessions: the sum over tuples of spare blocks of both sessions of the counts of the game
`Spare.twoGame`, summed over the secrets of the first session, equals the sum over tuples of
strings of both sessions of the counts of the explicit game `twoAsk`. Conditions: the strategy
of the first session satisfies `Ask.Once` for all `t1` spare blocks, each strategy of the second
session for all `t2`. The equality is exact. -/
theorem two_world (codesA codesB : List (BitVec (8 * (s+1)))) (t1 t2 : Nat) (R tr p : Nat)
    (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (hB : ∀ ℓ z, Ask.Once codesB.length (List.range' codesB.length t2) (P2 ℓ z))
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (hA : Ask.Once codesA.length (List.range' codesA.length t1) P0) :
    cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (twoGame codesA codesB xs ys R tr p tk ctl p2 rest F gs H Rf A B M T D
            P2 C P0))) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun ys1 =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys2 =>
          secSum s w p (twoAsk codesA codesB t1 ys1 ys2 R tr p tk ctl p2 rest F gs H Rf A B M T
            D P2 C P0))) := by
  have hA' := once_annotate codesA.length R tk _ P0 hA
  unfold secSum
  simp only [cellsSum_mass]
  refine mass_congr _ (fun kd => mass_congr _ (fun k => ?_))
  conv => lhs; rw [cells3_swap]
  conv => rhs; rw [cells3_swap]
  refine cellsSum_congr _ _ (fun pool => ?_)
  -- One fixed secret: kd, k, pool.
  let Cf : Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m :=
    afterMark (afters (List.range R) (codesA.length + t1)
      (sumCont (List.range (secondSize s w m2 M e2)) (C kd)))
  let L0 : List (BitVec (8 * (s+1))) → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m := fun ys =>
    twoLeaf ctl R tr p p2 rest F gs H Rf A B (carryNext (codesB ++ ys) M T D p2 P2) kd
  let L1 : List (BitVec (8 * (s+1))) → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m := fun ys =>
    twoLeaf ctl R tr p p2 rest F gs H Rf A B (askNext codesB M T D p2 ys P2) kd
  have hL : cellsLeaf (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) L0 =
      cellsLeaf (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) L1 := by
    funext e sy air lost g st hist
    exact leaf_sum codesB t2 M T D p2 P2 hB ctl R tr p rest F gs H Rf A B kd e sy air lost g st
      hist
  have step : ∀ xs : List (BitVec (8 * (s+1))), xs.length = (List.replicate t1 (0 : Nat)).length →
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        twoGame codesA codesB xs ys R tr p tk ctl p2 rest F gs H Rf A B M T D P2 C P0 kd k
          pool) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        veilG (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (codesA ++ xs) (L1 ys) Cf k (init p)
          [] [] [] Watch.start State.start [] (annotate R tk P0) pool (fun _ => none)) := by
    intro xs hl
    rw [List.length_replicate] at hl
    have hlen : (codesA ++ xs).length = codesA.length + t1 := by
      rw [List.length_append, hl]
    have e1 : cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          twoGame codesA codesB xs ys R tr p tk ctl p2 rest F gs H Rf A B M T D P2 C P0 kd k
            pool) =
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          veilG (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (codesA ++ xs) (L0 ys)
            ((fun _ => Cf) ys) k (init p) [] [] [] Watch.start State.start [] (annotate R tk P0)
            pool (fun _ => none)) := by
      refine cellsSum_congr _ _ (fun ys => ?_)
      show veilG (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (codesA ++ xs) (L0 ys)
          (afterMark (afters (List.range R) (codesA ++ xs).length
            (sumCont (List.range (secondSize s w m2 M e2)) (C kd)))) k (init p) [] [] []
          Watch.start State.start [] (annotate R tk P0) pool (fun _ => none) = _
      rw [hlen]
    rw [e1, Supply.veilG_cells, hL, ← Supply.veilG_cells]
  rw [cellsSum_len _ _ step, Supply.cellsSum_swap]
  conv => rhs; rw [Supply.cellsSum_swap]
  refine cellsSum_congr _ _ (fun ys2 => ?_)
  exact Ask.ask_spares (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codesA (L1 ys2) Cf k t1
    (annotate R tk P0) hA' (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)

end World

/-! ## Estimates of two sessions against the explicit game -/

section Bounds

variable {s w m m2 : Nat}

/-- Keys of another cipher in two sessions with a rollover against the explicit game of two
sessions. The real world is as in `Spare.spare_two_all`: zero spare blocks are appended to the
streams of both sessions, and a request for a spare block gives the strategy the pad part of a
piece. The comparison world is the explicit game `twoAsk`: in the first session the `k`-th
request for a spare block consumes the `k`-th string of the list `ys1`, in the second that of
the list `ys2`; the strategy receives the string together with its tag under the mask of the tag
of the real piece, if the sender has the piece, it is unused, and the ledger allows the sending,
and a zero packet otherwise; the count is summed over all lists of `t1` and of `t2` strings.

The statement and the number are as in `Spare.spare_two_all`:
`(60r + 10q + 19r₂ + 3q₂ + γ) / 2^(w+1) + t1 · k / 2^d` in both directions, where the second
term is an upper bound on the fraction of tuples in which a ticket stands in the place of a
spare block of the first session (`k = ticketCount ctl`, `d = 8(s+1)`). That in the explicit
game it bounds the fraction of strings whose shift by the pad part of the piece is a ticket is a
reading, not a theorem: the receiver puts the shifted string into the history, and the rollover
rule reads it. The conditions are those of `Spare.spare_two_all` and `Ask.Once`: the strategy of
the first session requests each of its spare blocks at most once (that it requests no blocks
beyond the spare ones already follows from `sk`), and each strategy of the second session
requests each of its spare blocks at most once and no blocks beyond the spare ones. The
comparison world is the same as in `spare_two_all`, only written as a game (`two_world`). -/
theorem spare_two_ask (codesA0 codesA1 : List (BitVec (8 * (s+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1)))
    (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1) P0) (res : Reserved R P0)
    (hA : Ask.Once codesA1.length (List.range' codesA1.length t1) P0)
    (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (M : Nat) (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D0 D1 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete)
    (hB : ∀ ℓ z, Ask.Once codesB1.length (List.range' codesB1.length t2) (P2 ℓ z)) (d0 : ∀ ℓ z
      kd, Bounded M (D0 ℓ z kd))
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
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(8 * (s+1)) * (2^(w+1) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            secSum s w p (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1)
              (zeros (8 * (s+1)) t2) R tr p tk ctl p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0
              P0)))) ≤
      2^(8 * (s+1)) * (2^(w+1) *
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun ys1 =>
            cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys2 =>
              secSum s w p (twoAsk codesA1 codesB1 t1 ys1 ys2 R tr p tk ctl p2 rest F gs H1 Rf A1
                B1 M T D1 P2 C1 P0)))) +
        cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2^(8 * (s+1)) * (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) +
                  2 * (5 * r + q) + 2 * (6 * r + q)) +
                2^(w+1) * (t1 * ticketCount ctl)) *
              (secondSize s w m2 M e2 *
                  (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
                secCount s w p))) ∧
    2^(8 * (s+1)) * (2^(w+1) *
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun ys1 =>
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys2 =>
            secSum s w p (twoAsk codesA1 codesB1 t1 ys1 ys2 R tr p tk ctl p2 rest F gs H1 Rf A1
              B1 M T D1 P2 C1 P0)))) ≤
      2^(8 * (s+1)) * (2^(w+1) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
            (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
              secSum s w p (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1)
                (zeros (8 * (s+1)) t2) R tr p tk ctl p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0
                P0)))) +
        cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2^(8 * (s+1)) * (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) +
                  2 * (5 * r + q) + 2 * (6 * r + q)) +
                2^(w+1) * (t1 * ticketCount ctl)) *
              (secondSize s w m2 M e2 *
                  (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
                secCount s w p))) := by
  rw [← two_world codesA1 codesB1 t1 t2 R tr p tk ctl p2 rest F gs H1 Rf A1 B1 M T D1 P2 hB C1 P0
    hA]
  exact spare_two_all codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2 R tr ht p hw tk ctl hz
    link0 link1 tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ M T D0 D1 P2 inc2 d0 d1
    H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

set_option exponentiation.threshold 8192 in
/-- The form for the profile `IC-PILOT-3`: the fraction of "yes" in the world where the spare
blocks of both sessions are zero and the packets under them show the pad parts of the pieces,
and the fraction, averaged over the lists of strings, in the explicit game of two sessions
differ by at most `(60r + 10q + 19r₂ + 3q₂ + 1 + t1) / 2^64` in both directions. The conditions
are those of `Spare.pilot3_spare_all` and `Ask.Once` for the strategies of both sessions. -/
theorem pilot3_spare_ask {m m2 : Nat} (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (hk : ticketCount ctl * 2^64 ≤ 2^(8 * (1023+1)))
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1) P0) (res : Reserved R P0)
    (hA : Ask.Once codesA1.length (List.range' codesA1.length t1) P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (T : Log 1023 63 m → List Bool → Log 1023 63 m2 → Bool)
    (D0 D1 : Log 1023 63 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → List Bool → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete)
    (hB : ∀ ℓ z, Ask.Once codesB1.length (List.range' codesB1.length t2) (P2 ℓ z)) (d0 : ∀ ℓ z
      kd, Bounded M (D0 ℓ z kd))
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
    2^64 * (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
          secSum 1023 63 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
            (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 7104 F gs H0 Rf A0 B0 M T D0 P2 C0
            P0))) ≤
      2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) (fun ys1 =>
          cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys2 =>
            secSum 1023 63 p (twoAsk codesA1 codesB1 t1 ys1 ys2 R 3 p tk ctl 8 7104 F gs H1 Rf A1
              B1 M T D1 P2 C1 P0))) +
        cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + t1) *
              (secondSize 1023 63 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
                secCount 1023 63 p))) ∧
    2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) (fun ys1 =>
        cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys2 =>
          secSum 1023 63 p (twoAsk codesA1 codesB1 t1 ys1 ys2 R 3 p tk ctl 8 7104 F gs H1 Rf A1
            B1 M T D1 P2 C1 P0))) ≤
      2^64 * (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            secSum 1023 63 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
              (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 7104 F gs H0 Rf A0 B0 M T D0 P2 C0
              P0))) +
        cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + t1) *
              (secondSize 1023 63 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
                secCount 1023 63 p))) := by
  rw [← two_world codesA1 codesB1 t1 t2 R 3 p tk ctl 8 7104 F gs H1 Rf A1 B1 M T D1 P2 hB C1 P0
    hA]
  exact pilot3_spare_all codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2 R hR3 p hw tk ctl hz
    hk link0 link1 tkIn hr P0 inc sk res F hF gs len M T D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf hR
    A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1

end Bounds


/-! ## The conditions are satisfiable -/

section Small

/-- The condition `Ask.Once` holds for the strategy `Supply.askKey`, which requests a single
spare block, and is preserved by the annotation: the conditions of `two_world` on the strategies
are nonempty. -/
theorem two_once_example :
    Ask.Once 0 (List.range' 0 1) askKey ∧
      Ask.Once 0 (List.range' 0 1) (annotate 3 (fun _ => false) askKey) :=
  ⟨Ask.ask_once.1, once_annotate 0 3 _ _ askKey Ask.ask_once.1⟩

end Small

end FreshTwo
end Retry
