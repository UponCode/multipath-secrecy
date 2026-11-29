import Compose
import Spare

set_option autoImplicit false

/-!
# Key supply in the device game and the bad outcome under supply

`Spare.lean` proved for the model game: the world in which the keys supplied to another cipher are
shown to the adversary, and the average over values in their place, differ by no more than the chain
bound. Two places remained open. The device game of `Compose.lean`, in which the device itself
composes the ticket and the grant, was not connected with key supply. The bound on the bad outcome
(`ChainBad.lean`) for streams with spare blocks was not stated as a theorem. Both are done here.
There is no new game: all statements are consequences of earlier ones.

## Key supply in the device game

The spare blocks are appended to the stream of the device game `Compose.madeGame`; the request
places at which the device composes blocks itself follow immediately after them. A key supply is
a sending step with the number of a spare block: the device seals the block that stands at that
place of the stream. In the real world this is a zero block, and the packet shows the strategy
and the log the pad part of the piece (`Carry.seal_zero`). In the comparison world a value stands
at this place. The device composes the ticket and the grant on request, as in `Compose.lean`: the
text is a function of the request and of its three lists, including the memory of the pieces
under which a sending step passed. When and under which piece to seal a spare block is decided by
the strategy.

A supply block is a block of the stream, not a block composed on request: its text does not
depend on the state of the device. In the comparison world each spare block has its own value,
not each supply: if the strategy seals the same spare block under two pieces, both supplies get
the same value there, and such a world cannot be described by independent random blocks (as in
`Spare.lean`).

The text function `T`, the kind of requests, the ticket flag, the marks of the control places,
the strategy, the rollover rule and the receipt guesses are the same in the two worlds. The
streams without spare blocks, the leaf payoffs and the continuations may differ. The statements
are read as key supply when they coincide in the two worlds.

## What is proved

Supply in the device game:

* `MadeSpare`: a chain of sessions in whose rolling sessions the blocks are composed by the
  device, and spare blocks are appended to the streams. `made_spare_valid`: for each valid tuple
  of values, the pair "real world, world with these values" is a chain `Compose.MadeSessions`,
  in both orders of the worlds.
* `made_spare_chain`: any number of sessions: the fraction of "yes" in the real world and the
  average fraction over the list of valid tuples differ by no more than `β / 2^(w+1)` in both
  directions; `β` is `19r + 3q` for the last session and `60r + 10q + γ` for each rolling
  session.
* `made_le`: the count of the device game is at most the number of variants on any stream.
  `made_spare_le`: the same for a chain: in the real world and in the comparison world, for each
  tuple of the required shape, with tickets or without. `made_spare_mixed`: the list is divided
  into valid tuples and arbitrary tuples of the required shape: the fraction of the latter is
  added to the bound.
* `made_spare_two`: two sessions: a pair `SpareTwo` with the bound
  `60r + 10q + 19r₂ + 3q₂ + γ`. `pilot3_made_spare`, `pilot5_made_spare`: profiles of the bench:
  `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64` for values without tickets and
  `(60r + 10q + 19r₂ + 3q₂ + 1 + t1) / 2^64` for values on all blocks when the fraction of
  tickets is at most `2^-64`; for `IC-PILOT-5`: `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^128` and the
  same quantity plus `t1 / 2^64`.

General lemmas about pairs "real world, family of comparison worlds" are properties of sums; the
game in them is arbitrary:

* `tilt_mixed`: a list of tuples that contains invalid ones.
* `SpareTwo`: a pair for two sessions; `PlainTilt`, `AllTilt`: comparison with values without
  tickets in the first session and with values on all blocks; `two_plain`, `two_all`,
  `two_share`: both comparisons follow from a pair `SpareTwo`, the second with the addition
  `t1 · k / 2^d`, an upper bound on the fraction of tuples with a ticket.

The bad outcome under supply:

* `bad_spare`, `made_bad_spare`: a rolling session with zero spare blocks appended to its stream
  is a link of the chains `ChainBad.BadChain` and `Compose.MadeChain`. The last session needs no
  conditions on the stream. Therefore for a chain of any number of sessions with supply the
  bound on the bad outcome is given by `ChainBad.chain_bad` and `Compose.made_chain_bad`.
* `spare_two_bad`, `made_two_bad`: two sessions; `pilot3_spare_bad`, `pilot5_spare_bad`,
  `pilot3_made_bad`, `pilot5_made_bad`: profiles of the bench:
  `(60r + 10q + 11r₂ + 2q₂ + 1) / 2^64` and the same with `2^128`. The bound is the same as
  without supply and does not depend on the number of spare blocks.

Examples `made_spare_three`, `made_two_nonempty`, `bad_spare_three`, `made_bad_three`: the
definitions are not empty and the conditions of the theorems are satisfiable.

## Assumptions

* As for the theorems on which the module relies (`Compose.made_sessions`,
  `Compose.made_chain_bad`, `ChainBad.chain_bad`, `Spare.spare_chain`): in each sending the
  strategy reads at most `m` channels out of `m + 1`; the hash keys and the shared masks of the
  first session are uniform and unknown to the adversary; the adversary reads and changes the
  data channel entirely; the text of a composed block is a function of the request and of three
  lists of the device; the receipt guesses, the stream and the strategy of the next session are
  functions of the log without the observations of the rounds and the value of the receipt.
* The spare blocks are appended to the end of the stream of the session. A zero block is not a
  ticket. The marks of the control places named before the game lie in the stream without spare
  blocks. The strategy does not request blocks beyond the spare ones, and in the device game
  beyond the request places.
* In the comparison of two worlds, for chains that follow one session under different logs and
  receipt values, the conditions on the tuples are the same: the number of spare blocks in each
  next session and the set of tickets in the next rolling session in which a spare block exists.
  The values of the spare blocks of the next sessions do not depend on the log or on the
  receipt. As in `Spare.SpareChain`.
* In `made_spare_le` the count bound of the comparison world is proved for tuples of the required
  shape: the same number of blocks in each session. Therefore in `made_spare_mixed` the remaining
  tuples are of the required shape. For the model game (`Spare.spare_mixed`) there is no such
  condition. Here it is sufficient: the request places of the device game are counted from the
  length of the stream. Whether the bound holds without it has not been investigated.

## What is not here

* Supply on request with a composed text. The function `T` may give a zero block for some
  request; the packet under it would also show the pad part of a piece. The theorems hold for
  such a `T` as well, but this supply is the same in the two worlds: there is no value in its
  place, and nothing is claimed about such a key. The supply that the theorems speak about is a
  spare block of the stream.
* A separate value for each supply. A value belongs to a spare block; one spare block sealed
  under two pieces gives the two supplies the same value.
* An explicit game of the comparison world, an explicit sum over all tuples for three or more
  sessions, the fact that the ticket flag of the model is the same as on the bench, and that the
  addition `t1 · k / 2^d` is attained: as in `Spare.lean`. For two sessions with values on all
  blocks the explicit game is in the module `FreshMade.lean` (stage M59). In a tuple with a
  ticket the comparison world is a summand of the sum, not a description of the device on a
  stream with random blocks.
* The choice of a piece by the device, the inseparability of the cutting and the grant, closing a
  supply by a rollover, parts of the key, the receiver's actions on a grant: as in
  `Compose.lean`.
* Anything new in the bound on the bad outcome: the events and the leaves in which the next
  session is counted are the same as in `ChainBad.lean`. The bound does not say that both
  parties hold the supplied key, and does not say what another cipher does with the key.
* Statements about the program of the bench; observations of rounds in the arguments of the next
  session; sessions with data in both directions.
-/
namespace Retry
namespace Handout

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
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
open Retry.Adaptive
open Retry.Compose
open Retry.Spare

/-! ## Families of games with values in place of the supplied keys -/

section Family

variable {s w : Nat}

/-- A list of tuples that contains invalid ones, for any pair "real world, family of comparison
worlds". Suppose the game `Γ0` and each game `G x` are bounded against each other (`h01`, `h10`),
the count of `Γ0` is at most `N` (`l0`), and for the games `B y` it is known only that their
count is at most `N` (`lb`). Then the fraction of "yes" in `Γ0` and the average fraction over
both lists together differ by no more than `β / 2^(w+1)` plus the share of the list `bs` among
all, in both directions. This is a property of sums; `Spare.spare_mixed` is a special case of
it. -/
theorem tilt_mixed {X Y : Type} (p : Nat) (Γ0 : FromSecret w) (G : X → FromSecret w)
    (B : Y → FromSecret w) (N β : Nat)
    (h01 : ∀ x, SecTilt s w p Γ0 (G x) N β) (h10 : ∀ x, SecTilt s w p (G x) Γ0 N β)
    (l0 : ∀ kd k pool, Γ0 kd k pool ≤ N) (lb : ∀ y kd k pool, B y kd k pool ≤ N)
    (gs : List X) (bs : List Y) :
    2^(w+1) * ((gs.length + bs.length) * secSum s w p Γ0) ≤
        2^(w+1) * (mass gs (fun x => secSum s w p (G x)) +
            mass bs (fun y => secSum s w p (B y))) +
          ((gs.length + bs.length) * (β * (N * secCount s w p)) +
            2^(w+1) * (bs.length * (N * secCount s w p))) ∧
      2^(w+1) * (mass gs (fun x => secSum s w p (G x)) +
          mass bs (fun y => secSum s w p (B y))) ≤
        2^(w+1) * ((gs.length + bs.length) * secSum s w p Γ0) +
          ((gs.length + bs.length) * (β * (N * secCount s w p)) +
            2^(w+1) * (bs.length * (N * secCount s w p))) := by
  have sc1 := spare_tilt gs p Γ0 G N β h01
  have sc2 := spare_back gs p Γ0 G N β h10
  have r0 : secSum s w p Γ0 ≤ N * secCount s w p := secSum_le p Γ0 N l0
  have mb : mass bs (fun y => secSum s w p (B y)) ≤ bs.length * (N * secCount s w p) := by
    have h := mass_mono bs (fun y => secSum_le (s := s) p (B y) N (lb y))
    rwa [mass_const] at h
  generalize mass gs (fun x => secSum s w p (G x)) = MG at *
  generalize mass bs (fun y => secSum s w p (B y)) = MB at *
  generalize secSum s w p Γ0 = R0 at *
  generalize N * secCount s w p = NC at *
  generalize 2^(w+1) = c at *
  generalize gs.length = g at *
  generalize bs.length = b at *
  have h1 : c * (b * R0) ≤ c * (b * NC) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left b r0)
  have h2 : c * MB ≤ c * (b * NC) := Nat.mul_le_mul_left c mb
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add c MG MB, Nat.add_mul]
  constructor <;> omega

/-- Comparison for two sessions, the values of the first session being blocks that are not
tickets. `Γ0` is the real world, `G xs ys` is the world in which the values `xs` stand at the
places of the spare blocks of the first session, and `ys` at those of the second. The statement:
the fraction of "yes" in `Γ0` and the average fraction in `G xs ys` over all tuples of `t1`
blocks that are not tickets and `t2` arbitrary blocks differ by no more than `num / 2^(w+1)` in
both directions. `N` is the number of variants of the game; the definition itself does not
require that the count of the games is at most `N`: this is given by `SpareTwo`. -/
def PlainTilt (s w p : Nat) (Γ0 : FromSecret w)
    (G : List (BitVec (8 * (s+1))) → List (BitVec (8 * (s+1))) → FromSecret w)
    (ctl : BitVec (8 * (s+1)) → Bool) (t1 t2 N num : Nat) : Prop :=
  2^(w+1) * (cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
      (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
        secSum s w p Γ0)) ≤
    2^(w+1) * cellsSum (fun _ : Nat => plain ctl) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (G xs ys))) +
      cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
          (num * (N * secCount s w p))) ∧
  2^(w+1) * cellsSum (fun _ : Nat => plain ctl) (List.replicate t1 0) (fun xs =>
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        secSum s w p (G xs ys))) ≤
    2^(w+1) * (cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
          secSum s w p Γ0)) +
      cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
          (num * (N * secCount s w p)))

/-- Comparison for two sessions, the values in both being arbitrary blocks. Like `PlainTilt`, but
the tuples of the first session are from `t1` arbitrary blocks: the fraction of "yes" in `Γ0`
and the average fraction in `G xs ys` over all tuples differ by no more than `num / 2^(w+1)` in
both directions. -/
def AllTilt (s w p : Nat) (Γ0 : FromSecret w)
    (G : List (BitVec (8 * (s+1))) → List (BitVec (8 * (s+1))) → FromSecret w)
    (t1 t2 N num : Nat) : Prop :=
  2^(w+1) * (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
      (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
        secSum s w p Γ0)) ≤
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (G xs ys))) +
      cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
          (num * (N * secCount s w p))) ∧
  2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        secSum s w p (G xs ys))) ≤
    2^(w+1) * (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
          secSum s w p Γ0)) +
      cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
          (num * (N * secCount s w p)))

/-- A pair "real world, family of comparison worlds" for two sessions. For each tuple in which
the first session has `t1` blocks without tickets and the second `t2` arbitrary blocks, the games
`Γ0` and `G xs ys` are bounded against each other by the number `β` (`fwd`, `bwd`). The count of
`Γ0` is at most `N` (`le0`); the count of `G xs ys` is at most `N` for any values if the number
of blocks is the same (`le1`). -/
structure SpareTwo (s w p : Nat) (Γ0 : FromSecret w)
    (G : List (BitVec (8 * (s+1))) → List (BitVec (8 * (s+1))) → FromSecret w)
    (ctl : BitVec (8 * (s+1)) → Bool) (t1 t2 N β : Nat) : Prop where
  fwd : ∀ xs ys, xs.length = t1 → (∀ y, y ∈ xs → ctl y = false) → ys.length = t2 →
    SecTilt s w p Γ0 (G xs ys) N β
  bwd : ∀ xs ys, xs.length = t1 → (∀ y, y ∈ xs → ctl y = false) → ys.length = t2 →
    SecTilt s w p (G xs ys) Γ0 N β
  le0 : ∀ kd k pool, Γ0 kd k pool ≤ N
  le1 : ∀ xs ys, xs.length = t1 → ys.length = t2 → ∀ kd k pool, G xs ys kd k pool ≤ N

/-- From a pair `SpareTwo`: comparison with values among which there are no tickets in the first
session: the same bound `β`. -/
theorem two_plain {p : Nat} {Γ0 : FromSecret w}
    {G : List (BitVec (8 * (s+1))) → List (BitVec (8 * (s+1))) → FromSecret w}
    {ctl : BitVec (8 * (s+1)) → Bool} {t1 t2 N β : Nat}
    (h : SpareTwo s w p Γ0 G ctl t1 t2 N β) : PlainTilt s w p Γ0 G ctl t1 t2 N β := by
  unfold PlainTilt
  refine cells_bounds_mem (fun _ : Nat => plain ctl) (2^(w+1)) _ _ (List.replicate t1 0) _
    (fun xs hd => ?_)
  have dx := drawn_const (plain ctl) xs t1 hd
  exact cells_bounds (fun _ : Nat => words (8 * (s+1))) (2^(w+1)) _ _ (List.replicate t2 0) _
    (fun ys hl => by
      rw [List.length_replicate] at hl
      exact ⟨(h.fwd xs ys dx.1 (fun y hy => mem_plain ctl y (dx.2 y hy)) hl).tilt,
        (h.bwd xs ys dx.1 (fun y hy => mem_plain ctl y (dx.2 y hy)) hl).tilt⟩)

/-- From a pair `SpareTwo`: comparison with values on all blocks. To the bound `β / 2^(w+1)` is
added `t1 · k / 2^d`: an upper bound on the fraction of tuples in which a ticket stands at the
place of a spare block of the first session (`k = ticketCount ctl`, `d = 8(s+1)`). Both sides are
multiplied by `2^d` to avoid division. -/
theorem two_all {p : Nat} {Γ0 : FromSecret w}
    {G : List (BitVec (8 * (s+1))) → List (BitVec (8 * (s+1))) → FromSecret w}
    {ctl : BitVec (8 * (s+1)) → Bool} {t1 t2 N β : Nat}
    (h : SpareTwo s w p Γ0 G ctl t1 t2 N β) :
    2^(8 * (s+1)) * (2^(w+1) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            secSum s w p Γ0))) ≤
      2^(8 * (s+1)) * (2^(w+1) *
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
            cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
              secSum s w p (G xs ys)))) +
        cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2^(8 * (s+1)) * β + 2^(w+1) * (t1 * ticketCount ctl)) *
              (N * secCount s w p))) ∧
    2^(8 * (s+1)) * (2^(w+1) *
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
            secSum s w p (G xs ys)))) ≤
      2^(8 * (s+1)) * (2^(w+1) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
            (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
              secSum s w p Γ0))) +
        cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2^(8 * (s+1)) * β + 2^(w+1) * (t1 * ticketCount ctl)) *
              (N * secCount s w p))) := by
  have pl := two_plain h
  unfold PlainTilt at pl
  have r0 : secSum s w p Γ0 ≤ N * secCount s w p := secSum_le p _ _ h.le0
  have fb : ∀ xs : List (BitVec (8 * (s+1))),
      (if xs.length = t1 then
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (G xs ys)) else 0) ≤
      cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
        (N * secCount s w p) := fun xs => by
    split
    · rename_i hx
      rw [← Confirm.Loss.cellsSum_const]
      exact Confirm.Loss.cellsSum_len_le _ _ (fun ys hy =>
        secSum_le p _ _ (h.le1 xs ys hx (by rw [hy, List.length_replicate])))
    · exact Nat.zero_le _
  have eA : cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
        if xs.length = t1 then
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
            secSum s w p (G xs ys)) else 0) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (G xs ys))) :=
    cellsSum_len _ _ (fun xs hx => by
      rw [List.length_replicate] at hx
      simp [hx])
  have eG : cellsSum (fun _ : Nat => (words (8 * (s+1))).filter (fun x => !ctl x))
        (List.replicate t1 0) (fun xs =>
        if xs.length = t1 then
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
            secSum s w p (G xs ys)) else 0) =
      cellsSum (fun _ : Nat => (words (8 * (s+1))).filter (fun x => !ctl x))
        (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (G xs ys))) :=
    cellsSum_len _ _ (fun xs hx => by
      rw [List.length_replicate] at hx
      simp [hx])
  have hGA := cells_sub (words (8 * (s+1))) ctl t1 (fun xs =>
    if xs.length = t1 then
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        secSum s w p (G xs ys)) else 0)
  have hAG := cells_taint (words (8 * (s+1))) ctl _ t1 _ fb
  have hPW := size_sub (words (8 * (s+1))) ctl t1
  have hW := size_taint (words (8 * (s+1))) ctl t1
  rw [eA, eG] at hGA hAG
  rw [WC.words_length] at hAG hW
  unfold ticketCount
  exact ⟨taint_up _ _ _ _ _ _ _ _ _ _ _ _ pl.1 hGA hPW hW r0,
    taint_down _ _ _ _ _ _ _ _ _ _ _ _ pl.2 hPW hAG⟩

/-- `two_all` for a known fraction of tickets. If the tickets among all blocks number at most
`2^d / A2` (`hk`) and `2^(w+1) = A2 · B2` (`hc`), then from a pair `SpareTwo` follows the
comparison with values on all blocks with the bound `(β + B2 · t1) / 2^(w+1)`. -/
theorem two_share {p : Nat} {Γ0 : FromSecret w}
    {G : List (BitVec (8 * (s+1))) → List (BitVec (8 * (s+1))) → FromSecret w}
    {ctl : BitVec (8 * (s+1)) → Bool} {t1 t2 N β : Nat}
    (h : SpareTwo s w p Γ0 G ctl t1 t2 N β) (A2 B2 : Nat) (hc : 2^(w+1) = A2 * B2)
    (hk : ticketCount ctl * A2 ≤ 2^(8 * (s+1))) :
    AllTilt s w p Γ0 G t1 t2 N (β + B2 * t1) := by
  have all := two_all h
  unfold AllTilt
  exact ⟨share_arith _ _ _ _ _ _ _ _ _ _ _ _ hc hk (two_pos _) all.1,
    share_arith _ _ _ _ _ _ _ _ _ _ _ _ hc hk (two_pos _) all.2⟩

end Family

/-! ## The device game with spare blocks in the stream -/

section Device

variable {s w : Nat}

/-- The count of the device game in a rolling session is at most the number of variants. There are
no conditions on the stream: only conditions on the device and the strategy are needed. The form
of a composed block is set by the request (`hT`), the mask places fit into the first part of the
packet (`hw`), the bound on deliveries is at most the service number (`hr`), the strategy does
not bring packets under service numbers (`res`), and the payoffs and continuations are bounded.
The request places begin immediately after the stream. -/
theorem made_le {m : Nat} (codes : List (BitVec (8 * (s+1)))) (p R : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (res : Reserved R P0)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (hL : ∀ kd e' sy air lost g st hist, L kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b : ∀ kd i, Bounded 1 (C kd i)) (kd k : List Bool) (pool : List (MCell (w+1))) :
    madeGame codes p T (List.range R) L N C
        (annotate R (tkMade codes.length (8 * (s+1)) kind tk0) P0) kd k pool ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e := by
  have mono := madeGame_mono codes p T (List.range R) L N C (fun _ _ => allCont)
    (fun kd i => le_allCont _ (b kd i))
    (annotate R (tkMade codes.length (8 * (s+1)) kind tk0) P0) kd k pool
  have htk : ∀ (ℓ : Log s w m) (j : Nat),
      tkAll codes.length ctl tk0 (spot R codes.length p T ℓ j) =
        tkMade codes.length (8 * (s+1)) kind tk0 j :=
    fun ℓ j => tk_spot R codes.length p kind ctl tk0 T hT ℓ j
  have eq := madeGame_eq codes codes.length rfl T p R hw _ _ htk (List.range R) L N
    (fun _ _ => allCont) (fun _ _ => deaf_allCont) hr P0 res
  rw [eq] at mono
  exact Nat.le_trans mono (chainGame_le _ _ L N _ p _ hL (fun _ _ => allCont_bounded) kd k pool)

/-- A chain of sessions in whose rolling sessions the blocks are composed by the device, and
spare blocks are appended to the streams. This is `Spare.SpareChain` with the device game
`Compose.madeGame` in place of `Rollover.chainGame`.

The first world is single: in each session `t` zero blocks are appended to the stream `codes0`.
A sending step with the number of a spare block seals a zero block under the named piece, and the
packet shows the pad part of this piece: this is a key supply. The second world is its own for
each tuple of values `xss`: the values of the spare blocks of this session are appended to the
stream `codes1`. The request places at which the device composes blocks itself (ticket, grant)
follow immediately after the spare blocks: from the number `codes1.length + t`.

* `last`: the last session, the game `Carry.carryGame`: as `Spare.SpareChain.last`.
* `device`: a rolling session, the device game. The conditions are as for
  `Compose.MadeSessions.device`, with the following differences. The conditions on the agreement
  of the marks (`link0`, `link1`) and `tkIn` refer to the streams without spare blocks: the
  marks `tk0` lie in them. The condition `sk` refers to the stream with spare blocks: the
  strategy does not request blocks beyond the request places. There is one new condition: a zero
  block is not a ticket (`hz`). The number of named pieces here is `tr`. The bound is
  `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`.

Two conditions on tuples. `V` is a valid tuple: in a rolling session `t` blocks without tickets,
in the last one `t` arbitrary blocks. `Sh` is a tuple of the required shape: in each session `t`
blocks, arbitrary. For chains that follow one session under different logs and receipt values,
both conditions are the same, as in `Spare.SpareChain`; the values of the spare blocks of the
next sessions do not depend on the log or on the receipt.

The text function `T`, the kind of requests `kind`, the ticket flag `ctl`, the marks `tk0`, the
strategy, the rollover rule and the receipt guesses are the same in the two worlds; the streams
without spare blocks, the leaf payoffs and the continuations are each world's own. The strategy
may seal one spare block under several pieces: it has one value in the comparison world. -/
inductive MadeSpare (s w : Nat) :
    Nat → Nat → Nat → FromSecret w → (Spares s → FromSecret w) → (Spares s → Prop) →
      (Spares s → Prop) → Nat → Nat → Prop
  | last {m : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (t : Nat) (p : Nat) {e r q : Nat}
      (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
      (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
      (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
      MadeSpare s w 1 m p
        (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes0 ++ zeros (8 * (s+1)) t) M T (C0 kd) k p P pool)
        (fun xss kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes1 ++ xss.headD []) M T (C1 kd) k p P pool)
        (fun xss => (xss.headD []).length = t)
        (fun xss => (xss.headD []).length = t)
        (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (19 * r + 3 * q)
  | device {m m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (t : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat)
      (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
      (hz : ctl 0 = false) (kind : Nat → Bool)
      (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
      (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
      (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk0 j)
      (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk0 j)
      (tkIn : ∀ j, tk0 j = true → j < codes1.length)
      {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
      (inc : P0.Incomplete) (sk : SkipsFrom (codes1.length + t + 2^(8 * (s+1))) P0)
      (res : Reserved R P0)
      (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
      (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
      (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
      (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
      (Γ0 : Log s w m → List Bool → FromSecret w)
      (Γ1 : Spares s → Log s w m → List Bool → FromSecret w)
      (Vn Sn : Spares s → Prop) (N β : Nat)
      (next : ∀ ℓ z, MadeSpare s w n m' p2 (Γ0 ℓ z) (fun xss => Γ1 xss ℓ z) Vn Sn N β)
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
      MadeSpare s w (n+1) m p
        (madeGame (codes0 ++ zeros (8 * (s+1)) t) p T (List.range R)
          (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
            (rollLeaf ctl (List.range R) p tr
              (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
              (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0
          (annotate R (tkMade (codes1.length + t) (8 * (s+1)) kind tk0) P0))
        (fun xss => madeGame (codes1 ++ xss.headD []) p T (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p tr
              (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
              (nextPay p2 (benchBits s w p2 rest) F (Γ1 xss.tail)) Rf))) N C1
          (annotate R (tkMade (codes1.length + t) (8 * (s+1)) kind tk0) P0))
        (fun xss => (xss.headD []).length = t ∧ (∀ y, y ∈ xss.headD [] → ctl y = false) ∧
          Vn xss.tail)
        (fun xss => (xss.headD []).length = t ∧ Sn xss.tail)
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q))

/-- A chain of the device game with spare blocks, for each valid tuple of values, is a chain
`Compose.MadeSessions`, with the same number of variants and the same bound, in both orders of
the worlds. -/
theorem made_spare_valid : ∀ {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V Sh : Spares s → Prop} {N β : Nat}, MadeSpare s w n m p Γ0 Γ1 V Sh N β →
    ∀ xss : Spares s, V xss →
      MadeSessions s w n m p Γ0 (Γ1 xss) N β ∧ MadeSessions s w n m p (Γ1 xss) Γ0 N β
  | _, _, _, _, _, _, _, _, _, .last codes0 codes1 hlen t p P inc T M C0 C1 b0 b1, xss, hv => by
    have hv' : (xss.headD []).length = t := hv
    have e0 : (codes0 ++ zeros (8 * (s+1)) t).length = (codes1 ++ xss.headD []).length := by
      rw [List.length_append, List.length_append, zeros_len, hlen, hv']
    exact ⟨.last _ _ (sameShape_of_length _ _ e0) p P inc T M C0 C1 b0 b1,
      .last _ _ (sameShape_of_length _ _ e0.symm) p P inc T M C1 C0 b1 b0⟩
  | _, _, _, _, _, _, _, _, _, .device codes0 codes1 hlen t R tr ht p hw tk0 ctl hz kind T hT
      link0 link1 tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 Vn Sn N β next
      H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1, xss, hv => by
    have hv' : (xss.headD []).length = t ∧ (∀ y, y ∈ xss.headD [] → ctl y = false) ∧
        Vn xss.tail := hv
    have ih := fun ℓ z => made_spare_valid (next ℓ z) xss.tail hv'.2.2
    have l0 : (codes0 ++ zeros (8 * (s+1)) t).length = codes1.length + t := by
      rw [List.length_append, zeros_len, hlen]
    have l1 : (codes1 ++ xss.headD []).length = codes1.length + t := by
      rw [List.length_append, hv'.1]
    have tkIn0 : ∀ j, tk0 j = true → j < codes0.length := fun j hj => by
      rw [hlen]
      exact tkIn j hj
    have k0 := link_app codes0 ctl tk0 link0 tkIn0 (zeros (8 * (s+1)) t)
      (zeros_plain ctl hz t)
    have k1 := link_app codes1 ctl tk0 link1 tkIn (xss.headD []) hv'.2.1
    have in0 : ∀ j, tk0 j = true → j < (codes0 ++ zeros (8 * (s+1)) t).length := fun j hj => by
      rw [l0]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
    have in1 : ∀ j, tk0 j = true → j < (codes1 ++ xss.headD []).length := fun j hj => by
      rw [l1]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
    have sk0 : SkipsFrom ((codes0 ++ zeros (8 * (s+1)) t).length + 2^(8 * (s+1))) P0 := by
      rw [l0]
      exact sk
    have sk1 : SkipsFrom ((codes1 ++ xss.headD []).length + 2^(8 * (s+1))) P0 := by
      rw [l1]
      exact sk
    have c1 := MadeSessions.device (codes0 ++ zeros (8 * (s+1)) t) (codes1 ++ xss.headD [])
      (l0.trans l1.symm) R tr ht p hw tk0 ctl kind T hT k0 k1 in1 hr P0 inc sk1 res p2 rest κ
      fit F hF gs a γ len hγ Γ0 (Γ1 xss.tail) N β (fun ℓ z => (ih ℓ z).1) H0 H1 h0 h1 Rf hR
      A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1
    have c2 := MadeSessions.device (codes1 ++ xss.headD []) (codes0 ++ zeros (8 * (s+1)) t)
      (l1.trans l0.symm) R tr ht p hw tk0 ctl kind T hT k1 k0 in0 hr P0 inc sk0 res p2 rest κ
      fit F hF gs a γ len hγ (Γ1 xss.tail) Γ0 N β (fun ℓ z => (ih ℓ z).2) H1 H0 h1 h0 Rf hR
      A1 A0 B1 B0 a1 a0 bb1 bb0 C1 C0 b1 b0
    rw [l1] at c1
    rw [l0] at c2
    exact ⟨c1, c2⟩

/-- The count of the games of a device chain with spare blocks is at most the number of variants:
in the first world and in the second world for any tuple of the required shape, with tickets or
without. -/
theorem made_spare_le : ∀ {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V Sh : Spares s → Prop} {N β : Nat}, MadeSpare s w n m p Γ0 Γ1 V Sh N β →
    (∀ kd k pool, Γ0 kd k pool ≤ N) ∧
      ∀ xss : Spares s, Sh xss → ∀ kd k pool, Γ1 xss kd k pool ≤ N
  | _, _, _, _, _, _, _, _, _, .last codes0 codes1 hlen t p P inc T M C0 C1 b0 b1 =>
    ⟨fun kd k pool => carryGame_le _ _ _ _ _ _ (b0 kd) _ _ _ _,
      fun xss _ kd k pool => carryGame_le _ _ _ _ _ _ (b1 kd) _ _ _ _⟩
  | _, _, _, _, _, _, _, _, _, .device codes0 codes1 hlen t R tr ht p hw tk0 ctl hz kind T hT
      link0 link1 tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 Vn Sn N β next
      H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 => by
    have ih := fun ℓ z => made_spare_le (next ℓ z)
    have l0 : (codes0 ++ zeros (8 * (s+1)) t).length = codes1.length + t := by
      rw [List.length_append, zeros_len, hlen]
    refine ⟨fun kd k pool => ?_, fun xss hs kd k pool => ?_⟩
    · have g := made_le (codes0 ++ zeros (8 * (s+1)) t) p R hw tk0 ctl kind T hT hr P0 res
        (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
          (rollLeaf ctl (List.range R) p tr
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
            (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N
        (leaf_le ctl R p tr _ gs A0 B0 H0 _ Rf N a0 bb0 h0
          (fun ℓ _ => (ih ℓ _).1 _ _ _) hR) C0 b0 kd k pool
      rw [l0] at g
      exact g
    · have hs' : (xss.headD []).length = t ∧ Sn xss.tail := hs
      have l1 : (codes1 ++ xss.headD []).length = codes1.length + t := by
        rw [List.length_append, hs'.1]
      have g := made_le (codes1 ++ xss.headD []) p R hw tk0 ctl kind T hT hr P0 res
        (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
          (rollLeaf ctl (List.range R) p tr
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
            (nextPay p2 (benchBits s w p2 rest) F (Γ1 xss.tail)) Rf))) N
        (leaf_le ctl R p tr _ gs A1 B1 H1 _ Rf N a1 bb1 h1
          (fun ℓ _ => (ih ℓ _).2 xss.tail hs'.2 _ _ _) hR) C1 b1 kd k pool
      rw [l1] at g
      exact g

/-- The keys of another cipher in a chain of any number of sessions in which the blocks are
composed by the device. For a chain `MadeSpare` and any list of valid tuples of values, the
fraction of "yes" in the world in which the spare blocks are zero and the packets under them show
the pad parts of the pieces, and the average over the list of the fraction in the worlds with
values, differ by no more than `β / 2^(w+1)` in both directions: `19r + 3q` for the last session
and `60r + 10q + γ` for each rolling session. This is `Spare.spare_chain` for the device
game. -/
theorem made_spare_chain {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V Sh : Spares s → Prop} {N β : Nat} (hc : MadeSpare s w n m p Γ0 Γ1 V Sh N β)
    (xs : List {xss : Spares s // V xss}) :
    2^(w+1) * (xs.length * secSum s w p Γ0) ≤
        2^(w+1) * mass xs (fun x => secSum s w p (Γ1 x.val)) +
          xs.length * (β * (N * secCount s w p)) ∧
      2^(w+1) * mass xs (fun x => secSum s w p (Γ1 x.val)) ≤
        2^(w+1) * (xs.length * secSum s w p Γ0) +
          xs.length * (β * (N * secCount s w p)) :=
  ⟨spare_tilt xs p Γ0 (fun x => Γ1 x.val) N β
      (fun x => made_sessions (made_spare_valid hc x.val x.property).1),
    spare_back xs p Γ0 (fun x => Γ1 x.val) N β
      (fun x => made_sessions (made_spare_valid hc x.val x.property).2)⟩

/-- The same for a list that contains invalid tuples: the list is divided into valid tuples `gs`
and arbitrary tuples of the required shape `bs` (tickets may occur in them). To the bound
`β / 2^(w+1)` is added the share of the list `bs` among all, in both directions. This is
`Spare.spare_mixed` for the device game; here the remaining tuples are required to have the
required shape: the same number of blocks in each session. -/
theorem made_spare_mixed {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V Sh : Spares s → Prop} {N β : Nat} (hc : MadeSpare s w n m p Γ0 Γ1 V Sh N β)
    (gs : List {xss : Spares s // V xss}) (bs : List {xss : Spares s // Sh xss}) :
    2^(w+1) * ((gs.length + bs.length) * secSum s w p Γ0) ≤
        2^(w+1) * (mass gs (fun x => secSum s w p (Γ1 x.val)) +
            mass bs (fun y => secSum s w p (Γ1 y.val))) +
          ((gs.length + bs.length) * (β * (N * secCount s w p)) +
            2^(w+1) * (bs.length * (N * secCount s w p))) ∧
      2^(w+1) * (mass gs (fun x => secSum s w p (Γ1 x.val)) +
          mass bs (fun y => secSum s w p (Γ1 y.val))) ≤
        2^(w+1) * ((gs.length + bs.length) * secSum s w p Γ0) +
          ((gs.length + bs.length) * (β * (N * secCount s w p)) +
            2^(w+1) * (bs.length * (N * secCount s w p))) :=
  tilt_mixed p Γ0 (fun x : {xss : Spares s // V xss} => Γ1 x.val)
    (fun y : {xss : Spares s // Sh xss} => Γ1 y.val) N β
    (fun x => made_sessions (made_spare_valid hc x.val x.property).1)
    (fun x => made_sessions (made_spare_valid hc x.val x.property).2)
    (made_spare_le hc).1 (fun y => (made_spare_le hc).2 y.val y.property) gs bs

end Device

/-! ## Two sessions of the device game explicitly; profiles of the bench -/

section DeviceTwo

variable {s w m m2 : Nat}

/-- The game of two sessions, in the first of which the blocks are composed by the device, with
spare blocks in the streams: `xs` are appended to the stream `codesA` of the first session, `ys`
to the stream `codesB` of the second. The first session is `Compose.madeGame` on the stream
`codesA ++ xs`, the second is `Carry.carryGame` on the stream `codesB ++ ys`
(`Rollover.carryNext`). The request places of the first session are marked from the number
`base`; in the theorems `base` is the length of the stream of the first session together with
the spare blocks (for the comparison world, when `xs` has the required length). -/
def madeTwo (codesA codesB xs ys : List (BitVec (8 * (s+1)))) (base R tr p : Nat)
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
  madeGame (codesA ++ xs) p T (List.range R)
    (fun kd => badLeaf (B kd) (splitLeaf (A kd)
      (rollLeaf ctl (List.range R) p tr (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H
        (nextPay p2 (benchBits s w p2 rest) F (carryNext (codesB ++ ys) M V D p2 P2)) Rf)))
    (secondSize s w m2 M e2) C (annotate R (tkMade base (8 * (s+1)) kind tk0) P0)

/-- The keys of another cipher in two sessions, in the first of which the blocks are composed
by the device. `t1` spare blocks are appended to the stream of the first session, `t2` to that of
the second.

* The real world: the spare blocks are zero. A sending step with the number of a spare block
  seals a zero block under the named piece, and the packet shows the strategy and the log the pad
  part of the piece: this is a key supply. The tickets and the data blocks, like the grant for a
  supply, are composed by the device itself on request: the text `T x` from its three lists,
  including the memory of the pieces under which a sending step passed.
* The comparison world: the values `xs` and `ys` stand at the places of the spare blocks.

The statement is a pair `SpareTwo`. For each tuple in which the first session has `t1` blocks
without tickets and the second `t2` arbitrary blocks, the two worlds are bounded against each
other by the number `60r + 10q + 19r₂ + 3q₂ + γ`, the bound of `Compose.compose_two`. The count of
both worlds is at most the number of variants for any values, if the number of blocks is the
same. Comparison with values without tickets follows from this by `two_plain`, and with values on
all blocks by `two_all` and `two_share`.

The conditions are as for `Compose.compose_two`, with the following differences. The conditions
`link0`, `link1`, `tkIn` refer to the streams without spare blocks: the marks `tk0` lie in them.
The condition `sk` refers to the stream with spare blocks: the request places follow immediately
after them, and the strategy does not request blocks beyond the request places. There is one new
condition: a zero block is not a ticket (`hz`). The streams of the second session without spare
blocks have the same length (`hlenB`; in `compose_two` the same shape). The text function, the
strategies and the check are the same in the two worlds; the streams without spare blocks, the
leaf payoffs and the continuations are each world's own. -/
theorem made_spare_two (codesA0 codesA1 : List (BitVec (8 * (s+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1)))
    (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false)
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1 + 2^(8 * (s+1))) P0) (res : Reserved
      R P0)
    (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (M : Nat) (V : Log s w m → List Bool → Log s w m2 → Bool)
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
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    SpareTwo s w p
      (madeTwo codesA0 codesB0 (zeros (8 * (s+1)) t1) (zeros (8 * (s+1)) t2)
        (codesA1.length + t1) R tr p kind tk0 ctl T p2 rest F gs H0 Rf A0 B0 M V D0 P2 C0 P0)
      (fun xs ys => madeTwo codesA1 codesB1 xs ys (codesA1.length + t1) R tr p kind tk0 ctl T
        p2 rest F gs H1 Rf A1 B1 M V D1 P2 C1 P0)
      ctl t1 t2
      (secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) +
        2 * (6 * r + q)) := by
  have chain := MadeSpare.device (s := s) (w := w) (n := 1) (m' := m2) codesA0 codesA1 hlenA t1
    R tr ht p hw tk0 ctl hz kind T hT link0 link1 tkIn hr P0 inc sk res p2 rest κ fit F hF gs
    a γ len hγ
    (carryNext (codesB0 ++ zeros (8 * (s+1)) t2) M V D0 p2 P2)
    (fun xss => carryNext (codesB1 ++ xss.headD []) M V D1 p2 P2)
    (fun xss => (xss.headD []).length = t2) (fun xss => (xss.headD []).length = t2)
    (secondSize s w m2 M e2) (19 * r2 + 3 * q2)
    (fun ℓ z => MadeSpare.last codesB0 codesB1 hlenB t2 p2 (P2 ℓ z) (inc2 ℓ z) (V ℓ z) M
      (D0 ℓ z) (D1 ℓ z) (d0 ℓ z) (d1 ℓ z))
    H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1
  exact ⟨fun xs ys hx hp hy => made_sessions (made_spare_valid chain [xs, ys] ⟨hx, hp, hy⟩).1,
    fun xs ys hx hp hy => made_sessions (made_spare_valid chain [xs, ys] ⟨hx, hp, hy⟩).2,
    (made_spare_le chain).1,
    fun xs ys hx hy => (made_spare_le chain).2 [xs, ys] ⟨hx, hy⟩⟩

end DeviceTwo

section DeviceProfiles

variable {m m2 : Nat}

/-- The keys of another cipher in two sessions of `IC-PILOT-3` (and `IC-PILOT-4`: the number
of routes `m + 1` is arbitrary), the blocks in the first session composed by the device: a block
of 1024 bytes, tags of 64 bits, three named pieces, eight masks of the second session, a receipt
of 192 bits, eight guesses.

The first statement is a pair `SpareTwo` with the bound `60r + 10q + 19r₂ + 3q₂ + 1`. By
`two_plain` this means: the fraction of "yes" in the world in which the spare blocks are zero,
and the average fraction over tuples of values, with blocks that are not tickets in the first
session and arbitrary ones in the second, differ by no more than
`(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64` in both directions.

The second statement, under the condition that the tickets among all blocks make up at most the
fraction `2^-64`: the fraction of "yes" in the real world and the average fraction over all
tuples of arbitrary blocks differ by no more than `(60r + 10q + 19r₂ + 3q₂ + 1 + t1) / 2^64` in
both directions (`AllTilt`).

A special case of `made_spare_two`. -/
theorem pilot3_made_spare (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk0 : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1 + 2^(8 * (1023+1))) P0) (res :
      Reserved R P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (V : Log 1023 63 m → List Bool → Log 1023 63 m2 → Bool)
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
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    SpareTwo 1023 63 p
        (madeTwo codesA0 codesB0 (zeros (8 * (1023+1)) t1) (zeros (8 * (1023+1)) t2)
          (codesA1.length + t1) R 3 p kind tk0 ctl T 8 7104 F gs H0 Rf A0 B0 M V D0 P2 C0 P0)
        (fun xs ys => madeTwo codesA1 codesB1 xs ys (codesA1.length + t1) R 3 p kind tk0 ctl T
          8 7104 F gs H1 Rf A1 B1 M V D1 P2 C1 P0)
        ctl t1 t2
        (secondSize 1023 63 m2 M e2 *
          (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e)
        (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) ∧
      (ticketCount ctl * 2^64 ≤ 2^(8 * (1023+1)) →
        AllTilt 1023 63 p
          (madeTwo codesA0 codesB0 (zeros (8 * (1023+1)) t1) (zeros (8 * (1023+1)) t2)
            (codesA1.length + t1) R 3 p kind tk0 ctl T 8 7104 F gs H0 Rf A0 B0 M V D0 P2 C0
            P0)
          (fun xs ys => madeTwo codesA1 codesB1 xs ys (codesA1.length + t1) R 3 p kind tk0 ctl
            T 8 7104 F gs H1 Rf A1 B1 M V D1 P2 C1 P0)
          t1 t2
          (secondSize 1023 63 m2 M e2 *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e)
          (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + t1)) := by
  have h := made_spare_two (s := 1023) (w := 63) codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2
    R 3 hR3 p hw tk0 ctl hz kind T hT link0 link1 tkIn hr P0 inc sk res 8 7104 192 pilot3_roll_fit
    F hF gs 8 1 len (gamma_one 63 192 (by decide)) M V D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf hR A0 A1
    B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq] at h
  refine ⟨h, fun hk => ?_⟩
  have a := two_share h (2^64) 1 (by decide) hk
  rw [Nat.one_mul] at a
  exact a

/-- The same as `pilot3_made_spare`, for `IC-PILOT-5`: tags, masks and confirmation strings of
128 bits each, a receipt of 512 bits. The first statement is the bound
`(60r + 10q + 19r₂ + 3q₂ + 1) / 2^128` for values without tickets in the first session. The
second is `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^128 + t1 / 2^64` for values on all blocks when the
fraction of tickets is at most `2^-64`. -/
theorem pilot5_made_spare (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk0 : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1 + 2^(8 * (1023+1))) P0) (res :
      Reserved R P0)
    (F : Log 1023 127 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 512)
    (gs : Log 1023 127 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (V : Log 1023 127 m → List Bool → Log 1023 127 m2 → Bool)
    (D0 D1 : Log 1023 127 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 127 m → List Bool → VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m2 e2 r2 q2)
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
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    SpareTwo 1023 127 p
        (madeTwo codesA0 codesB0 (zeros (8 * (1023+1)) t1) (zeros (8 * (1023+1)) t2)
          (codesA1.length + t1) R 3 p kind tk0 ctl T 8 5888 F gs H0 Rf A0 B0 M V D0 P2 C0 P0)
        (fun xs ys => madeTwo codesA1 codesB1 xs ys (codesA1.length + t1) R 3 p kind tk0 ctl T
          8 5888 F gs H1 Rf A1 B1 M V D1 P2 C1 P0)
        ctl t1 t2
        (secondSize 1023 127 m2 M e2 *
          (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e)
        (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) ∧
      (ticketCount ctl * 2^64 ≤ 2^(8 * (1023+1)) →
        AllTilt 1023 127 p
          (madeTwo codesA0 codesB0 (zeros (8 * (1023+1)) t1) (zeros (8 * (1023+1)) t2)
            (codesA1.length + t1) R 3 p kind tk0 ctl T 8 5888 F gs H0 Rf A0 B0 M V D0 P2 C0
            P0)
          (fun xs ys => madeTwo codesA1 codesB1 xs ys (codesA1.length + t1) R 3 p kind tk0 ctl
            T 8 5888 F gs H1 Rf A1 B1 M V D1 P2 C1 P0)
          t1 t2
          (secondSize 1023 127 m2 M e2 *
            (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e)
          (60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + 2^64 * t1)) := by
  have h := made_spare_two (s := 1023) (w := 127) codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2
    R 3 hR3 p hw tk0 ctl hz kind T hT link0 link1 tkIn hr P0 inc sk res 8 5888 512 pilot5_roll_fit
    F hF gs 8 1 len (gamma_one 127 512 (by decide)) M V D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf hR A0 A1
    B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq] at h
  refine ⟨h, fun hk => ?_⟩
  have a := two_share h (2^64) (2^64) (by decide) hk
  exact a

end DeviceProfiles

/-! ## The bad outcome under key supply -/

section Bad

variable {s w : Nat}

/-- A rolling session with zero spare blocks appended to its stream is a link of the chain
`ChainBad.BadChain`. The conditions are as for `ChainBad.BadChain.roll`, with the following
differences. The conditions `link` and `tkIn` refer to the stream without spare blocks: the marks
of the control places lie in it. The condition `sk` refers to the stream with spare blocks: the
strategy does not request blocks beyond the spare ones. There is one new condition: a zero block
is not a ticket (`hz`).

The last session needs no conditions on the stream: `ChainBad.BadChain.last` takes any stream,
including one with spare blocks. Therefore for a chain of any number of sessions with key supply
the bound on the bad outcome is given by `ChainBad.chain_bad`. -/
theorem bad_spare {m m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (t1 : Nat) (R t : Nat)
    (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + t1) P0) (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (next : ∀ ℓ z, BadChain s w n m' p2 (Γ ℓ z) N β) :
    BadChain s w (n+1) m p
      (badRoll (codes ++ zeros (8 * (s+1)) t1) R t p tk ctl p2 rest F gs Γ N P0)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have l : (codes ++ zeros (8 * (s+1)) t1).length = codes.length + t1 := by
    rw [List.length_append, zeros_len]
  exact .roll (codes ++ zeros (8 * (s+1)) t1) R t ht p hw tk ctl
    (link_app codes ctl tk link tkIn (zeros (8 * (s+1)) t1) (zeros_plain ctl hz t1))
    (fun j hj => by
      rw [l]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _))
    hr P0 inc (by rw [l]; exact sk) res p2 rest κ fit F hF gs a γ len hγ Γ N β next

/-- The same for a session in which the blocks are composed by the device: a session with zero
spare blocks in the stream is a link of the chain `Compose.MadeChain`. The request places follow
immediately after the spare blocks, from the number `codes.length + t1`. For a chain of any
number of sessions the bound on the bad outcome is given by `Compose.made_chain_bad`. -/
theorem made_bad_spare {m m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (t1 : Nat)
    (R t : Nat) (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + t1 + 2^(8 * (s+1))) P0)
    (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (next : ∀ ℓ z, MadeChain s w n m' p2 (Γ ℓ z) N β) :
    MadeChain s w (n+1) m p
      (badMade (codes ++ zeros (8 * (s+1)) t1) R t p
        (tkMade (codes.length + t1) (8 * (s+1)) kind tk0) ctl T p2 rest F gs Γ N P0)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have l : (codes ++ zeros (8 * (s+1)) t1).length = codes.length + t1 := by
    rw [List.length_append, zeros_len]
  have c := MadeChain.device (codes ++ zeros (8 * (s+1)) t1) R t ht p hw tk0 ctl kind T hT
    (link_app codes ctl tk0 link tkIn (zeros (8 * (s+1)) t1) (zeros_plain ctl hz t1))
    (fun j hj => by
      rw [l]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _))
    hr P0 inc (by rw [l]; exact sk) res p2 rest κ fit F hF gs a γ len hγ Γ N β next
  rw [l] at c
  exact c

end Bad

section BadTwo

variable {s w m m2 : Nat}

/-- The bad outcome in two sessions with key supply. Zero spare blocks are appended to the streams
of both sessions: `t1` in the first, `t2` in the second; a sending step with the number of a
spare block shows the adversary the pad part of a piece. The fraction of variants in which the
bad outcome occurred in the first or in the second session is at most
`(60r + 10q + γ + 11r₂ + 2q₂) / 2^(w+1)`: the same bound as `ChainBad.two_bad` without supply.
The conditions are as for `two_bad`, with the differences named at `bad_spare`. -/
theorem spare_two_bad (codes : List (BitVec (8 * (s+1)))) (t1 : Nat) (R t : Nat) (ht : t ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + t1) P0) (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (codes2 : Log s w m → List Bool → List (BitVec (8 * (s+1)))) (t2 : Nat) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    SecBound s w p
      (badRoll (codes ++ zeros (8 * (s+1)) t1) R t p tk ctl p2 rest F gs
        (fun ℓ z => badLast (codes2 ℓ z ++ zeros (8 * (s+1)) t2) p2 (P2 ℓ z))
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2) P0)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + γ) + 2 * (5 * r + q) +
        2 * (6 * r + q)) :=
  chain_bad (bad_spare codes t1 R t ht p hw tk ctl hz link tkIn hr P0 inc sk res p2 rest κ fit
    F hF gs a γ len hγ _ _ _
    (fun ℓ z => .last (codes2 ℓ z ++ zeros (8 * (s+1)) t2) p2 (P2 ℓ z) (inc2 ℓ z)))

/-- The same when in the first session the blocks are composed by the device (`Compose.badMade`):
the bound of `Compose.compose_two_bad` without supply. -/
theorem made_two_bad (codes : List (BitVec (8 * (s+1)))) (t1 : Nat) (R t : Nat) (ht : t ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + t1 + 2^(8 * (s+1))) P0)
    (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (codes2 : Log s w m → List Bool → List (BitVec (8 * (s+1)))) (t2 : Nat) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    SecBound s w p
      (badMade (codes ++ zeros (8 * (s+1)) t1) R t p
        (tkMade (codes.length + t1) (8 * (s+1)) kind tk0) ctl T p2 rest F gs
        (fun ℓ z => badLast (codes2 ℓ z ++ zeros (8 * (s+1)) t2) p2 (P2 ℓ z))
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2) P0)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + γ) + 2 * (5 * r + q) +
        2 * (6 * r + q)) :=
  made_chain_bad (made_bad_spare codes t1 R t ht p hw tk0 ctl hz kind T hT link tkIn hr P0 inc
    sk res p2 rest κ fit F hF gs a γ len hγ _ _ _
    (fun ℓ z => .last (codes2 ℓ z ++ zeros (8 * (s+1)) t2) p2 (P2 ℓ z) (inc2 ℓ z)))

end BadTwo

section BadProfiles

variable {m m2 : Nat}

/-- The bad outcome in two sessions of `IC-PILOT-3` (and `IC-PILOT-4`: the number of routes
`m + 1` is arbitrary) with key supply: zero spare blocks are appended to the streams, `t1` in the
first session and `t2` in the second. The fraction of variants in which, in the first or the
second session, the receiver accepted an own sending or a data packet of the adversary (including a
ticket), an early answer coincided or the copies of a piece diverged, or in the first session
the adversary named the receipt before its release, is at most
`(60r + 10q + 11r₂ + 2q₂ + 1) / 2^64`: the same bound as `ChainBad.pilot3_chain_bad` without
supply; it does not depend on the number of spare blocks. A special case of `spare_two_bad`. -/
theorem pilot3_spare_bad (codes : List (BitVec (8 * (1023+1)))) (t1 : Nat) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + t1) P0) (res : Reserved R P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codes2 : Log 1023 63 m → List Bool → List (BitVec (8 * (1023+1)))) (t2 : Nat) {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → List Bool → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    2^64 * secSum 1023 63 p
        (badRoll (codes ++ zeros (8 * (1023+1)) t1) R 3 p tk ctl 8 7104 F gs (fun ℓ z => badLast
          (codes2 ℓ z ++ zeros (8 * (1023+1)) t2) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2)
          P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
          secCount 1023 63 p) := by
  have h := (spare_two_bad (s := 1023) (w := 63) codes t1 R 3 hR3 p hw tk ctl hz link tkIn hr P0
    inc sk res 8 7104 192 pilot3_roll_fit F hF gs 8 1 len (gamma_one 63 192 (by decide)) codes2 t2
    P2 inc2).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The same as `pilot3_spare_bad`, for `IC-PILOT-5`: tags of 128 bits, a receipt of 512 bits.
The fraction of variants with the bad outcome in the first or the second session is at most
`(60r + 10q + 11r₂ + 2q₂ + 1) / 2^128`. -/
theorem pilot5_spare_bad (codes : List (BitVec (8 * (1023+1)))) (t1 : Nat) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + t1) P0) (res : Reserved R P0)
    (F : Log 1023 127 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 512)
    (gs : Log 1023 127 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codes2 : Log 1023 127 m → List Bool → List (BitVec (8 * (1023+1)))) (t2 : Nat) {e2 r2 q2 : Nat}
    (P2 : Log 1023 127 m → List Bool →
      VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    2^128 * secSum 1023 127 p
        (badRoll (codes ++ zeros (8 * (1023+1)) t1) R 3 p tk ctl 8 5888 F gs (fun ℓ z => badLast
          (codes2 ℓ z ++ zeros (8 * (1023+1)) t2) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
            (127+1) m2)^e2) P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m)^e *
          secCount 1023 127 p) := by
  have h := (spare_two_bad (s := 1023) (w := 127) codes t1 R 3 hR3 p hw tk ctl hz link tkIn hr P0
    inc sk res 8 5888 512 pilot5_roll_fit F hF gs 8 1 len (gamma_one 127 512 (by decide)) codes2 t2
    P2 inc2).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The bad outcome in two sessions of `IC-PILOT-3` (and `IC-PILOT-4`) with key supply, the blocks
in the first session composed by the device. The fraction of variants in which, in the first or
the second session, the receiver accepted an own sending or a data packet of the adversary
(including a ticket or a grant), an early answer coincided or the copies of a piece diverged, or in
the first session the adversary named the receipt before its release, is at most
`(60r + 10q + 11r₂ + 2q₂ + 1) / 2^64`: the bound of `Compose.pilot3_compose_bad` without supply.
A special case of `made_two_bad`. -/
theorem pilot3_made_bad (codes : List (BitVec (8 * (1023+1)))) (t1 : Nat) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + t1 + 2^(8 * (1023+1))) P0)
    (res : Reserved R P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codes2 : Log 1023 63 m → List Bool → List (BitVec (8 * (1023+1)))) (t2 : Nat) {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → List Bool → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    2^64 * secSum 1023 63 p
        (badMade (codes ++ zeros (8 * (1023+1)) t1) R 3 p (tkMade (codes.length + t1) (8 *
          (1023+1)) kind tk0) ctl T 8 7104 F gs
          (fun ℓ z => badLast (codes2 ℓ z ++ zeros (8 * (1023+1)) t2) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2)
          P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
          secCount 1023 63 p) := by
  have h := (made_two_bad (s := 1023) (w := 63) codes t1 R 3 hR3 p hw tk0 ctl hz kind T hT link
    tkIn hr P0 inc sk res 8 7104 192 pilot3_roll_fit F hF gs 8 1 len (gamma_one 63 192 (by decide))
    codes2 t2 P2 inc2).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The same as `pilot3_made_bad`, for `IC-PILOT-5`: tags of 128 bits, a receipt of 512 bits. The
fraction of variants with the bad outcome is at most `(60r + 10q + 11r₂ + 2q₂ + 1) / 2^128`. -/
theorem pilot5_made_bad (codes : List (BitVec (8 * (1023+1)))) (t1 : Nat) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (1023+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codes.length + t1 + 2^(8 * (1023+1))) P0)
    (res : Reserved R P0)
    (F : Log 1023 127 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 512)
    (gs : Log 1023 127 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codes2 : Log 1023 127 m → List Bool → List (BitVec (8 * (1023+1)))) (t2 : Nat) {e2 r2 q2 : Nat}
    (P2 : Log 1023 127 m → List Bool →
      VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    2^128 * secSum 1023 127 p
        (badMade (codes ++ zeros (8 * (1023+1)) t1) R 3 p (tkMade (codes.length + t1) (8 *
          (1023+1)) kind tk0) ctl T 8 5888 F gs
          (fun ℓ z => badLast (codes2 ℓ z ++ zeros (8 * (1023+1)) t2) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
            (127+1) m2)^e2) P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m)^e *
          secCount 1023 127 p) := by
  have h := (made_two_bad (s := 1023) (w := 127) codes t1 R 3 hR3 p hw tk0 ctl hz kind T hT link
    tkIn hr P0 inc sk res 8 5888 512 pilot5_roll_fit F hF gs 8 1 len (gamma_one 127 512 (by
    decide)) codes2 t2 P2 inc2).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 := by omega
  rw [eq] at h
  exact h

end BadProfiles

/-! ## The definitions are not empty -/

section Small

/-- The definition `MadeSpare` is not empty: the conditions of its constructors are satisfiable
for three sessions with the parameters of `IC-PILOT-3` on three routes: three named pieces,
eight masks of the next session, a receipt mask of 192 bits, at most eight guesses, with one
spare block in each session. The streams without spare blocks are empty, there are no tickets,
the requests are not tickets, the text of a composed block is constant, the strategies have no
steps, so that no rollover and no supply occurs in the example: it shows only that the
definition has elements, that the bounds add up, and that a valid tuple and a tuple of the
required shape exist. The numerator of the bound here is 2: one `γ` for each of the two rolling
sessions. -/
theorem made_spare_three : ∃ (Γ0 : FromSecret 63) (Γ1 : Spares 1023 → FromSecret 63)
    (V Sh : Spares 1023 → Prop) (N β : Nat),
    MadeSpare 1023 63 3 2 8 Γ0 Γ1 V Sh N β ∧ β = 2 ∧ V [[0], [0], [0]] ∧
      Sh [[0], [0], [0]] := by
  have nb : ∀ M : Nat, Bounded M
      (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1) (c := 63+1)
        (m := 2)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    MadeSpare.last (s := 1023) (w := 63) (m := 2) [] [] rfl 1 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial (fun _ => true) 1
      (fun _ => noCont) (fun _ => noCont) (fun _ => nb 1) (fun _ => nb 1)
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    MadeSpare.device (s := 1023) (w := 63) (m := 2) [] [] rfl 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ => false) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => rfl) (fun _ _ h => by simp at h)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ _ _ _
      lastS
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1)
  exact ⟨_, _, _, _, _, _,
    MadeSpare.device (s := 1023) (w := 63) (m := 2) [] [] rfl 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ => false) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => rfl) (fun _ _ h => by simp at h)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ _ _ _
      midS
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1),
    rfl, ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- The conditions of the theorem `made_spare_two` are satisfiable, and a pair `SpareTwo` exists:
two sessions with the parameters of `IC-PILOT-3` on three routes, one spare block in each. The
streams without spare blocks are empty, the strategies have no steps. The numerator of the bound
here is 1: the `γ` of the first session. -/
theorem made_two_nonempty : ∃ (Γ0 : FromSecret 63)
    (G : List (BitVec (8 * (1023+1))) → List (BitVec (8 * (1023+1))) → FromSecret 63)
    (ctl : BitVec (8 * (1023+1)) → Bool) (N β : Nat),
    SpareTwo 1023 63 8 Γ0 G ctl 1 1 N β ∧ β = 1 := by
  have nb : ∀ M : Nat, Bounded M
      (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1) (c := 63+1)
        (m := 2)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  exact ⟨_, _, _, _, _,
    made_spare_two (s := 1023) (w := 63) (m := 2) (m2 := 2) (e := 0) (r := 0) (q := 0)
      (e2 := 0) (r2 := 0) (q2 := 0) [] [] rfl 1 [] [] rfl 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ => false) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => rfl) (fun _ _ h => by simp at h)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide))
      1 (fun _ _ _ => true) (fun _ _ _ => noCont) (fun _ _ _ => noCont)
      (fun _ _ => (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0))
      (fun _ _ => trivial) (fun _ _ _ => nb 1) (fun _ _ _ => nb 1)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1),
    rfl⟩

/-- A chain of the bad outcome with key supply is not empty: three sessions with the parameters
of `IC-PILOT-3`, one zero spare block appended to the stream of each; the rolling links are
built by the lemma `bad_spare`. The numerator of the bound is 2. -/
theorem bad_spare_three :
    ∃ (Γ : FromSecret 63) (N β : Nat), BadChain 1023 63 3 2 8 Γ N β ∧ β = 2 := by
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    BadChain.last (s := 1023) (w := 63) (m := 2) ([] ++ zeros (8 * (1023+1)) 1) 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    bad_spare (s := 1023) (w := 63) (m := 2) [] 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ lastS
  exact ⟨_, _, _,
    bad_spare (s := 1023) (w := 63) (m := 2) [] 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ midS,
    rfl⟩

/-- The same for a chain in which the blocks are composed by the device: the rolling links are
built by the lemma `made_bad_spare`. -/
theorem made_bad_three :
    ∃ (Γ : FromSecret 63) (N β : Nat), MadeChain 1023 63 3 2 8 Γ N β ∧ β = 2 := by
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    MadeChain.last (s := 1023) (w := 63) (m := 2) ([] ++ zeros (8 * (1023+1)) 1) 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    made_bad_spare (s := 1023) (w := 63) (m := 2) [] 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ => false) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => rfl) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ lastS
  exact ⟨_, _, _,
    made_bad_spare (s := 1023) (w := 63) (m := 2) [] 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ => false) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => rfl) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ midS,
    rfl⟩

end Small

end Handout
end Retry
