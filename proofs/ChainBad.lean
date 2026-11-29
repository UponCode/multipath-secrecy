import Rollover

set_option autoImplicit false

/-!
# Bad outcome in a chain of sessions

`Rollover.sessions_tilt` compares two streams: it is an estimate of how well the adversary
distinguishes one world from the other. From it alone it does not follow how often a forgery
happens in the whole chain of sessions. This module gives such an estimate separately: the
fraction of variants of the chain in which a bad outcome happened in at least one session.

## What counts as a bad outcome

In each session of the chain, the last one included:

* the receiver accepted an own sending of a round composed by the adversary;
* the receiver accepted a data packet that Alice did not seal under this piece, including the
  ticket block and the block of the grant for key supply, because in the game these are data
  blocks;
* an early answer matched Alice's confirmation string;
* the two sides' copies of some piece diverged.

In a session with a rollover, one more: the adversary named the receipt before it was issued
(among at most `a` values named from the log), and Alice's device holds the required number of
unused pieces.

About the grant for key supply only one thing is covered: the acceptance of a block that Alice
did not seal. What the bench does on a genuine grant, namely which keys it hands out and under
which identifiers, is a rule of the bench, and the game does not contain it.

## When the next session is counted

In those leaves where Alice's device holds the required number of unused pieces, the receipt is
not named, the receiver opened the ticket, and its copies of the named pieces are in place. In
the other leaves without a bad outcome, the model does not start the next session and counts
nothing. Among them is the leaf where the receiver opened the ticket and does not have its copy
of the named piece: this is a stop of the rollover, not an accepted forgery. That the receiver's
device in such a case really does not pass to the next session is a rule of the bench, not a
statement of the model.

## How it is proved

`Rollover.roll_next` holds for any leaf payoffs, its own in each world. Here both worlds run on
one stream. In the first, the payoffs are bad outcomes (`badRoll`); in the second, all payoffs
are zero, and the count of the second world is zero (`zero_roll`). The estimate "the first world
is at most the second plus `β`" becomes an upper bound for the first. For the last session the
estimate is the sum of `Ticket.toeplitz_bad` and `Chain.agree_sum` (`last_bad`).

## Results

* `chain_bad`: for any chain `BadChain`, the fraction of variants with a bad outcome in some
  session is at most `β / 2^(w+1)`, where `β` is the sum of `11r + 2q` for the last session and
  `60r + 10q + γ` for each session with a rollover.
* `two_bad`, `pilot3_chain_bad`, `pilot5_chain_bad`: two sessions in explicit form:
  `(60r + 10q + 11r₂ + 2q₂ + 1) / 2^64` for `IC-PILOT-3` and `-4`, the same with `2^128` for
  `IC-PILOT-5`.
* `bad_counts`, `bad_three`: the definitions are non-empty.

## Model and assumptions

The same as for `Rollover.sessions_tilt`. In each sending the strategy reads at most `m`
channels out of `m + 1`; the hash keys and the shared masks of the first session are uniform and
unknown to the adversary; the adversary reads and changes the data channel entirely. Alice's
device names the `t` pieces with the smallest names among those whose keys it holds unused; the
secret of the next session and the receipt are cut from their pad parts by the layout of the
bench. The guesses of the receipt, and the stream and the strategy of the next session, depend on
the log of this session without observations of the rounds and on the value of the receipt. All
chains that follow one session under different logs and receipt values have the same number of
sessions, number of routes, number of initial masks, number of variants (and hence number of
sendings), and the same estimate.

## What is not here

* An exact estimate. In a session with a rollover the coefficients are `60r + 10q`, as in the
  secrecy estimate, and not `11r + 2q`: they include the replacement of the secret of the next
  session by a uniform one. In the last session two estimates are added although their events
  overlap. The estimate is correct but not the smallest.
* Statements about the bench program. Only the model is proved.
* A statement that everything sent is delivered: this is an estimate of a bad outcome, not of
  delivery. A stopped rollover does not count as a bad outcome.
* A session in which data go in both directions: under each piece Alice sends.
* The readings of the model in the form of lemmas, the same as named in `Rollover.lean`: the
  ticket text that depends on the play is written as a stream with all possible tickets; the
  names of the keys are computed by the strategy itself; what was read in flight reaches the
  next session only if the strategy wrote it into the log. The first two readings are proved
  separately: for the ticket in `Adaptive.lean`, for the grant for key supply in `Compose.lean`.
* A separate statement for families of chains with key supply to another cipher
  (`Rollover.sessions_spare`).
-/

namespace Retry
namespace ChainBad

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
open Retry.Rollover

section Pay

variable {K : Type} {d v w c m : Nat}

/-- A leaf payoff that counts each variant of the remaining sendings `N` times: the leaf is
counted in full. -/
def allLeaf (N : Nat) : LeafPay d v w c m :=
  fun e _ _ _ _ _ _ => N * (veilSize (((d + v) + c) + (w + w)) w m)^e

/-- A continuation after a stop that counts each variant of the remaining sendings once: the
stop is counted in full. -/
def allCont : Cont K d v w c m :=
  fun e _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (veilSize (((d + v) + c) + (w + w)) w m)^e

theorem allCont_bounded : Bounded 1 (allCont (K := K) (d := d) (v := v) (w := w) (c := c)
    (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_of_eq (Nat.one_mul _).symm

theorem noCont_bounded (M : Nat) : Bounded M (noCont (K := K) (d := d) (v := v) (w := w)
    (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _

end Pay

section Bound

variable {s w : Nat}

/-- An upper bound for a game from a secret. The count of the game at each secret is at most
`N`, the number of its variants. The sum of the counts over all secrets, multiplied by
`2^(w+1)`, is at most `β · N` multiplied by the number of secrets. In fractions: the fraction of
counted variants is at most `β / 2^(w+1)`. -/
structure SecBound (s w p : Nat) (Γ : FromSecret w) (N β : Nat) : Prop where
  le : ∀ kd k pool, Γ kd k pool ≤ N
  bound : 2^(w+1) * secSum s w p Γ ≤ β * (N * secCount s w p)

/-- A game that counts nothing has a zero sum. -/
theorem secSum_zero (s w p : Nat) : secSum s w p (fun _ _ _ => 0) = 0 := by
  unfold secSum
  have inner : ∀ kd : List Bool, mass (pubKeys s (w+1) w (w+1)) (fun _ =>
      cellsSum (mconc (w+1)) (start p) (fun _ => 0)) = 0 := fun _ => by
    rw [Confirm.Loss.cellsSum_const, Nat.mul_zero]
    exact mass_zero _
  rw [mass_congr _ inner]
  exact mass_zero _

/-- An upper bound is an estimate `SecTilt` against a game that counts nothing. -/
theorem bound_tilt (p : Nat) (Γ : FromSecret w) (N β : Nat) (h : SecBound s w p Γ N β) :
    SecTilt s w p Γ (fun _ _ _ => 0) N β :=
  ⟨h.le, fun _ _ _ => Nat.zero_le N, Nat.le_trans h.bound (Nat.le_add_left _ _)⟩

end Bound

section Verdicts

variable {K : Type} {d v w c m : Nat}

/-- The verdict "forgery of data, or the copies of some piece diverged": `Conceal.badH` or
`Agree.splitH`. -/
def badSplit : State d v w c m → List (BitVec d) → Bool :=
  fun st hist => badH st hist || Retry.Agree.splitH st hist

/-- The count of one variant under the verdict "one of the two" is at most the sum of the counts
under each of the two verdicts. -/
theorem or_le (a b : Bool) (X : Nat) :
    1 * ((if (a || b) = true then 1 else 0) * X) ≤
      1 * ((if a = true then 1 else 0) * X) + 1 * ((if b = true then 1 else 0) * X) := by
  cases a <;> cases b
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

/-- The count of the stopped game `Veil.veilX` with the verdict "one of the two" is at most the
sum of the counts with each of the two verdicts. Stops of the game are counted in both
summands, so this is an upper bound, not an equality. It holds for any state, mask stock and
attempts in flight. -/
theorem veilX_or (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V1 V2 : State d v w c m → List (BitVec d) → Bool) (k : K) {e r q : Nat}
    (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch)
    (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    veilX hash h codes (onHist (fun st hist => V1 st hist || V2 st hist)) k s mm air lost g st
        hist P pool fl ≤
      veilX hash h codes (onHist V1) k s mm air lost g st hist P pool fl +
        veilX hash h codes (onHist V2) k s mm air lost g st hist P pool fl := by
  have sub := veilG_sub hash h codes
    (leafX 1 (onHist (fun st hist => V1 st hist || V2 st hist))) (leafX 1 (onHist V1))
    (leafX 1 (onHist V2))
    (stopX 1 (onHist (fun st hist => V1 st hist || V2 st hist))) (stopX 1 (onHist V1))
    (stopX 1 (onHist V2))
    (fun e _ _ _ _ st hist => or_le (V1 st hist) (V2 st hist) _)
    (fun e r q stop k s mm air lost g st hist next pool fl => by
      cases stop with
      | early i z => exact Nat.le_add_right _ _
      | solo i key tg => exact or_le (V1 _ hist) (V2 _ hist) _)
    k P s mm air lost g st hist pool fl
  rw [veilG_stop, veilG_stop, veilG_stop, Nat.one_mul, Nat.one_mul, Nat.one_mul] at sub
  exact sub

end Verdicts

section Games

variable {s w m : Nat}

/-- The game "bad outcome" of the last session from its secret: the stopped game `Veil.veilX`
with the verdict `badSplit`. The variants counted are those in which the receiver accepted an
own sending of a round composed by the adversary, or a data packet that Alice did not seal under
this piece, or an early answer matched, or at the end the two sides' copies of some piece
diverged. -/
def badLast (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool =>
    veilGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes badSplit k p P pool

/-- The game "bad outcome" of a session with a rollover and of everything after it, from the
secret of this session.

This is `Rollover.chainGame` with these payoffs. The number of variants of everything after this
session is `N`.

* A stop of the session (an early answer matched or the receiver accepted an adversary's own
  sending) is counted in full (`allCont`).
* A leaf with a data forgery (`Ticket.badLeaf`: the receiver accepted a packet that Alice did not
  seal under this piece, including the ticket) is counted in full.
* A leaf where the copies of some piece diverged (`Chain.splitLeaf`) is counted in full.
* Otherwise `Rollover.rollLeaf`. If Alice's device holds the required number of unused pieces
  and the adversary named the receipt before it was issued, the leaf is counted in full. If it
  holds them, the receipt is not named, the receiver opened the ticket, and its copies of the
  named pieces are in place: as many variants are counted as the next stage `Γ` has bad ones
  from a secret cut by the bench layout. In all other leaves nothing is counted.

The game of the next stage depends on the log of this session and on the value of the receipt.

On the leaves where nothing is counted. Among them is a leaf in which the receiver opened the
ticket and does not have its copy of the named piece, or Alice does not have enough pieces. The
model does not start the next session in such a leaf and does not count it as a bad outcome:
this is a stop of the rollover, not an accepted forgery. That the receiver's device in this case
really does not pass to the next session is a rule of the bench, not a statement of the model. -/
def badRoll (codes : List (BitVec (8 * (s+1)))) (R t p : Nat) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (Γ : Log s w m → List Bool → FromSecret w) (N : Nat) {e r q : Nat}
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  chainGame codes (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
    N (fun _ _ => allCont) p (annotate R tk P0)

/-- The bad outcome of the last session. The fraction of variants in which the receiver accepted
an own sending or a data packet of the adversary, an early answer matched, or at the end the
copies of some piece diverged is at most `(11r + 2q) / 2^(w+1)`: this is the sum of the
estimates `Ticket.toeplitz_bad` (`6r + q`) and `Chain.agree_sum` (`5r + q`). Variants in which
both happened, and stops of the game, are counted in both, so the bound is not the smallest.
The assumptions are those of these two estimates: in each sending the strategy reads at most `m`
channels out of `m + 1`; the hash keys and the `p` shared masks are uniform and unknown to the
adversary. -/
theorem last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) :
    SecBound s w p (badLast codes p P)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q) := by
  refine ⟨fun kd k pool => veilX_le (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes
    (onHist badSplit) k P (init p) [] [] [] Watch.start State.start [] pool (fun _ => none),
    ?_⟩
  have hb := toeplitz_bad codes p P inc
  have ha := agree_sum codes p P inc 1
  rw [Nat.one_mul, Nat.one_mul] at ha
  have et : stageTotal s w m p e =
      (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
        secCount s w p := by
    unfold stageTotal secCount
    ac_rfl
  rw [et] at hb ha
  have both : secSum s w p (badLast codes p P) ≤
      mass (pubDataKeys s (w+1)) (fun kd =>
          veilSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes badH p P) +
        mass (pubDataKeys s (w+1)) (fun kd =>
          veilSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes Retry.Agree.splitH p P) := by
    unfold secSum veilSum
    rw [← mass_add]
    refine mass_mono _ (fun kd => ?_)
    rw [← mass_add]
    refine mass_mono _ (fun k => ?_)
    rw [← Confirm.Loss.cellsSum_add]
    exact Confirm.Loss.cellsSum_mono _ _ (fun pool =>
      veilX_or (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes badH Retry.Agree.splitH k P
        (init p) [] [] [] Watch.start State.start [] pool (fun _ => none))
  have m2 := Nat.mul_le_mul_left (2^(w+1)) both
  rw [Nat.mul_add] at m2
  have sum : 11 * r + 2 * q = (6 * r + q) + (5 * r + q) := by omega
  rw [sum, Nat.add_mul]
  exact Nat.le_trans m2 (Nat.add_le_add hb ha)

/-- The game of a session with a rollover, all of whose payoffs are zero, counts nothing. -/
theorem zero_roll (codes : List (BitVec (8 * (s+1)))) (R t p : Nat)
    (ctl : BitVec (8 * (s+1)) → Bool)
    (rho : Log s w m → List (BitVec (8 * (s+1))) → List Bool)
    (gs : Log s w m → List (List Bool)) (N : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (kd k : List Bool)
    (pool : List (MCell (w+1))) :
    chainGame codes (List.range R) (fun _ => badLeaf (fun _ _ _ _ _ _ _ => 0)
        (splitLeaf (fun _ _ _ _ _ _ _ => 0)
          (rollLeaf ctl (List.range R) p t rho gs (fun _ _ => 0) (fun _ _ => 0)
            (fun _ => 0)))) N (fun _ _ => noCont) p P kd k pool = 0 := by
  have le := veilG_le (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes 0
    (badLeaf (fun _ _ _ _ _ _ _ => 0) (splitLeaf (fun _ _ _ _ _ _ _ => 0)
      (rollLeaf ctl (List.range R) p t rho gs (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0))))
    (afterMark (afters (List.range R) codes.length (sumCont (List.range N)
      (fun _ => noCont))))
    (fun e' sy air lost g st hist => by
      show (if st.bad then _ else (if Agree.splitV st then _ else _)) ≤ _
      split
      · exact Nat.zero_le _
      · split
        · exact Nat.zero_le _
        · exact rollLeaf_le ctl _ p t rho gs _ _ _ 0 (fun _ _ => Nat.le_refl 0)
            (fun _ _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) e' sy air lost g st hist)
    (fun e r q stop k s mm air lost g st hist next pool fl =>
      afters_bounded 0 _ (fun e r q stop k s mm air lost g st hist next pool fl => by
        show mass (List.range N) (fun _ => 0) ≤ _
        rw [mass_const, Nat.mul_zero]
        exact Nat.zero_le _) (List.range R) codes.length e r q stop k s mm air lost g st hist
        (thenMark next) pool fl)
    k P (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)
  rw [Nat.zero_mul] at le
  exact Nat.le_zero.mp le

/-- A chain step for the bad outcome. A session with a rollover by ticket and receipt; for the
next stage an estimate of its bad outcome is known (`hΓ`): for each log of this session and each
receipt value, the count of the next stage at each secret is at most `N`, and the fraction of its
bad variants is at most `β / 2^(w+1)`. The numbers `N` and `β` are the same for all logs and
receipt values. Then the bad outcome of this session and of everything after it is bounded by the
number `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`, that is,
`60r + 10q + γ + β`.

This is `Rollover.roll_next` on the same stream in both worlds: in the first world the payoffs
are bad outcomes (`badRoll`), in the second all payoffs are zero, and the count of the second
world is zero. The conditions are those of `roll_next`. The estimate is for the model; the
coefficients of `r` and `q` of this session are the same as in the secrecy estimate, not
`6r + q`: they include the replacement of the secret of the next session by a uniform one. -/
theorem roll_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes.length P0) (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecBound s w p2 (Γ ℓ z) N β) :
    SecBound s w p (badRoll codes R t p tk ctl p2 rest F gs Γ N P0)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have T := roll_next codes codes rfl R t ht p hw tk ctl link link tkIn hr P0 inc sk res p2
    rest κ fit F hF gs a γ len hγ Γ (fun _ _ _ _ _ => 0) N β
    (fun ℓ z => bound_tilt p2 (Γ ℓ z) N β (hΓ ℓ z))
    (fun _ _ => N) (fun _ _ => 0) (fun _ _ => Nat.le_refl N) (fun _ _ => Nat.zero_le N)
    (fun _ => 0) (fun _ => Nat.zero_le N)
    (fun _ => allLeaf N) (fun _ _ _ _ _ _ _ _ => 0) (fun _ => allLeaf N)
    (fun _ _ _ _ _ _ _ _ => 0)
    (fun _ _ _ _ _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
    (fun _ _ _ _ _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
    (fun _ _ => allCont) (fun _ _ => noCont) (fun _ _ => allCont_bounded)
    (fun _ _ => noCont_bounded 1)
  refine ⟨T.le0, ?_⟩
  have zero : secSum s w p (chainGame codes (List.range R)
      (fun _ => badLeaf (fun _ _ _ _ _ _ _ => 0) (splitLeaf (fun _ _ _ _ _ _ _ => 0)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs (fun _ _ => 0)
          (nextPay p2 (benchBits s w p2 rest) F (fun _ _ _ _ _ => 0)) (fun _ => 0))))
      N (fun _ _ => noCont) p (annotate R tk P0)) = 0 := by
    have each : chainGame codes (List.range R)
        (fun _ => badLeaf (fun _ _ _ _ _ _ _ => 0) (splitLeaf (fun _ _ _ _ _ _ _ => 0)
          (rollLeaf ctl (List.range R) p t
            (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs (fun _ _ => 0)
            (nextPay p2 (benchBits s w p2 rest) F (fun _ _ _ _ _ => 0)) (fun _ => 0))))
        N (fun _ _ => noCont) p (annotate R tk P0) = fun _ _ _ => 0 :=
      funext fun kd => funext fun k => funext fun pool =>
        zero_roll codes R t p ctl _ gs N (annotate R tk P0) kd k pool
    rw [each]
    exact secSum_zero s w p
  have tl := T.tilt
  rw [zero, Nat.mul_zero, Nat.zero_add] at tl
  exact tl

end Games

/-! ## A chain of any number of sessions -/

section Chain

variable {s w : Nat}

/-- A chain of sessions of the Toeplitz profile for the bad outcome: the game from the secret of
the first session, the number of sessions `n`, the number of variants `N`, and the estimate `β`.

* `last` is the last session: the game `badLast`; the estimate `11r + 2q`.
* `roll` is a session with a rollover by ticket and receipt, followed by a chain of `n`
  sessions: for each log of this session and each receipt value there is its own one (`next`),
  with its own stream and strategy. All these chains have the same: the number of sessions `n`,
  the number of routes of the first of them `m'`, the number of initial masks `p2`, the number
  of variants `N` (and hence the number of sendings), and the estimate `β`; the block and tag
  (`s`, `w`) are the same for the whole chain. The game is `badRoll`. The conditions are those of
  `Rollover.Sessions.roll`, for one stream. The estimate is
  `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`.

Unlike `Rollover.Sessions`, there is one world: here the variants with a bad outcome are
counted, and two streams are not compared. -/
inductive BadChain (s w : Nat) : Nat → Nat → Nat → FromSecret w → Nat → Nat → Prop
  | last {m : Nat} (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
      (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) :
      BadChain s w 1 m p (badLast codes p P)
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (11 * r + 2 * q)
  | roll {m m' n : Nat} (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R)
      (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool)
      (ctl : BitVec (8 * (s+1)) → Bool)
      (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
      (tkIn : ∀ j, tk j = true → j < codes.length)
      {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
      (inc : P0.Incomplete) (sk : SkipsFrom codes.length P0) (res : Reserved R P0)
      (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
      (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
      (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
      (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
      (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
      (next : ∀ ℓ z, BadChain s w n m' p2 (Γ ℓ z) N β) :
      BadChain s w (n+1) m p (badRoll codes R t p tk ctl p2 rest F gs Γ N P0)
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q))

/-- The bad outcome in the whole chain of sessions. For every chain `BadChain`, the sum over all
secrets of the first session of the number of variants with a bad outcome in some session of the
chain, multiplied by `2^(w+1)`, is at most `β · N` multiplied by the number of secrets. In
fractions: the fraction of variants of the whole chain in which a bad outcome happened somewhere
is at most `β / 2^(w+1)`, where `β` is the sum over sessions: `11r + 2q` for the last one and
`60r + 10q + γ` for each session with a rollover.

A bad outcome of a session is any of the following: the receiver accepted an own sending of a round
composed by the adversary; the receiver accepted a data packet that Alice did not seal under this
piece (the ticket included); an early answer matched Alice's string; the two sides' copies of
some piece diverged; in a session with a rollover, also that the adversary named the receipt
before it was issued.

The next session of the chain is counted in those leaves where Alice's device holds the required
number of unused pieces, the receipt is not named, the receiver opened the ticket, and its copies
of the named pieces are in place. In the other leaves without a bad outcome nothing is counted:
the model does not start the next session there (see `badRoll`).

The model and assumptions are those of `Rollover.sessions_tilt`: in each sending the strategy
reads at most `m` channels out of `m + 1`; the hash keys and the shared masks of the first
session are uniform and unknown to the adversary; the guesses of the receipt and the strategy of
the next session are functions of the log without observations of the rounds; the strategy is
marked by `Transfer.annotate`. The estimate is for the model: `r` and `q` are the bounds of the
strategy of each session. The estimate is not the smallest. -/
theorem chain_bad : ∀ {n m p : Nat} {Γ : FromSecret w} {N β : Nat},
    BadChain s w n m p Γ N β → SecBound s w p Γ N β
  | _, _, _, _, _, _, .last codes p P inc => last_bad codes p P inc
  | _, _, _, _, _, _, .roll codes R t ht p hw tk ctl link tkIn hr P0 inc sk res p2 rest κ fit
      F hF gs a γ len hγ Γ N β next =>
    roll_bad codes R t ht p hw tk ctl link tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ
      len hγ Γ N β (fun ℓ z => chain_bad (next ℓ z))

end Chain

/-! ## Two sessions in explicit form; the bench profiles -/

section Two

variable {s w m m2 : Nat}

/-- The bad outcome in two sessions with a rollover by ticket and receipt. The first session is
`badRoll` on the stream `codes`; the second is `badLast` on the stream `codes2 ℓ z` with the
strategy `P2 ℓ z`, which depend on the log of the first session and on the receipt value; the
number of sendings of the second session `e2` and the bounds of its strategy `r2`, `q2` are the
same for all logs and receipt values. The fraction of variants in which a bad outcome happened
in the first or in the second session is at most
`(60r + 10q + γ + 11r₂ + 2q₂) / 2^(w+1)`. A special case of `chain_bad`. -/
theorem two_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes.length P0) (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (codes2 : Log s w m → List Bool → List (BitVec (8 * (s+1)))) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    SecBound s w p
      (badRoll codes R t p tk ctl p2 rest F gs
        (fun ℓ z => badLast (codes2 ℓ z) p2 (P2 ℓ z))
        ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2) P0)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m2)^e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + γ) + 2 * (5 * r + q) +
        2 * (6 * r + q)) :=
  chain_bad (.roll codes R t ht p hw tk ctl link tkIn hr P0 inc sk res p2 rest κ fit F hF gs
    a γ len hγ _ _ _ (fun ℓ z => .last (codes2 ℓ z) p2 (P2 ℓ z) (inc2 ℓ z)))

end Two

section Profiles

variable {m m2 : Nat}

/-- The bad outcome in two sessions of `IC-PILOT-3` (and `IC-PILOT-4`: the number of routes
`m + 1` is arbitrary) with a rollover by ticket and receipt: a block of 1024 bytes, tags of 64
bits, three named pieces, eight masks of the second session, a receipt of 192 bits, eight
guesses of the adversary. The fraction of variants in which, in the first or the second session,
the receiver accepted an own sending or a data packet of the adversary (the ticket included), an
early answer matched, or the copies of a piece diverged, or in the first session the adversary
named the receipt before it was issued, is at most `(60r + 10q + 11r₂ + 2q₂ + 1) / 2^64`; with
all four limits equal to `10^6`, at most `4.50·10^-12`. A special case of `two_bad`. -/
theorem pilot3_chain_bad (codes : List (BitVec (8 * (1023+1)))) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes.length P0) (res : Reserved R P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codes2 : Log 1023 63 m → List Bool → List (BitVec (8 * (1023+1)))) {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → List Bool → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    2^64 * secSum 1023 63 p
        (badRoll codes R 3 p tk ctl 8 7104 F gs (fun ℓ z => badLast (codes2 ℓ z) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2)
          P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
          secCount 1023 63 p) := by
  have h := (two_bad codes R 3 hR3 p hw tk ctl link tkIn hr P0 inc sk res 8 7104 192
    pilot3_roll_fit F hF gs 8 1 len (gamma_one 63 192 (by decide)) codes2 P2 inc2).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The same for `IC-PILOT-5`: tags of 128 bits, a receipt of 512 bits. The fraction of variants
with a bad outcome in the first or the second session is at most
`(60r + 10q + 11r₂ + 2q₂ + 1) / 2^128`; with all four limits equal to `10^6`, at most
`2.44·10^-31`. -/
theorem pilot5_chain_bad (codes : List (BitVec (8 * (1023+1)))) (R : Nat) (hR3 : 3 ≤ R)
    (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1))) (tk : Nat → Bool)
    (ctl : BitVec (8 * (1023+1)) → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes.length P0) (res : Reserved R P0)
    (F : Log 1023 127 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 512)
    (gs : Log 1023 127 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (codes2 : Log 1023 127 m → List Bool → List (BitVec (8 * (1023+1)))) {e2 r2 q2 : Nat}
    (P2 : Log 1023 127 m → List Bool →
      VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) :
    2^128 * secSum 1023 127 p
        (badRoll codes R 3 p tk ctl 8 5888 F gs (fun ℓ z => badLast (codes2 ℓ z) 8 (P2 ℓ z))
          ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
            (127+1) m2)^e2) P0) ≤
      (60 * r + 10 * q + 11 * r2 + 2 * q2 + 1) *
        ((veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m2)^e2 *
            (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1)))
              (127+1) m)^e *
          secCount 1023 127 p) := by
  have h := (two_bad codes R 3 hR3 p hw tk ctl link tkIn hr P0 inc sk res 8 5888 512
    pilot5_roll_fit F hF gs 8 1 len (gamma_one 127 512 (by decide)) codes2 P2 inc2).bound
  have eq : 2 * (19 * r + 3 * q) + ((11 * r2 + 2 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 11 * r2 + 2 * q2 + 1 := by omega
  rw [eq] at h
  exact h

end Profiles

/-! ## Examples -/

section Small

/-- A leaf of the game `badRoll` on the example `Rollover.leaf_counts`: the ticket is a block
equal to one; two pieces are named; the receipt is the bits of the taken keys; the guesses are
`gs`; the number of variants of the next stage is 5, of which 2 are bad. -/
def badLeaf0 (gs : List (List Bool)) (st : State 1 0 0 1 0) (hist : List (BitVec 1)) : Nat :=
  badLeaf (allLeaf 5) (splitLeaf (allLeaf 5)
    (rollLeaf (fun x => x == 1) [0, 1, 2, 3] 2 2 (fun _ => pairBits) (fun _ => gs)
      (fun _ _ => 5) (fun _ _ => 2) (fun _ => 0))) 0 (run (init 2) evsAll) [] [] Watch.start st
    hist

/-- A state of the example in which the two sides' copies of piece 0 differ. -/
def stSplit : State 1 0 0 1 0 :=
  ⟨[⟨some 1, some 0, none⟩, bothC 0, bothC 1, bothC 1], false, []⟩

/-- The definitions are non-empty: values on the small parameters of `Rollover.leaf_counts`.

* In a leaf with a data forgery all 5 variants of the next stage are counted.
* In a leaf where the copies of piece 0 diverged, all 5.
* The adversary named the receipt `01`: all 5, including when the ticket is not opened.
* The receipt is not named, the receiver opened the ticket, the copies are in place: 2, as many
  as the next stage has bad variants.
* The ticket is not opened: 0. The ticket is opened but the receiver's copy is used up: 0. Five
  pieces are named and there are four: 0, even if the receipt is named. In such leaves there is
  no next session, and the model does not count them as a bad outcome.
* The verdict `badSplit`: false on the whole state, true on a forgery and on diverged copies.
* The last session without steps on the smallest Toeplitz profile (a block of one byte, tags of
  one bit): there are no bad variants.
* A leaf `allLeaf` with no sendings remaining counts `N` variants.

Only the values are proved; the explanations are a reading. -/
theorem bad_counts :
    badLeaf0 [] ⟨st4.cells, true, []⟩ [] = 5 ∧ badLeaf0 [] stSplit [] = 5 ∧
      badLeaf0 [[false, true]] st4 [1] = 5 ∧ badLeaf0 [[false, true]] st4 [] = 5 ∧
      badLeaf0 [] st4 [1] = 2 ∧ badLeaf0 [] st4 [] = 0 ∧ badLeaf0 [] st4b [1] = 0 ∧
      badLeaf (allLeaf 5) (splitLeaf (allLeaf 5)
        (rollLeaf (fun x => x == 1) [0, 1, 2, 3] 2 5 (fun _ => pairBits)
          (fun _ => [[false, true]]) (fun _ _ => 5) (fun _ _ => 2) (fun _ => 0))) 0
        (run (init 2) evsAll) [] [] Watch.start st4 [1] = 0 ∧
      badSplit st4 [] = false ∧ badSplit (⟨st4.cells, true, []⟩ : State 1 0 0 1 0) [] = true ∧
      badSplit stSplit [] = true ∧
      badLast (s := 0) (w := 0) (m := 0) [] 0
        (.done : VPlan (8 * (0+1)) (0+1) (0+1) (0+1) 0 0 0 0) [] [] [] = 0 ∧
      allLeaf (d := 1) (v := 0) (w := 0) (c := 1) (m := 0) 5 0 (init 2) [] [] Watch.start st4
        [] = 5 := by
  decide +kernel

/-- The definition of the chain is non-empty: the conditions of the constructors of `BadChain`
are satisfiable for three sessions with the parameters of `IC-PILOT-3` on three routes: three
named pieces, eight masks of the next session, a receipt mask of 192 bits, at most eight
guesses. The streams are empty and the strategies have no steps, so no rollover happens in this
example: it shows only that the definition has elements and that the estimates add up. The
estimate here is `2 / 2^64`: one `γ` for each of the two sessions with a rollover. -/
theorem bad_three : ∃ (Γ : FromSecret 63) (N β : Nat), BadChain 1023 63 3 2 8 Γ N β ∧ β = 2 := by
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    BadChain.last (s := 1023) (w := 63) (m := 2) [] 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    BadChain.roll (s := 1023) (w := 63) (m := 2) [] 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ lastS
  exact ⟨_, _, _,
    BadChain.roll (s := 1023) (w := 63) (m := 2) [] 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) (fun _ _ h => by simp at h)
      (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ midS,
    rfl⟩

end Small

end ChainBad
end Retry
