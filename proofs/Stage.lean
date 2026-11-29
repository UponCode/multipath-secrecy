import Supply

set_option autoImplicit false

/-!
# Two stages: what the first adds to the estimate of the second (stage M37)

The bench can start the next session with a secret cut from the unused data keys of the current
one. The question: how do the estimates of the two sessions add up? Here the part of the answer
that concerns the first session is proved, and the condition on the second is named. The second
session is written as a game, and this condition is derived for it in the module `Chain.lean`.

## Setting

The first stage is the game `Carry.carryGame`; in each leaf of the strategy the sender seals
zero blocks with pieces from a previously named list `ns`, so that the pad parts of these pieces
stand in the log (`Supply.thenSends`). The second stage is an arbitrary number `Φ` of this
log, not exceeding `N`: how many variants of its own randomness give the answer "yes". Such a
payoff expresses a second game that depends on the first only through the log: it takes from
it the strings shown and the other records. The states of the devices outside the log (the
receiver's copies, the remaining masks, the ledger, the hash keys) it does not see, and its
randomness does not depend on the first stage. On the branches where the first stage was stopped
there is no second stage: the count is given to bounded continuations, each its own in each world.

## What is proved

* `layer_cake`, `stage_layers`, `swap_layers` — a numeric payoff is the sum of `N` check payoffs
  "the value is greater than `i`", and a game with such a payoff is the sum of `N` games with a
  continuation.
* `toeplitz_stage` — for a numeric payoff: the count of the real world (the log holds the pad
  parts of the pieces) and the count of the ideal world (the log holds independent uniform
  strings) differ by at most `(19r + 3q) / 2^(w+1)` of the number of all variants. This is
  `Supply.toeplitz_many` summed over the layers; the streams of the first stage in the two
  worlds may be different, of the same length.
* `two_stage` — the addition, in one direction: if the count of the second stage on ideally
  issued keys in one world is at most the count in the other plus `D`, then the count of the
  two-stage game in the first world is at most the count in the second plus `2 · (19r + 3q)`
  times the number of all variants, plus `D`. In fractions: `2 · (19r + 3q) / 2^(w+1)` plus `D`
  divided by `2^(w+1)`, by the number of tuples of strings and by the number of all variants.
* `stage_counts` — the definitions are nonempty.

## What is not here

* The second session as a Lean game. The condition `second` of the theorem `two_stage` is a
  hypothesis. To derive it for the second session at least the following is needed, and this
  module does not have it: the second stage reads from the log exactly the strings shown and
  distinguishes them from other records; with a missing or unissued piece it does not start;
  cutting the session secret from uniform strings is uniform; for a second session started from
  such a secret there is an estimate of its own; the receiver's secret, taken from its copies of
  the pieces, coincides with the sender's secret (the event from `Agree.lean` must enter the
  sum); the rest of the state of the devices of the second session does not depend on the first
  or is in the log. This is done in the module `Chain.lean` (`Chain.toeplitz_chain`) for the
  game described there.
* Choosing the numbers of the pieces during the game and issuing in the middle of the game: the
  pieces `ns` are named in advance and shown in the leaf. For an arbitrary strategy there is
  `Supply.toeplitz_spare`, but there the comparison world is given by an average over the spare
  blocks rather than by an explicit game, and the payoff is a check rather than a number.
* Agreement of the secret at the two parties: it is bounded separately (`Agree.toeplitz_agree`)
  and does not enter this theorem. The secret of the second stage is taken here from the
  sender's copies.
* A gain in the estimate. This is a remark about formulas, not a theorem about one and the same
  game: the estimate of one session is linear in `r` and `q`, and by `two_stage` the first
  session enters the sum twice. If the second stage had the same linear estimate, then one long
  session without a key rollover with the same total `r` and `q` would have an estimate no worse.
  A session without a key rollover is a different protocol, and its estimate is
  `Carry.toeplitz_carry`.

The estimates refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Stage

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
open Retry.Supply

/-! ## A numeric payoff over the log and its layers -/

section Layers

variable {K : Type} {d v w c m : Nat}

/-- The leaf payoff by the log: the number `Φ` of the log without round observations,
multiplied by the number of variants of the remaining sendings. A leaf of a game with a
continuation (`Carry.leafX` with a check by the log) is a special case in which `Φ` takes
only the values `0` and `M`. -/
def payLeaf (Φ : List (Event d v w c m) → Nat) : LeafPay d v w c m :=
  fun e _ _ _ _ st _ => Φ (strip st).log * (veilSize (((d + v) + c) + (w + w)) w m)^e

theorem mass_append {X : Type} (xs ys : List X) (f : X → Nat) :
    mass (xs ++ ys) f = mass xs f + mass ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    show f x + mass (xs ++ ys) f = f x + mass xs f + mass ys f
    rw [ih, Nat.add_assoc]

/-- Among the numbers from `0` to `N - 1`, exactly `a` are less than `a` if `a ≤ N`, and `N`
otherwise. -/
theorem range_count : ∀ (N a : Nat),
    mass (List.range N) (fun i => if decide (i < a) then 1 else 0) = if a ≤ N then a else N
  | 0, a => by
    show 0 = if a ≤ 0 then a else 0
    split <;> omega
  | N+1, a => by
    rw [List.range_succ, mass_append, range_count N a]
    show (if a ≤ N then a else N) + ((if decide (N < a) then 1 else 0) + 0) =
      if a ≤ N + 1 then a else N + 1
    by_cases h : N < a
    · have e : (if decide (N < a) then 1 else 0) = 1 := by simp [h]
      rw [e]
      split <;> split <;> omega
    · have e : (if decide (N < a) then 1 else 0) = 0 := by simp [h]
      rw [e]
      split <;> split <;> omega

/-- Layers: a numeric payoff not exceeding `N` is the sum of `N` check payoffs "the value is
greater than `i`". -/
theorem layer_cake (Φ : List (Event d v w c m) → Nat) (N : Nat) (hΦ : ∀ ℓ, Φ ℓ ≤ N) :
    payLeaf Φ = sumLeaf (List.range N)
      (fun i => leafX 1 (onHist (seenV (fun ℓ => decide (i < Φ ℓ))))) := by
  funext e s air lost g st hist
  show Φ (strip st).log * (veilSize (((d + v) + c) + (w + w)) w m)^e =
    mass (List.range N) (fun i => 1 * ((if decide (i < Φ (strip st).log) then 1 else 0) *
      (veilSize (((d + v) + c) + (w + w)) w m)^e))
  rw [mass_congr _ (fun i => Nat.one_mul _), mass_scale, range_count, ite_eq_left (hΦ _)]

/-- The count of a game with an arbitrary leaf payoff under a uniform round hash key and a supply
of `p` common masks. `Carry.carrySum`, `Supply.handSum` and `Supply.swapSum` are special cases. -/
def stageSum (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (L : LeafPay d v w c m)
    (Cf : Cont K d v w c m) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) : Nat :=
  mass keys fun k => cellsSum (mconc w) (start p) fun pool =>
    veilG hash h codes L Cf k (init p) [] [] [] Watch.start State.start [] P pool (fun _ => none)

/-- A game with a numeric payoff is the sum of `N` games with a continuation: one for each layer.
The payoff after a stop is then the sum of `N` continuations, one for each layer. -/
theorem stage_layers (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (Φ : List (Event d v w c m) → Nat)
    (N : Nat) (hΦ : ∀ ℓ, Φ ℓ ≤ N) (C : Nat → Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) :
    stageSum keys hash h codes (payLeaf Φ) (sumCont (List.range N) C) p P =
      mass (List.range N) (fun i =>
        carrySum keys hash h codes 1 (fun ℓ => decide (i < Φ ℓ)) (C i) p P) := by
  unfold stageSum carrySum carryGame
  rw [layer_cake Φ N hΦ]
  refine Eq.trans ?_ (mass_swap keys (List.range N) _)
  refine mass_congr _ (fun k => ?_)
  refine Eq.trans ?_ (cellsSum_mass _ (List.range N) _ _)
  refine cellsSum_congr _ _ (fun pool => ?_)
  exact (veilG_mass (List.range N) hash h codes _ C k P _ _ _ _ _ _ _ _ _).symm

/-- The sender's step in a leaf commutes with the sum of payoffs. -/
theorem sealLeaf_sum {X : Type} (xs : List X) (h : BitVec d → BitVec v) (n : Nat)
    (x : BitVec d) (L : X → LeafPay d v w c m) :
    sealLeaf h n x (sumLeaf xs L) = sumLeaf xs (fun i => sealLeaf h n x (L i)) := by
  funext e s air lost g st hist
  exact (mass_ite xs _ _ _).symm

/-- The payoff of the ideal world for several pieces commutes with the sum of payoffs. -/
theorem swapLeafs_sum {X : Type} (xs : List X) (h : BitVec d → BitVec v) :
    ∀ (ns : List Nat) (ys : List (BitVec d)) (L : X → LeafPay d v w c m),
      swapLeafs h ns ys (sumLeaf xs L) = sumLeaf xs (fun i => swapLeafs h ns ys (L i))
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | n :: ns, y :: ys, L => by
    funext e s air lost g st hist
    show sealLeaf h n (padOr (heldKey n st) ^^^ y) (swapLeafs h ns ys (sumLeaf xs L))
        e s air lost g st hist =
      mass xs (fun i => sealLeaf h n (padOr (heldKey n st) ^^^ y) (swapLeafs h ns ys (L i))
        e s air lost g st hist)
    rw [swapLeafs_sum xs h ns ys L, sealLeaf_sum]
    rfl

/-- Passing the rest of the strategy together with the issuing commutes with the sum of
continuations. -/
theorem afters_sum {X : Type} (xs : List X) :
    ∀ (ns : List Nat) (j : Nat) (C : X → Cont K d v w c m),
      afters ns j (sumCont xs C) = sumCont xs (fun i => afters ns j (C i))
  | [], _, _ => rfl
  | n :: ns, j, C => by
    show after n j (afters ns (j + 1) (sumCont xs C)) =
      sumCont xs (fun i => after n j (afters ns (j + 1) (C i)))
    rw [afters_sum xs ns (j + 1) C]
    rfl

/-- The ideal world with a numeric payoff is the sum of `N` ideal worlds with checks. The payoff
after a stop is then the sum of `N` continuations, one for each layer. -/
theorem swap_layers (keys : List K) (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (ns : List Nat)
    (ys : List (BitVec d)) (j : Nat) (Φ : List (Event d v w c m) → Nat) (N : Nat)
    (hΦ : ∀ ℓ, Φ ℓ ≤ N) (C : Nat → Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) :
    stageSum keys hash h codes (swapLeafs h ns ys (payLeaf Φ))
        (afters ns j (sumCont (List.range N) C)) p P =
      mass (List.range N) (fun i =>
        swapSum keys hash h codes ns ys 1 (fun ℓ => decide (i < Φ ℓ)) (afters ns j (C i))
          p P) := by
  unfold stageSum swapSum
  rw [layer_cake Φ N hΦ, swapLeafs_sum, afters_sum]
  refine Eq.trans ?_ (mass_swap keys (List.range N) _)
  refine mass_congr _ (fun k => ?_)
  refine Eq.trans ?_ (cellsSum_mass _ (List.range N) _ _)
  refine cellsSum_congr _ _ (fun pool => ?_)
  exact (veilG_mass (List.range N) hash h codes _ _ k P _ _ _ _ _ _ _ _ _).symm

end Layers

/-! ## Two stages -/

section Counts

variable {K KD : Type} {d v w c m : Nat}

/-- The count of the real world of the two-stage game. The first stage is a game with reading in
flight on the stream `codes` with zero blocks appended; in each leaf the strategy tells the
sender to seal them with the pieces `ns`, so that the pad parts of these pieces stand in the
log. The second stage is a number `Φ` of this log, not exceeding `N`: how many variants of
its own randomness give the answer "yes". After a stop of the first stage the count is given to
the sum of `N` continuations `C kd i`. -/
def realCount (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (ns : List Nat) (j : Nat) (Φ : List (Event d v w c m) → Nat) (N : Nat)
    (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) :
    Nat :=
  mass dkeys (fun kd => stageSum keys hash (dhash kd) (codes ++ zeros d ns.length) (payLeaf Φ)
    (sumCont (List.range N) (C kd)) p (thenSends ns j P))

/-- The count of the ideal world of the two-stage game: the sum over all tuples of strings `ys`
of the counts of the game on the stream `codes`, in whose leaves the strings `ys` enter the
log instead of the pad parts of the pieces `ns` (`Supply.swapLeafs`: a string enters the
log if the sender has the piece and it is unused), and the payoff is the same number `Φ` of
the log. After a stop the count is given to the sum of `N` continuations `C kd i`, to which
the rest of the strategy is passed together with the issuing (`Supply.afters`). -/
def idealCount (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (ns : List Nat) (j : Nat) (Φ : List (Event d v w c m) → Nat) (N : Nat)
    (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) :
    Nat :=
  cellsSum (fun _ : Nat => words d) ns (fun ys => mass dkeys (fun kd =>
    stageSum keys hash (dhash kd) codes (swapLeafs (dhash kd) ns ys (payLeaf Φ))
      (afters ns j (sumCont (List.range N) (C kd))) p P))

/-- The real world of two stages, by layers. -/
theorem realCount_layers (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (ns : List Nat) (j : Nat) (Φ : List (Event d v w c m) → Nat) (N : Nat)
    (hΦ : ∀ ℓ, Φ ℓ ≤ N) (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) :
    realCount dkeys dhash keys hash codes ns j Φ N C p P =
      mass (List.range N) (fun i => mass dkeys (fun kd =>
        carrySum keys hash (dhash kd) (codes ++ zeros d ns.length) 1
          (fun ℓ => decide (i < Φ ℓ)) (C kd i) p (thenSends ns j P))) := by
  unfold realCount
  refine (mass_congr _ (fun kd => stage_layers keys hash (dhash kd) _ Φ N hΦ (C kd) p _)).trans ?_
  exact mass_swap dkeys (List.range N) _

/-- The ideal world of two stages, by layers. -/
theorem idealCount_layers (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (codes : List (BitVec d))
    (ns : List Nat) (j : Nat) (Φ : List (Event d v w c m) → Nat) (N : Nat)
    (hΦ : ∀ ℓ, Φ ℓ ≤ N) (C : KD → Nat → Cont K d v w c m) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) :
    idealCount dkeys dhash keys hash codes ns j Φ N C p P =
      mass (List.range N) (fun i => cellsSum (fun _ : Nat => words d) ns (fun ys =>
        mass dkeys (fun kd => swapSum keys hash (dhash kd) codes ns ys 1
          (fun ℓ => decide (i < Φ ℓ)) (afters ns j (C kd i)) p P))) := by
  unfold idealCount
  refine (cellsSum_congr _ _ (fun ys =>
    (mass_congr _ (fun kd =>
      swap_layers keys hash (dhash kd) codes ns ys j Φ N hΦ (C kd) p P)).trans
      (mass_swap dkeys (List.range N) _))).trans ?_
  exact cellsSum_mass _ (List.range N) ns _

/-- Adding two-sided estimates over a list. -/
theorem sum_pair {X : Type} (xs : List X) (c E : Nat) (A B : X → Nat)
    (h : ∀ x, c * A x ≤ c * B x + E ∧ c * B x ≤ c * A x + E) :
    c * mass xs A ≤ c * mass xs B + xs.length * E ∧
      c * mass xs B ≤ c * mass xs A + xs.length * E := by
  have ea : mass xs (fun x => c * A x) = c * mass xs A := mass_scale_left xs A c
  have eb : mass xs (fun x => c * B x) = c * mass xs B := mass_scale_left xs B c
  constructor
  · have h1 := mass_mono xs (fun x => (h x).1)
    rw [ea, mass_add xs (fun x => c * B x) (fun _ => E), eb, mass_const xs E] at h1
    exact h1
  · have h2 := mass_mono xs (fun x => (h x).2)
    rw [eb, mass_add xs (fun x => c * A x) (fun _ => E), ea, mass_const xs E] at h2
    exact h2

end Counts

section Profile

variable {s w m : Nat}

/-- `Supply.toeplitz_many` for two streams of the same length: the real world on the stream
`codes0` with zero blocks appended, the ideal world on the stream `codes1`. The conditions are
the same: in each sending the strategy reads at most `m` channels out of `m + 1` and does not
request blocks with indices from `codes1.length` on; the continuations are bounded. -/
theorem toeplitz_many2 (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (ns : List Nat) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes1.length P)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
    2^(w+1) * ((2^(8 * (s+1)))^ns.length * mass (pubDataKeys s (w+1)) (fun kd =>
        carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes0 ++ zeros (8 * (s+1)) ns.length) M T (C0 kd) p
          (thenSends ns codes1.length P))) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns (fun ys =>
          mass (pubDataKeys s (w+1)) (fun kd =>
            swapSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
              codes1 ns ys M T (afters ns codes1.length (C1 kd)) p P)) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^ns.length *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) ∧
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) ns (fun ys =>
        mass (pubDataKeys s (w+1)) (fun kd =>
          swapSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes1 ns ys M T (afters ns codes1.length (C1 kd)) p P)) ≤
      2^(w+1) * ((2^(8 * (s+1)))^ns.length * mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (codes0 ++ zeros (8 * (s+1)) ns.length) M T (C0 kd) p
            (thenSends ns codes1.length P))) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^ns.length *
          (M * ((pubDataKeys s (w+1)).length *
            ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) *
              (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))))) := by
  have each : ∀ xs : List (BitVec (8 * (s+1))), xs.length = ns.length → _ := fun xs hl =>
    toeplitz_carry (m := m) (codes0 ++ zeros (8 * (s+1)) ns.length) (codes1 ++ xs)
      (sameShape_of_length _ _ (by simp [zeros, hl, hlen])) p (thenSends ns codes1.length P)
      (thenSends_incomplete ns codes1.length P inc) T M C0 C1 b0 b1
  have key := cells_bounds (fun _ : Nat => words (8 * (s+1))) (2^(w+1)) _ _ ns _ each
  have ideal : cellsSum (fun _ : Nat => words (8 * (s+1))) ns (fun xs =>
        mass (pubDataKeys s (w+1)) (fun kd =>
          carrySum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            (codes1 ++ xs) M T (C1 kd) p (thenSends ns codes1.length P))) =
      cellsSum (fun _ : Nat => words (8 * (s+1))) ns (fun ys =>
        mass (pubDataKeys s (w+1)) (fun kd =>
          swapSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
            codes1 ns ys M T (afters ns codes1.length (C1 kd)) p P)) := by
    refine (cellsSum_mass _ _ ns _).trans ?_
    refine Eq.trans ?_ (cellsSum_mass _ _ ns _).symm
    exact mass_congr _ (fun kd => spares_average _ _ _ codes1 ns M T (C1 kd) p P sk)
  rw [texts_size, ideal,
    Nat.mul_left_comm ((2^(8 * (s+1)))^ns.length) (19 * r + 3 * q)] at key
  exact key

/-- The number of all variants of one game of the first stage: the data tag hash key, the round
hash key, the common masks and the randomness of `e` sendings. -/
def stageTotal (s w m p e : Nat) : Nat :=
  (pubDataKeys s (w+1)).length * ((pubKeys s (w+1) w (w+1)).length *
    (cellsSize (mconc (w+1)) (start p) *
      (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e))

/-- The first stage with a numeric payoff: the keys shown at the end against independent
strings. The Toeplitz profile with equal tag lengths. For any payoff `Φ` of the log not
exceeding `N`, the count of the real world on the stream `codes0` (`realCount`), multiplied by
`2^(w+1)` and by the number of tuples of strings, is at most the count of the ideal world on the
stream `codes1` of the same length (`idealCount`), multiplied by `2^(w+1)`, plus `(19r + 3q)`
multiplied by the number of tuples and by the number of all variants `N · stageTotal`; and
conversely. This is `toeplitz_many2` summed over the `N` layers of the payoff. The conditions are
as for `Supply.toeplitz_many`; the continuations after a stop are sums of `N` continuations, each
of which is bounded by one. -/
theorem toeplitz_stage (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (ns : List Nat) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes1.length P)
    (Φ : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Nat) (N : Nat) (hΦ : ∀ ℓ, Φ ℓ ≤ N)
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(w+1) * ((2^(8 * (s+1)))^ns.length *
        realCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
          (Toeplitz.hash (w+1)) codes0 ns codes1.length Φ N C0 p P) ≤
      2^(w+1) * idealCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 ns codes1.length Φ N C1 p P +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^ns.length * (N * stageTotal s w m p e)) ∧
    2^(w+1) * idealCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
        (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 ns codes1.length Φ N C1 p P ≤
      2^(w+1) * ((2^(8 * (s+1)))^ns.length *
          realCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
            (Toeplitz.hash (w+1)) codes0 ns codes1.length Φ N C0 p P) +
        (19 * r + 3 * q) * ((2^(8 * (s+1)))^ns.length * (N * stageTotal s w m p e)) := by
  have each := fun i : Nat =>
    toeplitz_many2 codes0 codes1 hlen ns p P inc sk (fun ℓ => decide (i < Φ ℓ)) 1
      (fun kd => C0 kd i) (fun kd => C1 kd i) (fun kd => b0 kd i) (fun kd => b1 kd i)
  have key := sum_pair (List.range N) (2^(w+1)) _ _ _ each
  rw [mass_scale_left, ← realCount_layers _ _ _ _ codes0 ns codes1.length Φ N hΦ C0 p P,
    ← idealCount_layers _ _ _ _ codes1 ns codes1.length Φ N hΦ C1 p P, List.length_range] at key
  have tot : N * ((19 * r + 3 * q) * ((2^(8 * (s+1)))^ns.length *
        (1 * ((pubDataKeys s (w+1)).length * ((pubKeys s (w+1) w (w+1)).length *
          (cellsSize (mconc (w+1)) (start p) *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)))))) =
      (19 * r + 3 * q) * ((2^(8 * (s+1)))^ns.length * (N * stageTotal s w m p e)) := by
    unfold stageTotal
    rw [Nat.one_mul]
    ac_rfl
  rw [tot] at key
  exact key

/-- Adding the estimates of two stages. Two pairs of worlds: the streams of the first stage
`codes0` and `codes1` of the same length, the payoffs of the second stage `Φ0` and `Φ1`. The
condition `second` is an estimate for the second stage on ideally issued keys: the counts of the
ideal world with the payoffs `Φ0` and `Φ1` on one and the same stream `codes1` differ by at most
`D`. Then the count of the real world with the stream `codes0` and the payoff `Φ0` is at most
the count of the real world with the stream `codes1` and the payoff `Φ1` plus `2 · (19r + 3q)`
multiplied by the number of all variants, plus `D` (all in the normalization of
`toeplitz_stage`). In fractions: the distinguishability of the two-stage game is at most
`2 · (19r + 3q) / 2^(w+1)` plus the distinguishability of the second stage on ideal keys.

What is not proved here. The condition `second` is a hypothesis of the theorem. To derive it for
the second session at least the following must be shown: that the second stage reads from the
log exactly the strings shown, that with a missing piece it does not start, that cutting the
secret from uniform strings is uniform, that the second session with such a secret has an
estimate of its own, and that the receiver's secret coincides with the sender's secret; this is
done in the module `Chain.lean` (`Chain.ideal_tilt`, `Chain.toeplitz_chain`). The second stage
depends on the first only through the log. The numbers of the pieces `ns` are named before the
game; the pieces are shown in the leaf. The converse inequality is obtained by swapping the
worlds under the condition `second` in the other direction. -/
theorem two_stage (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (ns : List Nat) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (sk : SkipsFrom codes1.length P)
    (Φ0 Φ1 : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Nat) (N : Nat)
    (h0 : ∀ ℓ, Φ0 ℓ ≤ N) (h1 : ∀ ℓ, Φ1 ℓ ≤ N)
    (R0 I0 I1 R1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (bR0 : ∀ kd i, Bounded 1 (R0 kd i)) (bI0 : ∀ kd i, Bounded 1 (I0 kd i))
    (bI1 : ∀ kd i, Bounded 1 (I1 kd i)) (bR1 : ∀ kd i, Bounded 1 (R1 kd i)) (D : Nat)
    (second : 2^(w+1) * idealCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 ns codes1.length Φ0 N I0 p P ≤
        2^(w+1) * idealCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1))
          (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) codes1 ns codes1.length Φ1 N I1 p P +
          D) :
    2^(w+1) * ((2^(8 * (s+1)))^ns.length *
        realCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
          (Toeplitz.hash (w+1)) codes0 ns codes1.length Φ0 N R0 p P) ≤
      2^(w+1) * ((2^(8 * (s+1)))^ns.length *
          realCount (pubDataKeys s (w+1)) (Toeplitz.hash (w+1)) (pubKeys s (w+1) w (w+1))
            (Toeplitz.hash (w+1)) codes1 ns codes1.length Φ1 N R1 p P) +
        (2 * ((19 * r + 3 * q) * ((2^(8 * (s+1)))^ns.length * (N * stageTotal s w m p e))) +
          D) := by
  have a := (toeplitz_stage codes0 codes1 hlen ns p P inc sk Φ0 N h0 R0 I0 bR0 bI0).1
  have b := (toeplitz_stage codes1 codes1 rfl ns p P inc sk Φ1 N h1 R1 I1 bR1 bI1).2
  omega

end Profile

/-! ## Checking the definitions at small parameters -/

section Small

/-- The second stage of the example: how many of the two first parts shown equal one. -/
def ones : List (Data.Event 1 0 0 1 0) → Nat
  | .inr (.sent _ p2) :: .inr (.sent _ p1) :: _ => p1.1.toNat + p2.1.toNat
  | _ => 0

/-- The real world of the example: two honest attempts, the pieces 0 and 1 are shown. -/
def real2 : Nat :=
  realCount [()] (fun (_ : Unit) (_ : BitVec 1) => (0 : BitVec 0)) [()]
    (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (0 + 0))) => (0 : BitVec 0)) [] [0, 1] 0 ones 2
    (fun _ _ => mute) 1 twoRounds

/-- The ideal world of the example: a sum over four tuples of strings. -/
def ideal2 : Nat :=
  idealCount [()] (fun (_ : Unit) (_ : BitVec 1) => (0 : BitVec 0)) [()]
    (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (0 + 0))) => (0 : BitVec 0)) [] [0, 1] 0 ones 2
    (fun _ _ => mute) 1 twoRounds

end Small

section SmallCounts

/-- The definitions of two stages are nonempty. The small parameters are as in
`Supply.many_counts`: the block and the confirmation string of one bit each, tags of length zero,
constant hashes, two honest attempts, 16 variants. The second stage counts how many of the two
first parts shown equal one; `N = 2`. The real world: the sum over variants is 16 (each pad part
equals one in half of the variants). The ideal world: the sum over four tuples of strings is 64.
The fractions coincide: `4 · 16 = 64`. The theorems of the module do not apply to the example:
they are stated for the Toeplitz profile with blocks of a whole number of bytes. -/
theorem stage_counts : real2 = 16 ∧ ideal2 = 64 := by
  decide +kernel

end SmallCounts

end Stage
end Retry
