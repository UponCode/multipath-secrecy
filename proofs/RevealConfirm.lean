import Reveal
import TotalBounds

set_option autoImplicit false

/-!
# Using the key during the session when Bob's answer is under the adversary's control

`Reveal.lean` allows the outputs of rounds to be used before the end of the session, but there
Bob's answer reaches Alice unaltered. Here the same is done for the session with confirmation
from `Confirmation.lean`: the adversary substitutes Bob's answer arbitrarily, and after Alice
stops it conducts the rounds with Bob itself.

The experiment is written as a tree (`CExp`). A node is a round: the adversary's attack, a
verdict for the case of Bob's refusal, and a continuation that is given the observation of the
round, Alice's output (if she accepted the round) and Bob's output. The check, the adversary's
strategy and any use of the outputs are merged into one tree.

## What is proved

* `expW_eq`, `expIdealW_eq`: a reduction: for given confirmation randomness, the experiment over
  the session with confirmation equals the experiment `Reveal.Exp` over a session of the earlier
  model.
* `exp_upper`, `exp_lower`: the verdict "yes" in the real world and in the comparison world
  differs by at most `KeyGrowth.slack`, that is, by `4r · (1 / 2^(g+w) + 1 / 2^w)` in fractions.
* `exp_false_ack_bound`, `exp_false_ack_sum`: Alice continues after a round rejected by Bob no
  more often than `1 / 2^c`, also when the outputs are used during the session.
* `expW_withAck_le`: the verdict "false acknowledgment or the earlier verdict" is reached no more
  often than the sum.
* `expW_le`: normalization.

## Assumptions

What is assumed and where it is recorded:
* Everything that `Confirmation.lean` assumes: the shared secret (hash key and first mask),
  Alice's private randomness, a packet is replaced only as a whole, Bob stops at the first
  refusal; the adversary shifts or replaces the packet of the confirmation string as a whole;
  it replaces Bob's answer with any string or does not deliver it; after Alice stops, it assigns
  Bob's packets and tag itself.
* The continuation receives the outputs of the round, but not the mask of the next round and not
  the hash key.
* If Bob rejected a round, the experiment ends with the verdict `stop`. Whether Alice continued
  is then visible in the observation: the verdict can take this into account.
* In the comparison world the parties have one and the same independent uniform output; if Alice
  stopped and Bob accepted the round, his extra output is also uniform and independent.

## What is not here

The data themselves: the experiment tree for data is built in `Interleave.lean`.
-/

namespace Confirm

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped)
open Counting
open AuthRound (Edit deliver ExactXU bitHash matrix_exact_xu untouched)
open KeyGrowth (outOf padOf roundSize slack)
open Reveal (Exp realX idealX realSumX idealSumX)

/-! ## The experiment tree -/

/-- An experiment over a session with confirmation of `r` rounds. A node specifies the
adversary's attack on the round, the verdict `stop` for the case that Bob rejected the round,
and the continuation `next`. The continuation is given the adversary's observation, Alice's
output in this round (`none` if she stopped) and Bob's output. A leaf holds a verdict. -/
inductive CExp (g w c m : Nat) : Nat → Type where
  | leaf (verdict : Bool) : CExp g w c m 0
  | round {r : Nat} (attack : CAttack (g + w) c m w) (stop : CView (g + w) c m w → Bool)
      (next : CView (g + w) c m w → Option (BitVec g) → BitVec g → CExp g w c m r) :
      CExp g w c m (r+1)

/-- In each round the adversary reads at most `m` channels out of `m + 1`. -/
def CExp.Incomplete {g w c m : Nat} : {r : Nat} → CExp g w c m r → Prop
  | _, .leaf _ => True
  | _, .round attack _ next => tapped attack.taps ≤ m ∧ ∀ v a b, (next v a b).Incomplete

/-- The same experiment in which a false acknowledgment itself yields the verdict "yes": if Bob
rejected the round and Alice continued, the experiment counts as successful. -/
def CExp.withAck {g w c m : Nat} : {r : Nat} → CExp g w c m r → CExp g w c m r
  | _, .leaf b => .leaf b
  | _, .round attack stop next =>
    .round attack (fun v => falseAckView v || stop v) (fun v a b => (next v a b).withAck)

theorem CExp.withAck_incomplete {g w c m : Nat} : ∀ {r : Nat} (plan : CExp g w c m r),
    plan.Incomplete → plan.withAck.Incomplete
  | _, .leaf _, _ => trivial
  | _, .round _ _ next, inc =>
    ⟨inc.1, fun v a b => CExp.withAck_incomplete (next v a b) (inc.2 v a b)⟩

section Counters

variable {K : Type} {g w c m : Nat}

/-- Solo rounds in the real world. Alice has stopped; if the adversary's tag agrees with Bob's
mask, Bob accepts the round, and the continuation receives the output of the key assigned to
him; otherwise Bob stops, and the experiment ends with the verdict `stop`. For uniform
normalization each solo round is counted as `roundSize` variants. -/
def expSoloW (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Tape (Coin c m) r → CExp g w c m r → K → BitVec w → Nat
  | _, .nil, .leaf b, _, _ => if b then 1 else 0
  | r+1, .cons _ ρs, .round A stop next, k, padB =>
    if soloAccepts hash A k padB then
      roundSize (g + w) m *
        expSoloW hash ρs (next (soloView A true) none (outOf (soloKey A))) k
          (padOf (soloKey A))
    else
      (if stop (soloView A false) then 1 else 0) * (roundSize (g + w) m)^(r+1)

/-- The real world of the experiment over a session with confirmation. The confirmation
randomness `ρ` is given for the whole session; Alice's private randomness for the keys is
enumerated. In a round there are three outcomes. Bob accepted and Alice continued: the
continuation receives the outputs of both parties. Bob accepted and Alice stopped: the
continuation receives only Bob's output, and solo rounds follow. Bob rejected: the experiment
ends with the verdict `stop`. -/
def expW (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Tape (Coin c m) r → CExp g w c m r → K → BitVec w → BitVec w → Nat
  | _, .nil, .leaf b, _, _, _ => if b then 1 else 0
  | r+1, .cons ρ ρs, .round A stop next, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks then
        if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
          expW hash ρs
            (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
              (some (outOf key))
              (outOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))) k
            (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
        else
          expSoloW hash ρs
            (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) none
              (outOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))) k
            (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
      else
        (if stop (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
          then 1 else 0) * (roundSize (g + w) m)^r

/-- Solo rounds in the comparison world: instead of the output of the accepted round, the
continuation receives an independent uniform output. -/
def expSoloIdealW (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Tape (Coin c m) r → CExp g w c m r → K → BitVec w → Nat
  | _, .nil, .leaf b, _, _ => if b then 1 else 0
  | r+1, .cons _ ρs, .round A stop next, k, padB =>
    if soloAccepts hash A k padB then
      roundSize (g + w) m * mass (words g) fun u =>
        expSoloIdealW hash ρs (next (soloView A true) none u) k (padOf (soloKey A))
    else
      (if stop (soloView A false) then 1 else 0) * (roundSize (g + w) m * 2^g)^(r+1)

/-- The comparison world. The observations are generated as in the real world, but the
continuation receives one and the same independent uniform output for both parties; if Alice
stopped, Bob's extra output is also uniform and independent. -/
def expIdealW (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Tape (Coin c m) r → CExp g w c m r → K → BitVec w → BitVec w → Nat
  | _, .nil, .leaf b, _, _, _ => if b then 1 else 0
  | r+1, .cons ρ ρs, .round A stop next, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks then
        if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
          mass (words g) fun u =>
            expIdealW hash ρs
              (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                (some u) u) k
              (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
        else
          mass (words g) fun u =>
            expSoloIdealW hash ρs
              (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) none
                u) k
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
      else
        (if stop (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
          then 1 else 0) * (2^g * (roundSize (g + w) m * 2^g)^r)

/-- The number of variants in which Alice continued the session after a round that Bob
rejected. After such a round all continuations are counted. The verdicts of the tree are not
used here: only the attacks matter, and how the continuation depends on the observations and
outputs. -/
def expAckW (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Tape (Coin c m) r → CExp g w c m r → K → BitVec w → BitVec w → Nat
  | _, .nil, .leaf _, _, _, _ => 0
  | r+1, .cons ρ ρs, .round A _ next, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks then
        if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
          expAckW hash ρs
            (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
              (some (outOf key))
              (outOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))) k
            (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
        else 0
      else
        if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
          (roundSize (g + w) m)^r
        else 0

/-- The real world with uniform confirmation randomness, hash key and initial mask common to
the parties. The total number of variants is `(coins.length · roundSize)^r · keys.length · 2^w`. -/
def expSum (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) : Nat :=
  mass (tapes (coins c m) r) fun ρ => mass keys fun k => mass (words w) fun pad =>
    expW hash ρ plan k pad pad

/-- The comparison world with the same uniform choices. -/
def expIdealSum (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) : Nat :=
  mass (tapes (coins c m) r) fun ρ => mass keys fun k => mass (words w) fun pad =>
    expIdealW hash ρ plan k pad pad

/-- The count of false acknowledgments with the same uniform choices. -/
def expAckSum (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) : Nat :=
  mass (tapes (coins c m) r) fun ρ => mass keys fun k => mass (words w) fun pad =>
    expAckW hash ρ plan k pad pad

end Counters

/-! ## Reduction to the experiment over a session of the earlier model -/

section Reduction

variable {K : Type} {g w c m : Nat}

private theorem round_count (L m : Nat) :
    (words L).length * (tapes (words L) m).length = roundSize L m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

/-- An experiment of the earlier model that repeats the solo rounds: the adversary reads
nothing, replaces all of Alice's packets with its own and substitutes its own tag. Alice's
output in such a round is not passed to the continuation. -/
def toSoloExp : {r : Nat} → Tape (Coin c m) r → CExp g w c m r → Exp g w m r
  | _, .nil, .leaf b => .leaf b
  | _, .cons _ ρs, .round A stop next =>
    .round A.toSolo (fun _ => stop (soloView A false))
      (fun _ _ ob => toSoloExp ρs (next (soloView A true) none ob))

/-- An experiment of the earlier model that repeats the experiment over the session with
confirmation for given confirmation randomness. While Alice continues, the round is attacked in
the same way. After she stops, the remaining rounds are solo. -/
def toExp : {r : Nat} → Tape (Coin c m) r → CExp g w c m r → Exp g w m r
  | _, .nil, .leaf b => .leaf b
  | _, .cons ρ ρs, .round A stop next =>
    .round (A.toOld ρ) (fun v => stop (lift A ρ v))
      (fun v oa ob =>
        if aliceOk A ρ v then toExp ρs (next (lift A ρ v) (some oa) ob)
        else toSoloExp ρs (next (lift A ρ v) none ob))

theorem toSoloExp_incomplete : ∀ {r : Nat} (ρs : Tape (Coin c m) r) (plan : CExp g w c m r),
    (toSoloExp ρs plan).Incomplete
  | _, .nil, .leaf _ => trivial
  | _, .cons _ ρs, .round A _ next =>
    ⟨by
      show tapped (noTaps (m+1)) ≤ m
      rw [tapped_noTaps]
      exact Nat.zero_le m,
    fun _ _ _ => toSoloExp_incomplete ρs _⟩

/-- If in the experiment over the session with confirmation the adversary in each round reads
not all channels, the same holds for the experiment of the earlier model that repeats it. -/
theorem toExp_incomplete : ∀ {r : Nat} (ρs : Tape (Coin c m) r) (plan : CExp g w c m r),
    plan.Incomplete → (toExp ρs plan).Incomplete
  | _, .nil, .leaf _, _ => trivial
  | _, .cons ρ ρs, .round A _ next, h =>
    ⟨h.1, fun v oa ob => by
      show (if aliceOk A ρ v = true then toExp ρs (next (lift A ρ v) (some oa) ob)
        else toSoloExp ρs (next (lift A ρ v) none ob)).Incomplete
      split
      · exact toExp_incomplete ρs _ (h.2 _ _ _)
      · exact toSoloExp_incomplete ρs _⟩

private theorem solo_real (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) :
    ∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
      realX hash (toSoloExp ρs plan) k padA padB = expSoloW hash ρs plan k padB := by
  induction plan with
  | leaf b =>
    intro ρs k padA padB
    cases ρs
    rfl
  | @round r A stop next ih =>
    intro ρs k padA padB
    cases ρs with
    | cons ρ ρs =>
      rw [toSoloExp, realX, expSoloW]
      by_cases acc : soloAccepts hash A k padB = true
      · rw [ite_eq_left acc]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
            expSoloW hash ρs (next (soloView A true) none (outOf (soloKey A))) k
              (padOf (soloKey A)))) _
          (fun key => mass_congr (g := fun _ =>
            expSoloW hash ρs (next (soloView A true) none (outOf (soloKey A))) k
              (padOf (soloKey A))) _ (fun masks => ?_))) ?_
        · have ans : KeyGrowth.answer hash A.toSolo k padA padB key masks = true :=
            (solo_answer hash A k padA padB key masks).trans acc
          rw [ite_eq_left ans, solo_bobKey]
          exact ih _ _ _ ρs k _ _
        · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count]
      · rw [ite_eq_right acc]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
            (if stop (soloView A false) = true then 1 else 0) * (roundSize (g + w) m)^r)) _
          (fun key => mass_congr (g := fun _ =>
            (if stop (soloView A false) = true then 1 else 0) * (roundSize (g + w) m)^r) _
            (fun masks => ?_))) ?_
        · have ans : ¬ (KeyGrowth.answer hash A.toSolo k padA padB key masks = true) := by
            rw [solo_answer]
            exact acc
          rw [ite_eq_right ans]
        · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ]
          ac_rfl

private theorem solo_ideal (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) :
    ∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
      idealX hash (toSoloExp ρs plan) k padA padB = expSoloIdealW hash ρs plan k padB := by
  induction plan with
  | leaf b =>
    intro ρs k padA padB
    cases ρs
    rfl
  | @round r A stop next ih =>
    intro ρs k padA padB
    cases ρs with
    | cons ρ ρs =>
      rw [toSoloExp, idealX, expSoloIdealW]
      by_cases acc : soloAccepts hash A k padB = true
      · rw [ite_eq_left acc]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
            mass (words g) (fun u =>
              expSoloIdealW hash ρs (next (soloView A true) none u) k (padOf (soloKey A))))) _
          (fun key => mass_congr (g := fun _ => mass (words g) (fun u =>
            expSoloIdealW hash ρs (next (soloView A true) none u) k (padOf (soloKey A)))) _
            (fun masks => ?_))) ?_
        · have ans : KeyGrowth.answer hash A.toSolo k padA padB key masks = true :=
            (solo_answer hash A k padA padB key masks).trans acc
          rw [ite_eq_left ans, solo_bobKey]
          exact mass_congr _ (fun u => ih _ _ _ ρs k _ _)
        · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count]
      · rw [ite_eq_right acc]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
            (if stop (soloView A false) = true then 1 else 0) *
              (2^g * (roundSize (g + w) m * 2^g)^r))) _
          (fun key => mass_congr (g := fun _ =>
            (if stop (soloView A false) = true then 1 else 0) *
              (2^g * (roundSize (g + w) m * 2^g)^r)) _ (fun masks => ?_))) ?_
        · have ans : ¬ (KeyGrowth.answer hash A.toSolo k padA padB key masks = true) := by
            rw [solo_answer]
            exact acc
          rw [ite_eq_right ans]
        · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ]
          ac_rfl

/-- Reduction in the real world: for any given confirmation randomness, the count of the
experiment over the session with confirmation equals the count `Reveal.realX` for the repeating
experiment `toExp`. -/
theorem expW_eq (hash : K → BitVec (g + w) → BitVec w) {r : Nat} (plan : CExp g w c m r) :
    ∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
      expW hash ρs plan k padA padB = realX hash (toExp ρs plan) k padA padB := by
  induction plan with
  | leaf b =>
    intro ρs k padA padB
    cases ρs
    rfl
  | @round r A stop next ih =>
    intro ρs k padA padB
    cases ρs with
    | cons ρ ρs =>
      rw [toExp, realX, expW]
      apply mass_congr
      intro key
      apply mass_congr
      intro masks
      by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
      · rw [ite_eq_left ans, ite_eq_left ans]
        by_cases ok :
            aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        · rw [ite_eq_left ok, ite_eq_left ok]
          exact ih _ _ _ ρs k _ _
        · rw [ite_eq_right ok, ite_eq_right ok]
          exact (solo_real hash _ ρs k _ _).symm
      · rw [ite_eq_right ans, ite_eq_right ans]

/-- Reduction in the comparison world. -/
theorem expIdealW_eq (hash : K → BitVec (g + w) → BitVec w) {r : Nat} (plan : CExp g w c m r) :
    ∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
      expIdealW hash ρs plan k padA padB = idealX hash (toExp ρs plan) k padA padB := by
  induction plan with
  | leaf b =>
    intro ρs k padA padB
    cases ρs
    rfl
  | @round r A stop next ih =>
    intro ρs k padA padB
    cases ρs with
    | cons ρ ρs =>
      rw [toExp, idealX, expIdealW]
      apply mass_congr
      intro key
      apply mass_congr
      intro masks
      by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
      · rw [ite_eq_left ans, ite_eq_left ans]
        by_cases ok :
            aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        · rw [ite_eq_left ok]
          apply mass_congr
          intro u
          rw [ite_eq_left ok]
          exact ih _ _ _ ρs k _ _
        · rw [ite_eq_right ok]
          apply mass_congr
          intro u
          rw [ite_eq_right ok]
          exact (solo_ideal hash _ ρs k _ _).symm
      · rw [ite_eq_right ans, ite_eq_right ans]

/-- Normalization: in the real world, for any confirmation randomness, there are at most
`roundSize^r` variants. -/
theorem expW_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat} (plan : CExp g w c m r)
    (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w) :
    expW hash ρs plan k padA padB ≤ (roundSize (g + w) m)^r := by
  rw [expW_eq]
  exact Nat.le.intro (Reveal.realX_compl hash (toExp ρs plan) k padA padB)

/-- Normalization of the comparison world: there are at most `(roundSize · 2^g)^r` variants. -/
theorem expIdealW_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat} (plan : CExp g w c m r)
    (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w) :
    expIdealW hash ρs plan k padA padB ≤ (roundSize (g + w) m * 2^g)^r := by
  rw [expIdealW_eq]
  exact Nat.le.intro (Reveal.idealX_compl hash (toExp ρs plan) k padA padB)

/-- Normalization of solo rounds in the comparison world. -/
theorem expSoloIdealW_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w) :
    expSoloIdealW hash ρs plan k padB ≤ (roundSize (g + w) m * 2^g)^r := by
  rw [← solo_ideal hash plan ρs k padB padB]
  exact Nat.le.intro (Reveal.idealX_compl hash (toSoloExp ρs plan) k padB padB)

/-- Normalization of solo rounds in the real world. -/
theorem expSoloW_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w) :
    expSoloW hash ρs plan k padB ≤ (roundSize (g + w) m)^r := by
  rw [← solo_real hash plan ρs k padB padB]
  exact Nat.le.intro (Reveal.realX_compl hash (toSoloExp ρs plan) k padB padB)

end Reduction

/-! ## Indistinguishability -/

section Bounds

variable {K : Type} {g w c m : Nat}

private theorem sum_affine {X : Type} (xs : List X) (a b c : Nat) (F G : X → Nat)
    (h : ∀ x, a * F x ≤ b * G x + c) : a * mass xs F ≤ b * mass xs G + xs.length * c := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs c, ← mass_add]
  exact mass_mono xs h

/-- Using the key during the session when the adversary substitutes Bob's answer: an upper
bound. The model is the same as in `confirm_agreed_key_upper`, but the continuation of the
experiment after each accepted round depends on the parties' outputs arbitrarily. The verdict
"yes" is reached in the real world no more often than in the comparison world, up to the
tolerance `KeyGrowth.slack`: in fractions this is `4r · (1 / 2^(g+w) + 1 / 2^w)`. The
comparison world: the parties have one and the same independent uniform output, and Bob's extra
outputs are also uniform and independent. The total number of variants is
`coins.length^r · keys.length · 2^w · roundSize^r` on the left and `(2^g)^r` times more on the
right. -/
theorem exp_upper {share : Nat} {keys : List K} {hash : K → BitVec (g + w) → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat} (plan : CExp g w c m r)
    (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * (2^g)^r * expSum keys hash plan ≤
      (keys.length * 2^(g + w))^r * expIdealSum keys hash plan +
        ((coins c m).length)^r * slack keys share g w m r := by
  have point : ∀ ρ : Tape (Coin c m) r,
      (keys.length * 2^(g + w))^r * (2^g)^r *
          (mass keys fun k => mass (words w) fun pad => expW hash ρ plan k pad pad) ≤
        (keys.length * 2^(g + w))^r *
          (mass keys fun k => mass (words w) fun pad => expIdealW hash ρ plan k pad pad) +
          slack keys share g w m r := by
    intro ρ
    have h := Reveal.reveal_upper xu (toExp ρ plan) (toExp_incomplete ρ plan incomplete)
    unfold Reveal.realSumX Reveal.idealSumX at h
    rw [mass_congr _ (fun k => mass_congr _ (fun pad => expW_eq hash plan ρ k pad pad)),
      mass_congr _ (fun k => mass_congr _ (fun pad => expIdealW_eq hash plan ρ k pad pad))]
    exact h
  have s := sum_affine (tapes (coins c m) r) _ _ _ _ _ point
  rw [WC.tapes_length] at s
  exact s

/-- The same in the other direction. Together with `exp_upper` this is indistinguishability in
both directions. -/
theorem exp_lower {share : Nat} {keys : List K} {hash : K → BitVec (g + w) → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat} (plan : CExp g w c m r)
    (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * expIdealSum keys hash plan ≤
      (keys.length * 2^(g + w))^r * (2^g)^r * expSum keys hash plan +
        ((coins c m).length)^r * slack keys share g w m r := by
  have point : ∀ ρ : Tape (Coin c m) r,
      (keys.length * 2^(g + w))^r *
          (mass keys fun k => mass (words w) fun pad => expIdealW hash ρ plan k pad pad) ≤
        (keys.length * 2^(g + w))^r * (2^g)^r *
          (mass keys fun k => mass (words w) fun pad => expW hash ρ plan k pad pad) +
          slack keys share g w m r := by
    intro ρ
    have h := Reveal.reveal_lower xu (toExp ρ plan) (toExp_incomplete ρ plan incomplete)
    unfold Reveal.realSumX Reveal.idealSumX at h
    rw [mass_congr _ (fun k => mass_congr _ (fun pad => expW_eq hash plan ρ k pad pad)),
      mass_congr _ (fun k => mass_congr _ (fun pad => expIdealW_eq hash plan ρ k pad pad))]
    exact h
  have s := sum_affine (tapes (coins c m) r) _ _ _ _ _ point
  rw [WC.tapes_length] at s
  exact s

end Bounds

/-! ## Authenticity of Bob's answer -/

section Ack

variable {K : Type} {g w c m : Nat}

private theorem round_count' (L m : Nat) :
    (words L).length * (tapes (words L) m).length = roundSize L m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

private theorem swap22 {A B C D : Type} (as : List A) (bs : List B) (cs : List C) (ds : List D)
    (f : A → B → C → D → Nat) :
    mass as (fun a => mass bs (fun b => mass cs (fun c => mass ds (fun d => f a b c d)))) =
      mass cs (fun c => mass ds (fun d => mass as (fun a => mass bs (fun b => f a b c d)))) := by
  calc mass as (fun a => mass bs (fun b => mass cs (fun c => mass ds (fun d => f a b c d))))
      = mass as (fun a => mass cs (fun c => mass bs (fun b => mass ds (fun d => f a b c d)))) :=
        mass_congr _ (fun a => mass_swap bs cs _)
    _ = mass cs (fun c => mass as (fun a => mass bs (fun b => mass ds (fun d => f a b c d)))) :=
        mass_swap as cs _
    _ = mass cs (fun c => mass as (fun a => mass ds (fun d => mass bs (fun b => f a b c d)))) :=
        mass_congr _ (fun c => mass_congr _ (fun a => mass_swap bs ds _))
    _ = _ := mass_congr _ (fun c => mass_swap as ds _)

private theorem sum_le_const {X : Type} (xs : List X) (c d : Nat) (F : X → Nat)
    (h : ∀ x, c * F x ≤ d) : c * mass xs F ≤ xs.length * d := by
  rw [← mass_scale_left, ← mass_const xs d]
  exact mass_mono xs h

private theorem swap_coins {X Y Z : Type} (xs : List X) (ys : List Y) (zs : List Z)
    (f : Z → X → Y → Nat) :
    mass xs (fun x => mass ys (fun y => mass zs (fun z => f z x y))) =
      mass zs (fun z => mass xs (fun x => mass ys (fun y => f z x y))) := by
  refine Eq.trans (mass_congr _ (fun x => mass_swap ys zs _)) ?_
  exact mass_swap xs zs _

private theorem mass_le_add {X : Type} (xs : List X) (f g₁ g₂ : X → Nat)
    (h : ∀ x, f x ≤ g₁ x + g₂ x) : mass xs f ≤ mass xs g₁ + mass xs g₂ := by
  rw [← mass_add]
  exact mass_mono xs h

private theorem or_stop_le (a b : Bool) (R : Nat) :
    (if (a || b) = true then 1 else 0) * R ≤
      (if a = true then R else 0) + (if b = true then 1 else 0) * R := by
  cases a <;> cases b <;> simp

/-- The contribution of one variant of a round to the count of false acknowledgments. -/
private def ackStep (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (A : CAttack (g + w) c m w)
    (next : CView (g + w) c m w → Option (BitVec g) → BitVec g → CExp g w c m r) (k : K)
    (padA padB : BitVec w) (ρ : Coin c m) (ρs : Tape (Coin c m) r) (key : BitVec (g + w))
    (masks : Tape (BitVec (g + w)) m) : Nat :=
  if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks then
    if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
      expAckW hash ρs
        (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
          (some (outOf key)) (outOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))) k
        (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
    else 0
  else
    if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
      (roundSize (g + w) m)^r
    else 0

private theorem expAckW_round (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (A : CAttack (g + w) c m w) (stop : CView (g + w) c m w → Bool)
    (next : CView (g + w) c m w → Option (BitVec g) → BitVec g → CExp g w c m r) (k : K)
    (padA padB : BitVec w) (ρ : Coin c m) (ρs : Tape (Coin c m) r) :
    expAckW hash (.cons ρ ρs) (.round A stop next) k padA padB =
      mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
        ackStep hash A next k padA padB ρ ρs key masks)) := rfl

/-- For one round, with given key and masks. Weight `1` goes to the variants of the
confirmation randomness in which Bob accepted the round, weight `2^c` to the variants in which
Bob rejected and Alice continued. The sum of the weights does not exceed the number of
variants. -/
private theorem weight_bound (hash : K → BitVec (g + w) → BitVec w) (A : CAttack (g + w) c m w)
    (closed : tapped A.taps ≤ m) (k : K) (padA padB : BitVec w) (key : BitVec (g + w))
    (masks : Tape (BitVec (g + w)) m) :
    mass (coins c m) (fun ρ =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
      else if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        then 2^c else 0) ≤ (coins c m).length := by
  let acc : Tape (Option (BitVec c)) (m+1) → Bool := fun o =>
    decide (tag (hash k) padB (combine (deliver
      (A.act (observe A.taps (split key masks)) o (tag (hash k) padA key)).1 (split key masks))) =
        (A.act (observe A.taps (split key masks)) o (tag (hash k) padA key)).2.2)
  let rej : Tape (Option (BitVec c)) (m+1) → Bool := fun o => !acc o
  let guess : Tape (Option (BitVec c)) (m+1) → Option (BitVec c) := fun o =>
    A.reply (observe A.taps (split key masks)) o (tag (hash k) padA key) none
  have pt : ∀ ρ : Coin c m,
      (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
        else if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
          then 2^c else 0) =
      (if rej (observe A.taps (split ρ.1 ρ.2)) = true then 0 else 1) +
        2^c * (if rej (observe A.taps (split ρ.1 ρ.2)) = true ∧
          guess (observe A.taps (split ρ.1 ρ.2)) = some ρ.1 then 1 else 0) := by
    intro ρ
    have ea : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks =
        acc (observe A.taps (split ρ.1 ρ.2)) := rfl
    by_cases h : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
    · have hr : rej (observe A.taps (split ρ.1 ρ.2)) = false := by
        show (!acc (observe A.taps (split ρ.1 ρ.2))) = false
        rw [← ea, h]
        rfl
      rw [ite_eq_left h]
      simp [hr]
    · have hf : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = false :=
        Bool.eq_false_iff.mpr h
      have hr : rej (observe A.taps (split ρ.1 ρ.2)) = true := by
        show (!acc (observe A.taps (split ρ.1 ρ.2))) = true
        rw [← ea, hf]
        rfl
      have bm : bobMsg A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) =
          none := by
        show (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
          then some _ else none) = none
        rw [ite_eq_right h]
      have eo : aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) =
          decide (guess (observe A.taps (split ρ.1 ρ.2)) = some ρ.1) := by
        show decide (A.reply _ _ _
          (bobMsg A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) = some ρ.1) = _
        rw [bm]
        rfl
      rw [ite_eq_right h, eo]
      by_cases hg : guess (observe A.taps (split ρ.1 ρ.2)) = some ρ.1
      · simp [hr, hg]
      · simp [hr, hg]
  rw [mass_congr _ pt, mass_add, mass_scale_left]
  have gb := guess_bound A.taps closed rej guess
  have whole : mass (coins c m) (fun ρ =>
        if rej (observe A.taps (split ρ.1 ρ.2)) = true then 0 else 1) +
      mass (coins c m) (fun ρ =>
        if rej (observe A.taps (split ρ.1 ρ.2)) = true then 1 else 0) = (coins c m).length := by
    rw [← mass_add]
    have one : ∀ ρ : Coin c m,
        (if rej (observe A.taps (split ρ.1 ρ.2)) = true then 0 else 1) +
          (if rej (observe A.taps (split ρ.1 ρ.2)) = true then 1 else 0) = 1 := by
      intro ρ
      split <;> rfl
    rw [mass_congr _ one, mass_const, Nat.mul_one]
  rw [← whole]
  exact Nat.add_le_add_left gb _

/-- Authenticity of Bob's answer when the outputs are used during the session. The adversary
substitutes Bob's answer arbitrarily and in each round reads at most `m` channels out of
`m + 1`; the continuation of the experiment depends on the parties' outputs arbitrarily. Then
the fraction of variants in which Alice at least once continued the session after a round
rejected by Bob is at most `1 / 2^c`, whatever the number of rounds. The bound holds for any
hash function, hash key and masks of the parties. -/
theorem exp_false_ack_bound (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) :
    plan.Incomplete → ∀ (k : K) (padA padB : BitVec w),
      2^c * mass (tapes (coins c m) r) (fun ρ => expAckW hash ρ plan k padA padB) ≤
        ((coins c m).length * roundSize (g + w) m)^r := by
  induction plan with
  | leaf b =>
    intro _ k padA padB
    rw [mass_tapes_zero, expAckW, Nat.mul_zero]
    exact Nat.zero_le _
  | @round r A stop next ih =>
    intro inc k padA padB
    obtain ⟨closed, incNext⟩ := inc
    rw [mass_tapes,
      mass_congr _ (fun ρ => mass_congr _ (fun ρs =>
        expAckW_round hash A stop next k padA padB ρ ρs)),
      swap22]
    have step : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        2^c * mass (coins c m) (fun ρ => mass (tapes (coins c m) r) (fun ρs =>
          ackStep hash A next k padA padB ρ ρs key masks)) ≤
        (coins c m).length * ((coins c m).length * roundSize (g + w) m)^r := by
      intro key masks
      have perρ : ∀ ρ : Coin c m,
          2^c * mass (tapes (coins c m) r) (fun ρs =>
            ackStep hash A next k padA padB ρ ρs key masks) ≤
          ((coins c m).length * roundSize (g + w) m)^r *
            (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
              else if aliceOk A ρ
                  (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
                then 2^c else 0) := by
        intro ρ
        by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
        · by_cases ok : aliceOk A ρ
              (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
          · have e : ∀ ρs : Tape (Coin c m) r,
                ackStep hash A next k padA padB ρ ρs key masks =
                  expAckW hash ρs
                    (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                      (some (outOf key))
                      (outOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)))
                    k (padOf key)
                    (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) := by
              intro ρs
              unfold ackStep
              rw [ite_eq_left ans, ite_eq_left ok]
            rw [mass_congr _ e, ite_eq_left ans, Nat.mul_one]
            exact ih _ _ _ (incNext _ _ _) k _ _
          · have e : ∀ ρs : Tape (Coin c m) r,
                ackStep hash A next k padA padB ρ ρs key masks = 0 := by
              intro ρs
              unfold ackStep
              rw [ite_eq_left ans, ite_eq_right ok]
            rw [mass_congr _ e, mass_const, Nat.mul_zero, Nat.mul_zero]
            exact Nat.zero_le _
        · by_cases ok : aliceOk A ρ
              (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
          · have e : ∀ ρs : Tape (Coin c m) r,
                ackStep hash A next k padA padB ρ ρs key masks = (roundSize (g + w) m)^r := by
              intro ρs
              unfold ackStep
              rw [ite_eq_right ans, ite_eq_left ok]
            rw [mass_congr _ e, mass_const, WC.tapes_length, ite_eq_right ans, ite_eq_left ok,
              Nat.mul_pow]
            exact Nat.le_of_eq (Nat.mul_comm _ _)
          · have e : ∀ ρs : Tape (Coin c m) r,
                ackStep hash A next k padA padB ρ ρs key masks = 0 := by
              intro ρs
              unfold ackStep
              rw [ite_eq_right ans, ite_eq_right ok]
            rw [mass_congr _ e, mass_const, Nat.mul_zero, Nat.mul_zero]
            exact Nat.zero_le _
      calc 2^c * mass (coins c m) (fun ρ => mass (tapes (coins c m) r) (fun ρs =>
              ackStep hash A next k padA padB ρ ρs key masks))
          = mass (coins c m) (fun ρ => 2^c * mass (tapes (coins c m) r) (fun ρs =>
              ackStep hash A next k padA padB ρ ρs key masks)) := (mass_scale_left _ _ _).symm
        _ ≤ mass (coins c m) (fun ρ => ((coins c m).length * roundSize (g + w) m)^r *
              (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
                else if aliceOk A ρ
                    (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
                  then 2^c else 0)) := mass_mono _ perρ
        _ = ((coins c m).length * roundSize (g + w) m)^r * mass (coins c m) (fun ρ =>
              (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
                else if aliceOk A ρ
                    (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
                  then 2^c else 0)) := mass_scale_left _ _ _
        _ ≤ ((coins c m).length * roundSize (g + w) m)^r * (coins c m).length :=
            Nat.mul_le_mul_left _ (weight_bound hash A closed k padA padB key masks)
        _ = _ := Nat.mul_comm _ _
    have total := sum_le_const (words (g + w)) (2^c) _ _ (fun key =>
      sum_le_const (tapes (words (g + w)) m) (2^c) _ _ (fun masks => step key masks))
    have size : (words (g + w)).length * ((tapes (words (g + w)) m).length *
        ((coins c m).length * ((coins c m).length * roundSize (g + w) m)^r)) =
        ((coins c m).length * roundSize (g + w) m)^(r+1) := by
      rw [Nat.pow_succ, ← round_count' (g + w) m]
      ac_rfl
    rw [size] at total
    exact total

/-- The same in the sum over the hash key and the initial mask: the fraction of variants with a
false acknowledgment is at most `1 / 2^c`. -/
theorem exp_false_ack_sum (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) (incomplete : plan.Incomplete) :
    2^c * expAckSum keys hash plan ≤
      keys.length * (2^w * ((coins c m).length * roundSize (g + w) m)^r) := by
  have per : ∀ (k : K) (pad : BitVec w),
      2^c * mass (tapes (coins c m) r) (fun ρ => expAckW hash ρ plan k pad pad) ≤
        ((coins c m).length * roundSize (g + w) m)^r :=
    fun k pad => exp_false_ack_bound hash plan incomplete k pad pad
  have summed : 2^c * mass keys (fun k => mass (words w) (fun pad =>
        mass (tapes (coins c m) r) (fun ρ => expAckW hash ρ plan k pad pad))) ≤
      keys.length * ((words w).length * ((coins c m).length * roundSize (g + w) m)^r) := by
    rw [← mass_scale_left, ← mass_const keys]
    apply mass_mono
    intro k
    rw [← mass_scale_left, ← mass_const (words w)]
    exact mass_mono _ (fun pad => per k pad)
  rw [WC.words_length] at summed
  have e : expAckSum keys hash plan = mass keys (fun k => mass (words w) (fun pad =>
      mass (tapes (coins c m) r) (fun ρ => expAckW hash ρ plan k pad pad))) :=
    (swap_coins keys (words w) (tapes (coins c m) r)
      (fun ρ k pad => expAckW hash ρ plan k pad pad)).symm
  rw [e]
  exact summed

/-- In solo rounds there is no false acknowledgment: the verdicts of `withAck` and of the
original experiment coincide there. -/
theorem expSoloW_withAck (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) :
    ∀ (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w),
      expSoloW hash ρs plan.withAck k padB = expSoloW hash ρs plan k padB := by
  induction plan with
  | leaf b =>
    intro ρs k padB
    rfl
  | @round r A stop next ih =>
    intro ρs k padB
    cases ρs with
    | cons ρ ρs =>
      show expSoloW hash (.cons ρ ρs) (.round A (fun v => falseAckView v || stop v)
        (fun v a b => (next v a b).withAck)) k padB = _
      rw [expSoloW, expSoloW]
      by_cases acc : soloAccepts hash A k padB = true
      · rw [ite_eq_left acc, ite_eq_left acc, ih]
      · rw [ite_eq_right acc, ite_eq_right acc, falseAckView_solo, Bool.false_or]

/-- The verdict "false acknowledgment or the earlier verdict" is reached no more often than the
false acknowledgment and the earlier verdict separately, taken together. -/
theorem expW_withAck_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) :
    ∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
      expW hash ρs plan.withAck k padA padB ≤
        expAckW hash ρs plan k padA padB + expW hash ρs plan k padA padB := by
  induction plan with
  | leaf b =>
    intro ρs k padA padB
    cases ρs
    exact Nat.le_add_left _ _
  | @round r A stop next ih =>
    intro ρs k padA padB
    cases ρs with
    | cons ρ ρs =>
      show expW hash (.cons ρ ρs) (.round A (fun v => falseAckView v || stop v)
        (fun v a b => (next v a b).withAck)) k padA padB ≤ _
      rw [expW, expAckW, expW]
      apply mass_le_add
      intro key
      apply mass_le_add
      intro masks
      by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
      · rw [ite_eq_left ans, ite_eq_left ans, ite_eq_left ans]
        by_cases ok :
            aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        · rw [ite_eq_left ok, ite_eq_left ok, ite_eq_left ok]
          exact ih _ _ _ ρs k _ _
        · rw [ite_eq_right ok, ite_eq_right ok, ite_eq_right ok, expSoloW_withAck,
            Nat.zero_add]
          exact Nat.le_refl _
      · have vno : (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks).2.2 = false :=
          Bool.eq_false_iff.mpr ans
        rw [ite_eq_right ans, ite_eq_right ans, ite_eq_right ans,
          falseAckView_reject A ρ _ vno]
        exact or_stop_le _ _ _

/-- The same for uniform confirmation randomness, hash key and initial mask. -/
theorem expSum_withAck_le (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CExp g w c m r) :
    expSum keys hash plan.withAck ≤ expAckSum keys hash plan + expSum keys hash plan := by
  unfold expSum expAckSum
  apply mass_le_add
  intro ρ
  apply mass_le_add
  intro k
  apply mass_le_add
  intro pad
  exact expW_withAck_le hash plan ρ k pad pad

end Ack

end Confirm
