import KeyGrowth

set_option autoImplicit false

/-!
# Pieces of the key can be used during the session

In `KeyGrowth.lean` and `KeyUse.lean` the adversary's strategy in the next round depends only on its
observations of the session, and the round outputs are handed to the check at the very end. So there
the key is used only after the whole session has run. Here this restriction is lifted at the session
level: the continuation of the experiment after each accepted round depends on the outputs of both
parties in that round in an arbitrary way.

The experiment is written as a tree (`Exp`). A node is a round: the adversary's attack, a verdict
for the case that Bob rejects, and a continuation that is given the round's observation, Alice's
output and Bob's output. A leaf is a verdict. The check, the adversary's strategy and any use of the
outputs are merged into one tree. A special case is a tree that reveals all outputs to the adversary
right after the round.

* `reveal_upper`, `reveal_lower`: the number of variants with verdict "yes" in the real world and in
  the comparison world differs by at most `KeyGrowth.slack`, that is, by
  `4r · (1 / 2^(g+w) + 1 / 2^w)` as a fraction. In the comparison world both parties have the same
  independent uniform output, and the continuation receives exactly that.
* `realX_compl`, `idealX_compl`, `realSumX_compl`, `idealSumX_compl`: normalization of the counts.
* `demoReveal`, `demoReveal_counts`: an example in which the attack of the second round is chosen by
  the output of the first.

What is assumed and where it is recorded:
* Everything that `KeyGrowth.growth_secrecy` assumes: the hash is an exact XOR-universal family; the
  hash key, the initial mask, and Alice's keys and masks are uniform and independent; in every round
  the adversary reads at most `m` of the `m + 1` channels (`Exp.Incomplete`); it shifts or replaces
  a packet only as a whole; both parties stop at the first rejection; Bob's reply reaches Alice
  unchanged.
* The continuation receives the round's outputs, but not the next round's mask and not the hash key.
  If the mask or the hash key is revealed to the adversary, the statement is false: it forges the
  next tag.
* After Bob's rejection the experiment ends with the verdict `stop`: there is no continuation.

What is not here. Substitution of Bob's reply: it is in `RevealConfirm.lean`. The data itself: the
experiment tree for data is built in `Interleave.lean`.
-/

namespace Reveal

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped)
open Counting
open AuthRound
open KeyGrowth (View answer sessView roundSize outOf padOf joinKey slack mass_split
  outOf_joinKey padOf_joinKey)

/-! ## The experiment tree -/

/-- An experiment over a session of `r` rounds. A node specifies the adversary's attack on the
round, the verdict `stop` for the case that Bob rejected the round, and the continuation `next`,
which is given the adversary's observation, Alice's output and Bob's output in this round. A leaf
holds a verdict. The continuation depends on the outputs in an arbitrary way: this is the use of the
key before the end of the session. -/
inductive Exp (g w m : Nat) : Nat → Type where
  | leaf (verdict : Bool) : Exp g w m 0
  | round {r : Nat} (attack : Attack (g + w) m w) (stop : View (g + w) m w → Bool)
      (next : View (g + w) m w → BitVec g → BitVec g → Exp g w m r) : Exp g w m (r+1)

/-- In every round the adversary reads at most `m` of the `m + 1` channels. -/
def Exp.Incomplete {g w m : Nat} : {r : Nat} → Exp g w m r → Prop
  | _, .leaf _ => True
  | _, .round attack _ next => tapped attack.taps ≤ m ∧ ∀ v a b, (next v a b).Incomplete

/-- The same experiment with the verdicts reversed. -/
def Exp.neg {g w m : Nat} : {r : Nat} → Exp g w m r → Exp g w m r
  | _, .leaf b => .leaf (!b)
  | _, .round attack stop next =>
    .round attack (fun v => !stop v) (fun v a b => (next v a b).neg)

theorem Exp.neg_incomplete {g w m : Nat} : ∀ {r : Nat} (plan : Exp g w m r),
    plan.Incomplete → plan.neg.Incomplete
  | _, .leaf _, _ => trivial
  | _, .round _ _ next, inc => ⟨inc.1, fun v a b => Exp.neg_incomplete (next v a b) (inc.2 v a b)⟩

section Counters

variable {K : Type} {g w m : Nat}

/-- Real world. The number of variants of Alice's private randomness over all rounds for which the
experiment ends with the verdict "yes". The hash key and the parties' masks are fixed. On the answer
"accepted" the continuation receives the round's observation and the outputs of both parties, and
the parties' masks are taken from the keys that Alice and Bob collected. On the answer "rejected"
the experiment ends with the verdict `stop`, and the count is multiplied by the number of unplayed
variants. -/
def realX (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Exp g w m r → K → BitVec w → BitVec w → Nat
  | _, .leaf b, _, _, _ => if b then 1 else 0
  | r+1, .round attack stop next, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if answer hash attack k padA padB key masks then
        realX hash (next (sessView hash attack k padA padB key masks) (outOf key)
            (outOf (bobKey hash attack k padA key masks))) k
          (padOf key) (padOf (bobKey hash attack k padA key masks))
      else
        (if stop (sessView hash attack k padA padB key masks) then 1 else 0) *
          (roundSize (g + w) m)^r

/-- Comparison world. The observations are generated as in the real world, but instead of the
outputs of an accepted round the continuation receives one and the same independent uniform output
for both parties: all its values are substituted. -/
def idealX (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Exp g w m r → K → BitVec w → BitVec w → Nat
  | _, .leaf b, _, _, _ => if b then 1 else 0
  | r+1, .round attack stop next, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if answer hash attack k padA padB key masks then
        mass (words g) fun u =>
          idealX hash (next (sessView hash attack k padA padB key masks) u u) k
            (padOf key) (padOf (bobKey hash attack k padA key masks))
      else
        (if stop (sessView hash attack k padA padB key masks) then 1 else 0) *
          (2^g * (roundSize (g + w) m * 2^g)^r)

/-- Real world with a uniform hash key and an initial mask shared by the parties. -/
def realSumX (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : Exp g w m r) : Nat :=
  mass keys fun k => mass (words w) fun pad => realX hash plan k pad pad

/-- Comparison world with the same uniform choices. -/
def idealSumX (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : Exp g w m r) : Nat :=
  mass keys fun k => mass (words w) fun pad => idealX hash plan k pad pad

end Counters

/-! ## Auxiliary lemmas -/

private theorem round_count (L m : Nat) :
    (words L).length * (tapes (words L) m).length = roundSize L m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

private theorem bit_compl (b : Bool) :
    (if b = true then (1 : Nat) else 0) + (if (!b) = true then 1 else 0) = 1 := by
  cases b <;> rfl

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

private theorem sum_bound' {X : Type} (xs : List X) (c e d : Nat) (F H : X → Nat)
    (h : ∀ x, c * F x ≤ e * H x + d) : c * mass xs F ≤ e * mass xs H + xs.length * d := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs d, ← mass_add]
  exact mass_mono xs h

section Totals

variable {K : Type} {g w m : Nat}

/-- In the real world the verdicts "yes" and "no" together give all `roundSize^r` variants. -/
theorem realX_compl (hash : K → BitVec (g + w) → BitVec w) {r : Nat} (plan : Exp g w m r) :
    ∀ (k : K) (padA padB : BitVec w),
      realX hash plan k padA padB + realX hash plan.neg k padA padB =
        (roundSize (g + w) m)^r := by
  induction plan with
  | leaf b =>
    intro k padA padB
    exact bit_compl b
  | @round r attack stop next ih =>
    intro k padA padB
    show realX hash (.round attack stop next) k padA padB +
      realX hash (.round attack (fun v => !stop v) (fun v a b => (next v a b).neg)) k padA padB =
        _
    rw [realX, realX]
    have pt : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        (if answer hash attack k padA padB key masks = true then
            realX hash (next (sessView hash attack k padA padB key masks) (outOf key)
              (outOf (bobKey hash attack k padA key masks))) k (padOf key)
              (padOf (bobKey hash attack k padA key masks))
          else (if stop (sessView hash attack k padA padB key masks) = true then 1 else 0) *
            (roundSize (g + w) m)^r) +
        (if answer hash attack k padA padB key masks = true then
            realX hash (next (sessView hash attack k padA padB key masks) (outOf key)
              (outOf (bobKey hash attack k padA key masks))).neg k (padOf key)
              (padOf (bobKey hash attack k padA key masks))
          else (if (!stop (sessView hash attack k padA padB key masks)) = true then 1 else 0) *
            (roundSize (g + w) m)^r) = (roundSize (g + w) m)^r := by
      intro key masks
      by_cases ans : answer hash attack k padA padB key masks = true
      · rw [ite_eq_left ans, ite_eq_left ans]
        exact ih _ _ _ k _ _
      · rw [ite_eq_right ans, ite_eq_right ans, ← Nat.add_mul, bit_compl, Nat.one_mul]
    refine Eq.trans (mass_add _ _ _).symm ?_
    refine Eq.trans (mass_congr _ (fun key =>
      (mass_add _ _ _).symm.trans (mass_congr _ (fun masks => pt key masks)))) ?_
    rw [mass_congr _ (fun _ => mass_const _ _), mass_const, ← Nat.mul_assoc, round_count,
      Nat.pow_succ, Nat.mul_comm]

/-- In the comparison world the verdicts "yes" and "no" together give all `(roundSize · 2^g)^r`
variants. -/
theorem idealX_compl (hash : K → BitVec (g + w) → BitVec w) {r : Nat} (plan : Exp g w m r) :
    ∀ (k : K) (padA padB : BitVec w),
      idealX hash plan k padA padB + idealX hash plan.neg k padA padB =
        (roundSize (g + w) m * 2^g)^r := by
  induction plan with
  | leaf b =>
    intro k padA padB
    exact bit_compl b
  | @round r attack stop next ih =>
    intro k padA padB
    show idealX hash (.round attack stop next) k padA padB +
      idealX hash (.round attack (fun v => !stop v) (fun v a b => (next v a b).neg)) k padA padB =
        _
    rw [idealX, idealX]
    have pt : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        (if answer hash attack k padA padB key masks = true then
            mass (words g) fun u =>
              idealX hash (next (sessView hash attack k padA padB key masks) u u) k (padOf key)
                (padOf (bobKey hash attack k padA key masks))
          else (if stop (sessView hash attack k padA padB key masks) = true then 1 else 0) *
            (2^g * (roundSize (g + w) m * 2^g)^r)) +
        (if answer hash attack k padA padB key masks = true then
            mass (words g) fun u =>
              idealX hash (next (sessView hash attack k padA padB key masks) u u).neg k
                (padOf key) (padOf (bobKey hash attack k padA key masks))
          else (if (!stop (sessView hash attack k padA padB key masks)) = true then 1 else 0) *
            (2^g * (roundSize (g + w) m * 2^g)^r)) =
          2^g * (roundSize (g + w) m * 2^g)^r := by
      intro key masks
      by_cases ans : answer hash attack k padA padB key masks = true
      · rw [ite_eq_left ans, ite_eq_left ans, ← mass_add,
          mass_congr _ (fun u => ih _ u u k _ _), mass_const, WC.words_length]
      · rw [ite_eq_right ans, ite_eq_right ans, ← Nat.add_mul, bit_compl, Nat.one_mul]
    refine Eq.trans (mass_add _ _ _).symm ?_
    refine Eq.trans (mass_congr _ (fun key =>
      (mass_add _ _ _).symm.trans (mass_congr _ (fun masks => pt key masks)))) ?_
    rw [mass_congr _ (fun _ => mass_const _ _), mass_const, ← Nat.mul_assoc, round_count,
      Nat.pow_succ]
    ac_rfl

private theorem realX_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat} (plan : Exp g w m r)
    (k : K) (padA padB : BitVec w) : realX hash plan k padA padB ≤ (roundSize (g + w) m)^r :=
  Nat.le.intro (realX_compl hash plan k padA padB)

private theorem idealX_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat} (plan : Exp g w m r)
    (k : K) (padA padB : BitVec w) :
    idealX hash plan k padA padB ≤ (roundSize (g + w) m * 2^g)^r :=
  Nat.le.intro (idealX_compl hash plan k padA padB)

/-- Normalization of `realSumX`: the total number of variants is `keys.length · 2^w · roundSize^r`.
-/
theorem realSumX_compl (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : Exp g w m r) :
    realSumX keys hash plan + realSumX keys hash plan.neg =
      keys.length * 2^w * (roundSize (g + w) m)^r := by
  unfold realSumX
  rw [← mass_add]
  have each : ∀ k : K,
      mass (words w) (fun pad => realX hash plan k pad pad) +
        mass (words w) (fun pad => realX hash plan.neg k pad pad) =
          2^w * (roundSize (g + w) m)^r := by
    intro k
    rw [← mass_add, mass_congr _ (fun pad => realX_compl hash plan k pad pad), mass_const,
      WC.words_length]
  rw [mass_congr _ each, mass_const, Nat.mul_assoc]

/-- Normalization of `idealSumX`: the total number of variants is
`keys.length · 2^w · (roundSize · 2^g)^r`. -/
theorem idealSumX_compl (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : Exp g w m r) :
    idealSumX keys hash plan + idealSumX keys hash plan.neg =
      keys.length * 2^w * (roundSize (g + w) m * 2^g)^r := by
  unfold idealSumX
  rw [← mass_add]
  have each : ∀ k : K,
      mass (words w) (fun pad => idealX hash plan k pad pad) +
        mass (words w) (fun pad => idealX hash plan.neg k pad pad) =
          2^w * (roundSize (g + w) m * 2^g)^r := by
    intro k
    rw [← mass_add, mass_congr _ (fun pad => idealX_compl hash plan k pad pad), mass_const,
      WC.words_length]
  rw [mass_congr _ each, mass_const, Nat.mul_assoc]

end Totals

/-! ## One round in a form to which `round_refresh` applies -/

section Steps

variable {K : Type} {g w m : Nat}

/-- The weight "real continuation of the experiment" as a function of the round's observation, the
hash key, Alice's key and the key accepted by Bob. The outputs of both parties are available to the
continuation. -/
private def stepR (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (stop : View (g + w) m w → Bool)
    (next : View (g + w) m w → BitVec g → BitVec g → Exp g w m r)
    (v : View (g + w) m w) (k : K) (y z : BitVec (g + w)) : Nat :=
  if v.2.2 then realX hash (next v (outOf y) (outOf z)) k (padOf y) (padOf z)
  else (if stop v then 1 else 0) * (roundSize (g + w) m)^r

/-- The weight "continuation of the experiment in the comparison world". -/
private def stepI (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (stop : View (g + w) m w → Bool)
    (next : View (g + w) m w → BitVec g → BitVec g → Exp g w m r)
    (v : View (g + w) m w) (k : K) (y z : BitVec (g + w)) : Nat :=
  if v.2.2 then
    mass (words g) fun u => idealX hash (next v u u) k (padOf y) (padOf z)
  else (if stop v then 1 else 0) * (2^g * (roundSize (g + w) m * 2^g)^r)

private theorem stepR_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (stop : View (g + w) m w → Bool)
    (next : View (g + w) m w → BitVec g → BitVec g → Exp g w m r)
    (v : View (g + w) m w) (k : K) (y z : BitVec (g + w)) :
    stepR hash stop next v k y z ≤ (roundSize (g + w) m)^r := by
  unfold stepR
  split
  · exact realX_le hash _ _ _ _
  · split
    · rw [Nat.one_mul]
      exact Nat.le_refl _
    · rw [Nat.zero_mul]
      exact Nat.zero_le _

private theorem stepI_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (stop : View (g + w) m w → Bool)
    (next : View (g + w) m w → BitVec g → BitVec g → Exp g w m r)
    (v : View (g + w) m w) (k : K) (y z : BitVec (g + w)) :
    stepI hash stop next v k y z ≤ 2^g * (roundSize (g + w) m * 2^g)^r := by
  unfold stepI
  split
  · calc _ ≤ mass (words g) (fun _ => (roundSize (g + w) m * 2^g)^r) :=
          mass_mono _ (fun u => idealX_le hash _ _ _ _)
      _ = 2^g * (roundSize (g + w) m * 2^g)^r := by rw [mass_const, WC.words_length]
  · split
    · rw [Nat.one_mul]
      exact Nat.le_refl _
    · rw [Nat.zero_mul]
      exact Nat.zero_le _

private theorem realSum_round (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (attack : Attack (g + w) m w) (stop : View (g + w) m w → Bool)
    (next : View (g + w) m w → BitVec g → BitVec g → Exp g w m r) :
    realSumX keys hash (.round attack stop next) =
      mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
        mass keys fun k => mass (words w) fun pad =>
          stepR hash stop next (view hash attack k pad key masks) k key
            (if accepted hash attack k pad key masks = true
              then bobKey hash attack k pad key masks else key) := by
  unfold realSumX
  rw [← swap22]
  apply mass_congr
  intro k
  apply mass_congr
  intro pad
  rw [realX]
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  show (if accepted hash attack k pad key masks = true then
      realX hash (next (view hash attack k pad key masks) (outOf key)
        (outOf (bobKey hash attack k pad key masks))) k (padOf key)
        (padOf (bobKey hash attack k pad key masks))
    else (if stop (view hash attack k pad key masks) then 1 else 0) *
      (roundSize (g + w) m)^r) = _
  unfold stepR
  show _ = (if accepted hash attack k pad key masks = true then _ else _)
  by_cases h : accepted hash attack k pad key masks = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem idealSum_round (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (attack : Attack (g + w) m w) (stop : View (g + w) m w → Bool)
    (next : View (g + w) m w → BitVec g → BitVec g → Exp g w m r) :
    idealSumX keys hash (.round attack stop next) =
      mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
        mass keys fun k => mass (words w) fun pad =>
          stepI hash stop next (view hash attack k pad key masks) k key
            (if accepted hash attack k pad key masks = true
              then bobKey hash attack k pad key masks else key) := by
  unfold idealSumX
  rw [← swap22]
  apply mass_congr
  intro k
  apply mass_congr
  intro pad
  rw [idealX]
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  show (if accepted hash attack k pad key masks = true then
      mass (words g) (fun u => idealX hash (next (view hash attack k pad key masks) u u) k
        (padOf key) (padOf (bobKey hash attack k pad key masks)))
    else (if stop (view hash attack k pad key masks) then 1 else 0) *
      (2^g * (roundSize (g + w) m * 2^g)^r)) = _
  unfold stepI
  show _ = (if accepted hash attack k pad key masks = true then _ else _)
  by_cases h : accepted hash attack k pad key masks = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The real continuation in the comparison world: a fresh hash key and key, the parties agree. -/
private theorem cmp_stepR (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (stop : View (g + w) m w → Bool)
    (next : View (g + w) m w → BitVec g → BitVec g → Exp g w m r) (v : View (g + w) m w) :
    mass keys (fun k' => mass (words (g + w))
        (fun y' => stepR hash stop next v k' y' y')) =
      if v.2.2 then mass (words g) (fun o => realSumX keys hash (next v o o))
      else keys.length * 2^(g + w) * ((if stop v then 1 else 0) * (roundSize (g + w) m)^r) := by
  unfold stepR
  by_cases h : v.2.2 = true
  · simp only [h, ite_true]
    unfold realSumX
    have inner : ∀ k' : K,
        mass (words (g + w)) (fun y' =>
          realX hash (next v (outOf y') (outOf y')) k' (padOf y') (padOf y')) =
        mass (words g) (fun o => mass (words w) (fun p => realX hash (next v o o) k' p p)) := by
      intro k'
      rw [mass_split]
      simp only [outOf_joinKey, padOf_joinKey]
    rw [mass_congr _ inner]
    exact mass_swap keys (words g) _
  · simp only [h, ite_false, Bool.false_eq_true]
    rw [mass_const, mass_const, WC.words_length, Nat.mul_assoc]

/-- The continuation of the comparison world after a fresh agreed state. -/
private theorem cmp_stepI (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (stop : View (g + w) m w → Bool)
    (next : View (g + w) m w → BitVec g → BitVec g → Exp g w m r) (v : View (g + w) m w) :
    mass keys (fun k' => mass (words (g + w))
        (fun y' => stepI hash stop next v k' y' y')) =
      if v.2.2 then 2^g * mass (words g) (fun u => idealSumX keys hash (next v u u))
      else keys.length * 2^(g + w) *
        ((if stop v then 1 else 0) * (2^g * (roundSize (g + w) m * 2^g)^r)) := by
  unfold stepI
  by_cases h : v.2.2 = true
  · simp only [h, ite_true]
    unfold idealSumX
    have inner : ∀ k' : K,
        mass (words (g + w)) (fun y' => mass (words g) (fun u =>
          idealX hash (next v u u) k' (padOf y') (padOf y'))) =
        2^g * mass (words w) (fun p => mass (words g) (fun u =>
          idealX hash (next v u u) k' p p)) := by
      intro k'
      rw [mass_split]
      simp only [padOf_joinKey]
      rw [mass_const, WC.words_length]
    rw [mass_congr _ inner, mass_scale_left]
    congr 1
    exact (mass_congr _ (fun k' => mass_swap (words w) (words g) _)).trans
      (mass_swap keys (words g) _)
  · simp only [h, ite_false, Bool.false_eq_true]
    rw [mass_const, mass_const, WC.words_length, Nat.mul_assoc]

end Steps

/-! ## `round_refresh` in the reverse direction -/

private theorem compl4 {A B C D : Type} (as : List A) (bs : List B) (cs : List C) (ds : List D)
    (c : Nat) (f : A → B → C → D → Nat) (h : ∀ a b x d, f a b x d ≤ c) :
    mass as (fun a => mass bs (fun b => mass cs (fun x => mass ds (fun d => c - f a b x d)))) +
      mass as (fun a => mass bs (fun b => mass cs (fun x => mass ds (fun d => f a b x d)))) =
      as.length * (bs.length * (cs.length * (ds.length * c))) := by
  have cancel : ∀ a b x d, c - f a b x d + f a b x d = c :=
    fun a b x d => Nat.sub_add_cancel (h a b x d)
  simp only [← mass_add, cancel, mass_const]

private theorem compl6 {A B C D E F : Type} (as : List A) (bs : List B) (cs : List C)
    (ds : List D) (es : List E) (fs : List F) (c : Nat) (f : A → B → C → D → E → F → Nat)
    (h : ∀ a b x d e y, f a b x d e y ≤ c) :
    mass as (fun a => mass bs (fun b => mass cs (fun x => mass ds (fun d => mass es (fun e =>
        mass fs (fun y => c - f a b x d e y)))))) +
      mass as (fun a => mass bs (fun b => mass cs (fun x => mass ds (fun d => mass es (fun e =>
        mass fs (fun y => f a b x d e y)))))) =
      as.length * (bs.length * (cs.length * (ds.length * (es.length * (fs.length * c))))) := by
  have cancel : ∀ a b x d e y, c - f a b x d e y + f a b x d e y = c :=
    fun a b x d e y => Nat.sub_add_cancel (h a b x d e y)
  simp only [← mass_add, cancel, mass_const]

private theorem rev_arith (D X R Y M S S' allow : Nat) (fwd : D * X ≤ Y + allow)
    (realC : X + R = S) (cmpC : Y + M = S') (size : D * S = S') : M ≤ D * R + allow := by
  have e1 : D * (X + R) = D * X + D * R := Nat.mul_add _ _ _
  rw [realC, size] at e1
  omega

private theorem refresh_rev {K : Type} {L m w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) (A : Attack L m w)
    (incomplete : tapped A.taps ≤ m) (C : Nat)
    (W : View L m w → K → BitVec L → BitVec L → Nat) (bounded : ∀ v k y z, W v k y z ≤ C) :
    (mass (words L) fun key => mass (tapes (words L) m) fun masks =>
        mass keys fun k => mass (words w) fun pad =>
          mass keys fun k' => mass (words L) fun y' => W (view hash A k pad key masks) k' y' y') ≤
      keys.length * 2^L *
        (mass (words L) fun key => mass (tapes (words L) m) fun masks =>
          mass keys fun k => mass (words w) fun pad =>
            W (view hash A k pad key masks) k key
              (if accepted hash A k pad key masks = true then bobKey hash A k pad key masks
                else key)) +
      2 * C * outcomes keys L m w * (keys.length + 2^L * share) := by
  have fwd := round_refresh xu A incomplete C (fun v k y z => C - W v k y z)
    (fun v k y z => Nat.sub_le _ _)
  have realC := compl4 (words L) (tapes (words L) m) keys (words w) C
    (fun key masks k pad => W (view hash A k pad key masks) k key
      (if accepted hash A k pad key masks = true then bobKey hash A k pad key masks else key))
    (fun key masks k pad => bounded _ _ _ _)
  have cmpC := compl6 (words L) (tapes (words L) m) keys (words w) keys (words L) C
    (fun key masks k pad k' y' => W (view hash A k pad key masks) k' y' y')
    (fun key masks k pad k' y' => bounded _ _ _ _)
  refine rev_arith _ _ _ _ _ _ _ _ fwd realC cmpC ?_
  rw [WC.words_length]
  ac_rfl

/-! ## Induction over rounds -/

private theorem step_arith (D Gs Dr Rn In CmpR CmpI aR aI s4 : Nat)
    (hR : D * Rn ≤ CmpR + aR) (hI : CmpI ≤ D * In + aI)
    (summed : Dr * Gs * CmpR ≤ Dr * CmpI + s4) :
    Dr * D * Gs * Rn ≤ Dr * D * In + (Dr * aI + Dr * Gs * aR + s4) := by
  have e1 : Dr * D * Gs * Rn = Dr * Gs * (D * Rn) := by ac_rfl
  have s1 : Dr * Gs * (D * Rn) ≤ Dr * Gs * (CmpR + aR) := Nat.mul_le_mul_left _ hR
  have e2 : Dr * Gs * (CmpR + aR) = Dr * Gs * CmpR + Dr * Gs * aR := Nat.mul_add _ _ _
  have s2 : Dr * CmpI ≤ Dr * (D * In + aI) := Nat.mul_le_mul_left _ hI
  have e3 : Dr * (D * In + aI) = Dr * D * In + Dr * aI := by rw [Nat.mul_add, Nat.mul_assoc]
  omega

/-- Induction over rounds. The first round is handled by two applications of `round_refresh`: the
real continuation is moved to the comparison world, and the ideal one is brought back from it.
Between them stands the induction hypothesis for a fresh agreed state. The weight in `round_refresh`
sees the keys of both parties in full, so the continuation may depend on their outputs. -/
private theorem reveal_step {K : Type} {g w m share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share) {r : Nat}
    (plan : Exp g w m r) :
    plan.Incomplete →
      (keys.length * 2^(g + w))^r * (2^g)^r * realSumX keys hash plan ≤
        (keys.length * 2^(g + w))^r * idealSumX keys hash plan + slack keys share g w m r := by
  induction plan with
  | leaf b =>
    intro _
    simp [realSumX, idealSumX, realX, idealX, slack]
  | @round r attack stop next ih =>
    intro inc
    obtain ⟨hA, hnext⟩ := inc
    have hR := round_refresh xu attack hA ((roundSize (g + w) m)^r)
      (stepR hash stop next) (stepR_le hash stop next)
    rw [← realSum_round keys hash attack stop next] at hR
    simp only [cmp_stepR] at hR
    have hI := refresh_rev xu attack hA (2^g * (roundSize (g + w) m * 2^g)^r)
      (stepI hash stop next) (stepI_le hash stop next)
    rw [← idealSum_round keys hash attack stop next] at hI
    simp only [cmp_stepI] at hI
    have point : ∀ v : View (g + w) m w,
        (keys.length * 2^(g + w))^r * (2^g)^(r+1) *
          (if v.2.2 then mass (words g) (fun o => realSumX keys hash (next v o o))
          else keys.length * 2^(g + w) *
            ((if stop v then 1 else 0) * (roundSize (g + w) m)^r)) ≤
        (keys.length * 2^(g + w))^r *
          (if v.2.2 then 2^g * mass (words g) (fun u => idealSumX keys hash (next v u u))
          else keys.length * 2^(g + w) *
            ((if stop v then 1 else 0) * (2^g * (roundSize (g + w) m * 2^g)^r))) +
        (2^g)^2 * slack keys share g w m r := by
      intro v
      by_cases h : v.2.2 = true
      · rw [ite_eq_left h, ite_eq_left h]
        have sm := sum_bound' (words g) ((keys.length * 2^(g + w))^r * (2^g)^r)
          ((keys.length * 2^(g + w))^r) (slack keys share g w m r)
          (fun o => realSumX keys hash (next v o o))
          (fun u => idealSumX keys hash (next v u u))
          (fun o => ih v o o (hnext v o o))
        rw [WC.words_length] at sm
        have sm' := Nat.mul_le_mul_left (2^g) sm
        have el : (keys.length * 2^(g + w))^r * (2^g)^(r+1) *
            mass (words g) (fun o => realSumX keys hash (next v o o)) =
            2^g * ((keys.length * 2^(g + w))^r * (2^g)^r *
              mass (words g) (fun o => realSumX keys hash (next v o o))) := by
          rw [Nat.pow_succ]
          ac_rfl
        have er : (keys.length * 2^(g + w))^r * (2^g * mass (words g)
              (fun u => idealSumX keys hash (next v u u))) +
            (2^g)^2 * slack keys share g w m r =
            2^g * ((keys.length * 2^(g + w))^r * mass (words g)
              (fun u => idealSumX keys hash (next v u u)) +
              2^g * slack keys share g w m r) := by
          rw [Nat.mul_add, Nat.pow_two]
          congr 1 <;> ac_rfl
        rw [el, er]
        exact sm'
      · rw [ite_eq_right h, ite_eq_right h]
        have e : (keys.length * 2^(g + w))^r * (2^g)^(r+1) *
            (keys.length * 2^(g + w) *
              ((if stop v then 1 else 0) * (roundSize (g + w) m)^r)) =
            (keys.length * 2^(g + w))^r * (keys.length * 2^(g + w) *
              ((if stop v then 1 else 0) * (2^g * (roundSize (g + w) m * 2^g)^r))) := by
          rw [Nat.mul_pow (roundSize (g + w) m) (2^g) r, Nat.pow_succ (2^g) r]
          ac_rfl
        rw [e]
        exact Nat.le_add_right _ _
    have summed := sum_bound' (words (g + w)) _ _ _ _ _ (fun key =>
      sum_bound' (tapes (words (g + w)) m) _ _ _ _ _ (fun masks =>
        sum_bound' keys _ _ _ _ _ (fun k =>
          sum_bound' (words w) _ _ _ _ _ (fun pad =>
            point (view hash attack k pad key masks)))))
    have size : (words (g + w)).length * ((tapes (words (g + w)) m).length *
        (keys.length * ((words w).length * ((2^g)^2 * slack keys share g w m r)))) =
        outcomes keys (g + w) m w * ((2^g)^2 * slack keys share g w m r) := by
      unfold outcomes
      rw [WC.words_length, WC.tapes_length, WC.words_length, WC.words_length]
      ac_rfl
    rw [size] at summed
    rw [Nat.pow_succ (keys.length * 2^(g + w)) r, slack]
    exact step_arith _ _ _ _ _ _ _ _ _ _ hR hI summed

/-! ## Main theorems -/

/-- Use of the key during the session, upper bound. The model is the same as in
`KeyGrowth.growth_secrecy`, but the continuation of the experiment after each accepted round depends
on the outputs of both parties in an arbitrary way: the key can be used until the end of the
session, and the adversary is let near whatever is visible from this use. The number of variants
with verdict "yes" in the real world is at most that in the comparison world, where the parties have
one and the same independent uniform output, plus the tolerance `KeyGrowth.slack`: as a fraction
this is `4r · (1 / 2^(g+w) + 1 / 2^w)`. The total number of variants is
`keys.length · 2^w · roundSize^r` on the left and `(2^g)^r` times larger on the right. -/
theorem reveal_upper {K : Type} {g w m share r : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share)
    (plan : Exp g w m r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * (2^g)^r * realSumX keys hash plan ≤
      (keys.length * 2^(g + w))^r * idealSumX keys hash plan + slack keys share g w m r :=
  reveal_step xu plan incomplete

/-- The same in the reverse direction: in the comparison world the verdict "yes" occurs no more
often than in the real one, with the same tolerance. Together with `reveal_upper` this is
indistinguishability in both directions. -/
theorem reveal_lower {K : Type} {g w m share r : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share)
    (plan : Exp g w m r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * idealSumX keys hash plan ≤
      (keys.length * 2^(g + w))^r * (2^g)^r * realSumX keys hash plan +
        slack keys share g w m r := by
  have up := reveal_upper xu plan.neg (Exp.neg_incomplete plan incomplete)
  have cp := congrArg (fun t => (keys.length * 2^(g + w))^r * (2^g)^r * t)
    (realSumX_compl keys hash plan)
  have ci := congrArg (fun t => (keys.length * 2^(g + w))^r * t)
    (idealSumX_compl keys hash plan)
  simp only [Nat.mul_add] at cp ci
  have tot : (keys.length * 2^(g + w))^r * (2^g)^r *
      (keys.length * 2^w * (roundSize (g + w) m)^r) =
      (keys.length * 2^(g + w))^r * (keys.length * 2^w * (roundSize (g + w) m * 2^g)^r) := by
    rw [Nat.mul_pow (roundSize (g + w) m) (2^g) r]
    ac_rfl
  rw [tot] at cp
  omega

/-! ## Example -/

/-- The attack for the example: one closed channel, output 1 bit, tag 1 bit. With `flip = true` the
packet is shifted so that the output is flipped and the tag is shifted by the guess `1`. Otherwise
the adversary changes nothing. -/
def demoAttack (flip : Bool) : Attack (1 + 1) 0 1 :=
  ⟨.cons false .nil, fun _ t =>
    if flip then (.cons (.shift (joinKey (g := 1) (w := 1) 1 0)) .nil, t ^^^ 1)
    else (untouched (1 + 1) 1, t)⟩

/-- The experiment for the example, two rounds. The first round passes without interference. The
attack of the second round is chosen by Alice's output in the first: if it equals `1`, the adversary
tries to flip the output. The verdict "yes": in the second round the parties' outputs differ. -/
def demoReveal : Exp 1 1 0 2 :=
  .round (demoAttack false) (fun _ => false) (fun _ a _ =>
    .round (demoAttack (a == 1)) (fun _ => false) (fun _ a2 b2 => .leaf (a2 != b2)))

theorem demoReveal_incomplete : demoReveal.Incomplete :=
  ⟨Nat.le_refl 0, fun _ _ _ => ⟨Nat.le_refl 0, fun _ _ _ => trivial⟩⟩

/-- The definitions are non-empty, and the tolerance cannot be replaced by zero. In the experiment
`demoReveal` the attack of the second round is chosen by the output of the first. In the real world
the verdict "yes" is given in 32 variants out of 128: the forgery passes. In the comparison world it
is given in none of 512: there the parties' outputs are equal by definition. -/
theorem demoReveal_counts :
    realSumX (WC.matrixKeys 1 (1 + 1)) bitHash demoReveal = 32 ∧
    idealSumX (WC.matrixKeys 1 (1 + 1)) bitHash demoReveal = 0 ∧
    (WC.matrixKeys 1 (1 + 1)).length * 2^1 * (roundSize (1 + 1) 0)^2 = 128 ∧
    (WC.matrixKeys 1 (1 + 1)).length * 2^1 * (roundSize (1 + 1) 0 * 2^1)^2 = 512 := by
  decide

end Reveal
