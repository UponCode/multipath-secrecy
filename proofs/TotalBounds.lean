import ConfirmUse

set_option autoImplicit false

/-!
# Total bounds: all bad outcomes as one event

In `ConfirmUse.lean`, the authenticity of the data, the secrecy of the data and the authenticity
of Bob's answer are proved as three separate inequalities, and the total for the whole work was
obtained by adding them on paper. Here the addition is done in Lean.

A false acknowledgment is visible in the history of observations: it is a round in which Bob's
message is absent and Alice continued (`falseAckSeen`). Therefore "at least one of the bad
events happened" is an ordinary check on the session, and no separate counter is needed.

## What is proved

* `falseAckSeen`, `pairWC_falseAck`, `pairSumC_falseAck`: the count of the check "the history
  contains a false acknowledgment" equals the count `falseAckW`.
* `pairWC_or_le`, `pairSumC_or_le`: the count of the check "one of two" is at most the sum of
  the counts.
* `confirm_total_bound`, `confirm_total_secrecy`: total bounds when the shared secret is ready.
* `Boot.bootstrap_total_indist`: transfer of indistinguishability with all variants of the
  initial session taken into account.
* `boot_total_bound`, `boot_total_secrecy`, `matrix_total`: total bounds for the whole work,
  when the broker takes part only at the start.
* `honest_total_zero`, `boot_honest_total_zero`: without interference there are no bad outcomes
  at all.
* `demoTotal_counts`: an example: the event "false acknowledgment" is not contained in the
  event "data forgery".

## Assumptions

What is assumed and where it is recorded:
* Everything that `Confirmation.lean`, `ConfirmUse.lean` and `Bootstrap.lean` assume. There are
  no new assumptions.
* What counts as a bad outcome for authenticity: in the initial session Bob accepted a foreign
  output; Alice continued after a round rejected by Bob; Bob received a text different from
  Alice's message; Bob accepted a packet under a spare piece. A forgery of the key in the
  rolling session is not itself counted as a bad outcome: it is accounted for through what it
  leads to in the data.
* What counts as an uncovered variant for secrecy: a forgery in the initial session and a false
  acknowledgment. The model asserts nothing about the adversary's observations in them. In the
  total bound, on the first series of messages all such variants are counted as triggered, and
  on the second as not triggered: the bound holds whatever happens in them.
* Variants in which the initial session is rejected do not enter the secrecy bounds: the
  parties stopped, there are no data, and the adversary's observations do not depend on Alice's
  messages.

## What is not here

Exact bounds: the summands are added although the events may overlap. Statements about what
happens after a false acknowledgment or when the secrets have diverged.
-/

namespace Confirm

open WC (Tape tapes words mass tag)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu untouched)
open KeyGrowth (outOf padOf joinKey roundSize)
open KeyUse (toList Packet Seen DataPlan sealPacket verify dataViews dataForged relay)

/-! ## A false acknowledgment as a check on the history -/

section History

variable {L c m w : Nat}

/-- A false acknowledgment in the observation of one round: Bob's message is absent, that is,
he rejected the round, and Alice continued. -/
def falseAckView (v : CView L c m w) : Bool := v.2.2.2.1.isNone && v.2.2.2.2

/-- The history of the session contains a round with a false acknowledgment. The history is
available to a check on the session, so "Alice continued after Bob's refusal" is an ordinary
check on observations. -/
def falseAckSeen (hN : List (CView L c m w)) : Bool := hN.any falseAckView

theorem falseAckSeen_cons (v : CView L c m w) (hN : List (CView L c m w)) :
    falseAckSeen (v :: hN) = (falseAckView v || falseAckSeen hN) := rfl

/-- A solo round is never a false acknowledgment: Alice has already stopped. -/
theorem falseAckView_solo (A : CAttack L c m w) (ok : Bool) :
    falseAckView (soloView A ok) = false := by
  show ((if ok = true then some (soloEcho A) else none).isNone && false) = false
  exact Bool.and_false _

/-- A round that Bob accepted is never a false acknowledgment. -/
theorem falseAckView_accept (A : CAttack L c m w) (ρ : Coin c m) (v : KeyGrowth.View L m w)
    (ok : v.2.2 = true) : falseAckView (lift A ρ v) = false := by
  show ((if v.2.2 = true then some (echo A ρ v.1 v.2.1) else none).isNone &&
    aliceOk A ρ v) = false
  rw [ite_eq_left ok]
  rfl

/-- In a round that Bob rejected there is a false acknowledgment exactly when Alice
continued. -/
theorem falseAckView_reject (A : CAttack L c m w) (ρ : Coin c m) (v : KeyGrowth.View L m w)
    (no : v.2.2 = false) : falseAckView (lift A ρ v) = aliceOk A ρ v := by
  have ne : ¬ (v.2.2 = true) := Bool.eq_false_iff.mp no
  show ((if v.2.2 = true then some (echo A ρ v.1 v.2.1) else none).isNone &&
    aliceOk A ρ v) = aliceOk A ρ v
  rw [ite_eq_right ne]
  rfl

end History

/-! ## Counts -/

section Counters

variable {K : Type} {g w c m : Nat}

private theorem bit_or_le (a b : Bool) :
    (if (a || b) = true then (1 : Nat) else 0) ≤
      (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  cases a <;> cases b <;> decide

private theorem mass_le_add {X : Type} (xs : List X) (f g₁ g₂ : X → Nat)
    (h : ∀ x, f x ≤ g₁ x + g₂ x) : mass xs f ≤ mass xs g₁ + mass xs g₂ := by
  rw [← mass_add]
  exact mass_mono xs h

/-- Solo rounds: the count of the check "one of two" is at most the sum of the counts. -/
theorem soloW_or_le (hash : K → BitVec (g + w) → BitVec w)
    (T₁ T₂ : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g))
      (k : K) (padB : BitVec w),
      soloW hash (fun h a b => T₁ h a b || T₂ h a b) ρs plan hN aN bN k padB ≤
        soloW hash T₁ ρs plan hN aN bN k padB + soloW hash T₂ ρs plan hN aN bN k padB := by
  induction plan with
  | done =>
    intro ρs hN aN bN k padB
    cases ρs
    exact bit_or_le (T₁ hN aN bN) (T₂ hN aN bN)
  | @round r A next ih =>
    intro ρs hN aN bN k padB
    cases ρs with
    | cons ρ ρs =>
      rw [soloW, soloW, soloW]
      by_cases acc : soloAccepts hash A k padB = true
      · rw [ite_eq_left acc, ite_eq_left acc, ite_eq_left acc, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (ih _ ρs _ aN _ k _)
      · rw [ite_eq_right acc, ite_eq_right acc, ite_eq_right acc, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (bit_or_le _ _)

/-- The session count for the check "one of two" is at most the sum of the counts of the two
checks. Variants in which both checks triggered are counted twice on the right. -/
theorem pairWC_or_le (hash : K → BitVec (g + w) → BitVec w)
    (T₁ T₂ : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g))
      (k : K) (padA padB : BitVec w),
      pairWC hash (fun h a b => T₁ h a b || T₂ h a b) ρs plan hN aN bN k padA padB ≤
        pairWC hash T₁ ρs plan hN aN bN k padA padB +
          pairWC hash T₂ ρs plan hN aN bN k padA padB := by
  induction plan with
  | done =>
    intro ρs hN aN bN k padA padB
    cases ρs
    exact bit_or_le (T₁ hN aN bN) (T₂ hN aN bN)
  | @round r A next ih =>
    intro ρs hN aN bN k padA padB
    cases ρs with
    | cons ρ ρs =>
      rw [pairWC, pairWC, pairWC]
      apply mass_le_add
      intro key
      apply mass_le_add
      intro masks
      by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
      · rw [ite_eq_left ans, ite_eq_left ans, ite_eq_left ans]
        by_cases ok :
            aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        · rw [ite_eq_left ok, ite_eq_left ok, ite_eq_left ok]
          exact ih _ ρs _ _ _ k _ _
        · rw [ite_eq_right ok, ite_eq_right ok, ite_eq_right ok]
          exact soloW_or_le hash T₁ T₂ _ ρs _ _ _ k _
      · rw [ite_eq_right ans, ite_eq_right ans, ite_eq_right ans, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (bit_or_le _ _)

/-- The same for uniform confirmation randomness, hash key and initial mask. -/
theorem pairSumC_or_le (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (T₁ T₂ : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    pairSumC keys hash (fun h a b => T₁ h a b || T₂ h a b) plan ≤
      pairSumC keys hash T₁ plan + pairSumC keys hash T₂ plan := by
  unfold pairSumC
  apply mass_le_add
  intro ρ
  apply mass_le_add
  intro k
  apply mass_le_add
  intro pad
  exact pairWC_or_le hash T₁ T₂ plan ρ [] [] [] k pad pad

private theorem soloW_noAck (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g))
      (k : K) (padB : BitVec w), falseAckSeen hN = false →
      soloW hash (fun h _ _ => falseAckSeen h) ρs plan hN aN bN k padB = 0 := by
  induction plan with
  | done =>
    intro ρs hN aN bN k padB clean
    cases ρs
    show (if falseAckSeen hN = true then 1 else 0) = 0
    rw [clean]
    rfl
  | @round r A next ih =>
    intro ρs hN aN bN k padB clean
    cases ρs with
    | cons ρ ρs =>
      have step : ∀ ok : Bool, falseAckSeen (soloView A ok :: hN) = false := fun ok => by
        rw [falseAckSeen_cons, falseAckView_solo, clean]
        rfl
      rw [soloW]
      by_cases acc : soloAccepts hash A k padB = true
      · rw [ite_eq_left acc, ih _ ρs _ aN _ k _ (step true), Nat.mul_zero]
      · rw [ite_eq_right acc, step false]
        exact Nat.zero_mul _

/-- The session count for the check "the history contains a false acknowledgment" equals the
count `falseAckW`: this is the same event. A condition on the initial history: it does not yet
contain a false acknowledgment. -/
theorem pairWC_falseAck (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g))
      (k : K) (padA padB : BitVec w), falseAckSeen hN = false →
      pairWC hash (fun h _ _ => falseAckSeen h) ρs plan hN aN bN k padA padB =
        falseAckW hash ρs plan k padA padB := by
  induction plan with
  | done =>
    intro ρs hN aN bN k padA padB clean
    cases ρs
    show (if falseAckSeen hN = true then 1 else 0) = 0
    rw [clean]
    rfl
  | @round r A next ih =>
    intro ρs hN aN bN k padA padB clean
    cases ρs with
    | cons ρ ρs =>
      rw [pairWC, falseAckW]
      apply mass_congr
      intro key
      apply mass_congr
      intro masks
      by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
      · have vok : (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks).2.2 = true := ans
        have step : falseAckSeen
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN) =
              false := by
          rw [falseAckSeen_cons, falseAckView_accept A ρ _ vok, clean]
          rfl
        rw [ite_eq_left ans, ite_eq_left ans]
        by_cases ok :
            aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        · rw [ite_eq_left ok, ite_eq_left ok]
          exact ih _ ρs _ _ _ k _ _ step
        · rw [ite_eq_right ok, ite_eq_right ok]
          exact soloW_noAck hash _ ρs _ _ _ k _ step
      · have vno : (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks).2.2 = false :=
          Bool.eq_false_iff.mpr ans
        have step : falseAckSeen
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN) =
              aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) := by
          rw [falseAckSeen_cons, falseAckView_reject A ρ _ vno, clean]
          exact Bool.or_false _
        rw [ite_eq_right ans, ite_eq_right ans, step]
        by_cases ok :
            aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        · rw [ite_eq_left ok, ite_eq_left ok, Nat.one_mul]
        · rw [ite_eq_right ok, ite_eq_right ok, Nat.zero_mul]

/-- The same for uniform confirmation randomness, hash key and initial mask. -/
theorem pairSumC_falseAck (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    pairSumC keys hash (fun h _ _ => falseAckSeen h) plan = falseAckSumC keys hash plan := by
  unfold pairSumC falseAckSumC
  exact mass_congr _ (fun ρ => mass_congr _ (fun k => mass_congr _ (fun pad =>
    pairWC_falseAck hash plan ρ [] [] [] k pad pad rfl)))

end Counters

/-! ## Total bounds when the shared secret is ready -/

section Total

variable {K KD : Type} {d v w c m : Nat}

private theorem total_arith (e P X Y FA D B1 B2 : Nat) (split : X ≤ D * FA + Y)
    (forged : P * Y ≤ B1) (ack : e * FA ≤ B2) :
    e * (P * X) ≤ e * B1 + P * (D * B2) :=
  calc e * (P * X) ≤ e * (P * (D * FA + Y)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ split)
    _ = e * (P * Y) + P * (D * (e * FA)) := by
        rw [Nat.mul_add, Nat.mul_add]
        ac_rfl
    _ ≤ e * B1 + P * (D * B2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ forged)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ack))

private theorem secrecy_arith (e P X Y0 Y1 FA D S2 B2 : Nat) (split : X ≤ D * FA + Y0)
    (sec : P * Y0 ≤ P * Y1 + S2) (ack : e * FA ≤ B2) :
    e * (P * X) ≤ e * (P * Y1) + (e * S2 + P * (D * B2)) :=
  calc e * (P * X) ≤ e * (P * (D * FA + Y0)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ split)
    _ = e * (P * Y0) + P * (D * (e * FA)) := by
        rw [Nat.mul_add, Nat.mul_add]
        ac_rfl
    _ ≤ e * (P * Y1 + S2) + P * (D * B2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ sec)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ack))
    _ = e * (P * Y1) + (e * S2 + P * (D * B2)) := by
        rw [Nat.mul_add, Nat.add_assoc]

/-- Sum over the hash keys of the data tag: the count of the check "false acknowledgment or
`T`" is at most the count of false acknowledgments, taken once for each hash key, plus the
count of `T`. -/
private theorem dsum_or_le (dkeys : List KD) (keys : List K) {g : Nat}
    (hash : K → BitVec (g + w) → BitVec w)
    (T : KD → List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool)
    {r : Nat} (plan : CPlan (g + w) c m w r) :
    mass dkeys (fun kd => pairSumC keys hash
        (fun hN aN bN => falseAckSeen hN || T kd hN aN bN) plan) ≤
      dkeys.length * falseAckSumC keys hash plan +
        mass dkeys (fun kd => pairSumC keys hash (T kd) plan) := by
  rw [← mass_const dkeys (falseAckSumC keys hash plan)]
  apply mass_le_add
  intro kd
  have h := pairSumC_or_le keys hash (fun hN _ _ => falseAckSeen hN) (T kd) plan
  rw [pairSumC_falseAck] at h
  exact h

/-- Total bound on authenticity when the shared secret is ready. The model is the same as in
`confirm_data_forgery_bound`: the adversary substitutes Bob's answer arbitrarily and in each
round reads not all channels. A bad outcome: Alice at least once continued after a round
rejected by Bob, or Bob received a text different from Alice's message, or Bob accepted a
packet under a spare piece. The fraction of variants with a bad outcome is at most
`r · bound / dkeys.length + 6r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c`: the sum of the bounds
`confirm_data_forgery_bound` and `false_ack_sum_bound`. The total number of variants is
`dkeys.length · keys.length · 2^w · (coins.length · roundSize)^r`; the inequality is multiplied
by `2^c`, `(keys.length · 2^(d+v+w))^r` and `(2^(d+v))^r`. -/
theorem confirm_total_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) {r : Nat}
    (plan : CPlan ((d + v) + w) c m w r) (incomplete : plan.Incomplete)
    (data : List (CView ((d + v) + w) c m w) → DataPlan d v) :
    2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd => pairSumC keys hash
          (fun hN aN bN => falseAckSeen hN || useForged dhash data kd hN aN bN) plan)) ≤
      2^c * (((coins c m).length)^r * ((keys.length * 2^((d + v) + w))^r *
            (r * bound * (keys.length * 2^w * (roundSize ((d + v) + w) m * 2^(d + v))^r)) +
          dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r)) +
        (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          (dkeys.length * (keys.length * (2^w * ((coins c m).length *
            roundSize ((d + v) + w) m)^r))) :=
  total_arith (2^c) _ _ _ _ _ _ _
    (dsum_or_le dkeys keys hash (useForged dhash data) plan)
    (confirm_data_forgery_bound xu axu big plan incomplete data)
    (false_ack_sum_bound keys hash plan incomplete)

/-- Total bound on secrecy when the shared secret is ready. The model is the same as in
`confirm_data_secrecy`. Two series of messages under the same delivery strategy. The model
asserts nothing about what the adversary sees after a false acknowledgment, so such variants
are counted in the worst direction: on the left, on the first series, the check is counted as
triggered in all variants with a false acknowledgment, and on the right, on the second series,
in none of them. Then the left count is at most the right count with a tolerance of
`12r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c` in fractions. Thus, whatever happens after a false
acknowledgment, the check triggers on the first series no more often than on the second, up to
this tolerance. -/
theorem confirm_total_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : CPlan ((d + v) + w) c m w r) (incomplete : plan.Incomplete)
    (data0 data1 : List (CView ((d + v) + w) c m w) → DataPlan d v)
    (sameAttack : ∀ hN, (data0 hN).blank = (data1 hN).blank)
    (test : List (CView ((d + v) + w) c m w) → List (Seen d v) → Bool) :
    2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd => pairSumC keys hash
          (fun hN aN bN => falseAckSeen hN ||
            test hN (useViews dhash data0 kd hN aN bN)) plan)) ≤
      2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          mass dkeys (fun kd => pairSumC keys hash
            (fun hN aN bN => !falseAckSeen hN &&
              test hN (useViews dhash data1 kd hN aN bN)) plan)) +
        (2^c * (((coins c m).length)^r *
            (2 * (dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r))) +
          (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
            (dkeys.length * (keys.length * (2^w * ((coins c m).length *
              roundSize ((d + v) + w) m)^r)))) := by
  have same : ∀ kd : KD, pairSumC keys hash
      (fun hN aN bN => falseAckSeen hN || test hN (useViews dhash data0 kd hN aN bN)) plan =
      pairSumC keys hash
        (fun hN aN bN => falseAckSeen hN ||
          (!falseAckSeen hN && test hN (useViews dhash data0 kd hN aN bN))) plan := by
    intro kd
    have e : (fun (hN : List (CView ((d + v) + w) c m w)) (aN bN : List (BitVec (d + v))) =>
          falseAckSeen hN || test hN (useViews dhash data0 kd hN aN bN)) =
        (fun hN aN bN => falseAckSeen hN ||
          (!falseAckSeen hN && test hN (useViews dhash data0 kd hN aN bN))) := by
      funext hN aN bN
      cases falseAckSeen hN <;> rfl
    rw [e]
  exact secrecy_arith (2^c) _ _ _ _ _ _ _ _
    (Nat.le_trans (Nat.le_of_eq (mass_congr dkeys same))
      (dsum_or_le dkeys keys hash
        (fun kd hN aN bN => !falseAckSeen hN && test hN (useViews dhash data0 kd hN aN bN))
        plan))
    (confirm_data_secrecy dkeys dhash xu plan incomplete data0 data1 sameAttack
      (fun hN seen => !falseAckSeen hN && test hN seen))
    (false_ack_sum_bound keys hash plan incomplete)

private theorem honest_union_zero (hash : K → BitVec ((d + v) + w) → BitVec w)
    (dhash : KD → BitVec d → BitVec v) (kd : KD) (taps : Tape Bool (m+1))
    (xs : List (BitVec d)) (r : Nat) (ρ : Tape (Coin c m) r) (k : K) (pad : BitVec w) :
    pairWC hash
      (fun hN aN bN => falseAckSeen hN || useForged dhash (fun _ => relay xs) kd hN aN bN)
      ρ (honestPlan ((d + v) + w) taps r) [] [] [] k pad pad = 0 := by
  have quiet : ∀ (hN : List (CView ((d + v) + w) c m w)) (o : List (BitVec (d + v))),
      useForged dhash (fun _ => relay xs) kd hN o o = false := by
    intro hN o
    have hd := KeyUse.honest_data (dhash kd) xs o
    have sh : shared o o = o := by simp [shared]
    have ex : extra o o = [] := by simp [extra]
    show forgedC (dhash kd) (relay xs) o (shared o o) (extra o o) = false
    rw [sh, ex, forgedC_nil_extra, hd.1]
  have le := pairWC_or_le hash (fun hN _ _ => falseAckSeen hN)
    (useForged dhash (fun _ => relay xs) kd) (honestPlan ((d + v) + w) taps r)
    ρ [] [] [] k pad pad
  rw [pairWC_falseAck hash _ ρ [] [] [] k pad pad rfl, honest_no_false_ack hash taps r ρ k pad,
    honest_pair_zero hash taps _ quiet r ρ [] [] k pad, Nat.add_zero] at le
  exact Nat.eq_zero_of_le_zero le

/-- Without interference there are no bad outcomes at all. In the session the adversary only
reads the channels and passes Bob's answers on as they are, and data packets are delivered as
they are. Then, for any randomness, there is no variant in which Alice continued after Bob's
refusal, Bob received a text different from Alice's message, or accepted a packet under a
spare piece. -/
theorem honest_total_zero (keys : List K) (hash : K → BitVec ((d + v) + w) → BitVec w)
    (dhash : KD → BitVec d → BitVec v) (kd : KD) (taps : Tape Bool (m+1))
    (xs : List (BitVec d)) (r : Nat) :
    pairSumC keys hash
      (fun hN aN bN => falseAckSeen hN || useForged dhash (fun _ => relay xs) kd hN aN bN)
      (honestPlan (c := c) ((d + v) + w) taps r) = 0 := by
  unfold pairSumC
  rw [mass_congr _ (fun ρ => mass_congr _ (fun k => mass_congr _ (fun pad =>
    honest_union_zero hash dhash kd taps xs r ρ k pad)))]
  simp [mass_const]

end Total

end Confirm

/-! ## Transfer of indistinguishability with all variants of the initial session -/

namespace Boot

open WC (Tape tapes words mass)
open Counting
open AuthRound (ExactXU)

section TotalIndist

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {w : Nat}

private theorem boot_arith (K0 a G W1 W2 C F S T q : Nat)
    (ind : a * (G * W1) ≤ a * (G * (W2 + C * F)) + S * T) (fo : K0 * F ≤ q * T) :
    K0 * (a * (G * (W1 + C * F))) ≤
      K0 * (a * (G * W2)) + (K0 * S + 2 * (a * (G * (C * q)))) * T := by
  have e1 : K0 * (a * (G * (W1 + C * F))) =
      K0 * (a * (G * W1)) + a * (G * C) * (K0 * F) := by
    rw [Nat.mul_add G, Nat.mul_add a, Nat.mul_add]
    ac_rfl
  have e2 : K0 * (a * (G * (W2 + C * F)) + S * T) =
      K0 * (a * (G * W2)) + K0 * S * T + a * (G * C) * (K0 * F) := by
    rw [Nat.mul_add G, Nat.mul_add a, Nat.mul_add, Nat.mul_add]
    ac_rfl
  have e3 : K0 * (a * (G * W2)) + K0 * S * T + a * (G * C) * (q * T) +
        a * (G * C) * (q * T) =
      K0 * (a * (G * W2)) + (K0 * S + 2 * (a * (G * (C * q)))) * T := by
    rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
    ac_rfl
  have step := Nat.mul_le_mul_left (a * (G * C)) fo
  calc K0 * (a * (G * (W1 + C * F)))
      = K0 * (a * (G * W1)) + a * (G * C) * (K0 * F) := e1
    _ ≤ K0 * (a * (G * (W2 + C * F)) + S * T) + a * (G * C) * (K0 * F) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ind) _
    _ = K0 * (a * (G * W2)) + K0 * S * T + a * (G * C) * (K0 * F) +
          a * (G * C) * (K0 * F) := by rw [e2]
    _ ≤ K0 * (a * (G * W2)) + K0 * S * T + a * (G * C) * (q * T) +
          a * (G * C) * (q * T) :=
        Nat.add_le_add (Nat.add_le_add_left step _) step
    _ = K0 * (a * (G * W2)) + (K0 * S + 2 * (a * (G * (C * q)))) * T := e3

/-- Transfer of indistinguishability with all variants of the initial session taken into
account. The model is the same as in `bootstrap_total`. `use₁` and `use₂` are two events of
the later work; for an ideal secret, event 1 happens no more often than event 2, up to the
tolerance `S`. The model asserts nothing about the variants in which Bob accepted a foreign
output in the initial session, so they are counted in the worst direction: on the left all of
them are counted, on the right none. Then the left count is at most the right count up to the
tolerance `S` and twice the forgery bound of the initial session, `2 · r₀ · share₀ /
keys₀.length`. The doubling: once the fraction of forgeries enters because on the left such
variants are counted in full, and a second time because on the right event 2 is taken only
when the secrets coincide. As in `bootstrap_total`, the inequality reads in fractions when `C`
is the number of variants of the later work for one secret. -/
theorem bootstrap_total_indist (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec)
    (use₁ use₂ : List (PD.View KH g₀ w₀ m₀) → KD → K → BitVec w → Nat) (a S C : Nat)
    (bounded : ∀ hist kd k pad, use₂ hist kd k pad ≤ C)
    (rel : ∀ hist, a * seedSum dkeys keys w (use₁ hist) ≤
      a * seedSum dkeys keys w (use₂ hist) + S) :
    keys₀.length * (a * ((2^g₀)^r₀ *
        (bootW keys₀ hash₀ dec use₁ plan₀ + C * PD.forgeW keys₀ hash₀ plan₀))) ≤
      keys₀.length * (a * ((2^g₀)^r₀ * bootW keys₀ hash₀ dec use₂ plan₀)) +
        (keys₀.length * S + 2 * (a * ((2^g₀)^r₀ * (C * (r₀ * share₀))))) *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  boot_arith _ _ _ _ _ _ _ _ _ _
    (bootstrap_indist keys₀ hash₀ lin plan₀ incomplete fair use₁ use₂ a a S C bounded rel)
    (PD.session_forgery_bound xu₀ plan₀)

end TotalIndist

end Boot

namespace Confirm

open WC (Tape tapes words mass tag)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu untouched)
open KeyGrowth (outOf padOf joinKey roundSize)
open KeyUse (toList Packet Seen DataPlan sealPacket verify dataViews dataForged relay)

/-! ## Total bounds for the whole work -/

section BootTotal

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {d v w c m : Nat}

private theorem swap3 {X Y Z : Type} (xs : List X) (ys : List Y) (zs : List Z)
    (f : Z → X → Y → Nat) :
    mass xs (fun x => mass ys (fun y => mass zs (fun z => f z x y))) =
      mass zs (fun z => mass xs (fun x => mass ys (fun y => f z x y))) := by
  refine Eq.trans (mass_congr _ (fun x => mass_swap ys zs _)) ?_
  exact mass_swap xs zs _

private theorem seedSum_sum {g : Nat} (dkeys : List KD) (keys : List K)
    (hash : K → BitVec (g + w) → BitVec w)
    (T : KD → List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    Boot.seedSum dkeys keys w (fun kd k pad => mass (tapes (coins c m) r) (fun ρ =>
        pairWC hash (T kd) ρ plan [] [] [] k pad pad)) =
      mass dkeys (fun kd => pairSumC keys hash (T kd) plan) := by
  unfold Boot.seedSum
  exact mass_congr _ (fun kd => swap3 keys (words w) (tapes (coins c m) r)
    (fun ρ k pad => pairWC hash (T kd) ρ plan [] [] [] k pad pad))

private theorem pairWC_le0 {g : Nat} (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Tape (Coin c m) r) (plan : CPlan (g + w) c m w r) (k : K) (padA padB : BitVec w) :
    pairWC hash T ρ plan [] [] [] k padA padB ≤ (roundSize (g + w) m)^r := by
  rw [pairWC_eq_old]
  exact Nat.le.intro (KeyUse.pairW_compl hash (oldTest T ρ plan) (toOldPlan ρ plan) [] [] []
    k padA padB)

/-- Total bound on authenticity for the whole work: the broker only at the start, Bob's
answer in the rolling session under the adversary's control, the data. The model is the same
as in `boot_confirm_wrong_text_bound`. A bad outcome: in the initial session Bob accepted a
foreign output, whatever happens afterwards, or the parties' secrets coincided and at least
one of three things happened: Alice continued after a round rejected by Bob; Bob received a
text different from Alice's message; Bob accepted a packet under a spare piece. The fraction
of variants with a bad outcome is at most
`r · bound / dkeys.length + 6r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c +
r₀ · share₀ / keys₀.length`. The total number of variants is
`roundCount^r₀ · coins.length^r · roundSize^r`. In the remaining variants either the initial
session is rejected and the parties stopped, or the secrets coincided, there was no false
acknowledgment and Bob received no foreign text. -/
theorem boot_total_bound (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share bound : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → CPlan ((d + v) + w) c m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data : List (PD.View KH g₀ w₀ m₀) → List (CView ((d + v) + w) c m w) → DataPlan d v) :
    keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
        ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC hash
              (fun hN aN bN => falseAckSeen hN || useForged dhash (data hist) kd hN aN bN)
              ρ (plan hist) [] [] [] k pad pad)) plan₀ +
          ((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
            PD.forgeW keys₀ hash₀ plan₀))) ≤
      (keys₀.length * (2^c * (((coins c m).length)^r * ((keys.length * 2^((d + v) + w))^r *
              (r * bound * (keys.length * 2^w * (roundSize ((d + v) + w) m * 2^(d + v))^r)) +
            dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r)) +
          (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
            (dkeys.length * (keys.length * (2^w * ((coins c m).length *
              roundSize ((d + v) + w) m)^r)))) +
        2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
          ((2^g₀)^r₀ * (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
            (r₀ * share₀)))) *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_total keys₀ hash₀ lin plan₀ incomplete₀ xu₀ fair
    (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
      pairWC hash (fun hN aN bN => falseAckSeen hN || useForged dhash (data hist) kd hN aN bN)
        ρ (plan hist) [] [] [] k pad pad))
    (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r)) _
    (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r)
    (fun hist => by
      rw [seedSum_sum dkeys keys hash
        (fun kd hN aN bN => falseAckSeen hN || useForged dhash (data hist) kd hN aN bN)
        (plan hist), Nat.mul_assoc]
      exact confirm_total_bound xu axu big (plan hist) (incomplete hist) (data hist))

/-- Total bound on secrecy for the whole work. The model is the same as in
`boot_confirm_data_secrecy`. Two series of messages under the same delivery strategy; the
check is given the history of the initial session, the history of the rolling session and
everything the adversary sees in the data phase. The uncovered variants, a forgery in the
initial session and a false acknowledgment, are counted in the worst direction: on the left,
on the first series, the check is counted as triggered in all such variants, on the right, on
the second series, in none. Then the left count is at most the right count up to the tolerance
`12r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c + 2 · r₀ · share₀ / keys₀.length` in fractions.
Variants in which the initial session is rejected enter neither side: the parties stopped,
there are no data, and the adversary's observations do not depend on Alice's messages. -/
theorem boot_total_secrecy (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → CPlan ((d + v) + w) c m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data0 data1 : List (PD.View KH g₀ w₀ m₀) → List (CView ((d + v) + w) c m w) →
      DataPlan d v)
    (sameAttack : ∀ hist hN, (data0 hist hN).blank = (data1 hist hN).blank)
    (test : List (PD.View KH g₀ w₀ m₀) → List (CView ((d + v) + w) c m w) →
      List (Seen d v) → Bool) :
    keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
        ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC hash
              (fun hN aN bN => falseAckSeen hN ||
                test hist hN (useViews dhash (data0 hist) kd hN aN bN))
              ρ (plan hist) [] [] [] k pad pad)) plan₀ +
          ((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
            PD.forgeW keys₀ hash₀ plan₀))) ≤
      keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
          ((2^g₀)^r₀ * Boot.bootW keys₀ hash₀ dec
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              pairWC hash
                (fun hN aN bN => !falseAckSeen hN &&
                  test hist hN (useViews dhash (data1 hist) kd hN aN bN))
                ρ (plan hist) [] [] [] k pad pad)) plan₀)) +
        (keys₀.length * (2^c * (((coins c m).length)^r *
              (2 * (dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r))) +
            (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
              (dkeys.length * (keys.length * (2^w * ((coins c m).length *
                roundSize ((d + v) + w) m)^r)))) +
          2 * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
            ((2^g₀)^r₀ * (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
              (r₀ * share₀))))) *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_total_indist keys₀ hash₀ lin plan₀ incomplete₀ xu₀ fair
    (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
      pairWC hash
        (fun hN aN bN => falseAckSeen hN ||
          test hist hN (useViews dhash (data0 hist) kd hN aN bN))
        ρ (plan hist) [] [] [] k pad pad))
    (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
      pairWC hash
        (fun hN aN bN => !falseAckSeen hN &&
          test hist hN (useViews dhash (data1 hist) kd hN aN bN))
        ρ (plan hist) [] [] [] k pad pad))
    (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r)) _
    (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r)
    (fun hist kd k pad => by
      have h := mass_mono (tapes (coins c m) r) (fun ρ =>
        pairWC_le0 hash
          (fun hN aN bN => !falseAckSeen hN &&
            test hist hN (useViews dhash (data1 hist) kd hN aN bN))
          ρ (plan hist) k pad pad)
      rw [mass_const, WC.tapes_length] at h
      exact h)
    (fun hist => by
      rw [seedSum_sum dkeys keys hash
          (fun kd hN aN bN => falseAckSeen hN ||
            test hist hN (useViews dhash (data0 hist) kd hN aN bN)) (plan hist),
        seedSum_sum dkeys keys hash
          (fun kd hN aN bN => !falseAckSeen hN &&
            test hist hN (useViews dhash (data1 hist) kd hN aN bN)) (plan hist),
        Nat.mul_assoc (2^c) ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) _,
        Nat.mul_assoc (2^c) ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) _]
      exact confirm_total_secrecy dkeys dhash xu (plan hist) (incomplete hist)
        (data0 hist) (data1 hist) (sameAttack hist) (test hist))

/-- The whole work without interference: there are no bad outcomes at all. In the rolling
session the adversary only reads the channels and passes Bob's answers on as they are, and data
packets are delivered as they are. Then, for any adversary strategy in the initial session,
there is no variant in which the parties' secrets coincided and Alice continued after Bob's
refusal, Bob received a text different from Alice's message, or accepted a packet under a
spare piece. Together with `Boot.boot_honest_seed`: without interference, in the initial
session as well, the fraction of bad outcomes is zero. -/
theorem boot_honest_total_zero (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (dhash : KD → BitVec d → BitVec v)
    (taps : Tape Bool (m+1)) (xs : List (BitVec d)) (r : Nat) :
    Boot.bootW keys₀ hash₀ dec
      (fun _ kd k pad => mass (tapes (coins c m) r) (fun ρ =>
        pairWC hash
          (fun hN aN bN => falseAckSeen hN || useForged dhash (fun _ => relay xs) kd hN aN bN)
          ρ (honestPlan ((d + v) + w) taps r) [] [] [] k pad pad)) plan₀ = 0 :=
  Boot.bootW_zero keys₀ hash₀ dec _ plan₀ (fun _ kd k pad => by
    rw [mass_congr _ (fun ρ => honest_union_zero hash dhash kd taps xs r ρ k pad), mass_const,
      Nat.mul_zero])

end BootTotal

/-! ## Matrix hash -/

/-- The whole work with matrix hashes, one bound for all bad outcomes. The broker takes
part only in the initial session (`r₀` rounds, output `g₀ + 1` bits, check string `w₀` bits);
the parse `Boot.matrixSeed` cuts its outputs into the hash key of the data tag, the hash key
of the rounds and the first mask of the tag. Then come the rolling session with a confirmation
string of `c` bits and the data: a message of `d + 1` bits, a data tag of `v` bits, a round tag
of `w + 1` bits. The adversary substitutes Bob's answer arbitrarily; the adversary's strategies
depend on the whole previous history; in each round of both sessions it reads not all
channels. Here `ε = 1 / 2^((d+1)+v+(w+1)) + 1 / 2^(w+1)`. Two statements.
The first, authenticity. A bad outcome: in the initial session Bob accepted a foreign output,
or the secrets coincided and at least one of three things happened: Alice continued after a
round rejected by Bob; Bob received a text different from Alice's message; Bob accepted a
packet under a spare piece. The fraction of variants with a bad outcome is at most
`r / 2^v + 6r · ε + 1 / 2^c + r₀ / 2^w₀`.
The second, secrecy. The uncovered variants, a forgery in the initial session and a false
acknowledgment, are counted in the worst direction: on the first series of messages the check
is counted as triggered in all such variants, on the second in none. Then the two series are
distinguishable by no more than `12r · ε + 1 / 2^c + 2r₀ / 2^w₀`. -/
theorem matrix_total {g₀ w₀ m₀ r₀ d v w c m r : Nat}
    (size : (g₀+1) * r₀ = (v * (d+1) + (w+1) * (((d+1) + v) + (w+1))) + (w+1))
    (plan₀ : PD.Plan (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀ r₀)
    (incomplete₀ : plan₀.Incomplete)
    (plan : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      CPlan (((d+1) + v) + (w+1)) c m (w+1) r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data data' : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      List (CView (((d+1) + v) + (w+1)) c m (w+1)) → DataPlan (d+1) v)
    (sameAttack : ∀ hist hN, (data hist hN).blank = (data' hist hN).blank)
    (test : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      List (CView (((d+1) + v) + (w+1)) c m (w+1)) → List (Seen (d+1) v) → Bool) :
    (WC.matrixKeys w₀ (g₀+1)).length *
        (2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
              2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              pairWC bitHash
                (fun hN aN bN => falseAckSeen hN || useForged bitHash (data hist) kd hN aN bN)
                ρ (plan hist) [] [] [] k pad pad)) plan₀ +
            ((coins c m).length)^r * (roundSize (((d+1) + v) + (w+1)) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀))) ≤
      ((WC.matrixKeys w₀ (g₀+1)).length * (2^c * (((coins c m).length)^r *
              (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                  2^(((d+1) + v) + (w+1)))^r *
                (r * (2^v)^d * ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(w+1) *
                  (roundSize (((d+1) + v) + (w+1)) m * 2^((d+1) + v))^r)) +
              (WC.matrixKeys v (d+1)).length *
                KeyUse.agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
                  ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r)) +
            ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r *
              ((WC.matrixKeys v (d+1)).length *
                ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                  (2^(w+1) * ((coins c m).length *
                    roundSize (((d+1) + v) + (w+1)) m)^r)))) +
          2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
              2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
            ((2^(g₀+1))^r₀ * (((coins c m).length)^r *
              (roundSize (((d+1) + v) + (w+1)) m)^r * (r₀ * (2^w₀)^g₀)))) *
        (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ ∧
    (WC.matrixKeys w₀ (g₀+1)).length *
        (2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
              2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              pairWC bitHash
                (fun hN aN bN => falseAckSeen hN ||
                  test hist hN (useViews bitHash (data hist) kd hN aN bN))
                ρ (plan hist) [] [] [] k pad pad)) plan₀ +
            ((coins c m).length)^r * (roundSize (((d+1) + v) + (w+1)) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀))) ≤
      (WC.matrixKeys w₀ (g₀+1)).length *
          (2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
            ((2^(g₀+1))^r₀ * Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash
              (Boot.matrixSeed size)
              (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
                pairWC bitHash
                  (fun hN aN bN => !falseAckSeen hN &&
                    test hist hN (useViews bitHash (data' hist) kd hN aN bN))
                  ρ (plan hist) [] [] [] k pad pad)) plan₀)) +
        ((WC.matrixKeys w₀ (g₀+1)).length * (2^c * (((coins c m).length)^r *
                (2 * ((WC.matrixKeys v (d+1)).length *
                  KeyUse.agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
                    ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r))) +
              ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                  2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r *
                ((WC.matrixKeys v (d+1)).length *
                  ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                    (2^(w+1) * ((coins c m).length *
                      roundSize (((d+1) + v) + (w+1)) m)^r)))) +
            2 * (2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
              ((2^(g₀+1))^r₀ * (((coins c m).length)^r *
                (roundSize (((d+1) + v) + (w+1)) m)^r * (r₀ * (2^w₀)^g₀))))) *
          (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ :=
  have axu : WC.AXU (WC.matrixKeys v (d+1)) (bitHash (w := v) (n := d+1)) ((2^v)^d) :=
    fun msg x ne delta => Nat.le_of_eq ((matrix_exact_xu v d).2 msg x ne delta)
  have lin : PD.Linear (bitHash (w := w₀) (n := g₀+1)) := fun k x y => PD.bitHash_linear k x y
  ⟨boot_total_bound (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrix_exact_xu w₀ g₀) (Boot.matrixSeed_fair size)
      (matrix_exact_xu (w+1) (((d+1) + v) + w)) axu (Nat.le_of_eq (matrix_exact_xu v d).1)
      plan incomplete data,
    boot_total_secrecy (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrix_exact_xu w₀ g₀) (Boot.matrixSeed_fair size) bitHash
      (matrix_exact_xu (w+1) (((d+1) + v) + w)) plan incomplete data data' sameAttack test⟩

/-! ## Example -/

/-- The event "false acknowledgment" is not contained in the event "data forgery", so the total
bound does not follow from `confirm_data_forgery_bound` alone. A session of one round with the
attack `demoGarble 1`: Bob rejects the round, and the adversary substitutes a guess for Alice.
There are no data, and the data forgery count is zero. The count of the check "false
acknowledgment or data forgery" is 32 out of 64: exactly the fraction `1 / 2^c` at `c = 1`. -/
theorem demoTotal_counts :
    mass (WC.matrixKeys 0 1) (fun kd =>
      pairSumC (WC.matrixKeys 1 ((1 + 0) + 1)) bitHash
        (useForged bitHash (fun _ => (DataPlan.done : DataPlan 1 0)) kd)
        (CPlan.round (demoGarble 1) (fun _ => CPlan.done))) = 0 ∧
    mass (WC.matrixKeys 0 1) (fun kd =>
      pairSumC (WC.matrixKeys 1 ((1 + 0) + 1)) bitHash
        (fun hN aN bN => falseAckSeen hN ||
          useForged bitHash (fun _ => (DataPlan.done : DataPlan 1 0)) kd hN aN bN)
        (CPlan.round (demoGarble 1) (fun _ => CPlan.done))) = 32 ∧
    (WC.matrixKeys 0 1).length * ((WC.matrixKeys 1 ((1 + 0) + 1)).length * 2^1 *
      ((coins 1 0).length * roundSize ((1 + 0) + 1) 0)) = 64 := by
  decide

end Confirm
