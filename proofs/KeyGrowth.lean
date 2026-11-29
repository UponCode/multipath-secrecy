import AuthenticatedRound

set_option autoImplicit false

/-!
# Key growth: a session of many rounds

A session consists of `r` rounds from `AuthenticatedRound.lean`. In each round Alice delivers a
key of `g + w` bits. There is one hash key for the whole session. The tag mask of the first round
is common from the start, and the mask of each following round is the low `w` bits of the key
delivered by the previous round (`padOf`). The high `g` bits of the key of each accepted round go
into the output (`outOf`). The initial common secret, a hash key and one mask, does not depend on
the number of rounds, while the output grows by `g` bits per round.

* `growth_secrecy`: secrecy of the accumulated key (T6): with a tolerance of
  `4r · (1 / 2^(g+w) + 1 / 2^w)`, Alice's outputs are indistinguishable from independent uniform
  strings for someone who saw everything the adversary saw.
* `session_forgery_bound`: authenticity over the session (T5): Bob accepts a foreign key at least
  once with probability at most `2r · (1 / 2^(g+w) + 1 / 2^w)`.
* `honest_session`, `honest_session_no_forgery`: an honest session: all rounds are accepted, and
  the keys of the sides coincide.
* `growth_accounting`, `realW_total`, `idealW_total`: accounting of consumption (T8) and
  normalization of the counters.
* `slack_closed`, `forgeSlack_closed`: the tolerances in closed form.
* `matrix_growth`: both guarantees for the matrix hash.
* `demoPlan_forgery_counts`, `demoPlan_guess_counts`: examples: forgery is possible, secrecy is
  not perfect, neither tolerance can be replaced by zero.

What is assumed and where it is recorded:
* A3. The hash key and the initial mask range over `keys` and `words w` in `realSum`, `idealSum`,
  `forgeSum`: they are uniform, independent and unknown to the adversary. The hash is `ExactXU`.
* A2. Alice's key and masks in each round range inside `realW`.
* A1. `Plan.Incomplete`: in each round the adversary reads at most `m` channels out of `m + 1`.
  He chooses the set of channels anew in each round, from everything seen earlier.
* The adversary is active as in `AuthenticatedRound.lean`: a sealed packet he can only shift or
  replace as a whole. The strategy for a session is a tree `Plan`.
* Both sides stop at the first refusal. Bob's answer reaches Alice unchanged: the adversary cannot
  substitute it. This is an assumption of the model.

What is not here. Substitution of Bob's answer. Partial replacement of a sealed packet. Secrecy of
the keys on Bob's side after an accepted forgery: it is accounted for only by the bound
`session_forgery_bound`. A description of the session as a protocol from `IdealCrypto.lean`: the
theorem `Necessity.all_tapped_approximate_bound` is stated for any protocol with a common secret
over channels, but is not applied to the session. Packet loss.
-/

namespace KeyGrowth

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped)
open Counting
open AuthRound

/-! ## The round key: the output and the mask of the next round -/

/-- The tag mask of the next round: the low `w` bits of the delivered key. -/
def padOf {g w : Nat} (key : BitVec (g + w)) : BitVec w := key.setWidth w

/-- The output of a round: the high `g` bits of the delivered key. -/
def outOf {g w : Nat} (key : BitVec (g + w)) : BitVec g := (key >>> w).setWidth g

/-- The key assembled from an output and a mask. -/
def joinKey {g w : Nat} (out : BitVec g) (pad : BitVec w) : BitVec (g + w) := out ++ pad

theorem padOf_joinKey {g w : Nat} (out : BitVec g) (pad : BitVec w) :
    padOf (joinKey out pad) = pad := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [padOf, joinKey, BitVec.getLsbD_append, hi]

theorem outOf_joinKey {g w : Nat} (out : BitVec g) (pad : BitVec w) :
    outOf (joinKey out pad) = out := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [outOf, joinKey, BitVec.getLsbD_append, hi]

theorem joinKey_split {g w : Nat} (key : BitVec (g + w)) :
    joinKey (outOf key) (padOf key) = key := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [joinKey, outOf, padOf, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < w
  · simp [h]
  · have e : w + (i - w) = i := by omega
    have lt : i - w < g := by omega
    simp [h, e, lt]

/-- A uniform round key is an independent uniform output and mask: the sum over all keys equals
the sum over all pairs (output, mask). -/
theorem mass_split {g w : Nat} (F : BitVec (g + w) → Nat) :
    mass (words (g + w)) F =
      mass (words g) (fun o => mass (words w) (fun p => F (joinKey o p))) := by
  have iff : ∀ (key : BitVec (g + w)) (o : BitVec g) (p : BitVec w),
      joinKey o p = key ↔ (o = outOf key ∧ p = padOf key) := by
    intro key o p
    constructor
    · intro h
      subst h
      exact ⟨(outOf_joinKey o p).symm, (padOf_joinKey o p).symm⟩
    · intro h
      rw [h.1, h.2]
      exact joinKey_split key
  have hit : ∀ key : BitVec (g + w),
      mass (words g) (fun o => mass (words w)
        (fun p => if joinKey o p = key then 1 else 0)) = 1 := by
    intro key
    have inner : ∀ o : BitVec g,
        mass (words w) (fun p => if joinKey o p = key then 1 else 0) =
          if o = outOf key then 1 else 0 := by
      intro o
      by_cases ho : o = outOf key
      · rw [ite_eq_left ho]
        have e : (fun p : BitVec w => if joinKey o p = key then 1 else 0) =
            (fun p => if p = padOf key then 1 else 0) := by
          funext p
          by_cases hp : p = padOf key
          · rw [ite_eq_left hp, ite_eq_left ((iff key o p).mpr ⟨ho, hp⟩)]
          · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((iff key o p).mp h).2)]
        rw [e, one_word]
      · rw [ite_eq_right ho]
        have e : ∀ p : BitVec w, (if joinKey o p = key then 1 else 0) = 0 :=
          fun p => ite_eq_right (fun h => ho ((iff key o p).mp h).1)
        rw [mass_congr _ e, mass_const, Nat.mul_zero]
    rw [mass_congr _ inner, one_word]
  calc mass (words (g + w)) F
      = mass (words (g + w)) (fun key => F key * mass (words g) (fun o => mass (words w)
          (fun p => if joinKey o p = key then 1 else 0))) := by
        apply mass_congr
        intro key
        rw [hit key, Nat.mul_one]
    _ = mass (words (g + w)) (fun key => mass (words g) (fun o => mass (words w)
          (fun p => if joinKey o p = key then F key else 0))) := by
        apply mass_congr
        intro key
        rw [← mass_scale_left]
        apply mass_congr
        intro o
        rw [← mass_scale_left]
        apply mass_congr
        intro p
        by_cases h : joinKey o p = key <;> simp [h]
    _ = mass (words g) (fun o => mass (words w) (fun p => mass (words (g + w))
          (fun key => if joinKey o p = key then F key else 0))) := by
        rw [mass_swap]
        apply mass_congr
        intro o
        exact mass_swap _ _ _
    _ = mass (words g) (fun o => mass (words w) (fun p => F (joinKey o p))) := by
        apply mass_congr
        intro o
        apply mass_congr
        intro p
        have e : (fun key : BitVec (g + w) => if joinKey o p = key then F key else 0) =
            (fun key => if key = joinKey o p then F key else 0) := by
          funext key
          by_cases h : key = joinKey o p
          · rw [ite_eq_left h, ite_eq_left h.symm]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
        rw [e, mass_pick]

/-! ## The session -/

/-- The adversary's observation of one round: the packets of the available channels, Alice's tag,
Bob's answer. -/
abbrev View (L m w : Nat) : Type := Tape (Option (BitVec L)) (m+1) × BitVec w × Bool

/-- Bob's answer in a round of the session. Bob's mask `padB` may differ from Alice's mask
`padA`: this happens after an accepted forgery. The adversary reacts to Alice's tag. -/
def answer {K : Type} {L m w : Nat} (hash : K → BitVec L → BitVec w) (A : Attack L m w)
    (k : K) (padA padB : BitVec w) (key : BitVec L) (masks : Tape (BitVec L) m) : Bool :=
  decide (tag (hash k) padB (bobKey hash A k padA key masks) =
    (received hash A k padA key masks).2)

/-- The adversary's observation in a round of the session. -/
def sessView {K : Type} {L m w : Nat} (hash : K → BitVec L → BitVec w) (A : Attack L m w)
    (k : K) (padA padB : BitVec w) (key : BitVec L) (masks : Tape (BitVec L) m) : View L m w :=
  (observe A.taps (split key masks), tag (hash k) padA key, answer hash A k padA padB key masks)

/-- The adversary strategy for a session of `r` rounds. In each round he acts as `Attack`, and he
chooses the further strategy according to everything he saw in this round, including Bob's
answer. After a refusal the session ends, and the continuation is not used. -/
inductive Plan (L m w : Nat) : Nat → Type where
  | done : Plan L m w 0
  | round {r : Nat} (attack : Attack L m w) (next : View L m w → Plan L m w r) :
      Plan L m w (r+1)

/-- In each round the adversary reads at most `m` channels out of `m + 1`. -/
def Plan.Incomplete {L m w : Nat} : {r : Nat} → Plan L m w r → Prop
  | _, .done => True
  | _, .round attack next => tapped attack.taps ≤ m ∧ ∀ v, (next v).Incomplete

/-- The number of variants of Alice's private randomness in one round: a key and `m` masks. -/
def roundSize (L m : Nat) : Nat := 2^L * (2^L)^m

section Counters

variable {K : Type} {g w m : Nat}

/-- The real world. The number of variants of Alice's private randomness over all rounds for
which the test `test` fires on the history of observations and on Alice's outputs. The hash key
and the masks of the sides are given. Round by round: on the answer "accepted", the output of the
round is appended to the outputs, and the masks of the sides are taken from the keys assembled by
Alice and Bob; on the answer "rejected", the session ends, and the count is multiplied by the
number of unplayed variants. -/
def realW (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) :
    {r : Nat} → Plan (g + w) m w r → List (View (g + w) m w) → List (BitVec g) →
      K → BitVec w → BitVec w → Nat
  | _, .done, hist, outs, _, _, _ => if test hist outs then 1 else 0
  | r+1, .round attack next, hist, outs, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if answer hash attack k padA padB key masks then
        realW hash test (next (sessView hash attack k padA padB key masks))
          (sessView hash attack k padA padB key masks :: hist) (outOf key :: outs) k
          (padOf key) (padOf (bobKey hash attack k padA key masks))
      else
        (if test (sessView hash attack k padA padB key masks :: hist) outs then 1 else 0) *
          (roundSize (g + w) m)^r

/-- The ideal world. Observations are generated as in the real world, but instead of the output
of each accepted round all possible values are substituted: the outputs are uniform and
independent of the observations. -/
def idealW (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) :
    {r : Nat} → Plan (g + w) m w r → List (View (g + w) m w) → List (BitVec g) →
      K → BitVec w → BitVec w → Nat
  | _, .done, hist, outs, _, _, _ => if test hist outs then 1 else 0
  | r+1, .round attack next, hist, outs, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if answer hash attack k padA padB key masks then
        mass (words g) fun u =>
          idealW hash test (next (sessView hash attack k padA padB key masks))
            (sessView hash attack k padA padB key masks :: hist) (u :: outs) k
            (padOf key) (padOf (bobKey hash attack k padA key masks))
      else
        (if test (sessView hash attack k padA padB key masks :: hist) outs then 1 else 0) *
          (2^g * (roundSize (g + w) m * 2^g)^r)

/-- The real world with a uniform hash key and an initial mask common to the sides. -/
def realSum (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) (hist : List (View (g + w) m w)) (outs : List (BitVec g)) :
    Nat :=
  mass keys fun k => mass (words w) fun pad => realW hash test plan hist outs k pad pad

/-- The ideal world with a uniform hash key and an initial mask common to the sides. -/
def idealSum (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) (hist : List (View (g + w) m w)) (outs : List (BitVec g)) :
    Nat :=
  mass keys fun k => mass (words w) fun pad => idealW hash test plan hist outs k pad pad

end Counters

/-! ## Auxiliary lemmas -/

private theorem round_count (L m : Nat) :
    (words L).length * (tapes (words L) m).length = roundSize L m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

/-- In the real world there are `roundSize^r` variants in total. -/
private theorem realW_le {K : Type} {g w m : Nat} (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K) (padA padB : BitVec w),
      realW hash test plan hist outs k padA padB ≤ (roundSize (g + w) m)^r := by
  induction plan with
  | done =>
    intro hist outs k padA padB
    rw [realW]
    split <;> simp
  | @round r attack next ih =>
    intro hist outs k padA padB
    rw [realW]
    calc _ ≤ mass (words (g + w)) (fun _ => mass (tapes (words (g + w)) m)
          (fun _ => (roundSize (g + w) m)^r)) := by
          apply mass_mono
          intro key
          apply mass_mono
          intro masks
          split
          · exact ih _ _ _ _ _ _
          · split
            · rw [Nat.one_mul]
              exact Nat.le_refl _
            · rw [Nat.zero_mul]
              exact Nat.zero_le _
      _ = (roundSize (g + w) m)^(r+1) := by
          rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ, Nat.mul_comm]

/-- In the ideal world there are `(roundSize * 2^g)^r` variants in total. -/
private theorem idealW_le {K : Type} {g w m : Nat} (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K) (padA padB : BitVec w),
      idealW hash test plan hist outs k padA padB ≤ (roundSize (g + w) m * 2^g)^r := by
  induction plan with
  | done =>
    intro hist outs k padA padB
    rw [idealW]
    split <;> simp
  | @round r attack next ih =>
    intro hist outs k padA padB
    rw [idealW]
    calc _ ≤ mass (words (g + w)) (fun _ => mass (tapes (words (g + w)) m)
          (fun _ => 2^g * (roundSize (g + w) m * 2^g)^r)) := by
          apply mass_mono
          intro key
          apply mass_mono
          intro masks
          split
          · calc _ ≤ mass (words g) (fun _ => (roundSize (g + w) m * 2^g)^r) :=
                  mass_mono _ (fun u => ih _ _ _ _ _ _)
              _ = 2^g * (roundSize (g + w) m * 2^g)^r := by rw [mass_const, WC.words_length]
          · split
            · rw [Nat.one_mul]
              exact Nat.le_refl _
            · rw [Nat.zero_mul]
              exact Nat.zero_le _
      _ = (roundSize (g + w) m * 2^g)^(r+1) := by
          rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ]
          ac_rfl

/-- Permutation of two pairs of independent choices. -/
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

/-- A pointwise bound with factors sums up. -/
private theorem sum_bound' {X : Type} (xs : List X) (c e d : Nat) (F H : X → Nat)
    (h : ∀ x, c * F x ≤ e * H x + d) : c * mass xs F ≤ e * mass xs H + xs.length * d := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs d, ← mass_add]
  exact mass_mono xs h

section Steps

variable {K : Type} {g w m : Nat}

/-- The weight "the real continuation of the session" as a function of the round observation,
the hash key, Alice's key and the key accepted by Bob. -/
private def stepR (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (next : View (g + w) m w → Plan (g + w) m w r) (hist : List (View (g + w) m w))
    (outs : List (BitVec g)) (v : View (g + w) m w) (k : K) (y z : BitVec (g + w)) : Nat :=
  if v.2.2 then realW hash test (next v) (v :: hist) (outOf y :: outs) k (padOf y) (padOf z)
  else (if test (v :: hist) outs then 1 else 0) * (roundSize (g + w) m)^r

/-- The weight "the ideal continuation of the session". -/
private def stepI (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (next : View (g + w) m w → Plan (g + w) m w r) (hist : List (View (g + w) m w))
    (outs : List (BitVec g)) (v : View (g + w) m w) (k : K) (y z : BitVec (g + w)) : Nat :=
  if v.2.2 then
    mass (words g) fun u => idealW hash test (next v) (v :: hist) (u :: outs) k (padOf y) (padOf z)
  else (if test (v :: hist) outs then 1 else 0) * (2^g * (roundSize (g + w) m * 2^g)^r)

private theorem stepR_le (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (next : View (g + w) m w → Plan (g + w) m w r) (hist : List (View (g + w) m w))
    (outs : List (BitVec g)) (v : View (g + w) m w) (k : K) (y z : BitVec (g + w)) :
    stepR hash test next hist outs v k y z ≤ (roundSize (g + w) m)^r := by
  unfold stepR
  split
  · exact realW_le hash test (next v) _ _ _ _ _
  · split
    · rw [Nat.one_mul]
      exact Nat.le_refl _
    · rw [Nat.zero_mul]
      exact Nat.zero_le _

private theorem stepI_le (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (next : View (g + w) m w → Plan (g + w) m w r) (hist : List (View (g + w) m w))
    (outs : List (BitVec g)) (v : View (g + w) m w) (k : K) (y z : BitVec (g + w)) :
    stepI hash test next hist outs v k y z ≤ 2^g * (roundSize (g + w) m * 2^g)^r := by
  unfold stepI
  split
  · calc _ ≤ mass (words g) (fun _ => (roundSize (g + w) m * 2^g)^r) :=
          mass_mono _ (fun u => idealW_le hash test (next v) _ _ _ _ _)
      _ = 2^g * (roundSize (g + w) m * 2^g)^r := by rw [mass_const, WC.words_length]
  · split
    · rw [Nat.one_mul]
      exact Nat.le_refl _
    · rw [Nat.zero_mul]
      exact Nat.zero_le _

/-- The first round of the real world in the form to which `round_refresh` applies. -/
private theorem realSum_round (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (attack : Attack (g + w) m w) (next : View (g + w) m w → Plan (g + w) m w r)
    (hist : List (View (g + w) m w)) (outs : List (BitVec g)) :
    realSum keys hash test (.round attack next) hist outs =
      mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
        mass keys fun k => mass (words w) fun pad =>
          stepR hash test next hist outs (view hash attack k pad key masks) k key
            (if accepted hash attack k pad key masks = true
              then bobKey hash attack k pad key masks else key) := by
  unfold realSum
  rw [← swap22]
  apply mass_congr
  intro k
  apply mass_congr
  intro pad
  rw [realW]
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  show (if accepted hash attack k pad key masks = true then
      realW hash test (next (view hash attack k pad key masks))
        (view hash attack k pad key masks :: hist) (outOf key :: outs) k (padOf key)
        (padOf (bobKey hash attack k pad key masks))
    else (if test (view hash attack k pad key masks :: hist) outs then 1 else 0) *
      (roundSize (g + w) m)^r) = _
  unfold stepR
  show _ = (if accepted hash attack k pad key masks = true then _ else _)
  by_cases h : accepted hash attack k pad key masks = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The first round of the ideal world in the same form. -/
private theorem idealSum_round (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (attack : Attack (g + w) m w) (next : View (g + w) m w → Plan (g + w) m w r)
    (hist : List (View (g + w) m w)) (outs : List (BitVec g)) :
    idealSum keys hash test (.round attack next) hist outs =
      mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
        mass keys fun k => mass (words w) fun pad =>
          stepI hash test next hist outs (view hash attack k pad key masks) k key
            (if accepted hash attack k pad key masks = true
              then bobKey hash attack k pad key masks else key) := by
  unfold idealSum
  rw [← swap22]
  apply mass_congr
  intro k
  apply mass_congr
  intro pad
  rw [idealW]
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  show (if accepted hash attack k pad key masks = true then
      mass (words g) (fun u => idealW hash test (next (view hash attack k pad key masks))
        (view hash attack k pad key masks :: hist) (u :: outs) k (padOf key)
        (padOf (bobKey hash attack k pad key masks)))
    else (if test (view hash attack k pad key masks :: hist) outs then 1 else 0) *
      (2^g * (roundSize (g + w) m * 2^g)^r)) = _
  unfold stepI
  show _ = (if accepted hash attack k pad key masks = true then _ else _)
  by_cases h : accepted hash attack k pad key masks = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The real continuation in the comparison world: a fresh hash key and key, the sides agreed. -/
private theorem cmp_stepR (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (next : View (g + w) m w → Plan (g + w) m w r) (hist : List (View (g + w) m w))
    (outs : List (BitVec g)) (v : View (g + w) m w) :
    mass keys (fun k' => mass (words (g + w))
        (fun y' => stepR hash test next hist outs v k' y' y')) =
      if v.2.2 then
        mass (words g) (fun o => realSum keys hash test (next v) (v :: hist) (o :: outs))
      else keys.length * 2^(g + w) *
        ((if test (v :: hist) outs then 1 else 0) * (roundSize (g + w) m)^r) := by
  unfold stepR
  by_cases h : v.2.2 = true
  · simp only [h, ite_true]
    unfold realSum
    have inner : ∀ k' : K,
        mass (words (g + w)) (fun y' => realW hash test (next v) (v :: hist)
          (outOf y' :: outs) k' (padOf y') (padOf y')) =
        mass (words g) (fun o => mass (words w) (fun p =>
          realW hash test (next v) (v :: hist) (o :: outs) k' p p)) := by
      intro k'
      rw [mass_split]
      simp only [outOf_joinKey, padOf_joinKey]
    rw [mass_congr _ inner]
    exact mass_swap keys (words g) _
  · simp only [h, ite_false, Bool.false_eq_true]
    rw [mass_const, mass_const, WC.words_length, Nat.mul_assoc]

/-- The ideal continuation in the comparison world. -/
private theorem cmp_stepI (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (next : View (g + w) m w → Plan (g + w) m w r) (hist : List (View (g + w) m w))
    (outs : List (BitVec g)) (v : View (g + w) m w) :
    mass keys (fun k' => mass (words (g + w))
        (fun y' => stepI hash test next hist outs v k' y' y')) =
      if v.2.2 then
        2^g * mass (words g) (fun u => idealSum keys hash test (next v) (v :: hist) (u :: outs))
      else keys.length * 2^(g + w) *
        ((if test (v :: hist) outs then 1 else 0) * (2^g * (roundSize (g + w) m * 2^g)^r)) := by
  unfold stepI
  by_cases h : v.2.2 = true
  · simp only [h, ite_true]
    unfold idealSum
    have inner : ∀ k' : K,
        mass (words (g + w)) (fun y' => mass (words g) (fun u =>
          idealW hash test (next v) (v :: hist) (u :: outs) k' (padOf y') (padOf y'))) =
        2^g * mass (words w) (fun p => mass (words g) (fun u =>
          idealW hash test (next v) (v :: hist) (u :: outs) k' p p)) := by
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

/-- `round_refresh` in the reverse direction: the average of the weight in the comparison world
exceeds the average in the real world by no more than the same tolerance. It is obtained by
applying `round_refresh` to the complement of the weight to `C`. -/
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

/-! ## Secrecy of the accumulated key -/

/-- The secrecy tolerance for a session of `r` rounds in absolute numbers. As a fraction of the
total number of variants it is `4r · (1 / 2^(g+w) + 1 / 2^w)`, see `slack_closed`. -/
def slack {K : Type} (keys : List K) (share g w m : Nat) : Nat → Nat
  | 0 => 0
  | r+1 =>
    (keys.length * 2^(g + w))^r *
        (2 * (2^g * (roundSize (g + w) m * 2^g)^r) * outcomes keys (g + w) m w *
          (keys.length + 2^(g + w) * share)) +
      (keys.length * 2^(g + w))^r * (2^g)^(r+1) *
        (2 * (roundSize (g + w) m)^r * outcomes keys (g + w) m w *
          (keys.length + 2^(g + w) * share)) +
      outcomes keys (g + w) m w * ((2^g)^2 * slack keys share g w m r)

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

/-- Induction on rounds. The first round is handled by two applications of `round_refresh`: the
real continuation is moved to the comparison world, and the ideal one is returned from it.
Between them stands the induction hypothesis for a fresh agreed state. -/
private theorem growth_step {K : Type} {g w m share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    plan.Incomplete → ∀ (hist : List (View (g + w) m w)) (outs : List (BitVec g)),
      (keys.length * 2^(g + w))^r * (2^g)^r * realSum keys hash test plan hist outs ≤
        (keys.length * 2^(g + w))^r * idealSum keys hash test plan hist outs +
          slack keys share g w m r := by
  induction plan with
  | done =>
    intro _ hist outs
    simp [realSum, idealSum, realW, idealW, slack]
  | @round r attack next ih =>
    intro inc hist outs
    obtain ⟨hA, hnext⟩ := inc
    -- the real world is no better than the comparison world
    have hR := round_refresh xu attack hA ((roundSize (g + w) m)^r)
      (stepR hash test next hist outs) (stepR_le hash test next hist outs)
    rw [← realSum_round keys hash test attack next hist outs] at hR
    simp only [cmp_stepR] at hR
    -- the comparison world is no better than the ideal one
    have hI := refresh_rev xu attack hA (2^g * (roundSize (g + w) m * 2^g)^r)
      (stepI hash test next hist outs) (stepI_le hash test next hist outs)
    rw [← idealSum_round keys hash test attack next hist outs] at hI
    simp only [cmp_stepI] at hI
    -- pointwise in the round observation: the induction hypothesis
    have point : ∀ v : View (g + w) m w,
        (keys.length * 2^(g + w))^r * (2^g)^(r+1) *
          (if v.2.2 then
            mass (words g) (fun o => realSum keys hash test (next v) (v :: hist) (o :: outs))
          else keys.length * 2^(g + w) *
            ((if test (v :: hist) outs then 1 else 0) * (roundSize (g + w) m)^r)) ≤
        (keys.length * 2^(g + w))^r *
          (if v.2.2 then
            2^g * mass (words g)
              (fun u => idealSum keys hash test (next v) (v :: hist) (u :: outs))
          else keys.length * 2^(g + w) *
            ((if test (v :: hist) outs then 1 else 0) *
              (2^g * (roundSize (g + w) m * 2^g)^r))) +
        (2^g)^2 * slack keys share g w m r := by
      intro v
      by_cases h : v.2.2 = true
      · rw [ite_eq_left h, ite_eq_left h]
        have sm := sum_bound' (words g) ((keys.length * 2^(g + w))^r * (2^g)^r)
          ((keys.length * 2^(g + w))^r) (slack keys share g w m r)
          (fun o => realSum keys hash test (next v) (v :: hist) (o :: outs))
          (fun u => idealSum keys hash test (next v) (v :: hist) (u :: outs))
          (fun o => ih v (hnext v) (v :: hist) (o :: outs))
        rw [WC.words_length] at sm
        have sm' := Nat.mul_le_mul_left (2^g) sm
        have el : (keys.length * 2^(g + w))^r * (2^g)^(r+1) *
            mass (words g) (fun o => realSum keys hash test (next v) (v :: hist) (o :: outs)) =
            2^g * ((keys.length * 2^(g + w))^r * (2^g)^r *
              mass (words g)
                (fun o => realSum keys hash test (next v) (v :: hist) (o :: outs))) := by
          rw [Nat.pow_succ]
          ac_rfl
        have er : (keys.length * 2^(g + w))^r * (2^g * mass (words g)
              (fun u => idealSum keys hash test (next v) (v :: hist) (u :: outs))) +
            (2^g)^2 * slack keys share g w m r =
            2^g * ((keys.length * 2^(g + w))^r * mass (words g)
              (fun u => idealSum keys hash test (next v) (v :: hist) (u :: outs)) +
              2^g * slack keys share g w m r) := by
          rw [Nat.mul_add, Nat.pow_two]
          congr 1 <;> ac_rfl
        rw [el, er]
        exact sm'
      · rw [ite_eq_right h, ite_eq_right h]
        have e : (keys.length * 2^(g + w))^r * (2^g)^(r+1) *
            (keys.length * 2^(g + w) *
              ((if test (v :: hist) outs then 1 else 0) * (roundSize (g + w) m)^r)) =
            (keys.length * 2^(g + w))^r * (keys.length * 2^(g + w) *
              ((if test (v :: hist) outs then 1 else 0) *
                (2^g * (roundSize (g + w) m * 2^g)^r))) := by
          rw [Nat.mul_pow (roundSize (g + w) m) (2^g) r, Nat.pow_succ (2^g) r]
          ac_rfl
        rw [e]
        exact Nat.le_add_right _ _
    -- sum over the outcomes of the round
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

/-- Secrecy of the accumulated key (T6). A session of `r` rounds: in each round Alice delivers a
key of `g + w` bits over `m + 1` channels with a tag of `w` bits; there is one hash key for the
whole session, the tag mask of the first round is common from the start, and the mask of each
following round is the low `w` bits of the key delivered by the previous round. The high `g` bits
of the key of each accepted round go into the output.

The model. The hash is an exact XOR-universal family; the hash key, the initial mask, and Alice's
keys and masks are uniform and independent. In each round the adversary reads at most `m`
channels out of `m + 1`, sees the tag and Bob's answer, shifts or replaces packets as a whole,
replaces the tag arbitrarily, and chooses the next step according to everything he saw (`Plan`).
Both sides stop at the first refusal: Bob's answer reaches Alice unchanged, and the adversary
cannot substitute it.

The statement. Any test that is given all the adversary's observations over the session and all of
Alice's outputs fires in the real world no more often than in the world where the outputs are
replaced by independent uniform strings, plus the tolerance `slack`. As a fraction this is
`4r · (1 / 2^(g+w) + 1 / 2^w)`. -/
theorem growth_secrecy {K : Type} {g w m share r : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool)
    (plan : Plan (g + w) m w r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * (2^g)^r * realSum keys hash test plan [] [] ≤
      (keys.length * 2^(g + w))^r * idealSum keys hash test plan [] [] +
        slack keys share g w m r :=
  growth_step xu test plan incomplete [] []

private theorem outcomes_eq {K : Type} (keys : List K) (L m w : Nat) :
    outcomes keys L m w = roundSize L m * keys.length * 2^w := rfl

/-- The secrecy tolerance in closed form. The total number of variants in the ideal world is
`keys.length * 2^w * (roundSize * 2^g)^r`, and the statement `growth_secrecy` is multiplied by
`(keys.length * 2^(g+w))^r`. In these units the tolerance equals
`4r · (keys.length + 2^(g+w) · share) / (keys.length · 2^(g+w))`, that is,
`4r · (1 / 2^(g+w) + 1 / 2^w)` for an exact XOR-universal family. -/
theorem slack_closed {K : Type} (keys : List K) (share g w m r : Nat) :
    slack keys share g w m r * (keys.length * 2^(g + w)) =
      4 * r * (keys.length + 2^(g + w) * share) *
        ((keys.length * 2^(g + w))^r *
          (keys.length * 2^w * (roundSize (g + w) m * 2^g)^r)) := by
  induction r with
  | zero => simp [slack]
  | succ r ih =>
    rw [slack, Nat.add_mul, Nat.add_mul]
    have t1 : (keys.length * 2^(g + w))^r *
        (2 * (2^g * (roundSize (g + w) m * 2^g)^r) * outcomes keys (g + w) m w *
          (keys.length + 2^(g + w) * share)) * (keys.length * 2^(g + w)) =
        2 * ((keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^(r+1) *
          (keys.length * 2^w * (roundSize (g + w) m * 2^g)^(r+1)))) := by
      rw [outcomes_eq, Nat.pow_succ (keys.length * 2^(g + w)) r,
        Nat.pow_succ (roundSize (g + w) m * 2^g) r]
      ac_rfl
    have t2 : (keys.length * 2^(g + w))^r * (2^g)^(r+1) *
        (2 * (roundSize (g + w) m)^r * outcomes keys (g + w) m w *
          (keys.length + 2^(g + w) * share)) * (keys.length * 2^(g + w)) =
        2 * ((keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^(r+1) *
          (keys.length * 2^w * (roundSize (g + w) m * 2^g)^(r+1)))) := by
      rw [outcomes_eq, Nat.pow_succ (keys.length * 2^(g + w)) r,
        Nat.pow_succ (roundSize (g + w) m * 2^g) r, Nat.pow_succ (2^g) r,
        Nat.mul_pow (roundSize (g + w) m) (2^g) r]
      ac_rfl
    have t3 : outcomes keys (g + w) m w * ((2^g)^2 * slack keys share g w m r) *
        (keys.length * 2^(g + w)) =
        4 * r * ((keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^(r+1) *
          (keys.length * 2^w * (roundSize (g + w) m * 2^g)^(r+1)))) := by
      have move : outcomes keys (g + w) m w * ((2^g)^2 * slack keys share g w m r) *
          (keys.length * 2^(g + w)) =
          outcomes keys (g + w) m w * (2^g)^2 *
            (slack keys share g w m r * (keys.length * 2^(g + w))) := by
        ac_rfl
      rw [move, ih, outcomes_eq, Nat.pow_succ (keys.length * 2^(g + w)) r,
        Nat.pow_succ (roundSize (g + w) m * 2^g) r, Nat.pow_two, Nat.pow_add]
      ac_rfl
    rw [t1, t2, t3, Nat.mul_assoc (4 * (r + 1))]
    generalize (keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^(r+1) *
      (keys.length * 2^w * (roundSize (g + w) m * 2^g)^(r+1))) = unit
    have e : 4 * (r + 1) * unit = 4 * r * unit + 4 * unit := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    rw [e]
    omega

/-! ## Authenticity over the whole session -/

section Forgery

variable {K : Type} {g w m : Nat}

/-- The number of variants of Alice's private randomness for which Bob accepted, in at least one
round, a key different from Alice's key. After the first such forgery all continuations are
counted. -/
def forgeW (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Plan (g + w) m w r → K → BitVec w → BitVec w → Nat
  | _, .done, _, _, _ => 0
  | r+1, .round attack next, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if answer hash attack k padA padB key masks then
        if bobKey hash attack k padA key masks = key then
          forgeW hash (next (sessView hash attack k padA padB key masks)) k (padOf key)
            (padOf (bobKey hash attack k padA key masks))
        else (roundSize (g + w) m)^r
      else 0

/-- The same with a uniform hash key and an initial mask common to the sides. -/
def forgeSum (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : Plan (g + w) m w r) : Nat :=
  mass keys fun k => mass (words w) fun pad => forgeW hash plan k pad pad

private theorem forgeW_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (k : K) (padA padB : BitVec w),
      forgeW hash plan k padA padB ≤ (roundSize (g + w) m)^r := by
  induction plan with
  | done =>
    intro k padA padB
    rw [forgeW]
    exact Nat.zero_le _
  | @round r attack next ih =>
    intro k padA padB
    rw [forgeW]
    calc _ ≤ mass (words (g + w)) (fun _ => mass (tapes (words (g + w)) m)
          (fun _ => (roundSize (g + w) m)^r)) := by
          apply mass_mono
          intro key
          apply mass_mono
          intro masks
          split
          · split
            · exact ih _ _ _ _
            · exact Nat.le_refl _
          · exact Nat.zero_le _
      _ = (roundSize (g + w) m)^(r+1) := by
          rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ, Nat.mul_comm]

/-- The weight "a forgery happened in this round or will happen later". -/
private def stepF (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (next : View (g + w) m w → Plan (g + w) m w r) (v : View (g + w) m w) (k : K)
    (y z : BitVec (g + w)) : Nat :=
  if v.2.2 then
    if z = y then forgeW hash (next v) k (padOf y) (padOf z) else (roundSize (g + w) m)^r
  else 0

private theorem stepF_le (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (next : View (g + w) m w → Plan (g + w) m w r) (v : View (g + w) m w) (k : K)
    (y z : BitVec (g + w)) : stepF hash next v k y z ≤ (roundSize (g + w) m)^r := by
  unfold stepF
  split
  · split
    · exact forgeW_le hash (next v) _ _ _
    · exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem forgeSum_round (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    {r : Nat} (attack : Attack (g + w) m w) (next : View (g + w) m w → Plan (g + w) m w r) :
    forgeSum keys hash (.round attack next) =
      mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
        mass keys fun k => mass (words w) fun pad =>
          stepF hash next (view hash attack k pad key masks) k key
            (if accepted hash attack k pad key masks = true
              then bobKey hash attack k pad key masks else key) := by
  unfold forgeSum
  rw [← swap22]
  apply mass_congr
  intro k
  apply mass_congr
  intro pad
  rw [forgeW]
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  show (if accepted hash attack k pad key masks = true then
      (if bobKey hash attack k pad key masks = key then
        forgeW hash (next (view hash attack k pad key masks)) k (padOf key)
          (padOf (bobKey hash attack k pad key masks))
      else (roundSize (g + w) m)^r)
    else 0) = _
  unfold stepF
  show _ = (if accepted hash attack k pad key masks = true then _ else _)
  by_cases h : accepted hash attack k pad key masks = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem cmp_stepF (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (next : View (g + w) m w → Plan (g + w) m w r) (v : View (g + w) m w) :
    mass keys (fun k' => mass (words (g + w)) (fun y' => stepF hash next v k' y' y')) =
      if v.2.2 then 2^g * forgeSum keys hash (next v) else 0 := by
  unfold stepF
  by_cases h : v.2.2 = true
  · simp only [h, ite_true]
    unfold forgeSum
    have inner : ∀ k' : K,
        mass (words (g + w)) (fun y' => forgeW hash (next v) k' (padOf y') (padOf y')) =
        2^g * mass (words w) (fun p => forgeW hash (next v) k' p p) := by
      intro k'
      rw [mass_split]
      simp only [padOf_joinKey]
      rw [mass_const, WC.words_length]
    rw [mass_congr _ inner, mass_scale_left]
  · simp only [h, ite_false, Bool.false_eq_true]
    rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- The authenticity tolerance for a session of `r` rounds in absolute numbers; the closed form is
in `forgeSlack_closed`. -/
def forgeSlack (keys : List K) (share g w m : Nat) : Nat → Nat
  | 0 => 0
  | r+1 =>
    (keys.length * 2^(g + w))^r *
        (2 * (roundSize (g + w) m)^r * outcomes keys (g + w) m w *
          (keys.length + 2^(g + w) * share)) +
      outcomes keys (g + w) m w * (2^g * forgeSlack keys share g w m r)

private theorem sum_le_const {X : Type} (xs : List X) (c d : Nat) (F : X → Nat)
    (h : ∀ x, c * F x ≤ d) : c * mass xs F ≤ xs.length * d := by
  rw [← mass_scale_left, ← mass_const xs d]
  exact mass_mono xs h

/-- Authenticity over the whole session (T5). The model is the same as in `growth_secrecy`. The
number of variants in which Bob accepted, at least once, a key different from Alice's key does
not exceed `forgeSlack`. The total number of variants is `keys.length * 2^w * roundSize^r`, the
inequality is multiplied by `(keys.length * 2^(g+w))^r`; as a fraction the bound equals
`2r · (1 / 2^(g+w) + 1 / 2^w)`, see `forgeSlack_closed`. -/
theorem session_forgery_bound {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share) {r : Nat}
    (plan : Plan (g + w) m w r) :
    plan.Incomplete →
      (keys.length * 2^(g + w))^r * forgeSum keys hash plan ≤ forgeSlack keys share g w m r := by
  induction plan with
  | done =>
    intro _
    simp [forgeSum, forgeW, forgeSlack, mass_const]
  | @round r attack next ih =>
    intro inc
    obtain ⟨hA, hnext⟩ := inc
    have hF := round_refresh xu attack hA ((roundSize (g + w) m)^r) (stepF hash next)
      (stepF_le hash next)
    rw [← forgeSum_round keys hash attack next] at hF
    simp only [cmp_stepF] at hF
    have point : ∀ v : View (g + w) m w,
        (keys.length * 2^(g + w))^r *
          (if v.2.2 then 2^g * forgeSum keys hash (next v) else 0) ≤
        2^g * forgeSlack keys share g w m r := by
      intro v
      by_cases h : v.2.2 = true
      · rw [ite_eq_left h]
        have e : (keys.length * 2^(g + w))^r * (2^g * forgeSum keys hash (next v)) =
            2^g * ((keys.length * 2^(g + w))^r * forgeSum keys hash (next v)) := by ac_rfl
        rw [e]
        exact Nat.mul_le_mul_left _ (ih v (hnext v))
      · rw [ite_eq_right h, Nat.mul_zero]
        exact Nat.zero_le _
    have summed := sum_le_const (words (g + w)) _ _ _ (fun key =>
      sum_le_const (tapes (words (g + w)) m) _ _ _ (fun masks =>
        sum_le_const keys _ _ _ (fun k =>
          sum_le_const (words w) _ _ _ (fun pad =>
            point (view hash attack k pad key masks)))))
    have size : (words (g + w)).length * ((tapes (words (g + w)) m).length *
        (keys.length * ((words w).length * (2^g * forgeSlack keys share g w m r)))) =
        outcomes keys (g + w) m w * (2^g * forgeSlack keys share g w m r) := by
      unfold outcomes
      rw [WC.words_length, WC.tapes_length, WC.words_length, WC.words_length]
      ac_rfl
    rw [size] at summed
    rw [Nat.pow_succ (keys.length * 2^(g + w)) r, forgeSlack]
    have s1 := Nat.mul_le_mul_left ((keys.length * 2^(g + w))^r) hF
    rw [Nat.mul_add] at s1
    have e1 : (keys.length * 2^(g + w))^r * (keys.length * 2^(g + w)) *
        forgeSum keys hash (Plan.round attack next) =
        (keys.length * 2^(g + w))^r *
          (keys.length * 2^(g + w) * forgeSum keys hash (Plan.round attack next)) := by
      rw [Nat.mul_assoc]
    rw [e1]
    omega

/-- The authenticity tolerance in closed form: in the same units as in `session_forgery_bound`
it equals `2r · (keys.length + 2^(g+w) · share) / (keys.length · 2^(g+w))`. -/
theorem forgeSlack_closed (keys : List K) (share r : Nat) :
    forgeSlack keys share g w m r * (keys.length * 2^(g + w)) =
      2 * r * (keys.length + 2^(g + w) * share) *
        ((keys.length * 2^(g + w))^r * (keys.length * 2^w * (roundSize (g + w) m)^r)) := by
  induction r with
  | zero => simp [forgeSlack]
  | succ r ih =>
    rw [forgeSlack, Nat.add_mul]
    have t1 : (keys.length * 2^(g + w))^r *
        (2 * (roundSize (g + w) m)^r * outcomes keys (g + w) m w *
          (keys.length + 2^(g + w) * share)) * (keys.length * 2^(g + w)) =
        2 * ((keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^(r+1) *
          (keys.length * 2^w * (roundSize (g + w) m)^(r+1)))) := by
      rw [outcomes_eq, Nat.pow_succ (keys.length * 2^(g + w)) r,
        Nat.pow_succ (roundSize (g + w) m) r]
      ac_rfl
    have t2 : outcomes keys (g + w) m w * (2^g * forgeSlack keys share g w m r) *
        (keys.length * 2^(g + w)) =
        2 * r * ((keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^(r+1) *
          (keys.length * 2^w * (roundSize (g + w) m)^(r+1)))) := by
      have move : outcomes keys (g + w) m w * (2^g * forgeSlack keys share g w m r) *
          (keys.length * 2^(g + w)) =
          outcomes keys (g + w) m w * 2^g *
            (forgeSlack keys share g w m r * (keys.length * 2^(g + w))) := by
        ac_rfl
      rw [move, ih, outcomes_eq, Nat.pow_succ (keys.length * 2^(g + w)) r,
        Nat.pow_succ (roundSize (g + w) m) r, Nat.pow_add]
      ac_rfl
    rw [t1, t2, Nat.mul_assoc (2 * (r + 1))]
    generalize (keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^(r+1) *
      (keys.length * 2^w * (roundSize (g + w) m)^(r+1))) = unit
    have e : 2 * (r + 1) * unit = 2 * r * unit + 2 * unit := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    rw [e]
    omega

end Forgery

/-! ## The honest session and accounting of consumption -/

section Honest

variable {K : Type} {g w m : Nat}

/-- An adversary who in each round only reads the channels `taps`. -/
def passivePlan (L w : Nat) {m : Nat} (taps : Tape Bool (m+1)) : (r : Nat) → Plan L m w r
  | 0 => .done
  | r+1 => .round (Attack.passive taps) (fun _ => passivePlan L w taps r)

/-- The total number of variants of the real world: `roundSize` per round, whatever the course of
the session. The initial secret is not included in this number and does not depend on `r`. -/
theorem realW_total (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K) (padA padB : BitVec w),
      realW hash (fun _ _ => true) plan hist outs k padA padB = (roundSize (g + w) m)^r := by
  induction plan with
  | done =>
    intro hist outs k padA padB
    simp [realW]
  | @round r attack next ih =>
    intro hist outs k padA padB
    rw [realW]
    refine Eq.trans (mass_congr
      (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => (roundSize (g + w) m)^r)) _
      (fun key => mass_congr (g := fun _ => (roundSize (g + w) m)^r) _ (fun masks => ?_))) ?_
    · split
      · exact ih _ _ _ _ _ _
      · simp
    · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ, Nat.mul_comm]

/-- The honest session. If the adversary only reads channels, all `r` rounds are accepted: for any
hash key, initial mask and private randomness of Alice, she ends up with exactly `r` outputs of
`g` bits. The counter counts the variants with `n` outputs. -/
theorem honest_session (hash : K → BitVec (g + w) → BitVec w) (taps : Tape Bool (m+1))
    (n : Nat) :
    ∀ (r : Nat) (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K)
      (pad : BitVec w),
      realW hash (fun _ o => decide (o.length = n)) (passivePlan (g + w) w taps r) hist outs
        k pad pad = if outs.length + r = n then (roundSize (g + w) m)^r else 0 := by
  intro r
  induction r with
  | zero =>
    intro hist outs k pad
    simp [passivePlan, realW]
  | succ r ih =>
    intro hist outs k pad
    rw [passivePlan, realW]
    have body : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        (if answer hash (Attack.passive taps) k pad pad key masks = true then
          realW hash (fun _ o => decide (o.length = n)) (passivePlan (g + w) w taps r)
            (sessView hash (Attack.passive taps) k pad pad key masks :: hist)
            (outOf key :: outs) k (padOf key)
            (padOf (bobKey hash (Attack.passive taps) k pad key masks))
        else (if (fun (_ : List (View (g + w) m w)) (o : List (BitVec g)) =>
            decide (o.length = n))
            (sessView hash (Attack.passive taps) k pad pad key masks :: hist) outs = true
          then 1 else 0) * (roundSize (g + w) m)^r) =
        if outs.length + (r + 1) = n then (roundSize (g + w) m)^r else 0 := by
      intro key masks
      have honest := honest_round hash taps k pad key masks
      have ok : answer hash (Attack.passive taps) k pad pad key masks = true := honest.2
      rw [ite_eq_left ok, honest.1, ih]
      have len : (outOf key :: outs).length + r = outs.length + (r + 1) := by
        simp only [List.length_cons]
        omega
      rw [len]
    simp only [body]
    rw [mass_const, mass_const, ← Nat.mul_assoc, round_count]
    split
    · rw [Nat.pow_succ, Nat.mul_comm]
    · rw [Nat.mul_zero]

/-- In an honest session the sides agree. If the adversary only reads channels (any, even all of
them), then for any hash key, common initial mask and private randomness of Alice the counter of
forgeries is zero: Bob in no round accepts a key different from Alice's. Together with
`honest_session` (all `r` rounds are accepted) this means that the keys of the sides coincide in
all `r` rounds. -/
theorem honest_session_no_forgery (hash : K → BitVec (g + w) → BitVec w)
    (taps : Tape Bool (m+1)) :
    ∀ (r : Nat) (k : K) (pad : BitVec w),
      forgeW hash (passivePlan (g + w) w taps r) k pad pad = 0 := by
  intro r
  induction r with
  | zero =>
    intro k pad
    simp [passivePlan, forgeW]
  | succ r ih =>
    intro k pad
    rw [passivePlan, forgeW]
    refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => 0)) _
      (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
    · have honest := honest_round hash taps k pad key masks
      have ok : answer hash (Attack.passive taps) k pad pad key masks = true := honest.2
      rw [ite_eq_left ok, ite_eq_left honest.1, honest.1]
      exact ih k (padOf key)
    · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- Accounting of consumption for key growth (T8): four equalities about sizes. Alice's private
randomness per round is a key and `m` masks, `(m+1)·(g+w)` bits in total. The delivered key of
`g + w` bits is an output of `g` bits and a mask of the next round of `w` bits: a round consumes
`w` bits of the common secret (the tag mask) and returns as many, a net gain of `g` bits. The
outputs of `r` accepted rounds are `g·r` bits. The common secret for the matrix hash is a hash key
and one mask, `(g+w)·w + w` bits for any number of rounds. -/
theorem growth_accounting (g w m r : Nat) :
    roundSize (g + w) m = 2^((m + 1) * (g + w)) ∧
    (words (g + w)).length = (words g).length * (words w).length ∧
    (tapes (words g) r).length = 2^(g * r) ∧
    (WC.matrixKeys w (g + w)).length * (words w).length = 2^((g + w) * w + w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold roundSize
    rw [← Nat.pow_succ', ← Nat.pow_mul, Nat.mul_comm]
  · rw [WC.words_length, WC.words_length, WC.words_length, Nat.pow_add]
  · rw [WC.tapes_length, WC.words_length, ← Nat.pow_mul]
  · rw [WC.tapes_length, WC.words_length, ← Nat.pow_mul, ← Nat.pow_add,
      Nat.mul_comm w (g + w)]

/-- The total number of variants of the ideal world: `roundSize * 2^g` per round. -/
theorem idealW_total (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K) (padA padB : BitVec w),
      idealW hash (fun _ _ => true) plan hist outs k padA padB =
        (roundSize (g + w) m * 2^g)^r := by
  induction plan with
  | done =>
    intro hist outs k padA padB
    simp [idealW]
  | @round r attack next ih =>
    intro hist outs k padA padB
    rw [idealW]
    refine Eq.trans (mass_congr
      (g := fun _ => mass (tapes (words (g + w)) m)
        (fun _ => 2^g * (roundSize (g + w) m * 2^g)^r)) _
      (fun key => mass_congr (g := fun _ => 2^g * (roundSize (g + w) m * 2^g)^r) _
        (fun masks => ?_))) ?_
    · split
      · rw [mass_congr _ (fun u => ih _ _ _ _ _ _), mass_const, WC.words_length]
      · simp
    · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ]
      ac_rfl

/-- A reading adversary with an incomplete set of channels is an admissible strategy for any
number of rounds: the conditions of the session theorems are non-empty. -/
theorem passivePlan_incomplete {L w m : Nat} (taps : Tape Bool (m+1)) (closed : tapped taps ≤ m) :
    ∀ r : Nat, (passivePlan L w taps r).Incomplete
  | 0 => trivial
  | r+1 => ⟨closed, fun _ => passivePlan_incomplete taps closed r⟩

end Honest

/-! ## The matrix hash -/

/-- Key growth with the matrix hash from `WegmanCarter.lean`. A tag of `w + 1` bits, a round
output of `g` bits, the initial common secret of `(g + w + 1)·(w + 1) + (w + 1)` bits for any
number of rounds. For any strategy of an adversary who in each round reads not all channels, both
guarantees of the session hold: secrecy of the accumulated key and authenticity. -/
theorem matrix_growth {g w m r : Nat} (plan : Plan (g + (w+1)) m (w+1) r)
    (incomplete : plan.Incomplete)
    (test : List (View (g + (w+1)) m (w+1)) → List (BitVec g) → Bool) :
    ((WC.matrixKeys (w+1) (g + (w+1))).length * 2^(g + (w+1)))^r * (2^g)^r *
        realSum (WC.matrixKeys (w+1) (g + (w+1))) bitHash test plan [] [] ≤
      ((WC.matrixKeys (w+1) (g + (w+1))).length * 2^(g + (w+1)))^r *
        idealSum (WC.matrixKeys (w+1) (g + (w+1))) bitHash test plan [] [] +
        slack (WC.matrixKeys (w+1) (g + (w+1))) ((2^(w+1))^(g + w)) g (w+1) m r ∧
    ((WC.matrixKeys (w+1) (g + (w+1))).length * 2^(g + (w+1)))^r *
        forgeSum (WC.matrixKeys (w+1) (g + (w+1))) bitHash plan ≤
      forgeSlack (WC.matrixKeys (w+1) (g + (w+1))) ((2^(w+1))^(g + w)) g (w+1) m r :=
  ⟨growth_secrecy (matrix_exact_xu (w+1) (g + w)) test plan incomplete,
    session_forgery_bound (matrix_exact_xu (w+1) (g + w)) plan incomplete⟩

/-! ## Examples: the definitions are non-empty -/

/-- The attack for the examples: a 1-bit output, a 1-bit tag, two channels. The adversary reads
the second channel, replaces the packet of the first channel by zero, and does not touch the tag.
The replacement coincides with the real packet in one case out of four. -/
def demoAttack : Attack (1 + 1) 1 1 :=
  ⟨.cons false (.cons true .nil), fun _ t => (.cons (.overwrite 0) (.cons (.shift 0) .nil), t)⟩

/-- The strategy for the examples: `demoAttack` in each of the `r` rounds, whatever the adversary
sees. -/
def demoPlan : (r : Nat) → Plan (1 + 1) 1 1 r
  | 0 => .done
  | r+1 => .round demoAttack (fun _ => demoPlan r)

/-- `demoPlan` reads one channel out of two: the condition `Plan.Incomplete` holds. -/
theorem demoPlan_incomplete : ∀ r : Nat, (demoPlan r).Incomplete
  | 0 => trivial
  | r+1 => ⟨by decide, fun _ => demoPlan_incomplete r⟩

/-- A test for `demoPlan 1`: "Bob accepted, and Alice's output equals the high bit of the packet
seen". -/
def demoTest : List (View (1 + 1) 1 1) → List (BitVec 1) → Bool
  | [(.cons _ (.cons (some packet) .nil), _, true)], [out] =>
    decide (out = outOf (g := 1) (w := 1) packet)
  | _, _ => false

/-- The forgery event is non-empty, and the bound `session_forgery_bound` cannot be replaced by
zero. Under `demoPlan` Bob accepts a foreign key in 48 variants out of 128 in one round and in
960 out of 2048 in two: fractions `3/8` and `15/32`. A second attempt appears when the
replacement in the first round coincided with the real packet and the session continued. With
such small parameters the bound of the theorem exceeds one; the example shows only that `forgeSum`
counts real forgeries. -/
theorem demoPlan_forgery_counts :
    forgeSum (WC.matrixKeys 1 (1 + 1)) bitHash (demoPlan 1) = 48 ∧
    (WC.matrixKeys 1 (1 + 1)).length * 2^1 * (roundSize (1 + 1) 1)^1 = 128 ∧
    forgeSum (WC.matrixKeys 1 (1 + 1)) bitHash (demoPlan 2) = 960 ∧
    (WC.matrixKeys 1 (1 + 1)).length * 2^1 * (roundSize (1 + 1) 1)^2 = 2048 := by
  decide

/-- In the session secrecy is not perfect, and the tolerance of `growth_secrecy` cannot be
replaced by zero. Under `demoPlan 1` the test `demoTest` fires in the real world in 48 variants
out of 128, and in the world with an independent output in 80 out of 256: fractions `3/8` and
`5/16`, a difference of `1/16`. Bob's answer turns into a test of a guess of the key, as in
`AuthRound.overwrite_tests_a_guess`. -/
theorem demoPlan_guess_counts :
    realSum (WC.matrixKeys 1 (1 + 1)) bitHash demoTest (demoPlan 1) [] [] = 48 ∧
    (WC.matrixKeys 1 (1 + 1)).length * 2^1 * (roundSize (1 + 1) 1)^1 = 128 ∧
    idealSum (WC.matrixKeys 1 (1 + 1)) bitHash demoTest (demoPlan 1) [] [] = 80 ∧
    (WC.matrixKeys 1 (1 + 1)).length * 2^1 * (roundSize (1 + 1) 1 * 2^1)^1 = 256 := by
  decide

end KeyGrowth
