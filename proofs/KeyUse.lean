import KeyGrowth

set_option autoImplicit false

/-!
# Using the key: data under a one-time pad and a tag

The key grown by a session from `KeyGrowth.lean` is spent on data packets. The output of a round
is a piece of key of `d + v` bits: the high `d` bits serve as a one-time pad for one message,
the low `v` bits as the mask of the tag of its ciphertext. A packet is a pair "ciphertext, tag".
Exactly one piece goes to a packet, and every piece is used once. The key of a rejected round
does not enter the outputs and is not used.

* `agreed_key_upper`, `agreed_key_lower`: the keys of both sides together are indistinguishable
  from an ideal common key: the sides have one and the same uniform tape, independent of the
  observations of the adversary. The slack is `agreedSlack`, in fractions
  `6r · (1 / 2^(g+w) + 1 / 2^w)` (`agreedSlack_closed`).
* `key_use_bound`, `key_use_indist`: transfer of any property from the ideal key to the grown
  one.
* `ideal_data_forgery`, `ideal_data_secrecy`: authenticity and secrecy of a series of packets
  on the ideal key; authenticity is reduced to `WC.adaptive_bound`.
* `data_forgery_bound`, `data_secrecy`: the same on the grown key (T10).
* `open_seal`, `honest_data`, `honest_use`: correctness.
* `use_accounting`, `traffic_accounting`: accounting of key consumption and of transmission.
* `matrix_use`: both guarantees for matrix hashes.
* `reused_chunk_leaks`, `known_hash_forges`, `demo_forgery_counts`, `demo_read_counts`:
  boundaries of the assumptions and examples.

What is assumed and where it is recorded:
* Everything that `KeyGrowth.growth_secrecy` assumes: A1 (`Plan.Incomplete`), A2, A3; the
  adversary shifts or replaces a sealed packet only as a whole; the sides stop at the first
  rejection; Bob's answer in the session reaches Alice unchanged.
* A hash key of the data tag is added to the common secret of A3. It ranges over the list
  `dkeys`: it is uniform, independent of everything else and unknown to the adversary. The
  family of hashes is required to be `WC.AXU`. This is a separate key, not the hash key of the
  rounds; its length does not depend on the number of rounds and packets. It is not needed for
  the secrecy of the data.
* Order: first the whole session, then the data. The adversary chooses the strategy of the data
  phase from everything it saw in the session (`data : List View → DataPlan`).
* In the data phase the adversary (`DataPlan`) assigns Alice's messages, sees the honest
  packets, replaces them arbitrarily and sees Bob's answers. In each slot Bob receives exactly
  one packet, and both sides spend one piece of key each, whatever the answer. The adversary
  is not bounded in computation.

What is not here. Interleaving of the rounds of the session and the data packets. Loss,
repetition and reordering of data packets: the slots of the two sides run in sync. Use of the
hash key of the rounds for the data tags. Hash families with a short key: for a matrix hash
the key of the data tag is `d · v` bits. Replacement of Bob's answer in the session and partial
replacement of a sealed packet, as in `KeyGrowth.lean`.
-/

namespace KeyUse

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped)
open Counting
open AuthRound
open KeyGrowth

/-! ## Keys of both sides -/

section Pair

variable {K : Type} {g w m : Nat}

/-- The real world with the outputs of both sides. The same as `KeyGrowth.realW`, but the test
receives both Alice's outputs and Bob's outputs: in an accepted round Alice appends the high
bits of her key, and Bob the high bits of the key he assembled. -/
def pairW (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool) :
    {r : Nat} → Plan (g + w) m w r → List (View (g + w) m w) → List (BitVec g) →
      List (BitVec g) → K → BitVec w → BitVec w → Nat
  | _, .done, hist, outsA, outsB, _, _, _ => if test hist outsA outsB then 1 else 0
  | r+1, .round attack next, hist, outsA, outsB, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if answer hash attack k padA padB key masks then
        pairW hash test (next (sessView hash attack k padA padB key masks))
          (sessView hash attack k padA padB key masks :: hist) (outOf key :: outsA)
          (outOf (bobKey hash attack k padA key masks) :: outsB) k
          (padOf key) (padOf (bobKey hash attack k padA key masks))
      else
        (if test (sessView hash attack k padA padB key masks :: hist) outsA outsB then 1 else 0) *
          (roundSize (g + w) m)^r

/-- The same with a uniform hash key and an initial mask common to the sides. -/
def pairSum (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) : Nat :=
  mass keys fun k => mass (words w) fun pad => pairW hash test plan [] [] [] k pad pad

private theorem round_count (L m : Nat) :
    (words L).length * (tapes (words L) m).length = roundSize L m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

private theorem pairW_le (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (hist : List (View (g + w) m w)) (outsA outsB : List (BitVec g)) (k : K)
      (padA padB : BitVec w),
      pairW hash test plan hist outsA outsB k padA padB ≤ (roundSize (g + w) m)^r := by
  induction plan with
  | done =>
    intro hist outsA outsB k padA padB
    rw [pairW]
    split <;> simp
  | @round r attack next ih =>
    intro hist outsA outsB k padA padB
    rw [pairW]
    calc _ ≤ mass (words (g + w)) (fun _ => mass (tapes (words (g + w)) m)
            (fun _ => (roundSize (g + w) m)^r)) := by
          apply mass_mono
          intro key
          apply mass_mono
          intro masks
          split
          · exact ih _ _ _ _ _ _ _
          · split <;> simp
      _ = _ := by
          rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ, Nat.mul_comm]

/-- Normalization of the count: the test and its negation together give all `roundSize^r`
variants. -/
theorem pairW_compl (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (hist : List (View (g + w) m w)) (outsA outsB : List (BitVec g)) (k : K)
      (padA padB : BitVec w),
      pairW hash test plan hist outsA outsB k padA padB +
        pairW hash (fun h a b => !test h a b) plan hist outsA outsB k padA padB =
          (roundSize (g + w) m)^r := by
  induction plan with
  | done =>
    intro hist outsA outsB k padA padB
    rw [pairW, pairW]
    cases test hist outsA outsB <;> simp
  | @round r attack next ih =>
    intro hist outsA outsB k padA padB
    rw [pairW, pairW, ← mass_add]
    refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m)
      (fun _ => (roundSize (g + w) m)^r)) _ (fun key => ?_)) ?_
    · rw [← mass_add]
      apply mass_congr
      intro masks
      by_cases ha : answer hash attack k padA padB key masks = true
      · rw [ite_eq_left ha, ite_eq_left ha]
        exact ih _ _ _ _ _ _ _
      · rw [ite_eq_right ha, ite_eq_right ha]
        cases test (sessView hash attack k padA padB key masks :: hist) outsA outsB <;> simp
    · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ, Nat.mul_comm]

/-- The same for the ideal world: `(roundSize * 2^g)^r` variants in total. -/
theorem idealW_compl (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K) (padA padB : BitVec w),
      idealW hash test plan hist outs k padA padB +
        idealW hash (fun h o => !test h o) plan hist outs k padA padB =
          (roundSize (g + w) m * 2^g)^r := by
  induction plan with
  | done =>
    intro hist outs k padA padB
    rw [idealW, idealW]
    cases test hist outs <;> simp
  | @round r attack next ih =>
    intro hist outs k padA padB
    rw [idealW, idealW, ← mass_add]
    refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m)
      (fun _ => 2^g * (roundSize (g + w) m * 2^g)^r)) _ (fun key => ?_)) ?_
    · rw [← mass_add]
      apply mass_congr
      intro masks
      by_cases ha : answer hash attack k padA padB key masks = true
      · rw [ite_eq_left ha, ite_eq_left ha, ← mass_add,
          mass_congr _ (fun u => ih _ _ _ _ _ _), mass_const, WC.words_length]
      · rw [ite_eq_right ha, ite_eq_right ha]
        cases test (sessView hash attack k padA padB key masks :: hist) outs <;> simp
    · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ]
      ac_rfl

/-- The count with the outputs of both sides does not exceed Alice's count for the same test on
equal outputs plus the count of forgeries: as long as there was no forgery, the outputs of the
sides coincide. -/
theorem pairW_le_real_add_forge (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K) (padA padB : BitVec w),
      pairW hash test plan hist outs outs k padA padB ≤
        realW hash (fun h o => test h o o) plan hist outs k padA padB +
          forgeW hash plan k padA padB := by
  induction plan with
  | done =>
    intro hist outs k padA padB
    rw [pairW, realW, forgeW]
    exact Nat.le_add_right _ _
  | @round r attack next ih =>
    intro hist outs k padA padB
    rw [pairW, realW, forgeW, ← mass_add]
    apply mass_mono
    intro key
    rw [← mass_add]
    apply mass_mono
    intro masks
    by_cases ha : answer hash attack k padA padB key masks = true
    · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha]
      by_cases hb : bobKey hash attack k padA key masks = key
      · rw [ite_eq_left hb, hb]
        exact ih _ _ _ _ _ _
      · rw [ite_eq_right hb]
        exact Nat.le_trans (pairW_le hash test _ _ _ _ _ _ _) (Nat.le_add_left _ _)
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha]
      exact Nat.le_add_right _ _

/-- Normalization of `pairSum`: `keys.length * 2^w * roundSize^r` variants in total. -/
theorem pairSum_compl (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    pairSum keys hash test plan + pairSum keys hash (fun h a b => !test h a b) plan =
      keys.length * 2^w * (roundSize (g + w) m)^r := by
  unfold pairSum
  rw [← mass_add]
  have each : ∀ k : K,
      mass (words w) (fun pad => pairW hash test plan [] [] [] k pad pad) +
        mass (words w) (fun pad => pairW hash (fun h a b => !test h a b) plan [] [] [] k pad pad) =
          2^w * (roundSize (g + w) m)^r := by
    intro k
    rw [← mass_add, mass_congr _ (fun pad => pairW_compl hash test plan [] [] [] k pad pad),
      mass_const, WC.words_length]
  rw [mass_congr _ each, mass_const, Nat.mul_assoc]

/-- Normalization of `idealSum`: `keys.length * 2^w * (roundSize * 2^g)^r` variants in
total. -/
theorem idealSum_compl (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    idealSum keys hash test plan [] [] + idealSum keys hash (fun h o => !test h o) plan [] [] =
      keys.length * 2^w * (roundSize (g + w) m * 2^g)^r := by
  unfold idealSum
  rw [← mass_add]
  have each : ∀ k : K,
      mass (words w) (fun pad => idealW hash test plan [] [] k pad pad) +
        mass (words w) (fun pad => idealW hash (fun h o => !test h o) plan [] [] k pad pad) =
          2^w * (roundSize (g + w) m * 2^g)^r := by
    intro k
    rw [← mass_add, mass_congr _ (fun pad => idealW_compl hash test plan [] [] k pad pad),
      mass_const, WC.words_length]
  rw [mass_congr _ each, mass_const, Nat.mul_assoc]

/-- Slack for the keys of both sides: the secrecy slack of Alice's outputs plus the
authenticity slack of the session in the same units. The closed form is in
`agreedSlack_closed`. -/
def agreedSlack {K : Type} (keys : List K) (share g w m r : Nat) : Nat :=
  slack keys share g w m r + (2^g)^r * forgeSlack keys share g w m r

/-- The keys of both sides against an ideal common key, upper bound. The model is the same as
in `growth_secrecy`. Any test that is given all the observations of the adversary over the
session, Alice's outputs and Bob's outputs, fires in the real world no more often than in the
ideal one, where both sides have the same independent uniform outputs, plus the slack
`agreedSlack`. Follows from `growth_secrecy` and `session_forgery_bound`. -/
theorem agreed_key_upper {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share)
    (test : List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * (2^g)^r * pairSum keys hash test plan ≤
      (keys.length * 2^(g + w))^r * idealSum keys hash (fun h o => test h o o) plan [] [] +
        agreedSlack keys share g w m r := by
  have h1 := growth_secrecy xu (fun h o => test h o o) plan incomplete
  have h2 := session_forgery_bound xu plan incomplete
  have h3 : pairSum keys hash test plan ≤
      realSum keys hash (fun h o => test h o o) plan [] [] + forgeSum keys hash plan := by
    unfold pairSum realSum forgeSum
    rw [← mass_add]
    apply mass_mono
    intro k
    rw [← mass_add]
    apply mass_mono
    intro pad
    exact pairW_le_real_add_forge hash test plan [] [] k pad pad
  have h4 := Nat.mul_le_mul_left ((keys.length * 2^(g + w))^r * (2^g)^r) h3
  rw [Nat.mul_add] at h4
  have h5 := Nat.mul_le_mul_left ((2^g)^r) h2
  have e : (keys.length * 2^(g + w))^r * (2^g)^r * forgeSum keys hash plan =
      (2^g)^r * ((keys.length * 2^(g + w))^r * forgeSum keys hash plan) := by ac_rfl
  rw [e] at h4
  unfold agreedSlack
  omega

/-- The same in the other direction: in the ideal world the test fires no more often than in
the real one, plus the slack `agreedSlack`. Together with `agreed_key_upper` this is
indistinguishability in both directions. -/
theorem agreed_key_lower {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share)
    (test : List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * idealSum keys hash (fun h o => test h o o) plan [] [] ≤
      (keys.length * 2^(g + w))^r * (2^g)^r * pairSum keys hash test plan +
        agreedSlack keys share g w m r := by
  have up := agreed_key_upper xu (fun h a b => !test h a b) plan incomplete
  have cp := congrArg (fun t => (keys.length * 2^(g + w))^r * (2^g)^r * t)
    (pairSum_compl keys hash test plan)
  have ci := congrArg (fun t => (keys.length * 2^(g + w))^r * t)
    (idealSum_compl keys hash (fun h o => test h o o) plan)
  simp only [Nat.mul_add] at cp ci
  have tot : (keys.length * 2^(g + w))^r * (2^g)^r *
      (keys.length * 2^w * (roundSize (g + w) m)^r) =
      (keys.length * 2^(g + w))^r * (keys.length * 2^w * (roundSize (g + w) m * 2^g)^r) := by
    rw [Nat.mul_pow (roundSize (g + w) m) (2^g) r]
    ac_rfl
  rw [tot] at cp
  omega

/-- The slack for the keys of both sides in closed form. In the same units as in
`slack_closed`, it equals `6r · (keys.length + 2^(g+w) · share) / (keys.length · 2^(g+w))`,
that is, `6r · (1 / 2^(g+w) + 1 / 2^w)` for an exact XOR-universal family. -/
theorem agreedSlack_closed (keys : List K) (share g w m r : Nat) :
    agreedSlack keys share g w m r * (keys.length * 2^(g + w)) =
      6 * r * (keys.length + 2^(g + w) * share) *
        ((keys.length * 2^(g + w))^r *
          (keys.length * 2^w * (roundSize (g + w) m * 2^g)^r)) := by
  unfold agreedSlack
  rw [Nat.add_mul, slack_closed,
    Nat.mul_assoc ((2^g)^r) (forgeSlack keys share g w m r) (keys.length * 2^(g + w)),
    forgeSlack_closed, Nat.mul_pow (roundSize (g + w) m) (2^g) r]
  have e2 : (2^g)^r * (2 * r * (keys.length + 2^(g + w) * share) *
      ((keys.length * 2^(g + w))^r * (keys.length * 2^w * (roundSize (g + w) m)^r))) =
      2 * (r * ((keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^r *
        (keys.length * 2^w * ((roundSize (g + w) m)^r * (2^g)^r))))) := by ac_rfl
  have e4 : 4 * r * (keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^r *
      (keys.length * 2^w * ((roundSize (g + w) m)^r * (2^g)^r))) =
      4 * (r * ((keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^r *
        (keys.length * 2^w * ((roundSize (g + w) m)^r * (2^g)^r))))) := by ac_rfl
  have e6 : 6 * r * (keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^r *
      (keys.length * 2^w * ((roundSize (g + w) m)^r * (2^g)^r))) =
      6 * (r * ((keys.length + 2^(g + w) * share) * ((keys.length * 2^(g + w))^r *
        (keys.length * 2^w * ((roundSize (g + w) m)^r * (2^g)^r))))) := by ac_rfl
  rw [e2, e4, e6]
  omega

end Pair

/-! ## Tapes and lists -/

/-- A tape as a list. -/
def toList {T : Type} : {n : Nat} → Tape T n → List T
  | _, .nil => []
  | _, .cons x xs => x :: toList xs

/-- Elementwise application of a function to a tape. -/
def tmap {S T : Type} (f : S → T) : {n : Nat} → Tape S n → Tape T n
  | _, .nil => .nil
  | _, .cons x xs => .cons (f x) (tmap f xs)

/-- A tape of key pieces is an independent pad tape and mask tape: the sum over tapes of pieces
equals the sum over pairs of tapes. -/
theorem mass_tapes_split {d v : Nat} :
    ∀ (n : Nat) (F : Tape (BitVec d) n → Tape (BitVec v) n → Nat),
      mass (tapes (words (d + v)) n) (fun us => F (tmap outOf us) (tmap padOf us)) =
        mass (tapes (words d) n) (fun as => mass (tapes (words v) n) (fun bs => F as bs))
  | 0, F => by
    rw [mass_tapes_zero, mass_tapes_zero, mass_tapes_zero]
    rfl
  | n+1, F => by
    rw [mass_tapes, mass_split, mass_tapes]
    apply mass_congr
    intro a
    have inner : ∀ b : BitVec v,
        mass (tapes (words (d + v)) n) (fun us =>
          F (tmap outOf (Tape.cons (joinKey a b) us))
            (tmap padOf (Tape.cons (joinKey a b) us))) =
        mass (tapes (words d) n) (fun as => mass (tapes (words v) n) (fun bs =>
          F (.cons a as) (.cons b bs))) := by
      intro b
      have e := mass_tapes_split n (fun as bs => F (.cons a as) (.cons b bs))
      simpa only [tmap, outOf_joinKey, padOf_joinKey] using e
    rw [mass_congr _ inner, mass_swap]
    apply mass_congr
    intro as
    rw [mass_tapes]

/-! ## Data packets -/

section Data

variable {d v : Nat}

/-- A data packet: a ciphertext of `d` bits and a tag of the ciphertext of `v` bits. -/
abbrev Packet (d v : Nat) : Type := BitVec d × BitVec v

/-- Alice seals the message `x` with the key piece `chunk` of `d + v` bits: the high `d` bits of
the piece are the one-time pad, the low `v` bits are the mask of the tag. The tag is computed
over the ciphertext. -/
def sealPacket (h : BitVec d → BitVec v) (chunk : BitVec (d + v)) (x : BitVec d) : Packet d v :=
  (x ^^^ outOf chunk, tag h (padOf chunk) (x ^^^ outOf chunk))

/-- Bob's check: the tag of the arrived ciphertext agrees with the arrived tag. -/
def verify (h : BitVec d → BitVec v) (chunk : BitVec (d + v)) (y : Packet d v) : Bool :=
  decide (tag h (padOf chunk) y.1 = y.2)

/-- Bob outputs the text only when the tag agrees: he removes the pad from the arrived
ciphertext. -/
def openPacket (h : BitVec d → BitVec v) (chunk : BitVec (d + v)) (y : Packet d v) :
    Option (BitVec d) :=
  if verify h chunk y then some (y.1 ^^^ outOf chunk) else none

/-- An honest packet passes the check with the same key piece. -/
theorem verify_seal (h : BitVec d → BitVec v) (chunk : BitVec (d + v)) (x : BitVec d) :
    verify h chunk (sealPacket h chunk x) = true := by
  simp [verify, sealPacket]

/-- Correctness of a packet: with the same key piece Bob opens Alice's packet and gets her
text. -/
theorem open_seal (h : BitVec d → BitVec v) (chunk : BitVec (d + v)) (x : BitVec d) :
    openPacket h chunk (sealPacket h chunk x) = some x := by
  rw [openPacket, ite_eq_left (verify_seal h chunk x)]
  simp [sealPacket, xor_cancel_right]

/-- The strategy of the adversary in the data phase. In each slot it assigns Alice's message
(a chosen-plaintext attack), sees the honest packet, chooses the packet that will reach Bob,
and receives Bob's answer. Further behavior depends on the packet seen and on the answer.
There is no loss or reordering: in each slot Bob receives exactly one packet. -/
inductive DataPlan (d v : Nat) : Type where
  | done : DataPlan d v
  | send (message : BitVec d) (deliver : Packet d v → Packet d v)
      (next : Packet d v → Bool → DataPlan d v) : DataPlan d v

/-- What the adversary sees in one slot: the honest packet and Bob's answer. -/
abbrev Seen (d v : Nat) : Type := Packet d v × Bool

/-- The observations of the adversary in the data phase. Alice takes key pieces from the first
list, Bob from the second; each slot uses one piece on each side, whatever the answer. The
phase ends when the strategy or the key is exhausted. -/
def dataViews (h : BitVec d → BitVec v) :
    DataPlan d v → List (BitVec (d + v)) → List (BitVec (d + v)) → List (Seen d v)
  | .send x deliver next, a :: as, b :: bs =>
    (sealPacket h a x, verify h b (deliver (sealPacket h a x))) ::
      dataViews h (next (sealPacket h a x) (verify h b (deliver (sealPacket h a x)))) as bs
  | _, _, _ => []

/-- A forgery in the data phase: in at least one slot Bob accepted a packet and obtained a text
different from Alice's message in that slot. -/
def dataForged (h : BitVec d → BitVec v) :
    DataPlan d v → List (BitVec (d + v)) → List (BitVec (d + v)) → Bool
  | .send x deliver next, a :: as, b :: bs =>
    (verify h b (deliver (sealPacket h a x)) &&
        decide ((deliver (sealPacket h a x)).1 ^^^ outOf b ≠ x)) ||
      dataForged h (next (sealPacket h a x) (verify h b (deliver (sealPacket h a x)))) as bs
  | _, _, _ => false

private theorem dataViews_nil (h : BitVec d → BitVec v) (plan : DataPlan d v) :
    dataViews h plan [] [] = [] := by
  cases plan <;> rfl

/-- The same strategy with all of Alice's messages replaced by zeros. Two strategies with equal
`blank` differ only in the messages. -/
def DataPlan.blank : DataPlan d v → DataPlan d v
  | .done => .done
  | .send _ deliver next => .send 0 deliver (fun p ok => (next p ok).blank)

/-- Honest delivery: Alice sends the messages from the list, the adversary passes the packets
on as they are. -/
def relay : List (BitVec d) → DataPlan d v
  | [] => .done
  | x :: xs => .send x (fun p => p) (fun _ _ => relay xs)

/-- Correctness of a series. With honest delivery and equal key pieces on the two sides there
are no forgeries and Bob accepts every packet: by `open_seal` he obtains Alice's text. -/
theorem honest_data (h : BitVec d → BitVec v) :
    ∀ (xs : List (BitVec d)) (chunks : List (BitVec (d + v))),
      dataForged h (relay xs) chunks chunks = false ∧
        ∀ s ∈ dataViews h (relay xs) chunks chunks, s.2 = true
  | [], chunks => by
    constructor
    · cases chunks <;> rfl
    · intro s hs
      cases chunks <;> simp [relay, dataViews] at hs
  | x :: xs, [] => by
    constructor
    · rfl
    · intro s hs
      simp [relay, dataViews] at hs
  | x :: xs, u :: us => by
    have ih := honest_data h xs us
    constructor
    · simp [relay, dataForged, sealPacket, xor_cancel_right, ih.1]
    · intro s hs
      simp only [relay, dataViews, List.mem_cons] at hs
      cases hs with
      | inl e => rw [e]; exact verify_seal h u x
      | inr e => exact ih.2 s e

/-! ## Secrecy of a series of packets on the ideal key -/

private theorem seal_mass (h : BitVec d → BitVec v) (x : BitVec d)
    (F : Packet d v → BitVec v → Nat) :
    mass (words (d + v)) (fun u => F (sealPacket h u x) (padOf u)) =
      mass (words d) (fun c => mass (words v) (fun b => F (c, tag h b c) b)) := by
  rw [mass_split]
  simp only [sealPacket, outOf_joinKey, padOf_joinKey]
  exact xor_mass x (fun c => mass (words v) (fun b => F (c, tag h b c) b))

/-- Perfect secrecy of a series on the ideal key. The tag hash function is arbitrary and may be
known to the adversary. The key pieces are uniform, independent and the same on both sides.
Then for any test on the observations of the adversary the number of key tapes on which it
fires does not depend on Alice's messages: it is the same as when zeros are sent. The adversary
is active here: it assigns the messages, replaces packets and sees Bob's answers. -/
theorem ideal_data_secrecy (h : BitVec d → BitVec v) :
    ∀ (n : Nat) (plan : DataPlan d v) (T : List (Seen d v) → Bool),
      mass (tapes (words (d + v)) n)
          (fun us => if T (dataViews h plan (toList us) (toList us)) then 1 else 0) =
        mass (tapes (words (d + v)) n)
          (fun us => if T (dataViews h plan.blank (toList us) (toList us)) then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro plan T
    rw [mass_tapes_zero, mass_tapes_zero]
    simp only [toList, dataViews_nil]
  | succ n ih =>
    intro plan T
    cases plan with
    | done => rfl
    | send x deliver next =>
      have L : ∀ (x' : BitVec d) (nxt : Packet d v → Bool → DataPlan d v),
          mass (tapes (words (d + v)) (n+1)) (fun us =>
            if T (dataViews h (.send x' deliver nxt) (toList us) (toList us)) then 1 else 0) =
          mass (words d) (fun c => mass (words v) (fun b =>
            mass (tapes (words (d + v)) n) (fun us =>
              if T (((c, tag h b c),
                  decide (tag h b (deliver (c, tag h b c)).1 = (deliver (c, tag h b c)).2)) ::
                dataViews h (nxt (c, tag h b c)
                  (decide (tag h b (deliver (c, tag h b c)).1 = (deliver (c, tag h b c)).2)))
                  (toList us) (toList us)) then 1 else 0))) := by
        intro x' nxt
        rw [mass_tapes]
        exact seal_mass h x' (fun p b => mass (tapes (words (d + v)) n) (fun us =>
          if T ((p, decide (tag h b (deliver p).1 = (deliver p).2)) ::
            dataViews h (nxt p (decide (tag h b (deliver p).1 = (deliver p).2)))
              (toList us) (toList us)) then 1 else 0))
      refine (L x next).trans (Eq.trans ?_ (L 0 (fun p ok => (next p ok).blank)).symm)
      apply mass_congr
      intro c
      apply mass_congr
      intro b
      exact ih (next _ _) (fun vs => T (_ :: vs))

/-! ## Authenticity of a series of packets on the ideal key -/

/-- A script of the Wegman-Carter game in which the adversary changes nothing. -/
private def idle (d v : Nat) : (n : Nat) → WC.Script (BitVec d) (BitVec v) n
  | 0 => .done
  | n+1 => .send 0 (fun t => (0, t)) (fun _ _ => idle d v n)

private theorem run_idle (h : BitVec d → BitVec v) :
    ∀ (n : Nat) (pads : Tape (BitVec v) n), WC.run h (idle d v n) pads = false
  | 0, .nil => rfl
  | n+1, .cons pad pads => by
    simp [idle, WC.run, run_idle h n pads]

/-- A script of the Wegman-Carter game for the data phase with given pads. The message of a
slot is the ciphertext; the adversary sees the ciphertext and the tag, as in the data phase. -/
private def script : {n : Nat} → Tape (BitVec d) n → DataPlan d v → WC.Script (BitVec d) (BitVec v) n
  | _, .nil, _ => .done
  | n+1, .cons _ _, .done => idle d v (n+1)
  | _, .cons a as, .send x deliver next =>
    .send (x ^^^ a) (fun t => deliver (x ^^^ a, t))
      (fun t ok => script as (next (x ^^^ a, t) ok))

private theorem forged_eq_run (h : BitVec d → BitVec v) :
    ∀ {n : Nat} (us : Tape (BitVec (d + v)) n) (plan : DataPlan d v),
      dataForged h plan (toList us) (toList us) =
        WC.run h (script (tmap outOf us) plan) (tmap padOf us) := by
  intro n us
  induction us with
  | nil =>
    intro plan
    cases plan <;> rfl
  | cons u us ih =>
    intro plan
    cases plan with
    | done =>
      show false = WC.run h (idle d v _) _
      exact (run_idle h _ _).symm
    | send x deliver next =>
      show (verify h u (deliver (sealPacket h u x)) &&
            decide ((deliver (sealPacket h u x)).1 ^^^ outOf u ≠ x) ||
          dataForged h (next (sealPacket h u x) (verify h u (deliver (sealPacket h u x))))
            (toList us) (toList us)) =
        (decide ((deliver (sealPacket h u x)).1 ≠ x ^^^ outOf u) &&
            verify h u (deliver (sealPacket h u x)) ||
          WC.run h (script (tmap outOf us)
            (next (sealPacket h u x) (verify h u (deliver (sealPacket h u x))))) (tmap padOf us))
      have e : decide ((deliver (sealPacket h u x)).1 ^^^ outOf u ≠ x) =
          decide ((deliver (sealPacket h u x)).1 ≠ x ^^^ outOf u) :=
        decide_eq_decide.mpr (not_congr (xor_eq_iff _ _ _))
      rw [ih, e, Bool.and_comm]

/-- Authenticity of a series on the ideal key, reduction to `WC.adaptive_bound`. The hash key of
the tag is uniform on `dkeys` and unknown to the adversary, the family of hashes is AXU with
the parameter `bound`. The key pieces are uniform, independent and the same on both sides.
Then for any strategy, among all pairs (hash key, tape of `n` pieces) a forgery occurs in at
most `n * bound * 2^(d+v)^n` of them. In fractions this is `n * bound / dkeys.length`, for a
matrix hash `n / 2^v`. -/
theorem ideal_data_forgery {KD : Type} {bound : Nat} {dkeys : List KD}
    {dhash : KD → BitVec d → BitVec v} (axu : WC.AXU dkeys dhash bound)
    (plan : DataPlan d v) (n : Nat) :
    mass dkeys (fun kd => mass (tapes (words (d + v)) n) (fun us =>
      if dataForged (dhash kd) plan (toList us) (toList us) then 1 else 0)) ≤
        n * bound * (2^(d + v))^n := by
  have step : ∀ kd : KD,
      mass (tapes (words (d + v)) n) (fun us =>
        if dataForged (dhash kd) plan (toList us) (toList us) then 1 else 0) =
      mass (tapes (words d) n) (fun as => WC.wins (dhash kd) (script as plan)) := by
    intro kd
    have e : ∀ us : Tape (BitVec (d + v)) n,
        (if dataForged (dhash kd) plan (toList us) (toList us) then 1 else 0) =
          (if WC.run (dhash kd) (script (tmap outOf us) plan) (tmap padOf us) then 1 else 0) := by
      intro us
      rw [forged_eq_run]
    rw [mass_congr _ e]
    refine (mass_tapes_split n
      (fun as bs => if WC.run (dhash kd) (script as plan) bs then 1 else 0)).trans ?_
    apply mass_congr
    intro as
    exact (WC.wins_counts_runs (dhash kd) (script as plan)).symm
  rw [mass_congr _ step, mass_swap]
  calc _ ≤ mass (tapes (words d) n) (fun _ => n * bound * (2^v)^n) := by
        apply mass_mono
        intro as
        exact WC.adaptive_bound axu (script as plan) n (WC.within_rounds _)
    _ = _ := by
        rw [mass_const, WC.tapes_length, WC.words_length, Nat.pow_add, Nat.mul_pow]
        ac_rfl

end Data

/-! ## Transfer from the ideal key to the grown one -/

section Compose

variable {K : Type} {g w m : Nat}

/-- The ideal world written through a test profile. `W hist j` is the number of key tapes of
length `j` on which the test fires for the history `hist`. The observations are generated as in
the real world, and at the end of the session the value of the profile is taken on the
accumulated history and the number of accepted rounds. -/
private def tallyW (hash : K → BitVec (g + w) → BitVec w)
    (W : List (View (g + w) m w) → Nat → Nat) :
    {r : Nat} → Plan (g + w) m w r → List (View (g + w) m w) → Nat →
      K → BitVec w → BitVec w → Nat
  | _, .done, hist, j, _, _, _ => W hist j
  | r+1, .round attack next, hist, j, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if answer hash attack k padA padB key masks then
        tallyW hash W (next (sessView hash attack k padA padB key masks))
          (sessView hash attack k padA padB key masks :: hist) (j + 1) k (padOf key)
          (padOf (bobKey hash attack k padA key masks))
      else
        W (sessView hash attack k padA padB key masks :: hist) j *
          (2^g * (roundSize (g + w) m * 2^g)^r)

private theorem swap22 {A B C D : Type} (as : List A) (bs : List B) (cs : List C) (ds : List D)
    (f : A → B → C → D → Nat) :
    mass as (fun a => mass bs (fun b => mass cs (fun c => mass ds (fun d => f a b c d)))) =
      mass cs (fun c => mass ds (fun d => mass as (fun a => mass bs (fun b => f a b c d)))) := by
  calc _ = mass as (fun a => mass cs (fun c => mass bs (fun b => mass ds (fun d => f a b c d)))) :=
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

/-- The ideal count of a family of tests, summed over the outputs already drawn, depends on
the tests only through their profile. -/
private theorem ideal_eq_tally {X : Type} (xs : List X) (hash : K → BitVec (g + w) → BitVec w)
    (T : X → List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (j : Nat) (hist : List (View (g + w) m w)) (k : K) (padA padB : BitVec w),
      mass xs (fun x => mass (tapes (words g) j) (fun us =>
        idealW hash (T x) plan hist (toList us) k padA padB)) =
      tallyW hash (fun h i => mass xs (fun x => mass (tapes (words g) i) (fun us =>
        if T x h (toList us) then 1 else 0))) plan hist j k padA padB := by
  induction plan with
  | done =>
    intro j hist k padA padB
    rfl
  | @round r attack next ih =>
    intro j hist k padA padB
    rw [tallyW]
    simp only [idealW]
    refine (swap22 xs (tapes (words g) j) (words (g + w)) (tapes (words (g + w)) m) _).trans ?_
    apply mass_congr
    intro key
    apply mass_congr
    intro masks
    by_cases ha : answer hash attack k padA padB key masks = true
    · simp only [ha]
      rw [← ih]
      apply mass_congr
      intro x
      rw [mass_tapes]
      exact mass_swap (tapes (words g) j) (words g) _
    · simp only [ha]
      rw [← mass_scale]
      apply mass_congr
      intro x
      exact mass_scale _ _ _

private theorem tallyW_mono (hash : K → BitVec (g + w) → BitVec w)
    (W W' : List (View (g + w) m w) → Nat → Nat) (c : Nat) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (j : Nat) (hist : List (View (g + w) m w)) (k : K) (padA padB : BitVec w),
      (∀ h i, i ≤ j + r → c * W h i ≤ W' h i) →
        c * tallyW hash W plan hist j k padA padB ≤ tallyW hash W' plan hist j k padA padB := by
  induction plan with
  | done =>
    intro j hist k padA padB H
    exact H hist j (Nat.le_add_right j 0)
  | @round r attack next ih =>
    intro j hist k padA padB H
    rw [tallyW, tallyW, ← mass_scale_left]
    apply mass_mono
    intro key
    rw [← mass_scale_left]
    apply mass_mono
    intro masks
    by_cases ha : answer hash attack k padA padB key masks = true
    · rw [ite_eq_left ha, ite_eq_left ha]
      exact ih _ (j + 1) _ _ _ _ (fun h i hi => H h i (by omega))
    · rw [ite_eq_right ha, ite_eq_right ha, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (H _ j (by omega))

private theorem tallyW_geometric (hash : K → BitVec (g + w) → BitVec w) (B : Nat) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (j : Nat) (hist : List (View (g + w) m w)) (k : K) (padA padB : BitVec w),
      tallyW hash (fun _ i => B * (2^g)^i) plan hist j k padA padB =
        B * (2^g)^j * (roundSize (g + w) m * 2^g)^r := by
  induction plan with
  | done =>
    intro j hist k padA padB
    rw [tallyW, Nat.pow_zero, Nat.mul_one]
  | @round r attack next ih =>
    intro j hist k padA padB
    rw [tallyW]
    refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m)
      (fun _ => B * (2^g)^j * (2^g * (roundSize (g + w) m * 2^g)^r))) _
      (fun key => mass_congr
        (g := fun _ => B * (2^g)^j * (2^g * (roundSize (g + w) m * 2^g)^r)) _
        (fun masks => ?_))) ?_
    · by_cases ha : answer hash attack k padA padB key masks = true
      · rw [ite_eq_left ha, ih, Nat.pow_succ]
        ac_rfl
      · rw [ite_eq_right ha]
    · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ]
      ac_rfl

private theorem idealSum_family {X : Type} (xs : List X) (keys : List K)
    (hash : K → BitVec (g + w) → BitVec w)
    (T : X → List (View (g + w) m w) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan (g + w) m w r) :
    mass xs (fun x => idealSum keys hash (T x) plan [] []) =
      mass keys (fun k => mass (words w) (fun pad =>
        tallyW hash (fun h i => mass xs (fun x => mass (tapes (words g) i) (fun us =>
          if T x h (toList us) then 1 else 0))) plan [] 0 k pad pad)) := by
  unfold idealSum
  rw [mass_swap]
  apply mass_congr
  intro k
  rw [mass_swap]
  apply mass_congr
  intro pad
  rw [← ideal_eq_tally xs hash T plan 0 [] k pad pad]
  apply mass_congr
  intro x
  exact (mass_tapes_zero (words g)
    (fun us => idealW hash (T x) plan [] (toList us) k pad pad)).symm

/-- The key use theorem. Let `T x` be a family of events of later use of the key: a test on the
history of observations and the outputs of both sides, `x` additional independent randomness.
If on the ideal key (the sides have one and the same uniform tape, independent of the
observations) for any history and any tape length `j ≤ r` the event occurs in at most a
`B / c` fraction of the pairs (tape, `x`), counted over `x`, then on the grown key it occurs no
more often than in this fraction plus the slack `agreedSlack`. The session model is the same as
in `growth_secrecy`. -/
theorem key_use_bound {X : Type} {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share) (xs : List X)
    (T : X → List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool) (c B : Nat)
    {r : Nat} (plan : Plan (g + w) m w r) (incomplete : plan.Incomplete)
    (ideal : ∀ (hist : List (View (g + w) m w)) (j : Nat), j ≤ r →
      c * mass xs (fun x => mass (tapes (words g) j) (fun us =>
        if T x hist (toList us) (toList us) then 1 else 0)) ≤ B * (2^g)^j) :
    c * ((keys.length * 2^(g + w))^r * (2^g)^r *
        mass xs (fun x => pairSum keys hash (T x) plan)) ≤
      (keys.length * 2^(g + w))^r *
          (B * (keys.length * 2^w * (roundSize (g + w) m * 2^g)^r)) +
        c * (xs.length * agreedSlack keys share g w m r) := by
  have up : (keys.length * 2^(g + w))^r * (2^g)^r *
      mass xs (fun x => pairSum keys hash (T x) plan) ≤
      (keys.length * 2^(g + w))^r *
          mass xs (fun x => idealSum keys hash (fun h o => T x h o o) plan [] []) +
        xs.length * agreedSlack keys share g w m r := by
    rw [← mass_scale_left, ← mass_scale_left,
      ← mass_const xs (agreedSlack keys share g w m r), ← mass_add]
    apply mass_mono
    intro x
    exact agreed_key_upper xu (T x) plan incomplete
  have point : ∀ (k : K) (pad : BitVec w),
      c * tallyW hash (fun h i => mass xs (fun x => mass (tapes (words g) i) (fun us =>
        if T x h (toList us) (toList us) then 1 else 0))) plan [] 0 k pad pad ≤
      B * (roundSize (g + w) m * 2^g)^r := by
    intro k pad
    have h1 := tallyW_mono hash
      (fun h i => mass xs (fun x => mass (tapes (words g) i) (fun us =>
        if T x h (toList us) (toList us) then 1 else 0)))
      (fun _ i => B * (2^g)^i) c plan 0 [] k pad pad
      (fun h i hi => ideal h i (by omega))
    rw [tallyW_geometric, Nat.pow_zero, Nat.mul_one] at h1
    exact h1
  have id : c * mass xs (fun x => idealSum keys hash (fun h o => T x h o o) plan [] []) ≤
      keys.length * ((words w).length * (B * (roundSize (g + w) m * 2^g)^r)) := by
    rw [idealSum_family xs keys hash (fun x h o => T x h o o) plan]
    exact sum_le_const keys c _ _ (fun k => sum_le_const (words w) c _ _ (fun pad => point k pad))
  rw [WC.words_length] at id
  have s1 := Nat.mul_le_mul_left c up
  have s2 := Nat.mul_le_mul_left ((keys.length * 2^(g + w))^r) id
  rw [Nat.mul_add] at s1
  have e1 : c * ((keys.length * 2^(g + w))^r *
      mass xs (fun x => idealSum keys hash (fun h o => T x h o o) plan [] [])) =
      (keys.length * 2^(g + w))^r *
        (c * mass xs (fun x => idealSum keys hash (fun h o => T x h o o) plan [] [])) := by
    ac_rfl
  have e2 : (keys.length * 2^(g + w))^r *
      (keys.length * (2^w * (B * (roundSize (g + w) m * 2^g)^r))) =
      (keys.length * 2^(g + w))^r *
        (B * (keys.length * 2^w * (roundSize (g + w) m * 2^g)^r)) := by
    ac_rfl
  rw [e1] at s1
  rw [e2] at s2
  omega

/-- Indistinguishability of two ways of using the key. If on the ideal key, for any history and
any tape length, two families of tests fire on the same number of pairs (tape, `x`), then on
the grown key their frequencies differ by at most two slacks `agreedSlack`. The session model
is the same as in `growth_secrecy`. -/
theorem key_use_indist {X : Type} {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share) (xs : List X)
    (T0 T1 : X → List (View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool)
    {r : Nat} (plan : Plan (g + w) m w r) (incomplete : plan.Incomplete)
    (same : ∀ (hist : List (View (g + w) m w)) (j : Nat),
      mass xs (fun x => mass (tapes (words g) j) (fun us =>
        if T0 x hist (toList us) (toList us) then 1 else 0)) =
      mass xs (fun x => mass (tapes (words g) j) (fun us =>
        if T1 x hist (toList us) (toList us) then 1 else 0))) :
    (keys.length * 2^(g + w))^r * (2^g)^r * mass xs (fun x => pairSum keys hash (T0 x) plan) ≤
      (keys.length * 2^(g + w))^r * (2^g)^r *
          mass xs (fun x => pairSum keys hash (T1 x) plan) +
        2 * (xs.length * agreedSlack keys share g w m r) := by
  have up : (keys.length * 2^(g + w))^r * (2^g)^r *
      mass xs (fun x => pairSum keys hash (T0 x) plan) ≤
      (keys.length * 2^(g + w))^r *
          mass xs (fun x => idealSum keys hash (fun h o => T0 x h o o) plan [] []) +
        xs.length * agreedSlack keys share g w m r := by
    rw [← mass_scale_left, ← mass_scale_left,
      ← mass_const xs (agreedSlack keys share g w m r), ← mass_add]
    apply mass_mono
    intro x
    exact agreed_key_upper xu (T0 x) plan incomplete
  have low : (keys.length * 2^(g + w))^r *
      mass xs (fun x => idealSum keys hash (fun h o => T1 x h o o) plan [] []) ≤
      (keys.length * 2^(g + w))^r * (2^g)^r *
          mass xs (fun x => pairSum keys hash (T1 x) plan) +
        xs.length * agreedSlack keys share g w m r := by
    rw [← mass_scale_left, ← mass_scale_left,
      ← mass_const xs (agreedSlack keys share g w m r), ← mass_add]
    apply mass_mono
    intro x
    exact agreed_key_lower xu (T1 x) plan incomplete
  have profile :
      (fun (h : List (View (g + w) m w)) (i : Nat) =>
        mass xs (fun x => mass (tapes (words g) i) (fun us =>
          if T0 x h (toList us) (toList us) then 1 else 0))) =
      (fun h i => mass xs (fun x => mass (tapes (words g) i) (fun us =>
          if T1 x h (toList us) (toList us) then 1 else 0))) :=
    funext (fun h => funext (fun i => same h i))
  have eq : mass xs (fun x => idealSum keys hash (fun h o => T0 x h o o) plan [] []) =
      mass xs (fun x => idealSum keys hash (fun h o => T1 x h o o) plan [] []) :=
    (idealSum_family xs keys hash (fun x h o => T0 x h o o) plan).trans
      ((congrArg (fun W => mass keys (fun k => mass (words w) (fun pad =>
        tallyW hash W plan [] 0 k pad pad))) profile).trans
        (idealSum_family xs keys hash (fun x h o => T1 x h o o) plan).symm)
  rw [eq] at up
  omega

end Compose

/-! ## T10: a series of packets on the grown key -/

section Use

variable {K KD : Type} {d v w m : Nat}

/-- Authenticity of a series of packets on the grown key (T10). A session of `r` rounds as in
`growth_secrecy`, the output of a round is a key piece of `d + v` bits. Then Alice sends data
packets: one piece goes to a packet, the high `d` bits are the one-time pad, the low `v` bits
are the mask of the tag of the ciphertext. Bob checks and opens the packets with his pieces.

Model. To the assumptions of `growth_secrecy` a hash key of the data tag is added: it is
uniform on `dkeys`, independent of everything else and unknown to the adversary, the family of
hashes is AXU with the parameter `bound`. In the data phase the adversary assigns messages,
sees the honest packets, replaces them and sees Bob's answers; it chooses the strategy of the
data phase `data` from everything it saw in the session. First comes the whole session, then
the data.

Statement. The number of variants in which Bob accepted a packet at least once and obtained a
text different from Alice's message does not exceed the sum of two terms: the bound on the
ideal key (`r * bound / dkeys.length` in fractions, for a matrix hash `r / 2^v`) and the slack
`agreedSlack` (`6r · (1 / 2^(d+v+w) + 1 / 2^w)` in fractions). -/
theorem data_forgery_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound) {r : Nat}
    (plan : Plan ((d + v) + w) m w r) (incomplete : plan.Incomplete)
    (data : List (View ((d + v) + w) m w) → DataPlan d v) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd => pairSum keys hash
          (fun hist a b => dataForged (dhash kd) (data hist) a b) plan) ≤
      (keys.length * 2^((d + v) + w))^r *
          (r * bound * (keys.length * 2^w * (roundSize ((d + v) + w) m * 2^(d + v))^r)) +
        dkeys.length * agreedSlack keys share (d + v) w m r := by
  have ideal : ∀ (hist : List (View ((d + v) + w) m w)) (j : Nat), j ≤ r →
      1 * mass dkeys (fun kd => mass (tapes (words (d + v)) j) (fun us =>
        if dataForged (dhash kd) (data hist) (toList us) (toList us) then 1 else 0)) ≤
      r * bound * (2^(d + v))^j := by
    intro hist j hj
    rw [Nat.one_mul]
    exact Nat.le_trans (ideal_data_forgery axu (data hist) j)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj))
  have h := key_use_bound xu dkeys
    (fun kd hist a b => dataForged (dhash kd) (data hist) a b) 1 (r * bound) plan incomplete ideal
  simpa only [Nat.one_mul] using h

/-- Secrecy of a series of packets on the grown key (T10). The model is the same as in
`data_forgery_bound`, but nothing is required of the hash of the data tag, and its key may be
known to the adversary. Let two strategies of the data phase differ only in Alice's messages
(their `blank` coincide). Then any test that is given all the observations of the adversary
over the session and over the data phase fires for the first strategy no more often than for
the second, plus two slacks `agreedSlack`: in fractions `12r · (1 / 2^(d+v+w) + 1 / 2^w)`. -/
theorem data_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : Plan ((d + v) + w) m w r) (incomplete : plan.Incomplete)
    (data0 data1 : List (View ((d + v) + w) m w) → DataPlan d v)
    (sameAttack : ∀ hist, (data0 hist).blank = (data1 hist).blank)
    (test : List (View ((d + v) + w) m w) → List (Seen d v) → Bool) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd => pairSum keys hash
          (fun hist a b => test hist (dataViews (dhash kd) (data0 hist) a b)) plan) ≤
      (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          mass dkeys (fun kd => pairSum keys hash
            (fun hist a b => test hist (dataViews (dhash kd) (data1 hist) a b)) plan) +
        2 * (dkeys.length * agreedSlack keys share (d + v) w m r) := by
  have same : ∀ (hist : List (View ((d + v) + w) m w)) (j : Nat),
      mass dkeys (fun kd => mass (tapes (words (d + v)) j) (fun us =>
        if test hist (dataViews (dhash kd) (data0 hist) (toList us) (toList us)) then 1 else 0)) =
      mass dkeys (fun kd => mass (tapes (words (d + v)) j) (fun us =>
        if test hist (dataViews (dhash kd) (data1 hist) (toList us) (toList us)) then 1 else 0)) := by
    intro hist j
    apply mass_congr
    intro kd
    rw [ideal_data_secrecy (dhash kd) j (data0 hist) (test hist),
      ideal_data_secrecy (dhash kd) j (data1 hist) (test hist), sameAttack hist]
  exact key_use_indist xu dkeys
    (fun kd hist a b => test hist (dataViews (dhash kd) (data0 hist) a b))
    (fun kd hist a b => test hist (dataViews (dhash kd) (data1 hist) a b)) plan incomplete same

end Use

/-! ## Honest use, accounting of consumption, matrix hash -/

section Honest

variable {K : Type} {d v w m : Nat}

private theorem realW_false {g : Nat} (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : Plan (g + w) m w r) :
    ∀ (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K) (padA padB : BitVec w),
      realW hash (fun _ _ => false) plan hist outs k padA padB = 0 := by
  induction plan with
  | done =>
    intro hist outs k padA padB
    rfl
  | @round r attack next ih =>
    intro hist outs k padA padB
    rw [realW]
    refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => 0)) _
      (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
    · by_cases ha : answer hash attack k padA padB key masks = true
      · rw [ite_eq_left ha]
        exact ih _ _ _ _ _ _
      · rw [ite_eq_right ha]
        simp
    · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- Honest use from start to finish. The adversary in the session only reads channels (any
ones, even all), the data packets are delivered as they are. Then for any hash key, initial
mask, data tag hash function and Alice's private randomness there is not a single variant in
which Bob rejected a packet or obtained a text different from Alice's message. -/
theorem honest_use (keys : List K) (hash : K → BitVec ((d + v) + w) → BitVec w)
    (h : BitVec d → BitVec v) (taps : Tape Bool (m+1)) (xs : List (BitVec d)) (r : Nat) :
    pairSum keys hash
      (fun _ a b => dataForged h (relay xs) a b ||
        !(dataViews h (relay xs) a b).all (fun s => s.2))
      (passivePlan ((d + v) + w) w taps r) = 0 := by
  have quiet : ∀ o : List (BitVec (d + v)),
      (dataForged h (relay xs) o o ||
        !(dataViews h (relay xs) o o).all (fun s => s.2)) = false := by
    intro o
    have hd := honest_data h xs o
    have all : (dataViews h (relay xs) o o).all (fun s => s.2) = true :=
      List.all_eq_true.mpr hd.2
    rw [hd.1, all]
    rfl
  have point : ∀ (k : K) (pad : BitVec w),
      pairW hash (fun _ a b => dataForged h (relay xs) a b ||
        !(dataViews h (relay xs) a b).all (fun s => s.2))
        (passivePlan ((d + v) + w) w taps r) [] [] [] k pad pad = 0 := by
    intro k pad
    have h1 := pairW_le_real_add_forge hash
      (fun _ a b => dataForged h (relay xs) a b ||
        !(dataViews h (relay xs) a b).all (fun s => s.2))
      (passivePlan ((d + v) + w) w taps r) [] [] k pad pad
    have e : (fun (_ : List (View ((d + v) + w) m w)) (o : List (BitVec (d + v))) =>
        dataForged h (relay xs) o o || !(dataViews h (relay xs) o o).all (fun s => s.2)) =
        (fun _ _ => false) := funext (fun _ => funext quiet)
    rw [e, realW_false, honest_session_no_forgery] at h1
    exact Nat.eq_zero_of_le_zero h1
  unfold pairSum
  rw [mass_congr _ (fun k => mass_congr _ (fun pad => point k pad))]
  simp [mass_const]

end Honest

/-- Accounting of consumption in key use (T10): three equalities on sizes. A key piece of
`d + v` bits is a pad of `d` bits and a tag mask of `v` bits: `d + v` bits of key go to `d`
bits of data. `n · (d + v)` bits of key go to `n` packets. The common secret for matrix hashes
is the hash key of the rounds, one mask and the hash key of the data tag,
`(d+v+w)·w + w + d·v` bits; it does not depend on the number of rounds and packets. -/
theorem use_accounting (d v w n : Nat) :
    (words (d + v)).length = (words d).length * (words v).length ∧
    (tapes (words (d + v)) n).length = 2^(n * (d + v)) ∧
    (WC.matrixKeys w ((d + v) + w)).length * (words w).length * (WC.matrixKeys v d).length =
      2^(((d + v) + w) * w + w + d * v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [WC.words_length, WC.words_length, WC.words_length, Nat.pow_add]
  · rw [WC.tapes_length, WC.words_length, ← Nat.pow_mul, Nat.mul_comm]
  · rw [WC.tapes_length, WC.words_length, WC.tapes_length, WC.words_length,
      ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add,
      Nat.mul_comm w ((d + v) + w), Nat.mul_comm v d]

/-- Accounting of transmission (T8, T10): two equalities on sizes. In one round of the session
`m + 1` key packets of `d + v + w` bits, a tag of `w` bits and one bit of Bob's answer go over
the channels, `(m+1)·(d+v+w) + w + 1` bits in total. A data packet is a ciphertext of `d` bits
and a tag of `v` bits: `d + v` bits are transmitted for `d` bits of data. -/
theorem traffic_accounting (d v w m : Nat) :
    (tapes (words ((d + v) + w)) (m + 1)).length * (words w).length * [false, true].length =
      2^((m + 1) * ((d + v) + w) + w + 1) ∧
    (words d).length * (words v).length = 2^(d + v) := by
  refine ⟨?_, ?_⟩
  · rw [WC.tapes_length, WC.words_length, WC.words_length, ← Nat.pow_mul, ← Nat.pow_add]
    show 2^(((d + v) + w) * (m + 1) + w) * 2 = _
    rw [Nat.pow_succ, Nat.mul_comm ((d + v) + w) (m + 1)]
  · rw [WC.words_length, WC.words_length, Nat.pow_add]

/-- T10 for the matrix hashes of `WegmanCarter.lean`. The message is `d + 1` bits, the data tag
is `v` bits, the round tag is `w + 1` bits. For any strategy of an adversary that in every
round reads not all channels, both guarantees hold: authenticity of a series of packets
(`data_forgery_bound`) and secrecy of a series of packets (`data_secrecy`). -/
theorem matrix_use {d v w m r : Nat}
    (plan : Plan (((d+1) + v) + (w+1)) m (w+1) r) (incomplete : plan.Incomplete)
    (data data' : List (View (((d+1) + v) + (w+1)) m (w+1)) → DataPlan (d+1) v)
    (sameAttack : ∀ hist, (data hist).blank = (data' hist).blank)
    (test : List (View (((d+1) + v) + (w+1)) m (w+1)) → List (Seen (d+1) v) → Bool) :
    ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
          (2^((d+1) + v))^r *
        mass (WC.matrixKeys v (d+1)) (fun kd =>
          pairSum (WC.matrixKeys (w+1) (((d+1) + v) + (w+1))) bitHash
            (fun hist a b => dataForged (bitHash kd) (data hist) a b) plan) ≤
      ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
          (r * (2^v)^d * ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(w+1) *
            (roundSize (((d+1) + v) + (w+1)) m * 2^((d+1) + v))^r)) +
        (WC.matrixKeys v (d+1)).length *
          agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
            ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r ∧
    ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
          (2^((d+1) + v))^r *
        mass (WC.matrixKeys v (d+1)) (fun kd =>
          pairSum (WC.matrixKeys (w+1) (((d+1) + v) + (w+1))) bitHash
            (fun hist a b => test hist (dataViews (bitHash kd) (data hist) a b)) plan) ≤
      ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
            (2^((d+1) + v))^r *
          mass (WC.matrixKeys v (d+1)) (fun kd =>
            pairSum (WC.matrixKeys (w+1) (((d+1) + v) + (w+1))) bitHash
              (fun hist a b => test hist (dataViews (bitHash kd) (data' hist) a b)) plan) +
        2 * ((WC.matrixKeys v (d+1)).length *
          agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
            ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r) :=
  have axu : WC.AXU (WC.matrixKeys v (d+1)) (bitHash (w := v) (n := d+1)) ((2^v)^d) :=
    fun msg x ne delta => Nat.le_of_eq ((matrix_exact_xu v d).2 msg x ne delta)
  ⟨data_forgery_bound (matrix_exact_xu (w+1) (((d+1) + v) + w)) axu plan incomplete data,
    data_secrecy (WC.matrixKeys v (d+1)) bitHash (matrix_exact_xu (w+1) (((d+1) + v) + w))
      plan incomplete data data' sameAttack test⟩

/-! ## Boundaries of the assumptions and examples -/

/-- A key piece cannot be used twice. If two messages are sealed with one piece, the XOR of the
ciphertexts equals the XOR of the messages: the adversary learns it for any hash. Moreover,
the first packet passes Bob's check in the second slot as well, and Bob obtains the first
message instead of the second. -/
theorem reused_chunk_leaks {d v : Nat} (h : BitVec d → BitVec v) (chunk : BitVec (d + v))
    (x y : BitVec d) :
    (sealPacket h chunk x).1 ^^^ (sealPacket h chunk y).1 = x ^^^ y ∧
      openPacket h chunk (sealPacket h chunk x) = some x := by
  refine ⟨?_, open_seal h chunk x⟩
  show (x ^^^ outOf chunk) ^^^ (y ^^^ outOf chunk) = x ^^^ y
  calc _ = (x ^^^ y) ^^^ (outOf chunk ^^^ outOf chunk) := by ac_rfl
    _ = _ := by simp

private theorem xor3 {n : Nat} (a b c : BitVec n) : ((a ^^^ b) ^^^ a) ^^^ c = c ^^^ b := by
  calc _ = (a ^^^ a) ^^^ (c ^^^ b) := by ac_rfl
    _ = _ := by simp

/-- The hash key of the data tag must be unknown to the adversary. Knowing the hash function,
the adversary builds from an honest packet a packet with the ciphertext shifted by any `delta`
that Bob will accept: Bob obtains `x ^^^ delta`. For `delta ≠ 0` this is a forgery, and it
always passes. -/
theorem known_hash_forges {d v : Nat} (h : BitVec d → BitVec v) (chunk : BitVec (d + v))
    (x delta : BitVec d) :
    openPacket h chunk ((sealPacket h chunk x).1 ^^^ delta,
      ((sealPacket h chunk x).2 ^^^ h (sealPacket h chunk x).1) ^^^
        h ((sealPacket h chunk x).1 ^^^ delta)) = some (x ^^^ delta) := by
  have hv : verify h chunk ((sealPacket h chunk x).1 ^^^ delta,
      ((sealPacket h chunk x).2 ^^^ h (sealPacket h chunk x).1) ^^^
        h ((sealPacket h chunk x).1 ^^^ delta)) = true := by
    simp only [verify, sealPacket, tag]
    exact decide_eq_true (xor3 _ _ _).symm
  rw [openPacket, ite_eq_left hv]
  show some (((x ^^^ outOf chunk) ^^^ delta) ^^^ outOf chunk) = some (x ^^^ delta)
  congr 1
  calc _ = (x ^^^ delta) ^^^ (outOf chunk ^^^ outOf chunk) := by ac_rfl
    _ = _ := by simp

/-- An attack of the data phase for the examples: one slot, message 0, one bit of the
ciphertext is flipped, the tag is not changed. -/
def demoFlip : DataPlan 1 1 :=
  .send 0 (fun p => (p.1 ^^^ 1, p.2)) (fun _ _ => .done)

/-- The bound `ideal_data_forgery` is attained, and the forgery event is not empty. On the ideal
key with a matrix hash with a one-bit tag the replacement `demoFlip` passes on 4 of 8 pairs
(hash key, piece); the bound of the theorem for `n = 1` and `bound = 1` equals the same 4. -/
theorem demoFlip_ideal_count :
    mass (WC.matrixKeys 1 1) (fun kd => mass (tapes (words (1 + 1)) 1) (fun us =>
      if dataForged (bitHash kd) demoFlip (toList us) (toList us) then 1 else 0)) = 4 ∧
    (WC.matrixKeys 1 1).length * (tapes (words (1 + 1)) 1).length = 8 ∧
    1 * 1 * (2^(1 + 1))^1 = 4 := by
  decide

/-- The session for the examples: one round, a round key of 3 bits, a round tag of 1 bit, two
channels. The adversary reads the second channel, replaces the packet of the first with zero,
and does not touch the tag. -/
def demoSession : Plan ((1 + 1) + 1) 1 1 1 :=
  .round ⟨.cons false (.cons true .nil),
    fun _ t => (.cons (.overwrite 0) (.cons (.shift 0) .nil), t)⟩ (fun _ => .done)

/-- A session for the examples in which the adversary only reads the second channel. -/
def demoQuiet : Plan ((1 + 1) + 1) 1 1 1 :=
  passivePlan ((1 + 1) + 1) 1 (.cons false (.cons true .nil)) 1

/-- Hash keys of the rounds for the examples. -/
def demoKeys : List (Tape (BitVec 1) ((1 + 1) + 1)) := WC.matrixKeys 1 ((1 + 1) + 1)

/-- Both session strategies of the examples read one channel of two. -/
theorem demo_incomplete : demoSession.Incomplete ∧ demoQuiet.Incomplete :=
  ⟨⟨by decide, fun _ => trivial⟩, passivePlan_incomplete _ (by decide) 1⟩

/-- A forgery of the data on the grown key is possible in two ways, and the bound
`data_forgery_bound` cannot be replaced by zero. There are 2048 variants in total. In a quiet
session the replacement `demoFlip` passes in 1024 variants, as on the ideal key. Under the
attack `demoSession` and honest delivery of the data, Bob obtains a foreign text in 256
variants: the keys of the sides diverged after a forgery accepted in the session. -/
theorem demo_forgery_counts :
    mass (WC.matrixKeys 1 1) (fun kd => pairSum demoKeys bitHash
      (fun _ a b => dataForged (bitHash kd) demoFlip a b) demoQuiet) = 1024 ∧
    mass (WC.matrixKeys 1 1) (fun kd => pairSum demoKeys bitHash
      (fun _ a b => dataForged (bitHash kd) (relay [1]) a b) demoSession) = 256 ∧
    (WC.matrixKeys 1 1).length *
      (demoKeys.length * 2^1 * (roundSize ((1 + 1) + 1) 1)^1) = 2048 := by
  decide

/-- The test for `demo_read_counts`: "the session is accepted, and the ciphertext minus the
guessed pad equals 1". The adversary guesses the pad from the packet it read in the
session. -/
def demoRead : List (View ((1 + 1) + 1) 1 1) → List (Seen 1 1) → Bool
  | [(.cons _ (.cons (some packet) .nil), _, true)], [((c, _), _)] =>
    decide (c ^^^ outOf (g := 1) (w := 1) (outOf (g := 1 + 1) (w := 1) packet) = 1)
  | _, _ => false

/-- Secrecy of the data on the grown key is not perfect, and the slack of `data_secrecy` cannot
be replaced by zero. Under the attack `demoSession` the test `demoRead` fires in 512 variants
of 2048 when Alice sends 0, and in 640 when she sends 1: the difference is `1/16`. -/
theorem demo_read_counts :
    mass (WC.matrixKeys 1 1) (fun kd => pairSum demoKeys bitHash
      (fun hist a b => demoRead hist (dataViews (bitHash kd) (relay [0]) a b)) demoSession) = 512 ∧
    mass (WC.matrixKeys 1 1) (fun kd => pairSum demoKeys bitHash
      (fun hist a b => demoRead hist (dataViews (bitHash kd) (relay [1]) a b)) demoSession) = 640 ∧
    (WC.matrixKeys 1 1).length *
      (demoKeys.length * 2^1 * (roundSize ((1 + 1) + 1) 1)^1) = 2048 := by
  decide

end KeyUse
