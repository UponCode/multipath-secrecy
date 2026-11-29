import KeyUse
import PublicDiscussion

set_option autoImplicit false

/-!
# Using the key without a shared secret: data as open messages

The key grown by the session from `PublicDiscussion.lean` is consumed as a one-time pad. The
ciphertext, the message added to the round output, is sent by Alice over the same authentic open
channel. The adversary reads it but cannot replace it, so the data need no tag: the whole round
output goes into the pad, and a message of `g` bits consumes `g` bits of key. Bob removes the pad
with his output of the same round.

* `agreed_upper`, `agreed_lower` — the keys of both parties together are indistinguishable from
  an ideal shared key; the additive term equals the fraction of forgeries of the session, at
  most `r / 2^w`.
* `public_data_secrecy` — the secrecy of the data is perfect: everything the adversary sees is
  independent of Alice's messages.
* `public_data_wrong_bound` — Bob receives at least once a text different from Alice's message
  no more often than `r / 2^w`.
* `public_data_honest` — without interference Bob receives all the texts.
* `public_data_accounting`, `matrix_public_data` — cost accounting and the matrix hash.
* `demo_wrong_count` — the bound is attained.

What is assumed and where it is recorded:
* Everything that `PublicDiscussion.lean` assumes: A4 (open messages cannot be modified), the
  order of publication, replacement of a packet only as a whole, stopping at the first
  rejection.
* The ciphertexts go over the authentic open channel. In the model the adversary has no way to
  modify a ciphertext: the function `wrong` compares Bob's text with Alice's message for one and
  the same ciphertext.
* First the whole session runs, then the data follow. The messages are assigned by the
  adversary: the source `Source` is chosen by everything it saw in the session, and each message
  depends on the ciphertexts already published.
* For secrecy: in each round the adversary reads not all channels, and the hash is linear. For
  authenticity: the hash is an exact XOR-universal family, and the adversary may read any
  channels.

What is not here. Data over ordinary channels with a tag: for this the tag's hash key must be
taken from the grown key. The transition to the variant with a shared secret, in which the
broker is needed only at the start. Interleaving of rounds and data.
-/

namespace PD

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu)
open KeyGrowth (outOf padOf joinKey roundSize)
open KeyUse (toList)

/-! ## The keys of both parties -/

section Pair

variable {KH : Type} {g w m : Nat}

/-- The real world with the outputs of both parties. The same as `realW`, but the check receives
both Alice's outputs and Bob's outputs: in an accepted round Bob appends the high bits of the
key he has assembled. -/
def pairW (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (test : List (View KH g w m) → List (BitVec g) → List (BitVec g) → Bool) :
    {r : Nat} → Plan KH g w m r → List (View KH g w m) → List (BitVec g) → List (BitVec g) → Nat
  | _, .done, hist, outsA, outsB => if test hist outsA outsB then 1 else 0
  | r+1, .round attack next, hist, outsA, outsB =>
    mass keys fun k => mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if accepted hash attack k key masks then
        pairW keys hash test (next (view hash attack k key masks))
          (view hash attack k key masks :: hist) (outOf key :: outsA)
          (outOf (bobKey attack key masks) :: outsB)
      else
        (if test (view hash attack k key masks :: hist) outsA outsB then 1 else 0) *
          (roundCount keys g w m)^r

private theorem round_count (keys : List KH) (g w m : Nat) :
    keys.length * ((words (g + w)).length * (tapes (words (g + w)) m).length) =
      roundCount keys g w m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

private theorem pairW_le (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (test : List (View KH g w m) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan KH g w m r) :
    ∀ (hist : List (View KH g w m)) (outsA outsB : List (BitVec g)),
      pairW keys hash test plan hist outsA outsB ≤ (roundCount keys g w m)^r := by
  induction plan with
  | done =>
    intro hist outsA outsB
    rw [pairW]
    split <;> simp
  | @round r attack next ih =>
    intro hist outsA outsB
    rw [pairW]
    calc _ ≤ mass keys (fun _ => mass (words (g + w)) (fun _ =>
            mass (tapes (words (g + w)) m) (fun _ => (roundCount keys g w m)^r))) := by
          apply mass_mono
          intro k
          apply mass_mono
          intro key
          apply mass_mono
          intro masks
          split
          · exact ih _ _ _ _
          · split <;> simp
      _ = _ := by
          rw [mass_const, mass_const, mass_const, ← Nat.mul_assoc, ← Nat.mul_assoc,
            Nat.mul_assoc keys.length, round_count, Nat.pow_succ, Nat.mul_comm]

private theorem realW_le (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (test : List (View KH g w m) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan KH g w m r) :
    ∀ (hist : List (View KH g w m)) (outs : List (BitVec g)),
      realW keys hash test plan hist outs ≤ (roundCount keys g w m)^r := by
  induction plan with
  | done =>
    intro hist outs
    rw [realW]
    split <;> simp
  | @round r attack next ih =>
    intro hist outs
    rw [realW]
    calc _ ≤ mass keys (fun _ => mass (words (g + w)) (fun _ =>
            mass (tapes (words (g + w)) m) (fun _ => (roundCount keys g w m)^r))) := by
          apply mass_mono
          intro k
          apply mass_mono
          intro key
          apply mass_mono
          intro masks
          split
          · exact ih _ _ _
          · split <;> simp
      _ = _ := by
          rw [mass_const, mass_const, mass_const, ← Nat.mul_assoc, ← Nat.mul_assoc,
            Nat.mul_assoc keys.length, round_count, Nat.pow_succ, Nat.mul_comm]

private theorem realW_false (keys : List KH) (hash : KH → BitVec g → BitVec w) {r : Nat}
    (plan : Plan KH g w m r) :
    ∀ (hist : List (View KH g w m)) (outs : List (BitVec g)),
      realW keys hash (fun _ _ => false) plan hist outs = 0 := by
  induction plan with
  | done =>
    intro hist outs
    rfl
  | @round r attack next ih =>
    intro hist outs
    rw [realW]
    refine Eq.trans (mass_congr (g := fun _ => mass (words (g + w)) (fun _ =>
      mass (tapes (words (g + w)) m) (fun _ => 0))) _
      (fun k => mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => 0)) _
        (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_)))) ?_
    · by_cases ha : accepted hash attack k key masks = true
      · rw [ite_eq_left ha]
        exact ih _ _ _
      · rw [ite_eq_right ha]
        simp
    · rw [mass_const, mass_const, mass_const, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]

/-- The counter with the outputs of both parties is at most Alice's counter for the same check
on equal outputs plus the forgery counter: as long as there was no forgery, the parties'
outputs coincide. -/
theorem pairW_le_real_add_forge (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (test : List (View KH g w m) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan KH g w m r) :
    ∀ (hist : List (View KH g w m)) (outs : List (BitVec g)),
      pairW keys hash test plan hist outs outs ≤
        realW keys hash (fun h o => test h o o) plan hist outs + forgeW keys hash plan := by
  induction plan with
  | done =>
    intro hist outs
    rw [pairW, realW, forgeW]
    exact Nat.le_add_right _ _
  | @round r attack next ih =>
    intro hist outs
    rw [pairW, realW, forgeW, ← mass_add]
    apply mass_mono
    intro k
    rw [← mass_add]
    apply mass_mono
    intro key
    rw [← mass_add]
    apply mass_mono
    intro masks
    by_cases ha : accepted hash attack k key masks = true
    · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha]
      by_cases hb : outOf (bobKey attack key masks) = outOf key
      · rw [ite_eq_left hb, hb]
        exact ih _ _ _
      · rw [ite_eq_right hb]
        exact Nat.le_trans (pairW_le keys hash test _ _ _ _) (Nat.le_add_left _ _)
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha]
      exact Nat.le_add_right _ _

/-- The same in the other direction: Alice's counter is at most the counter with the outputs of
both parties plus the forgery counter. -/
theorem realW_le_pair_add_forge (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (test : List (View KH g w m) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan KH g w m r) :
    ∀ (hist : List (View KH g w m)) (outs : List (BitVec g)),
      realW keys hash (fun h o => test h o o) plan hist outs ≤
        pairW keys hash test plan hist outs outs + forgeW keys hash plan := by
  induction plan with
  | done =>
    intro hist outs
    rw [pairW, realW, forgeW]
    exact Nat.le_add_right _ _
  | @round r attack next ih =>
    intro hist outs
    rw [pairW, realW, forgeW, ← mass_add]
    apply mass_mono
    intro k
    rw [← mass_add]
    apply mass_mono
    intro key
    rw [← mass_add]
    apply mass_mono
    intro masks
    by_cases ha : accepted hash attack k key masks = true
    · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha]
      by_cases hb : outOf (bobKey attack key masks) = outOf key
      · rw [ite_eq_left hb, hb]
        exact ih _ _ _
      · rw [ite_eq_right hb]
        exact Nat.le_trans (realW_le keys hash _ _ _ _) (Nat.le_add_left _ _)
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha]
      exact Nat.le_add_right _ _

/-- The keys of both parties against an ideal shared key, an upper bound. The model is the same
as in `session_secrecy`. Any check that is given all the adversary's observations, Alice's
outputs and Bob's outputs fires in the real world no more often than in the ideal one, where the
parties have the same independent uniform outputs, plus the fraction of forgeries of the
session. By `session_forgery_bound` this additive term is at most `r / 2^w`. -/
theorem agreed_upper (keys : List KH) (hash : KH → BitVec g → BitVec w) (lin : Linear hash)
    (test : List (View KH g w m) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan KH g w m r) (incomplete : plan.Incomplete) :
    (2^g)^r * pairW keys hash test plan [] [] [] ≤
      idealW keys hash (fun h o => test h o o) plan [] [] + (2^g)^r * forgeW keys hash plan := by
  have h := Nat.mul_le_mul_left ((2^g)^r) (pairW_le_real_add_forge keys hash test plan [] [])
  rw [Nat.mul_add, session_secrecy keys hash lin (fun h o => test h o o) plan incomplete [] []] at h
  exact h

/-- The same in the other direction. Together with `agreed_upper` this is indistinguishability in
both directions. -/
theorem agreed_lower (keys : List KH) (hash : KH → BitVec g → BitVec w) (lin : Linear hash)
    (test : List (View KH g w m) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan KH g w m r) (incomplete : plan.Incomplete) :
    idealW keys hash (fun h o => test h o o) plan [] [] ≤
      (2^g)^r * pairW keys hash test plan [] [] [] + (2^g)^r * forgeW keys hash plan := by
  have h := Nat.mul_le_mul_left ((2^g)^r) (realW_le_pair_add_forge keys hash test plan [] [])
  rw [Nat.mul_add, session_secrecy keys hash lin (fun h o => test h o o) plan incomplete [] []] at h
  exact h

/-! ## The ideal world depends on the check only through its profile -/

private def tallyW (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (W : List (View KH g w m) → Nat → Nat) :
    {r : Nat} → Plan KH g w m r → List (View KH g w m) → Nat → Nat
  | _, .done, hist, j => W hist j
  | r+1, .round attack next, hist, j =>
    mass keys fun k => mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if accepted hash attack k key masks then
        tallyW keys hash W (next (view hash attack k key masks))
          (view hash attack k key masks :: hist) (j + 1)
      else
        W (view hash attack k key masks :: hist) j * (2^g * (roundCount keys g w m * 2^g)^r)

private theorem swap13 {A B C D : Type} (as : List A) (bs : List B) (cs : List C) (ds : List D)
    (f : A → B → C → D → Nat) :
    mass as (fun a => mass bs (fun b => mass cs (fun c => mass ds (fun d => f a b c d)))) =
      mass bs (fun b => mass cs (fun c => mass ds (fun d => mass as (fun a => f a b c d)))) := by
  refine (mass_swap _ _ _).trans ?_
  apply mass_congr
  intro b
  refine (mass_swap _ _ _).trans ?_
  apply mass_congr
  intro c
  exact mass_swap _ _ _

private theorem ideal_eq_tally (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (T : List (View KH g w m) → List (BitVec g) → Bool) {r : Nat} (plan : Plan KH g w m r) :
    ∀ (j : Nat) (hist : List (View KH g w m)),
      mass (tapes (words g) j) (fun us => idealW keys hash T plan hist (toList us)) =
        tallyW keys hash (fun h i => mass (tapes (words g) i) (fun us =>
          if T h (toList us) then 1 else 0)) plan hist j := by
  induction plan with
  | done =>
    intro j hist
    rfl
  | @round r attack next ih =>
    intro j hist
    rw [tallyW]
    simp only [idealW]
    refine (swap13 (tapes (words g) j) keys (words (g + w)) (tapes (words (g + w)) m) _).trans ?_
    apply mass_congr
    intro k
    apply mass_congr
    intro key
    apply mass_congr
    intro masks
    by_cases ha : accepted hash attack k key masks = true
    · simp only [ha]
      rw [← ih, mass_tapes]
      exact mass_swap (tapes (words g) j) (words g) _
    · simp only [ha]
      exact mass_scale _ _ _

private theorem ideal_congr_profile (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (T0 T1 : List (View KH g w m) → List (BitVec g) → Bool) {r : Nat} (plan : Plan KH g w m r)
    (same : ∀ (hist : List (View KH g w m)) (j : Nat),
      mass (tapes (words g) j) (fun us => if T0 hist (toList us) then 1 else 0) =
        mass (tapes (words g) j) (fun us => if T1 hist (toList us) then 1 else 0))
    (hist : List (View KH g w m)) :
    idealW keys hash T0 plan hist [] = idealW keys hash T1 plan hist [] := by
  have e0 := ideal_eq_tally keys hash T0 plan 0 hist
  have e1 := ideal_eq_tally keys hash T1 plan 0 hist
  rw [mass_tapes_zero] at e0 e1
  have profile :
      (fun (h : List (View KH g w m)) (i : Nat) =>
        mass (tapes (words g) i) (fun us => if T0 h (toList us) then 1 else 0)) =
      (fun h i => mass (tapes (words g) i) (fun us => if T1 h (toList us) then 1 else 0)) :=
    funext (fun h => funext (fun i => same h i))
  exact e0.trans ((congrArg (fun W => tallyW keys hash W plan hist 0) profile).trans e1.symm)

end Pair

/-! ## Data as open messages -/

section PublicData

variable {KH : Type} {g w m : Nat}

/-- Alice's message source: the next message as a function of the ciphertexts already
published. -/
abbrev Source (g : Nat) : Type := List (BitVec g) → BitVec g

/-- The ciphertexts of the data phase, the latest at the head of the list. One output is consumed
per message: the ciphertext is the message added to the output. The second argument is the
ciphertexts already published. -/
def encrypt (s : Source g) : List (BitVec g) → List (BitVec g) → List (BitVec g)
  | [], acc => acc
  | a :: as, acc => encrypt s as ((s acc ^^^ a) :: acc)

/-- In at least one slot Bob received a text different from Alice's message. The ciphertext
reaches Bob unchanged; Alice seals the message with her output, Bob opens it with his. -/
def wrong (s : Source g) : List (BitVec g) → List (BitVec g) → List (BitVec g) → Bool
  | a :: as, b :: bs, acc =>
    decide ((s acc ^^^ a) ^^^ b ≠ s acc) || wrong s as bs ((s acc ^^^ a) :: acc)
  | _, _, _ => false

/-- With equal outputs of the parties Bob receives all of Alice's messages. -/
theorem wrong_diag (s : Source g) :
    ∀ (chunks acc : List (BitVec g)), wrong s chunks chunks acc = false
  | [], _ => rfl
  | a :: as, acc => by
    simp [wrong, xor_cancel_right, wrong_diag s as]

/-- On an ideal key the ciphertexts are uniform for any message source. -/
private theorem encrypt_uniform (s : Source g) :
    ∀ (j : Nat) (F : List (BitVec g) → Nat) (acc : List (BitVec g)),
      mass (tapes (words g) j) (fun us => F (encrypt s (toList us) acc)) =
        mass (tapes (words g) j) (fun cs => F (List.reverseAux (toList cs) acc))
  | 0, F, acc => by
    rw [mass_tapes_zero, mass_tapes_zero]
    rfl
  | j+1, F, acc => by
    rw [mass_tapes, mass_tapes]
    refine Eq.trans ?_ (xor_mass (s acc) (fun c => mass (tapes (words g) j)
      (fun cs => F (List.reverseAux (toList cs) (c :: acc)))))
    apply mass_congr
    intro u
    exact encrypt_uniform s j F ((s acc ^^^ u) :: acc)

/-- Secrecy of the data without a shared secret. The session is as in `session_secrecy`; then
Alice publishes the ciphertexts, one output per message. Let two message sources be chosen by
the session's observations, with each message depending on the ciphertexts already published.
Then any check that is given all the adversary's observations of the session and all the
ciphertexts fires under both sources on the same number of variants. The secrecy is perfect:
there is no allowance. -/
theorem public_data_secrecy (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (lin : Linear hash) {r : Nat} (plan : Plan KH g w m r) (incomplete : plan.Incomplete)
    (src0 src1 : List (View KH g w m) → Source g)
    (T : List (View KH g w m) → List (BitVec g) → Bool) :
    realW keys hash (fun hist outs => T hist (encrypt (src0 hist) outs [])) plan [] [] =
      realW keys hash (fun hist outs => T hist (encrypt (src1 hist) outs [])) plan [] [] := by
  have s0 := session_secrecy keys hash lin
    (fun hist outs => T hist (encrypt (src0 hist) outs [])) plan incomplete [] []
  have s1 := session_secrecy keys hash lin
    (fun hist outs => T hist (encrypt (src1 hist) outs [])) plan incomplete [] []
  have same : ∀ (hist : List (View KH g w m)) (j : Nat),
      mass (tapes (words g) j) (fun us =>
        if T hist (encrypt (src0 hist) (toList us) []) then 1 else 0) =
      mass (tapes (words g) j) (fun us =>
        if T hist (encrypt (src1 hist) (toList us) []) then 1 else 0) := by
    intro hist j
    exact (encrypt_uniform (src0 hist) j (fun cs => if T hist cs then 1 else 0) []).trans
      (encrypt_uniform (src1 hist) j (fun cs => if T hist cs then 1 else 0) []).symm
  have id := ideal_congr_profile keys hash
    (fun hist outs => T hist (encrypt (src0 hist) outs []))
    (fun hist outs => T hist (encrypt (src1 hist) outs [])) plan same []
  have e : (2^g)^r *
      realW keys hash (fun hist outs => T hist (encrypt (src0 hist) outs [])) plan [] [] =
      (2^g)^r *
        realW keys hash (fun hist outs => T hist (encrypt (src1 hist) outs [])) plan [] [] := by
    rw [s0, s1]
    exact id
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.two_pow_pos g)) e

/-- Authenticity of the data without a shared secret. The session model is the same as in
`session_forgery_bound`: the adversary may read any channels. The number of variants in which
Bob received at least once a text different from Alice's message is, as a fraction, at most
`r · share / keys.length`, that is `r / 2^w`: a text differs only when the keys have diverged. -/
theorem public_data_wrong_bound {share : Nat} {keys : List KH}
    {hash : KH → BitVec g → BitVec w} (xu : ExactXU keys hash share) {r : Nat}
    (plan : Plan KH g w m r) (src : List (View KH g w m) → Source g) :
    keys.length * pairW keys hash (fun hist a b => wrong (src hist) a b []) plan [] [] [] ≤
      r * share * (roundCount keys g w m)^r := by
  have h := pairW_le_real_add_forge keys hash (fun hist a b => wrong (src hist) a b []) plan [] []
  have z : (fun (hist : List (View KH g w m)) (o : List (BitVec g)) =>
      wrong (src hist) o o []) = (fun _ _ => false) :=
    funext (fun hist => funext (fun o => wrong_diag (src hist) o []))
  rw [z, realW_false, Nat.zero_add] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (session_forgery_bound xu plan)

/-- Honest use from beginning to end. If in the session the adversary only reads channels, then
for any randomness there is not a single variant in which Bob received a text different from
Alice's message. -/
theorem public_data_honest (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (taps : Tape Bool (m+1)) (src : List (View KH g w m) → Source g) (r : Nat) :
    pairW keys hash (fun hist a b => wrong (src hist) a b [])
      (passivePlan KH g w taps r) [] [] [] = 0 := by
  have h := pairW_le_real_add_forge keys hash (fun hist a b => wrong (src hist) a b [])
    (passivePlan KH g w taps r) [] []
  have z : (fun (hist : List (View KH g w m)) (o : List (BitVec g)) =>
      wrong (src hist) o o []) = (fun _ _ => false) :=
    funext (fun hist => funext (fun o => wrong_diag (src hist) o []))
  rw [z, realW_false, honest_session_no_forgery] at h
  exact Nat.eq_zero_of_le_zero h

end PublicData

/-- Cost accounting for data as open messages, two equalities about sizes. For `n` messages of
`g` bits, `n · g` bits of key are consumed: as many as there are data. Over the open channel per
message with a matrix hash go the hash key, the check string, the response bit and the
ciphertext: `g·w + w + 1 + g` bits. -/
theorem public_data_accounting (g w n : Nat) :
    (tapes (words g) n).length = 2^(n * g) ∧
    (WC.matrixKeys w g).length * (words w).length * [false, true].length * (words g).length =
      2^(g * w + w + 1 + g) := by
  refine ⟨?_, ?_⟩
  · rw [WC.tapes_length, WC.words_length, ← Nat.pow_mul, Nat.mul_comm]
  · rw [(pd_accounting g w 0).2, WC.words_length, ← Nat.pow_add]

/-- Data without a shared secret with a matrix hash: the message has `d + 1` bits, the check
string `w` bits. The secrecy of the data is perfect if in each round the adversary reads not all
channels; Bob receives a foreign text no more often than `r / 2^w` for any accessible
channels. -/
theorem matrix_public_data {d w m r : Nat}
    (plan : Plan (Tape (BitVec w) (d+1)) (d+1) w m r)
    (src0 src1 : List (View (Tape (BitVec w) (d+1)) (d+1) w m) → Source (d+1))
    (T : List (View (Tape (BitVec w) (d+1)) (d+1) w m) → List (BitVec (d+1)) → Bool) :
    (plan.Incomplete →
      realW (WC.matrixKeys w (d+1)) bitHash
          (fun hist outs => T hist (encrypt (src0 hist) outs [])) plan [] [] =
        realW (WC.matrixKeys w (d+1)) bitHash
          (fun hist outs => T hist (encrypt (src1 hist) outs [])) plan [] []) ∧
    (WC.matrixKeys w (d+1)).length *
        pairW (WC.matrixKeys w (d+1)) bitHash
          (fun hist a b => wrong (src0 hist) a b []) plan [] [] [] ≤
      r * (2^w)^d * (roundCount (WC.matrixKeys w (d+1)) (d+1) w m)^r :=
  ⟨fun incomplete => public_data_secrecy (WC.matrixKeys w (d+1)) bitHash
      (fun k x y => bitHash_linear k x y) plan incomplete src0 src1 T,
    public_data_wrong_bound (matrix_exact_xu w d) plan src0⟩

/-- The bound `public_data_wrong_bound` is attained. Under the attack `demoFlip` on a single
round Bob receives a text different from Alice's message in 4 variants out of 8: exactly the
fraction `1 / 2^w`. -/
theorem demo_wrong_count :
    pairW (WC.matrixKeys 1 1) bitHash (fun _ a b => wrong (fun _ => 1) a b [])
      (Plan.round demoFlip (fun _ => Plan.done) : Plan (Tape (BitVec 1) 1) 1 1 0 1) [] [] [] = 4 ∧
    roundCount (WC.matrixKeys 1 1) 1 1 0 = 8 := by
  decide

end PD
