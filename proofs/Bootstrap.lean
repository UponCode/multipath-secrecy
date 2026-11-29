import Pairing
import PublicUse

set_option autoImplicit false

/-!
# A broker only at the start: a shared secret from a session with an authentic channel

The variant with a shared secret (`KeyGrowth.lean`, `KeyUse.lean`) requires the parties to have
a short shared secret in advance (A3). Here the parties obtain this secret once, by a session
from `PublicDiscussion.lean` in which a broker vouches for the authenticity of the open
messages (A4). After the initial session the broker does not take part: the parties grow
the key and protect the data in the same way as in the variant with a shared secret.

* `agreed_seed_upper`, `agreed_seed_lower`: for any event of the later work, the count with
  the secret agreed through the broker differs from the count with an ideal secret by
  at most the fraction of forgeries of the initial session, that is, by `r₀ / 2^w₀`.
* `bootstrap_transfer`, `bootstrap_lower`, `bootstrap_indist`, `bootstrap_total`: transfer of
  any bound proved for an ideal secret to the secret from the initial session.
* `boot_session_forgery_bound`, `boot_agreed_key_upper`, `boot_agreed_key_lower`: authenticity
  and secrecy of the grown key (T5, T6).
* `boot_data_forgery_bound`, `boot_wrong_text_bound`, `boot_data_secrecy`: authenticity and
  secrecy of the data (T10).
* `boot_honest_seed`, `boot_honest_use`: without interference all the work succeeds;
  `bootW_zero`: an event that is impossible for every secret is also impossible after the
  initial session.
* `matrixSeed`, `matrixSeed_fair`: parsing of the outputs of the initial session into a secret
  for matrix hashes; `bootstrap_accounting`, `matrix_bootstrap`: the accounting of consumption
  and the whole work with matrix hashes.
* `demoBoot_counts`, `demoTapped_counts`, `demoUnfair_counts`: boundaries of the assumptions.

What is assumed and where it is recorded:
* Initial session: everything that `PublicDiscussion.lean` assumes. The open messages cannot be
  changed (A4), and this is required only during the initial session; the round hash key is
  published after the packets are delivered; a packet is replaced only as a whole; the parties
  stop at the first rejection. For secrecy: in each round the adversary does not read all the
  channels, and the hash is linear. For authenticity: the hash is an exact XOR-universal
  family.
* Later work: everything that `KeyGrowth.lean` and `KeyUse.lean` assume, together with their
  restrictions: a packet is replaced only as a whole, Bob's answer reaches Alice without
  substitution, the whole growth session runs first, and then the data follows. There is no
  authentic open channel in this part of the model.
* Order: the whole initial session runs first, and then the later work begins. The adversary
  chooses its strategy in the later work from the whole history of the initial session: the
  functions `plan`, `data`, `test` receive this history as the first argument.
* If the initial session is rejected, the parties stop. Such variants do not enter the count
  `bootW`.
* If after the initial session the parties' secrets differ, this file claims nothing about
  what follows: the counts of the shared-secret variant are defined only for one secret at
  both parties. The parties do not notice such a divergence. These variants are counted by the
  count `PD.forgeW`, and their fraction is at most `r₀ / 2^w₀`; the final bounds
  `bootstrap_total` and `boot_wrong_text_bound` include it.
* The outputs of the initial session are used once, as the initial secret. The parsing of the
  outputs into the secret is fair (`Fair`): uniform outputs give a uniform secret.
* The randomness of the later work does not depend on the initial session: the numbers of
  variants are multiplied.

What is not here. A repeated initial session and renewal of the secret. Confirmation that the
parties' secrets agree. Protection of Bob's answer in the growth session. Interleaving of the
initial session, growth and data.
-/

namespace Boot

open WC (Tape tapes words mass)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu)
open KeyGrowth (outOf padOf joinKey roundSize)
open KeyUse (toList)

/-! ## Tape and list -/

/-- A list as a tape of a given length; `none` if the length is different. -/
def ofList {T : Type} : (n : Nat) → List T → Option (Tape T n)
  | 0, [] => some .nil
  | 0, _ :: _ => none
  | _+1, [] => none
  | n+1, x :: xs => (ofList n xs).map (Tape.cons x)

theorem ofList_toList {T : Type} : ∀ {n : Nat} (t : Tape T n), ofList n (toList t) = some t
  | _, .nil => rfl
  | _, .cons x xs => by
    show (ofList _ (toList xs)).map (Tape.cons x) = some (Tape.cons x xs)
    rw [ofList_toList xs]
    rfl

theorem ofList_none {T : Type} : ∀ (n : Nat) (l : List T), l.length ≠ n → ofList n l = none
  | 0, [], h => absurd rfl h
  | 0, _ :: _, _ => rfl
  | _+1, [], _ => rfl
  | n+1, x :: xs, h => by
    have h' : xs.length ≠ n := fun e => h (by simp [e])
    show (ofList n xs).map (Tape.cons x) = none
    rw [ofList_none n xs h']
    rfl

theorem ofList_isSome {T : Type} :
    ∀ (n : Nat) (l : List T), l.length = n → (ofList n l).isSome = true
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _+1, [], h => by simp at h
  | n+1, x :: xs, h => by
    have h' : xs.length = n := by simpa using h
    show ((ofList n xs).map (Tape.cons x)).isSome = true
    rw [Option.isSome_map]
    exact ofList_isSome n xs h'

theorem toList_length {T : Type} : ∀ {n : Nat} (t : Tape T n), (toList t).length = n
  | _, .nil => rfl
  | _, .cons _ xs => by
    show (toList xs).length + 1 = _
    rw [toList_length xs]

/-! ## Initial session: counts with a weight -/

section Weighted

variable {KH : Type} {g w m : Nat}

/-- The real world of the initial session. This is the session from `PublicDiscussion.lean`,
but at the end there is a weight `Ω` instead of a check: the number of variants of the later
work in which the required event occurred. The weight receives the history of the adversary's
observations and Alice's outputs. On the answer "rejected" the session ends, and the weight is
multiplied by the number of unplayed variants. -/
def realN (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (Ω : List (PD.View KH g w m) → List (BitVec g) → Nat) :
    {r : Nat} → PD.Plan KH g w m r → List (PD.View KH g w m) → List (BitVec g) → Nat
  | _, .done, hist, outs => Ω hist outs
  | r+1, .round attack next, hist, outs =>
    mass keys fun k => mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if PD.accepted hash attack k key masks then
        realN keys hash Ω (next (PD.view hash attack k key masks))
          (PD.view hash attack k key masks :: hist) (outOf key :: outs)
      else
        Ω (PD.view hash attack k key masks :: hist) outs * (PD.roundCount keys g w m)^r

/-- The comparison world. The observations are generated in the same way, but instead of the
output of each accepted round all possible values are substituted: the outputs are uniform and
independent of the observations. -/
def idealN (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (Ω : List (PD.View KH g w m) → List (BitVec g) → Nat) :
    {r : Nat} → PD.Plan KH g w m r → List (PD.View KH g w m) → List (BitVec g) → Nat
  | _, .done, hist, outs => Ω hist outs
  | r+1, .round attack next, hist, outs =>
    mass keys fun k => mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if PD.accepted hash attack k key masks then
        mass (words g) fun u =>
          idealN keys hash Ω (next (PD.view hash attack k key masks))
            (PD.view hash attack k key masks :: hist) (u :: outs)
      else
        Ω (PD.view hash attack k key masks :: hist) outs *
          (2^g * (PD.roundCount keys g w m * 2^g)^r)

/-- The real world with the outputs of both parties: the weight receives both Alice's and
Bob's outputs. -/
def pairN (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (Ω : List (PD.View KH g w m) → List (BitVec g) → List (BitVec g) → Nat) :
    {r : Nat} → PD.Plan KH g w m r → List (PD.View KH g w m) → List (BitVec g) →
      List (BitVec g) → Nat
  | _, .done, hist, outsA, outsB => Ω hist outsA outsB
  | r+1, .round attack next, hist, outsA, outsB =>
    mass keys fun k => mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if PD.accepted hash attack k key masks then
        pairN keys hash Ω (next (PD.view hash attack k key masks))
          (PD.view hash attack k key masks :: hist) (outOf key :: outsA)
          (outOf (PD.bobKey attack key masks) :: outsB)
      else
        Ω (PD.view hash attack k key masks :: hist) outsA outsB *
          (PD.roundCount keys g w m)^r

private theorem round_count (keys : List KH) (g w m : Nat) :
    keys.length * ((words (g + w)).length * (tapes (words (g + w)) m).length) =
      PD.roundCount keys g w m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

/-- Perfect secrecy of the outputs of the initial session, in the form with a weight: the real
count multiplied by the number of output values equals the count of the comparison world. The
assumptions are those of `PD.session_secrecy`: in each round the adversary does not read all
the channels, and the hash is linear. -/
theorem realN_ideal (keys : List KH) (hash : KH → BitVec g → BitVec w) (lin : PD.Linear hash)
    (Ω : List (PD.View KH g w m) → List (BitVec g) → Nat) {r : Nat}
    (plan : PD.Plan KH g w m r) :
    plan.Incomplete → ∀ (hist : List (PD.View KH g w m)) (outs : List (BitVec g)),
      (2^g)^r * realN keys hash Ω plan hist outs = idealN keys hash Ω plan hist outs := by
  induction plan with
  | done =>
    intro _ hist outs
    simp [realN, idealN]
  | @round r attack next ih =>
    intro inc hist outs
    obtain ⟨hA, hnext⟩ := inc
    rw [realN, idealN, ← mass_scale_left]
    apply mass_congr
    intro k
    have pointR : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        (2^g)^(r+1) * (if PD.accepted hash attack k key masks = true then
            realN keys hash Ω (next (PD.view hash attack k key masks))
              (PD.view hash attack k key masks :: hist) (outOf key :: outs)
          else Ω (PD.view hash attack k key masks :: hist) outs *
            (PD.roundCount keys g w m)^r) =
        2^g * (fun (v : PD.View KH g w m) (o : BitVec g) =>
          if v.2.2.2 = true then idealN keys hash Ω (next v) (v :: hist) (o :: outs)
          else Ω (v :: hist) outs * (PD.roundCount keys g w m * 2^g)^r)
            (PD.view hash attack k key masks) (outOf key) := by
      intro key masks
      show _ = 2^g * (if PD.accepted hash attack k key masks = true then
          idealN keys hash Ω (next (PD.view hash attack k key masks))
            (PD.view hash attack k key masks :: hist) (outOf key :: outs)
        else Ω (PD.view hash attack k key masks :: hist) outs *
          (PD.roundCount keys g w m * 2^g)^r)
      by_cases ha : PD.accepted hash attack k key masks = true
      · rw [ite_eq_left ha, ite_eq_left ha, ← ih _ (hnext _), Nat.pow_succ]
        ac_rfl
      · rw [ite_eq_right ha, ite_eq_right ha, Nat.pow_succ,
          Nat.mul_pow (PD.roundCount keys g w m) (2^g) r]
        ac_rfl
    have pointI : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        mass (words g) (fun u => (fun (v : PD.View KH g w m) (o : BitVec g) =>
          if v.2.2.2 = true then idealN keys hash Ω (next v) (v :: hist) (o :: outs)
          else Ω (v :: hist) outs * (PD.roundCount keys g w m * 2^g)^r)
            (PD.view hash attack k key masks) u) =
        (if PD.accepted hash attack k key masks = true then
            mass (words g) fun u =>
              idealN keys hash Ω (next (PD.view hash attack k key masks))
                (PD.view hash attack k key masks :: hist) (u :: outs)
          else Ω (PD.view hash attack k key masks :: hist) outs *
            (2^g * (PD.roundCount keys g w m * 2^g)^r)) := by
      intro key masks
      show mass (words g) (fun u => if PD.accepted hash attack k key masks = true then
          idealN keys hash Ω (next (PD.view hash attack k key masks))
            (PD.view hash attack k key masks :: hist) (u :: outs)
        else Ω (PD.view hash attack k key masks :: hist) outs *
          (PD.roundCount keys g w m * 2^g)^r) = _
      by_cases ha : PD.accepted hash attack k key masks = true
      · simp only [ha]
        rfl
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        rw [mass_const, WC.words_length]
        ac_rfl
    rw [← mass_scale_left]
    rw [mass_congr _ (fun key => (mass_scale_left _ _ _).symm.trans
      (mass_congr _ (fun masks => pointR key masks)))]
    rw [← mass_congr _ (fun key => mass_congr _ (fun masks => pointI key masks))]
    rw [mass_congr _ (fun key => mass_scale_left _ _ _), mass_scale_left]
    exact PD.round_exact hash lin attack hA (fun (v : PD.View KH g w m) (o : BitVec g) =>
      if v.2.2.2 = true then idealN keys hash Ω (next v) (v :: hist) (o :: outs)
      else Ω (v :: hist) outs * (PD.roundCount keys g w m * 2^g)^r) k

private theorem pairN_off (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (Ω : List (PD.View KH g w m) → List (BitVec g) → List (BitVec g) → Nat)
    (off : ∀ h a b, a ≠ b → Ω h a b = 0) {r : Nat} (plan : PD.Plan KH g w m r) :
    ∀ (hist : List (PD.View KH g w m)) (a b : List (BitVec g)), a ≠ b →
      pairN keys hash Ω plan hist a b = 0 := by
  induction plan with
  | done =>
    intro hist a b ne
    exact off hist a b ne
  | @round r attack next ih =>
    intro hist a b ne
    rw [pairN]
    refine Eq.trans (mass_congr (g := fun _ => mass (words (g + w)) (fun _ =>
      mass (tapes (words (g + w)) m) (fun _ => 0))) _
      (fun k => mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => 0)) _
        (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_)))) ?_
    · by_cases ha : PD.accepted hash attack k key masks = true
      · rw [ite_eq_left ha]
        exact ih _ _ _ _ (fun e => ne (List.cons.inj e).2)
      · rw [ite_eq_right ha, off _ a b ne, Nat.zero_mul]
    · rw [mass_const, mass_const, mass_const, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]

/-- If the weight is zero when the parties' outputs differ, then the count with the outputs of
both parties does not exceed Alice's count for the same weight on equal outputs. -/
theorem pairN_le_realN (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (Ω : List (PD.View KH g w m) → List (BitVec g) → List (BitVec g) → Nat)
    (off : ∀ h a b, a ≠ b → Ω h a b = 0) {r : Nat} (plan : PD.Plan KH g w m r) :
    ∀ (hist : List (PD.View KH g w m)) (outs : List (BitVec g)),
      pairN keys hash Ω plan hist outs outs ≤
        realN keys hash (fun h o => Ω h o o) plan hist outs := by
  induction plan with
  | done =>
    intro hist outs
    exact Nat.le_refl _
  | @round r attack next ih =>
    intro hist outs
    rw [pairN, realN]
    apply mass_mono
    intro k
    apply mass_mono
    intro key
    apply mass_mono
    intro masks
    by_cases ha : PD.accepted hash attack k key masks = true
    · rw [ite_eq_left ha, ite_eq_left ha]
      by_cases hb : outOf (PD.bobKey attack key masks) = outOf key
      · rw [hb]
        exact ih _ _ _
      · rw [pairN_off keys hash Ω off _ _ _ _ (fun e => hb (List.cons.inj e).1.symm)]
        exact Nat.zero_le _
    · rw [ite_eq_right ha, ite_eq_right ha]
      exact Nat.le_refl _

private theorem realN_le (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (Ω : List (PD.View KH g w m) → List (BitVec g) → Nat) (C : Nat)
    (bound : ∀ h o, Ω h o ≤ C) {r : Nat} (plan : PD.Plan KH g w m r) :
    ∀ (hist : List (PD.View KH g w m)) (outs : List (BitVec g)),
      realN keys hash Ω plan hist outs ≤ C * (PD.roundCount keys g w m)^r := by
  induction plan with
  | done =>
    intro hist outs
    rw [realN, Nat.pow_zero, Nat.mul_one]
    exact bound hist outs
  | @round r attack next ih =>
    intro hist outs
    rw [realN]
    have size : keys.length * ((words (g + w)).length * ((tapes (words (g + w)) m).length *
        (C * (PD.roundCount keys g w m)^r))) = C * (PD.roundCount keys g w m)^(r+1) := by
      rw [Nat.pow_succ, ← round_count keys g w m]
      ac_rfl
    calc _ ≤ mass keys (fun _ => mass (words (g + w)) (fun _ =>
            mass (tapes (words (g + w)) m) (fun _ => C * (PD.roundCount keys g w m)^r))) := by
          apply mass_mono
          intro k
          apply mass_mono
          intro key
          apply mass_mono
          intro masks
          split
          · exact ih _ _ _
          · exact Nat.mul_le_mul_right _ (bound _ _)
      _ = _ := by rw [mass_const, mass_const, mass_const, size]

/-- The reverse comparison: Alice's count does not exceed the count with the outputs of both
parties plus `C` for each variant with a forgery, where `C` bounds the weight. As long as there
was no forgery, the parties' outputs agree. -/
theorem realN_le_pairN_add_forge (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (Ω : List (PD.View KH g w m) → List (BitVec g) → List (BitVec g) → Nat) (C : Nat)
    (bound : ∀ h o, Ω h o o ≤ C) {r : Nat} (plan : PD.Plan KH g w m r) :
    ∀ (hist : List (PD.View KH g w m)) (outs : List (BitVec g)),
      realN keys hash (fun h o => Ω h o o) plan hist outs ≤
        pairN keys hash Ω plan hist outs outs + C * PD.forgeW keys hash plan := by
  induction plan with
  | done =>
    intro hist outs
    rw [realN, pairN]
    exact Nat.le_add_right _ _
  | @round r attack next ih =>
    intro hist outs
    rw [realN, pairN, PD.forgeW, ← mass_scale_left, ← mass_add]
    apply mass_mono
    intro k
    rw [← mass_scale_left, ← mass_add]
    apply mass_mono
    intro key
    rw [← mass_scale_left, ← mass_add]
    apply mass_mono
    intro masks
    by_cases ha : PD.accepted hash attack k key masks = true
    · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha]
      by_cases hb : outOf (PD.bobKey attack key masks) = outOf key
      · rw [ite_eq_left hb, hb]
        exact ih _ _ _
      · rw [ite_eq_right hb]
        exact Nat.le_trans (realN_le keys hash _ C bound _ _ _) (Nat.le_add_left _ _)
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha, Nat.mul_zero]
      exact Nat.le_refl _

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

private theorem sum_affine {X : Type} (xs : List X) (a b c : Nat) (F G : X → Nat)
    (h : ∀ x, a * F x ≤ b * G x + c) : a * mass xs F ≤ b * mass xs G + xs.length * c := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs c, ← mass_add]
  exact mass_mono xs h

/-- Comparison of two weights in the comparison world. The weight `Ω₁` is zero on lists of
length other than `R`. If for any history the sum of `Ω₁` over tapes of length `R` is related to
the sum of `Ω₂` by the inequality `a · Σ Ω₁ ≤ b · Σ Ω₂ + S`, then the counts are related by the
same inequality, where `S` is multiplied by the number of variants of the session. -/
private theorem idealN_compare (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (Ω₁ Ω₂ : List (PD.View KH g w m) → List (BitVec g) → Nat) (R a b S : Nat)
    (short : ∀ hist outs, outs.length ≠ R → Ω₁ hist outs = 0)
    (rel : ∀ hist, a * mass (tapes (words g) R) (fun t => Ω₁ hist (toList t)) ≤
      b * mass (tapes (words g) R) (fun t => Ω₂ hist (toList t)) + S)
    {r : Nat} (plan : PD.Plan KH g w m r) :
    ∀ (j : Nat), j + r = R → ∀ (hist : List (PD.View KH g w m)),
      a * mass (tapes (words g) j) (fun us => idealN keys hash Ω₁ plan hist (toList us)) ≤
        b * mass (tapes (words g) j) (fun us => idealN keys hash Ω₂ plan hist (toList us)) +
          S * (PD.roundCount keys g w m)^r := by
  induction plan with
  | done =>
    intro j hj hist
    have e : j = R := by omega
    subst e
    simpa [idealN] using rel hist
  | @round r attack next ih =>
    intro j hj hist
    simp only [idealN]
    rw [swap13 (tapes (words g) j) keys (words (g + w)) (tapes (words (g + w)) m),
      swap13 (tapes (words g) j) keys (words (g + w)) (tapes (words (g + w)) m)]
    have point : ∀ (k : KH) (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        a * mass (tapes (words g) j) (fun us =>
          if PD.accepted hash attack k key masks = true then
            mass (words g) fun u =>
              idealN keys hash Ω₁ (next (PD.view hash attack k key masks))
                (PD.view hash attack k key masks :: hist) (u :: toList us)
          else Ω₁ (PD.view hash attack k key masks :: hist) (toList us) *
            (2^g * (PD.roundCount keys g w m * 2^g)^r)) ≤
        b * mass (tapes (words g) j) (fun us =>
          if PD.accepted hash attack k key masks = true then
            mass (words g) fun u =>
              idealN keys hash Ω₂ (next (PD.view hash attack k key masks))
                (PD.view hash attack k key masks :: hist) (u :: toList us)
          else Ω₂ (PD.view hash attack k key masks :: hist) (toList us) *
            (2^g * (PD.roundCount keys g w m * 2^g)^r)) +
          S * (PD.roundCount keys g w m)^r := by
      intro k key masks
      by_cases ha : PD.accepted hash attack k key masks = true
      · simp only [ha, ↓reduceIte]
        have conv : ∀ (Ω : List (PD.View KH g w m) → List (BitVec g) → Nat),
            mass (tapes (words g) j) (fun us => mass (words g) (fun u =>
              idealN keys hash Ω (next (PD.view hash attack k key masks))
                (PD.view hash attack k key masks :: hist) (u :: toList us))) =
            mass (tapes (words g) (j+1)) (fun us =>
              idealN keys hash Ω (next (PD.view hash attack k key masks))
                (PD.view hash attack k key masks :: hist) (toList us)) := by
          intro Ω
          rw [mass_tapes]
          exact mass_swap (tapes (words g) j) (words g) _
        rw [conv, conv]
        exact ih _ (j+1) (by omega) _
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        have z : ∀ us : Tape (BitVec g) j,
            Ω₁ (PD.view hash attack k key masks :: hist) (toList us) *
              (2^g * (PD.roundCount keys g w m * 2^g)^r) = 0 := by
          intro us
          rw [short _ _ (by rw [toList_length]; omega), Nat.zero_mul]
        rw [mass_congr _ z, mass_const, Nat.mul_zero, Nat.mul_zero]
        exact Nat.zero_le _
    have summed := sum_affine keys a b _ _ _ (fun k =>
      sum_affine (words (g + w)) a b _ _ _ (fun key =>
        sum_affine (tapes (words (g + w)) m) a b _ _ _ (fun masks => point k key masks)))
    have size : keys.length * ((words (g + w)).length * ((tapes (words (g + w)) m).length *
        (S * (PD.roundCount keys g w m)^r))) = S * (PD.roundCount keys g w m)^(r+1) := by
      rw [Nat.pow_succ, ← round_count keys g w m]
      ac_rfl
    rw [size] at summed
    exact summed

/-! ## The secret from the outputs of the initial session -/

/-- The weight of the later work when the outputs of one party are known. `Φ hist t` is the
number of variants of the work with the secret `t` of `n` pieces in which the required event
occurred; the adversary in this work may take into account the history `hist` of the initial
session. If the session stopped earlier and there are fewer than `n` pieces, there is no secret
and the weight is zero. -/
def gate1 {V T : Type} (n : Nat) (Φ : V → Tape T n → Nat) (hist : V) (o : List T) : Nat :=
  match ofList n o with
  | some t => Φ hist t
  | none => 0

/-- The same weight when the outputs of both parties are known: it is counted only if the
parties' outputs agree. If the parties diverged, the weight is zero: this file claims nothing
about the work of the parties with different secrets, and such variants are counted separately
by the count `PD.forgeW`. -/
def gate {V T : Type} [DecidableEq T] (n : Nat) (Φ : V → Tape T n → Nat) (hist : V)
    (a b : List T) : Nat :=
  if a = b then gate1 n Φ hist a else 0

theorem gate_diag {V T : Type} [DecidableEq T] (n : Nat) (Φ : V → Tape T n → Nat)
    (hist : V) (o : List T) : gate n Φ hist o o = gate1 n Φ hist o := by
  simp [gate]

theorem gate1_toList {V T : Type} (n : Nat) (Φ : V → Tape T n → Nat) (hist : V)
    (t : Tape T n) : gate1 n Φ hist (toList t) = Φ hist t := by
  simp [gate1, ofList_toList]

theorem gate1_short {V T : Type} (n : Nat) (Φ : V → Tape T n → Nat) (hist : V)
    (o : List T) (h : o.length ≠ n) : gate1 n Φ hist o = 0 := by
  simp [gate1, ofList_none n o h]

private theorem gate1_le {V T : Type} (n : Nat) (Φ : V → Tape T n → Nat) (C : Nat)
    (bound : ∀ h t, Φ h t ≤ C) (hist : V) (o : List T) : gate1 n Φ hist o ≤ C := by
  unfold gate1
  split
  · exact bound _ _
  · exact Nat.zero_le _

private theorem gate_off {V T : Type} [DecidableEq T] (n : Nat) (Φ : V → Tape T n → Nat)
    (hist : V) (a b : List T) (ne : a ≠ b) : gate n Φ hist a b = 0 := by
  simp [gate, ne]

private theorem gate_diag_fun {V T : Type} [DecidableEq T] (n : Nat) (Φ : V → Tape T n → Nat) :
    (fun (h : V) (o : List T) => gate n Φ h o o) = gate1 n Φ :=
  funext (fun h => funext (fun o => gate_diag n Φ h o))

/-- A secret agreed through the broker is no better for the adversary than an ideal one:
an upper bound. The model is that of `PD.session_secrecy`. For any weight `Φ`, the number of
variants "the session passed, the parties' secrets agree, the event occurred", multiplied by the
number of secret values, does not exceed the count of the comparison world, where the secret is
uniform and independent of the observations. There is no tolerance. -/
theorem agreed_seed_upper (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (lin : PD.Linear hash) {r₀ : Nat} (plan : PD.Plan KH g w m r₀) (incomplete : plan.Incomplete)
    (Φ : List (PD.View KH g w m) → Tape (BitVec g) r₀ → Nat) :
    (2^g)^r₀ * pairN keys hash (gate r₀ Φ) plan [] [] [] ≤
      idealN keys hash (gate1 r₀ Φ) plan [] [] := by
  have h1 := pairN_le_realN keys hash (gate r₀ Φ) (gate_off r₀ Φ) plan [] []
  rw [gate_diag_fun] at h1
  rw [← realN_ideal keys hash lin (gate1 r₀ Φ) plan incomplete [] []]
  exact Nat.mul_le_mul_left _ h1

/-- The same in the reverse direction. The weight is bounded by the number `C`. The count of
the comparison world does not exceed the real count plus `C` for each variant in which Bob
accepted a foreign piece. By `PD.session_forgery_bound` the fraction of such variants is at most
`r₀ · share / keys.length`. -/
theorem agreed_seed_lower (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (lin : PD.Linear hash) {r₀ : Nat} (plan : PD.Plan KH g w m r₀) (incomplete : plan.Incomplete)
    (Φ : List (PD.View KH g w m) → Tape (BitVec g) r₀ → Nat) (C : Nat)
    (bounded : ∀ hist t, Φ hist t ≤ C) :
    idealN keys hash (gate1 r₀ Φ) plan [] [] ≤
      (2^g)^r₀ * (pairN keys hash (gate r₀ Φ) plan [] [] [] + C * PD.forgeW keys hash plan) := by
  have h1 := realN_le_pairN_add_forge keys hash (gate r₀ Φ) C
    (fun h o => by rw [gate_diag]; exact gate1_le r₀ Φ C bounded h o) plan [] []
  rw [gate_diag_fun] at h1
  rw [← realN_ideal keys hash lin (gate1 r₀ Φ) plan incomplete [] []]
  exact Nat.mul_le_mul_left _ h1

/-- Transfer of an inequality in the comparison world. If for any history the sum of the weight
`Φ₁` over all secrets is related to the sum of the weight `Φ₂` by the inequality
`a · Σ Φ₁ ≤ b · Σ Φ₂ + S`, then the counts of the comparison world are related by the same
inequality, where `S` is multiplied by the number of variants of the session. Nothing is
required here of the hash or of the set of channels available to the adversary. -/
theorem ideal_seed_transfer (keys : List KH) (hash : KH → BitVec g → BitVec w) {r₀ : Nat}
    (plan : PD.Plan KH g w m r₀)
    (Φ₁ Φ₂ : List (PD.View KH g w m) → Tape (BitVec g) r₀ → Nat) (a b S : Nat)
    (rel : ∀ hist, a * mass (tapes (words g) r₀) (Φ₁ hist) ≤
      b * mass (tapes (words g) r₀) (Φ₂ hist) + S) :
    a * idealN keys hash (gate1 r₀ Φ₁) plan [] [] ≤
      b * idealN keys hash (gate1 r₀ Φ₂) plan [] [] + S * (PD.roundCount keys g w m)^r₀ := by
  have rel' : ∀ hist, a * mass (tapes (words g) r₀) (fun t => gate1 r₀ Φ₁ hist (toList t)) ≤
      b * mass (tapes (words g) r₀) (fun t => gate1 r₀ Φ₂ hist (toList t)) + S := by
    intro hist
    rw [mass_congr _ (fun t => gate1_toList r₀ Φ₁ hist t),
      mass_congr _ (fun t => gate1_toList r₀ Φ₂ hist t)]
    exact rel hist
  have h3 := idealN_compare keys hash (gate1 r₀ Φ₁) (gate1 r₀ Φ₂) r₀ a b S
    (fun hist outs h => gate1_short r₀ Φ₁ hist outs h) rel' plan 0 (by omega) []
  rw [mass_tapes_zero, mass_tapes_zero] at h3
  exact h3

end Weighted


/-! ## Parsing the outputs into the initial secret -/

/-- A string of `c · n` bits as a tape of `n` pieces of `c` bits. The low `c` bits are the first
piece. -/
def unpack {c : Nat} : (n : Nat) → BitVec (c * n) → Tape (BitVec c) n
  | 0, _ => .nil
  | n+1, x => .cons (padOf (g := c * n) (w := c) x) (unpack n (outOf (g := c * n) (w := c) x))

/-- The parsing of a string into pieces is one-to-one: a sum over strings of `c · n` bits equals
the sum over tapes of `n` pieces. -/
theorem mass_unpack {c : Nat} : ∀ (n : Nat) (F : Tape (BitVec c) n → Nat),
    mass (words (c * n)) (fun x => F (unpack n x)) = mass (tapes (words c) n) F
  | 0, F => by
    rw [mass_tapes_zero]
    show mass (words 0) (fun _ => F .nil) = F .nil
    rfl
  | n+1, F => by
    rw [mass_tapes]
    show mass (words (c * n + c)) (fun x => F (.cons (padOf x) (unpack n (outOf x)))) = _
    rw [KeyGrowth.mass_split]
    have inner : ∀ (o : BitVec (c * n)) (p : BitVec c),
        F (.cons (padOf (joinKey o p)) (unpack n (outOf (joinKey o p)))) =
          F (.cons p (unpack n o)) := by
      intro o p
      rw [KeyGrowth.padOf_joinKey, KeyGrowth.outOf_joinKey]
    rw [mass_congr _ (fun o => mass_congr _ (fun p => inner o p)), mass_swap]
    apply mass_congr
    intro p
    exact mass_unpack n (fun t => F (.cons p t))

private theorem mass_cast {a b : Nat} (h : a = b) (F : BitVec b → Nat) :
    mass (words a) (fun x => F (x.cast h)) = mass (words b) F := by
  subst h
  exact mass_congr _ (fun x => by rw [BitVec.cast_eq])

section Seed

variable {KD K : Type} {g₀ r₀ w : Nat}

/-- The sum of a weight over all initial secrets of the shared-secret variant. The secret
consists of the data-tag hash key, the round hash key and the first tag mask; they are uniform
and independent. -/
def seedSum (dkeys : List KD) (keys : List K) (w : Nat) (F : KD → K → BitVec w → Nat) : Nat :=
  mass dkeys fun kd => mass keys fun k => mass (words w) fun pad => F kd k pad

/-- The parsing `dec` turns the `r₀` outputs of the initial session of `g₀` bits each into the
initial secret of the shared-secret variant. The parsing is fair if uniform independent outputs
give a uniform secret: the sum of any weight over all tapes of outputs equals its sum over all
secrets. -/
def Fair (dkeys : List KD) (keys : List K) (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w) :
    Prop :=
  ∀ F : KD → K → BitVec w → Nat,
    mass (tapes (words g₀) r₀) (fun t => F (dec t).1 (dec t).2.1 (dec t).2.2) =
      seedSum dkeys keys w F

/-- If the weight does not depend on the data-tag hash key, the sum over secrets is the sum
over the round hash key and the mask, taken as many times as there are data-tag hash keys. -/
theorem seedSum_const (dkeys : List KD) (keys : List K) (F : K → BitVec w → Nat) :
    seedSum dkeys keys w (fun _ k pad => F k pad) =
      dkeys.length * mass keys (fun k => mass (words w) (fun pad => F k pad)) :=
  mass_const dkeys _

/-- With a fair parsing there are as many secrets as there are tapes of outputs of the initial
session: `(2^g₀)^r₀ = dkeys.length · keys.length · 2^w`. The bounds below are multiplied by this
number. -/
theorem fair_count {dkeys : List KD} {keys : List K}
    {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w} (fair : Fair dkeys keys dec) :
    (2^g₀)^r₀ = dkeys.length * (keys.length * 2^w) := by
  have h := fair (fun _ _ _ => 1)
  unfold seedSum at h
  rw [mass_const, mass_const, mass_const, mass_const, WC.tapes_length, WC.words_length,
    WC.words_length] at h
  simpa using h

end Seed

/-- A cut of a string into the three parts of the secret for matrix hashes: the high `c₁ · n₁`
bits are the data-tag hash key, the next `c₂ · n₂` bits are the round hash key, the low `w`
bits are the first tag mask. -/
def cut {c₁ n₁ c₂ n₂ w : Nat} (x : BitVec ((c₁ * n₁ + c₂ * n₂) + w)) :
    Tape (BitVec c₁) n₁ × Tape (BitVec c₂) n₂ × BitVec w :=
  (unpack n₁ (outOf (outOf x)), unpack n₂ (padOf (outOf x)), padOf x)

/-- The cut is one-to-one: a sum over strings equals the sum over triples. -/
theorem mass_cut {c₁ n₁ c₂ n₂ w : Nat}
    (F : Tape (BitVec c₁) n₁ → Tape (BitVec c₂) n₂ → BitVec w → Nat) :
    mass (words ((c₁ * n₁ + c₂ * n₂) + w)) (fun x => F (cut x).1 (cut x).2.1 (cut x).2.2) =
      seedSum (WC.matrixKeys c₁ n₁) (WC.matrixKeys c₂ n₂) w F := by
  rw [KeyGrowth.mass_split]
  have step1 : ∀ (o : BitVec (c₁ * n₁ + c₂ * n₂)) (p : BitVec w),
      F (cut (joinKey o p)).1 (cut (joinKey o p)).2.1 (cut (joinKey o p)).2.2 =
        F (unpack n₁ (outOf o)) (unpack n₂ (padOf o)) p := by
    intro o p
    show F (unpack n₁ (outOf (outOf (joinKey o p)))) (unpack n₂ (padOf (outOf (joinKey o p))))
      (padOf (joinKey o p)) = _
    rw [KeyGrowth.outOf_joinKey, KeyGrowth.padOf_joinKey]
  rw [mass_congr _ (fun o => mass_congr _ (fun p => step1 o p)), KeyGrowth.mass_split]
  have step2 : ∀ (a : BitVec (c₁ * n₁)) (b : BitVec (c₂ * n₂)),
      mass (words w) (fun p =>
        F (unpack n₁ (outOf (joinKey a b))) (unpack n₂ (padOf (joinKey a b))) p) =
      mass (words w) (fun p => F (unpack n₁ a) (unpack n₂ b) p) := by
    intro a b
    rw [KeyGrowth.outOf_joinKey, KeyGrowth.padOf_joinKey]
  rw [mass_congr _ (fun a => mass_congr _ (fun b => step2 a b))]
  refine Eq.trans (mass_unpack n₁ (fun kd => mass (words (c₂ * n₂)) (fun b =>
    mass (words w) (fun p => F kd (unpack n₂ b) p)))) ?_
  unfold seedSum
  apply mass_congr
  intro kd
  exact mass_unpack n₂ (fun k => mass (words w) (fun p => F kd k p))

/-- The parsing for matrix hashes. The outputs of the initial session are concatenated into one
string, which is cut into the three parts of the secret. The condition `size`: the initial
session gives exactly as many bits as are needed. -/
def matrixSeed {g₀ r₀ c₁ n₁ c₂ n₂ w : Nat} (size : g₀ * r₀ = (c₁ * n₁ + c₂ * n₂) + w)
    (t : Tape (BitVec g₀) r₀) : Tape (BitVec c₁) n₁ × Tape (BitVec c₂) n₂ × BitVec w :=
  cut ((Pairing.packList r₀ (toList t)).cast size)

/-- The parsing for matrix hashes is fair: the definition `Fair` is non-empty for all sizes. -/
theorem matrixSeed_fair {g₀ r₀ c₁ n₁ c₂ n₂ w : Nat}
    (size : g₀ * r₀ = (c₁ * n₁ + c₂ * n₂) + w) :
    Fair (WC.matrixKeys c₁ n₁) (WC.matrixKeys c₂ n₂) (matrixSeed size) := by
  intro F
  refine Eq.trans (Pairing.mass_pack r₀ (fun x : BitVec (g₀ * r₀) =>
    F (cut (x.cast size)).1 (cut (x.cast size)).2.1 (cut (x.cast size)).2.2)) ?_
  refine Eq.trans (mass_cast size (fun y => F (cut y).1 (cut y).2.1 (cut y).2.2)) ?_
  exact mass_cut F

/-! ## Transfer of the guarantees to the secret obtained through the broker -/

section Transfer

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ w : Nat}

/-- The world with the broker at the start. The initial session is the session from
`PublicDiscussion.lean` with the strategy `plan₀`; its `r₀` outputs are turned into the initial
secret by the parsing `dec`. `use hist kd k pad` is the number of variants of the later work
with the secret `(kd, k, pad)` in which the required event occurred; the adversary in this work
may take into account the history `hist` of the initial session. `bootW` is the number of
variants of the whole work in which all rounds of the initial session are accepted, the parties'
outputs agree and the event occurred. Variants in which the parties' outputs differ do not
enter here. -/
def bootW (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w)
    (use : List (PD.View KH g₀ w₀ m₀) → KD → K → BitVec w → Nat)
    (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) : Nat :=
  pairN keys₀ hash₀ (gate r₀ (fun hist t => use hist (dec t).1 (dec t).2.1 (dec t).2.2))
    plan₀ [] [] []

/-- The comparison world. The initial session runs in the same way, but the secret does not
depend on it: instead of the output of each accepted round, all values are substituted. -/
def bootIdeal (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w)
    (use : List (PD.View KH g₀ w₀ m₀) → KD → K → BitVec w → Nat)
    (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) : Nat :=
  idealN keys₀ hash₀ (gate1 r₀ (fun hist t => use hist (dec t).1 (dec t).2.1 (dec t).2.2))
    plan₀ [] []

private theorem rel_tapes {dkeys : List KD} {keys : List K}
    {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w} (fair : Fair dkeys keys dec)
    (use₁ use₂ : List (PD.View KH g₀ w₀ m₀) → KD → K → BitVec w → Nat) (a b S : Nat)
    (rel : ∀ hist, a * seedSum dkeys keys w (use₁ hist) ≤
      b * seedSum dkeys keys w (use₂ hist) + S) (hist : List (PD.View KH g₀ w₀ m₀)) :
    a * mass (tapes (words g₀) r₀)
        (fun t => use₁ hist (dec t).1 (dec t).2.1 (dec t).2.2) ≤
      b * mass (tapes (words g₀) r₀)
        (fun t => use₂ hist (dec t).1 (dec t).2.1 (dec t).2.2) + S := by
  rw [fair (use₁ hist), fair (use₂ hist)]
  exact rel hist

/-- The theorem on the transfer of a bound. Initial session with a broker: the model is
that of `PD.session_secrecy`. The parsing is fair. `use₁` and `use₂` are two events of the later
work with the secret. Suppose that for an ideal secret, that is, in the sum over all secrets,
for any history of the initial session, `a · Σ use₁ ≤ b · Σ use₂ + S` holds. Then the same
inequality relates the number of variants "the initial session passed, the parties' secrets
agree, event 1 occurred" to the number of variants of event 2 in the comparison world. The
tolerance `S` does not grow: it is multiplied by the number of variants of the initial session.
What the later work is, the theorem does not specify: `use₁` and `use₂` are arbitrary counts. -/
theorem bootstrap_transfer (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec)
    (use₁ use₂ : List (PD.View KH g₀ w₀ m₀) → KD → K → BitVec w → Nat) (a b S : Nat)
    (rel : ∀ hist, a * seedSum dkeys keys w (use₁ hist) ≤
      b * seedSum dkeys keys w (use₂ hist) + S) :
    a * ((2^g₀)^r₀ * bootW keys₀ hash₀ dec use₁ plan₀) ≤
      b * bootIdeal keys₀ hash₀ dec use₂ plan₀ +
        S * (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Nat.le_trans
    (Nat.mul_le_mul_left a (agreed_seed_upper keys₀ hash₀ lin plan₀ incomplete
      (fun hist t => use₁ hist (dec t).1 (dec t).2.1 (dec t).2.2)))
    (ideal_seed_transfer keys₀ hash₀ plan₀
      (fun hist t => use₁ hist (dec t).1 (dec t).2.1 (dec t).2.2)
      (fun hist t => use₂ hist (dec t).1 (dec t).2.1 (dec t).2.2) a b S
      (rel_tapes fair use₁ use₂ a b S rel))

/-- Transfer of a bound in the reverse direction: from the comparison world to the real one.
Event 2 is bounded by `C` variants. The addition `C · PD.forgeW` consists of the variants in
which Bob accepted a foreign output in the initial session; by `PD.session_forgery_bound` their
fraction is at most `r₀ · share / keys₀.length`, that is, `r₀ / 2^w₀`. -/
theorem bootstrap_lower (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec)
    (use₁ use₂ : List (PD.View KH g₀ w₀ m₀) → KD → K → BitVec w → Nat) (a b S C : Nat)
    (bounded : ∀ hist kd k pad, use₂ hist kd k pad ≤ C)
    (rel : ∀ hist, a * seedSum dkeys keys w (use₁ hist) ≤
      b * seedSum dkeys keys w (use₂ hist) + S) :
    a * bootIdeal keys₀ hash₀ dec use₁ plan₀ ≤
      b * ((2^g₀)^r₀ * (bootW keys₀ hash₀ dec use₂ plan₀ +
          C * PD.forgeW keys₀ hash₀ plan₀)) +
        S * (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Nat.le_trans
    (ideal_seed_transfer keys₀ hash₀ plan₀
      (fun hist t => use₁ hist (dec t).1 (dec t).2.1 (dec t).2.2)
      (fun hist t => use₂ hist (dec t).1 (dec t).2.1 (dec t).2.2) a b S
      (rel_tapes fair use₁ use₂ a b S rel))
    (Nat.add_le_add_right (Nat.mul_le_mul_left b
      (agreed_seed_lower keys₀ hash₀ lin plan₀ incomplete
        (fun hist t => use₂ hist (dec t).1 (dec t).2.1 (dec t).2.2) C
        (fun hist _ => bounded hist _ _ _))) _)

/-- Transfer of indistinguishability: both events are taken in the real world. If for an ideal
secret event 1 occurs no more often than event 2 with the tolerance `S`, then for the secret
obtained through the broker this holds with the same tolerance and an addition for a
forgery in the initial session. -/
theorem bootstrap_indist (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec)
    (use₁ use₂ : List (PD.View KH g₀ w₀ m₀) → KD → K → BitVec w → Nat) (a b S C : Nat)
    (bounded : ∀ hist kd k pad, use₂ hist kd k pad ≤ C)
    (rel : ∀ hist, a * seedSum dkeys keys w (use₁ hist) ≤
      b * seedSum dkeys keys w (use₂ hist) + S) :
    a * ((2^g₀)^r₀ * bootW keys₀ hash₀ dec use₁ plan₀) ≤
      b * ((2^g₀)^r₀ * (bootW keys₀ hash₀ dec use₂ plan₀ +
          C * PD.forgeW keys₀ hash₀ plan₀)) +
        S * (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Nat.le_trans
    (Nat.mul_le_mul_left a (agreed_seed_upper keys₀ hash₀ lin plan₀ incomplete
      (fun hist t => use₁ hist (dec t).1 (dec t).2.1 (dec t).2.2)))
    (bootstrap_lower keys₀ hash₀ lin plan₀ incomplete fair use₁ use₂ a b S C bounded rel)

/-- The full bound on a bad outcome. The event of the later work is bounded for an ideal
secret: `a · Σ use ≤ S` for any history. The bad outcome of the whole work is: in the initial
session Bob accepted a foreign output, whatever happened afterwards, or the secrets agree and
the event occurred. The number of such variants, as a fraction, is at most the sum of two
bounds: the bound of the event for a ready shared secret and the forgery bound of the initial
session `r₀ · share₀ / keys₀.length`. The inequality holds for any `C` and is multiplied by
`keys₀.length`, `a` and `(2^g₀)^r₀`; it reads as fractions when `C` is the number of variants
of the later work for one secret. For authenticity of the initial session, exact
XOR-universality of its hash is needed. -/
theorem bootstrap_total (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec)
    (use : List (PD.View KH g₀ w₀ m₀) → KD → K → BitVec w → Nat) (a S C : Nat)
    (rel : ∀ hist, a * seedSum dkeys keys w (use hist) ≤ S) :
    keys₀.length * (a * ((2^g₀)^r₀ *
        (bootW keys₀ hash₀ dec use plan₀ + C * PD.forgeW keys₀ hash₀ plan₀))) ≤
      (keys₀.length * S + a * ((2^g₀)^r₀ * (C * (r₀ * share₀)))) *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ := by
  have up := bootstrap_transfer keys₀ hash₀ lin plan₀ incomplete fair use (fun _ _ _ _ => 0)
    a 0 S (fun hist => by
      rw [Nat.zero_mul, Nat.zero_add]
      exact rel hist)
  rw [Nat.zero_mul, Nat.zero_add] at up
  have fo := PD.session_forgery_bound xu₀ plan₀
  generalize bootW keys₀ hash₀ dec use plan₀ = W at up ⊢
  generalize PD.forgeW keys₀ hash₀ plan₀ = F at fo ⊢
  generalize (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ = T at up fo ⊢
  generalize (2^g₀)^r₀ = G at up ⊢
  calc keys₀.length * (a * (G * (W + C * F)))
      = keys₀.length * (a * (G * W)) + a * (G * C) * (keys₀.length * F) := by
        rw [Nat.mul_add G, Nat.mul_add a, Nat.mul_add]
        ac_rfl
    _ ≤ keys₀.length * (S * T) + a * (G * C) * (r₀ * share₀ * T) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ up) (Nat.mul_le_mul_left _ fo)
    _ = (keys₀.length * S + a * (G * (C * (r₀ * share₀)))) * T := by
        rw [Nat.add_mul]
        ac_rfl

end Transfer


/-! ## Guarantees of the shared-secret variant after the initial session -/

section Apply

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {w m : Nat}

/-- Authenticity of the grown key when the initial secret is obtained through the broker
(T12 for T5). Initial session: the model of `PD.session_secrecy`. Then the key growth session
from `KeyGrowth.lean` without the broker: the model of
`KeyGrowth.session_forgery_bound`; the adversary chooses its strategy from the whole history of
the initial session. The number of variants in which the initial session passed, the parties'
secrets agree and Bob at least once accepted a key different from Alice's does not exceed
`forgeSlack`, in the same fractions as with a ready shared secret:
`2r · (1 / 2^(g+w) + share / keys.length)`. The total number of variants is
`roundCount^r₀ · roundSize^r`; the inequality is multiplied by `(2^g₀)^r₀`, that is, by the
number of secrets (`fair_count`), and by `(keys.length · 2^(g+w))^r`. -/
theorem boot_session_forgery_bound {g : Nat} (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec) {share : Nat} {hash : K → BitVec (g + w) → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → KeyGrowth.Plan (g + w) m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete) :
    (keys.length * 2^(g + w))^r *
        ((2^g₀)^r₀ * bootW keys₀ hash₀ dec
          (fun hist _ k pad => KeyGrowth.forgeW hash (plan hist) k pad pad) plan₀) ≤
      dkeys.length * KeyGrowth.forgeSlack keys share g w m r *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ := by
  have h := bootstrap_transfer keys₀ hash₀ lin plan₀ incomplete₀ fair
    (fun hist _ k pad => KeyGrowth.forgeW hash (plan hist) k pad pad) (fun _ _ _ _ => 0)
    ((keys.length * 2^(g + w))^r) 0 (dkeys.length * KeyGrowth.forgeSlack keys share g w m r)
    (fun hist => by
      have key : seedSum dkeys keys w
            (fun _ k pad => KeyGrowth.forgeW hash (plan hist) k pad pad) =
          dkeys.length * KeyGrowth.forgeSum keys hash (plan hist) := seedSum_const dkeys keys _
      have b := KeyGrowth.session_forgery_bound xu (plan hist) (incomplete hist)
      show (keys.length * 2^(g + w))^r * seedSum dkeys keys w
            (fun _ k pad => KeyGrowth.forgeW hash (plan hist) k pad pad) ≤
          0 * seedSum dkeys keys w (fun _ _ _ => 0) +
            dkeys.length * KeyGrowth.forgeSlack keys share g w m r
      rw [key, Nat.zero_mul, Nat.zero_add, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ b)
  rw [Nat.zero_mul, Nat.zero_add] at h
  exact h

/-- The keys of both parties and the ideal shared key when the initial secret is obtained
through the broker: an upper bound (T12 for T6). Model: `PD.session_secrecy` for the
initial session, then `KeyUse.agreed_key_upper` without the broker. The check is given the
history of the initial session, all the adversary's observations in the growth session, Alice's
outputs and Bob's outputs. On the left are the variants in which the initial session passed, the
parties' secrets agree and the check fired. On the right is the comparison world: the initial
secret does not depend on the initial session, and the parties have the same independent uniform
outputs. The tolerance `agreedSlack` is the same as with a ready shared secret:
`6r · (1 / 2^(g+w) + 1 / 2^w)`. -/
theorem boot_agreed_key_upper {g : Nat} (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec) {share : Nat} {hash : K → BitVec (g + w) → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → KeyGrowth.Plan (g + w) m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (test : List (PD.View KH g₀ w₀ m₀) → List (KeyGrowth.View (g + w) m w) →
      List (BitVec g) → List (BitVec g) → Bool) :
    (keys.length * 2^(g + w))^r * (2^g)^r *
        ((2^g₀)^r₀ * bootW keys₀ hash₀ dec
          (fun hist _ k pad => KeyUse.pairW hash (test hist) (plan hist) [] [] [] k pad pad)
          plan₀) ≤
      (keys.length * 2^(g + w))^r *
          bootIdeal keys₀ hash₀ dec
            (fun hist _ k pad =>
              KeyGrowth.idealW hash (fun h o => test hist h o o) (plan hist) [] [] k pad pad)
            plan₀ +
        dkeys.length * KeyUse.agreedSlack keys share g w m r *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  bootstrap_transfer keys₀ hash₀ lin plan₀ incomplete₀ fair _ _ _ _ _ (fun hist => by
    have k1 : seedSum dkeys keys w
          (fun _ k pad => KeyUse.pairW hash (test hist) (plan hist) [] [] [] k pad pad) =
        dkeys.length * KeyUse.pairSum keys hash (test hist) (plan hist) :=
      seedSum_const dkeys keys _
    have k2 : seedSum dkeys keys w (fun _ k pad =>
          KeyGrowth.idealW hash (fun h o => test hist h o o) (plan hist) [] [] k pad pad) =
        dkeys.length *
          KeyGrowth.idealSum keys hash (fun h o => test hist h o o) (plan hist) [] [] :=
      seedSum_const dkeys keys _
    have b := KeyUse.agreed_key_upper xu (test hist) (plan hist) (incomplete hist)
    show (keys.length * 2^(g + w))^r * (2^g)^r * seedSum dkeys keys w
          (fun _ k pad => KeyUse.pairW hash (test hist) (plan hist) [] [] [] k pad pad) ≤
        (keys.length * 2^(g + w))^r * seedSum dkeys keys w (fun _ k pad =>
          KeyGrowth.idealW hash (fun h o => test hist h o o) (plan hist) [] [] k pad pad) +
          dkeys.length * KeyUse.agreedSlack keys share g w m r
    rw [k1, k2, Nat.mul_left_comm, Nat.mul_left_comm ((keys.length * 2^(g + w))^r),
      ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ b)

/-- The same in the reverse direction. The variants in which Bob accepted a foreign output in
the initial session are added to the tolerance: `roundSize^r` variants of the growth session
for each such variant. By `PD.session_forgery_bound` their fraction is at most
`r₀ · share₀ / keys₀.length`, that is, `r₀ / 2^w₀`. Together with `boot_agreed_key_upper`
this is indistinguishability in both directions. -/
theorem boot_agreed_key_lower {g : Nat} (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec) {share : Nat} {hash : K → BitVec (g + w) → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → KeyGrowth.Plan (g + w) m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (test : List (PD.View KH g₀ w₀ m₀) → List (KeyGrowth.View (g + w) m w) →
      List (BitVec g) → List (BitVec g) → Bool) :
    (keys.length * 2^(g + w))^r *
        bootIdeal keys₀ hash₀ dec
          (fun hist _ k pad =>
            KeyGrowth.idealW hash (fun h o => test hist h o o) (plan hist) [] [] k pad pad)
          plan₀ ≤
      (keys.length * 2^(g + w))^r * (2^g)^r *
          ((2^g₀)^r₀ * (bootW keys₀ hash₀ dec
            (fun hist _ k pad => KeyUse.pairW hash (test hist) (plan hist) [] [] [] k pad pad)
            plan₀ + (roundSize (g + w) m)^r * PD.forgeW keys₀ hash₀ plan₀)) +
        dkeys.length * KeyUse.agreedSlack keys share g w m r *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  bootstrap_lower keys₀ hash₀ lin plan₀ incomplete₀ fair _ _ _ _ _ ((roundSize (g + w) m)^r)
    (fun hist _ k pad =>
      Nat.le.intro (KeyUse.pairW_compl hash (test hist) (plan hist) [] [] [] k pad pad))
    (fun hist => by
      have k1 : seedSum dkeys keys w
            (fun _ k pad => KeyUse.pairW hash (test hist) (plan hist) [] [] [] k pad pad) =
          dkeys.length * KeyUse.pairSum keys hash (test hist) (plan hist) :=
        seedSum_const dkeys keys _
      have k2 : seedSum dkeys keys w (fun _ k pad =>
            KeyGrowth.idealW hash (fun h o => test hist h o o) (plan hist) [] [] k pad pad) =
          dkeys.length *
            KeyGrowth.idealSum keys hash (fun h o => test hist h o o) (plan hist) [] [] :=
        seedSum_const dkeys keys _
      have b := KeyUse.agreed_key_lower xu (test hist) (plan hist) (incomplete hist)
      show (keys.length * 2^(g + w))^r * seedSum dkeys keys w (fun _ k pad =>
            KeyGrowth.idealW hash (fun h o => test hist h o o) (plan hist) [] [] k pad pad) ≤
          (keys.length * 2^(g + w))^r * (2^g)^r * seedSum dkeys keys w
            (fun _ k pad => KeyUse.pairW hash (test hist) (plan hist) [] [] [] k pad pad) +
            dkeys.length * KeyUse.agreedSlack keys share g w m r
      rw [k1, k2, Nat.mul_left_comm,
        Nat.mul_left_comm ((keys.length * 2^(g + w))^r * (2^g)^r), ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ b)

/-- Authenticity of the data when the initial secret is obtained through the broker (T12
for T10). Model: `PD.session_secrecy` for the initial session, then `KeyUse.data_forgery_bound`
without the broker. The adversary's strategies in the growth session and in the data
phase depend on the history of the initial session. The number of variants in which the initial
session passed, the parties' secrets agree and Bob at least once received a text different from
Alice's message is, as a fraction, at most
`r · bound / dkeys.length + 6r · (1 / 2^(d+v+w) + 1 / 2^w)`: the same bound as with a ready
shared secret. -/
theorem boot_data_forgery_bound {d v : Nat} (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec) {share bound : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → KeyGrowth.Plan ((d + v) + w) m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data : List (PD.View KH g₀ w₀ m₀) → List (KeyGrowth.View ((d + v) + w) m w) →
      KeyUse.DataPlan d v) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        ((2^g₀)^r₀ * bootW keys₀ hash₀ dec
          (fun hist kd k pad => KeyUse.pairW hash
            (fun h a b => KeyUse.dataForged (dhash kd) (data hist h) a b)
            (plan hist) [] [] [] k pad pad) plan₀) ≤
      ((keys.length * 2^((d + v) + w))^r *
          (r * bound * (keys.length * 2^w * (roundSize ((d + v) + w) m * 2^(d + v))^r)) +
        dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r) *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ := by
  have h := bootstrap_transfer keys₀ hash₀ lin plan₀ incomplete₀ fair
    (fun hist kd k pad => KeyUse.pairW hash
      (fun h a b => KeyUse.dataForged (dhash kd) (data hist h) a b)
      (plan hist) [] [] [] k pad pad) (fun _ _ _ _ => 0)
    ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) 0
    ((keys.length * 2^((d + v) + w))^r *
        (r * bound * (keys.length * 2^w * (roundSize ((d + v) + w) m * 2^(d + v))^r)) +
      dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r)
    (fun hist => by
      rw [Nat.zero_mul, Nat.zero_add]
      exact KeyUse.data_forgery_bound xu axu (plan hist) (incomplete hist) (data hist))
  rw [Nat.zero_mul, Nat.zero_add] at h
  exact h

/-- Secrecy of the data when the initial secret is obtained through the broker (T12 for
T10). Model: `PD.session_secrecy` for the initial session, then `KeyUse.data_secrecy` without
the broker. Two series of messages with the same delivery strategy; the check is given the
history of the initial session, the observations in the growth session and the observations in
the data phase. The check fires on the first series no more often than on the second, with the
tolerance `2 · agreedSlack`, as with a ready shared secret, and an addition for the variants in
which Bob accepted a foreign output in the initial session. Both on the left and on the right,
the variants in which the initial session passed and the parties' secrets agree are counted. -/
theorem boot_data_secrecy {d v : Nat} (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec) {share : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → KeyGrowth.Plan ((d + v) + w) m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data0 data1 : List (PD.View KH g₀ w₀ m₀) → List (KeyGrowth.View ((d + v) + w) m w) →
      KeyUse.DataPlan d v)
    (sameAttack : ∀ hist h, (data0 hist h).blank = (data1 hist h).blank)
    (test : List (PD.View KH g₀ w₀ m₀) → List (KeyGrowth.View ((d + v) + w) m w) →
      List (KeyUse.Seen d v) → Bool) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        ((2^g₀)^r₀ * bootW keys₀ hash₀ dec
          (fun hist kd k pad => KeyUse.pairW hash
            (fun h a b => test hist h (KeyUse.dataViews (dhash kd) (data0 hist h) a b))
            (plan hist) [] [] [] k pad pad) plan₀) ≤
      (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          ((2^g₀)^r₀ * (bootW keys₀ hash₀ dec
            (fun hist kd k pad => KeyUse.pairW hash
              (fun h a b => test hist h (KeyUse.dataViews (dhash kd) (data1 hist h) a b))
              (plan hist) [] [] [] k pad pad) plan₀ +
            (roundSize ((d + v) + w) m)^r * PD.forgeW keys₀ hash₀ plan₀)) +
        2 * (dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r) *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  bootstrap_indist keys₀ hash₀ lin plan₀ incomplete₀ fair _ _ _ _ _
    ((roundSize ((d + v) + w) m)^r)
    (fun hist kd k pad => Nat.le.intro (KeyUse.pairW_compl hash
      (fun h a b => test hist h (KeyUse.dataViews (dhash kd) (data1 hist h) a b))
      (plan hist) [] [] [] k pad pad))
    (fun hist => KeyUse.data_secrecy dkeys dhash xu (plan hist) (incomplete hist)
      (data0 hist) (data1 hist) (sameAttack hist) (test hist))

end Apply

/-! ## Work without interference -/

section Honest

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {w m : Nat}

private theorem gate1_one {V T : Type} (n : Nat) (hist : V) (o : List T) :
    gate1 n (fun (_ : V) (_ : Tape T n) => 1) hist o = if o.length = n then 1 else 0 := by
  by_cases h : o.length = n
  · have s := ofList_isSome n o h
    rw [ite_eq_left h]
    unfold gate1
    split
    · rfl
    · next e =>
      rw [e] at s
      exact absurd s (by simp)
  · rw [ite_eq_right h, gate1_short _ _ _ _ h]

private theorem pairN_zero {g : Nat} (keys : List KH) (hash : KH → BitVec g → BitVec w₀)
    (Ω : List (PD.View KH g w₀ m₀) → List (BitVec g) → List (BitVec g) → Nat)
    (zero : ∀ h a b, Ω h a b = 0) {r : Nat} (plan : PD.Plan KH g w₀ m₀ r) :
    ∀ (hist : List (PD.View KH g w₀ m₀)) (a b : List (BitVec g)),
      pairN keys hash Ω plan hist a b = 0 := by
  induction plan with
  | done =>
    intro hist a b
    exact zero hist a b
  | @round r attack next ih =>
    intro hist a b
    rw [pairN]
    refine Eq.trans (mass_congr (g := fun _ => mass (words (g + w₀)) (fun _ =>
      mass (tapes (words (g + w₀)) m₀) (fun _ => 0))) _
      (fun k => mass_congr (g := fun _ => mass (tapes (words (g + w₀)) m₀) (fun _ => 0)) _
        (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_)))) ?_
    · by_cases ha : PD.accepted hash attack k key masks = true
      · rw [ite_eq_left ha]
        exact ih _ _ _ _
      · rw [ite_eq_right ha, zero, Nat.zero_mul]
    · rw [mass_const, mass_const, mass_const, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]

private theorem pairN_passive {g : Nat} (keys : List KH) (hash : KH → BitVec g → BitVec w₀)
    (taps : Tape Bool (m₀+1)) (R : Nat) :
    ∀ (r : Nat) (hist : List (PD.View KH g w₀ m₀)) (outs : List (BitVec g)),
      pairN keys hash (gate R (fun _ _ => 1)) (PD.passivePlan KH g w₀ taps r) hist outs outs =
        if outs.length + r = R then (PD.roundCount keys g w₀ m₀)^r else 0 := by
  intro r
  induction r with
  | zero =>
    intro hist outs
    rw [PD.passivePlan, pairN, gate_diag, gate1_one]
    simp
  | succ r ih =>
    intro hist outs
    rw [PD.passivePlan, pairN]
    refine Eq.trans (mass_congr (g := fun _ => mass (words (g + w₀)) (fun _ =>
      mass (tapes (words (g + w₀)) m₀) (fun _ =>
        if outs.length + (r + 1) = R then (PD.roundCount keys g w₀ m₀)^r else 0))) _
      (fun k => mass_congr (g := fun _ => mass (tapes (words (g + w₀)) m₀) (fun _ =>
        if outs.length + (r + 1) = R then (PD.roundCount keys g w₀ m₀)^r else 0)) _
        (fun key => mass_congr
          (g := fun _ => if outs.length + (r + 1) = R then (PD.roundCount keys g w₀ m₀)^r
            else 0) _
          (fun masks => ?_)))) ?_
    · have honest := PD.honest_round hash taps k key masks
      rw [ite_eq_left honest.2, honest.1, ih]
      have len : (outOf key :: outs).length + r = outs.length + (r + 1) := by
        simp only [List.length_cons]
        omega
      rw [len]
    · rw [mass_const, mass_const, mass_const, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_assoc keys.length, round_count]
      split
      · rw [Nat.pow_succ, Nat.mul_comm]
      · rw [Nat.mul_zero]

/-- The initial session without interference. If the adversary only reads the channels (any of
them, even all), then for any randomness all rounds are accepted and the parties' secrets
agree: there are `roundCount^r₀` such variants, that is, all of them. Nothing is required of the
hash or of the parsing. -/
theorem boot_honest_seed (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w) (taps : Tape Bool (m₀+1)) :
    bootW keys₀ hash₀ dec (fun _ _ _ _ => 1) (PD.passivePlan KH g₀ w₀ taps r₀) =
      (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ := by
  have h := pairN_passive keys₀ hash₀ taps r₀ r₀ [] []
  rw [ite_eq_left (by simp)] at h
  exact h

/-- Work without interference after the initial session. The adversary in the growth session
only reads the channels, and the data packets are delivered as they are. Then for any
adversary strategy in the initial session there is no variant in which the parties' secrets
agree and Bob rejected a packet or received a text different from Alice's message. Together with
`boot_honest_seed`: without interference the whole work, from the initial session to the data,
succeeds for any randomness. -/
theorem boot_honest_use {d v : Nat} (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (dhash : KD → BitVec d → BitVec v)
    (taps : Tape Bool (m+1)) (xs : List (BitVec d)) (r : Nat) :
    bootW keys₀ hash₀ dec
      (fun _ kd k pad => KeyUse.pairW hash
        (fun _ a b => KeyUse.dataForged (dhash kd) (KeyUse.relay xs) a b ||
          !(KeyUse.dataViews (dhash kd) (KeyUse.relay xs) a b).all (fun s => s.2))
        (KeyGrowth.passivePlan ((d + v) + w) w taps r) [] [] [] k pad pad) plan₀ = 0 := by
  have point : ∀ (kd : KD) (k : K) (pad : BitVec w),
      KeyUse.pairW hash
        (fun _ a b => KeyUse.dataForged (dhash kd) (KeyUse.relay xs) a b ||
          !(KeyUse.dataViews (dhash kd) (KeyUse.relay xs) a b).all (fun s => s.2))
        (KeyGrowth.passivePlan ((d + v) + w) w taps r) [] [] [] k pad pad = 0 := by
    intro kd k pad
    have h := KeyUse.honest_use [k] hash (dhash kd) taps xs r
    unfold KeyUse.pairSum at h
    rw [mass_cons, mass_nil, Nat.add_zero] at h
    exact mass_eq_zero _ _ h pad (words_mem pad)
  apply pairN_zero
  intro h a b
  unfold gate
  split
  · unfold gate1
    split
    · exact point _ _ _
    · rfl
  · rfl

/-- If an event of the later work is impossible for every initial secret, it is also impossible
after the initial session, whatever the adversary's strategy in it. Nothing is required of the
hash or of the parsing. -/
theorem bootW_zero (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w)
    (use : List (PD.View KH g₀ w₀ m₀) → KD → K → BitVec w → Nat)
    (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (zero : ∀ hist kd k pad, use hist kd k pad = 0) :
    bootW keys₀ hash₀ dec use plan₀ = 0 := by
  apply pairN_zero
  intro h a b
  unfold gate
  split
  · unfold gate1
    split
    · exact zero _ _ _ _
    · rfl
  · rfl

end Honest


section Total

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {w m : Nat}

/-- Authenticity of the data with account of the divergence of the secrets: the final bound
(T12 for T10). Model: `PD.session_secrecy` and `PD.session_forgery_bound` for the initial
session, then `KeyUse.data_forgery_bound` without the broker. The bad outcome is: in the
initial session Bob accepted a foreign output, whatever happened afterwards, or the secrets
agree and Bob at least once received a text different from Alice's message. The fraction of such
variants is at most
`r · bound / dkeys.length + 6r · (1 / 2^(d+v+w) + 1 / 2^w) + r₀ · share₀ / keys₀.length`:
only the forgery bound of the initial session is added to the bound of the variant with a ready
shared secret. The total number of variants is `roundCount^r₀ · roundSize^r`. -/
theorem boot_wrong_text_bound {d v : Nat} (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Fair dkeys keys dec) {share bound : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → KeyGrowth.Plan ((d + v) + w) m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data : List (PD.View KH g₀ w₀ m₀) → List (KeyGrowth.View ((d + v) + w) m w) →
      KeyUse.DataPlan d v) :
    keys₀.length * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        ((2^g₀)^r₀ * (bootW keys₀ hash₀ dec
          (fun hist kd k pad => KeyUse.pairW hash
            (fun h a b => KeyUse.dataForged (dhash kd) (data hist h) a b)
            (plan hist) [] [] [] k pad pad) plan₀ +
          (roundSize ((d + v) + w) m)^r * PD.forgeW keys₀ hash₀ plan₀))) ≤
      (keys₀.length * ((keys.length * 2^((d + v) + w))^r *
            (r * bound * (keys.length * 2^w * (roundSize ((d + v) + w) m * 2^(d + v))^r)) +
          dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r) +
        (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          ((2^g₀)^r₀ * ((roundSize ((d + v) + w) m)^r * (r₀ * share₀)))) *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  bootstrap_total keys₀ hash₀ lin plan₀ incomplete₀ xu₀ fair
    (fun hist kd k pad => KeyUse.pairW hash
      (fun h a b => KeyUse.dataForged (dhash kd) (data hist h) a b)
      (plan hist) [] [] [] k pad pad)
    ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) _ ((roundSize ((d + v) + w) m)^r)
    (fun hist => KeyUse.data_forgery_bound xu axu (plan hist) (incomplete hist) (data hist))

end Total


/-! ## Accounting of consumption and the matrix hash -/

/-- Accounting of the consumption of the initial session with matrix hashes (T8), four
equalities about sizes. Alice's randomness over `r₀` rounds is
`r₀ · (g₀·w₀ + (m₀+1)·(g₀+w₀))` bits. Through the broker, `r₀ · (g₀·w₀ + w₀ + 1)` bits
pass during the initial session: the hash key, the check string and the answer bit in each
round. In the later work there are no open messages through the broker in the model. The
initial session gives `g₀ · r₀` bits. The initial secret of the shared-secret variant is
`c₁·n₁ + c₂·n₂ + w` bits: the data-tag hash key, the round hash key and the mask. The condition
`size` of the parsing `matrixSeed` equates the last two numbers: there are no spare bits. These
quantities do not depend on the number of growth rounds and data packets. -/
theorem bootstrap_accounting (g₀ w₀ m₀ r₀ c₁ n₁ c₂ n₂ w : Nat) :
    (PD.roundCount (WC.matrixKeys w₀ g₀) g₀ w₀ m₀)^r₀ =
      2^(r₀ * (g₀ * w₀ + (m₀ + 1) * (g₀ + w₀))) ∧
    ((WC.matrixKeys w₀ g₀).length * (words w₀).length * [false, true].length)^r₀ =
      2^(r₀ * (g₀ * w₀ + w₀ + 1)) ∧
    (tapes (words g₀) r₀).length = 2^(g₀ * r₀) ∧
    (WC.matrixKeys c₁ n₁).length * ((WC.matrixKeys c₂ n₂).length * (words w).length) =
      2^((c₁ * n₁ + c₂ * n₂) + w) := by
  obtain ⟨a1, a2⟩ := PD.pd_accounting g₀ w₀ m₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a1, ← Nat.pow_mul, Nat.mul_comm _ r₀]
  · rw [a2, ← Nat.pow_mul, Nat.mul_comm _ r₀]
  · exact (KeyGrowth.growth_accounting g₀ 0 0 r₀).2.2.1
  · rw [WC.tapes_length, WC.tapes_length, WC.words_length, WC.words_length, WC.words_length,
      ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, Nat.add_assoc]

/-- The whole work with matrix hashes when the broker takes part only at the start.
Initial session: `r₀` rounds, output of `g₀ + 1` bits, check string of `w₀` bits, in each round
the adversary does not read all the channels. Its outputs are cut by the parsing `matrixSeed`
into the data-tag hash key, the round hash key and the first tag mask. Then, without the
broker, the growth session and the data from `KeyUse.matrix_use` follow; the adversary's
strategies in them depend on the history of the initial session. Three statements.
First, authenticity: the variants "in the initial session Bob accepted a foreign output, or the
secrets agree and Bob received a foreign text" are, as a fraction, at most the bound of
`KeyUse.matrix_use` plus `r₀ / 2^w₀`, that is, `r / 2^v + 6r · ε + r₀ / 2^w₀` with
`ε = 1 / 2^((d+1)+v+(w+1)) + 1 / 2^(w+1)`.
Second, secrecy: on the variants with agreeing secrets, two series of messages are
indistinguishable with the tolerance of `KeyUse.matrix_use` and an addition for the variants in
which Bob accepted a foreign output in the initial session.
Third: the size of the family of hashes of the initial session; with it
`share₀ / keys₀.length = 1 / 2^w₀`. -/
theorem matrix_bootstrap {g₀ w₀ m₀ r₀ d v w m r : Nat}
    (size : (g₀+1) * r₀ = (v * (d+1) + (w+1) * (((d+1) + v) + (w+1))) + (w+1))
    (plan₀ : PD.Plan (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀ r₀)
    (incomplete₀ : plan₀.Incomplete)
    (plan : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      KeyGrowth.Plan (((d+1) + v) + (w+1)) m (w+1) r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data data' : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      List (KeyGrowth.View (((d+1) + v) + (w+1)) m (w+1)) → KeyUse.DataPlan (d+1) v)
    (sameAttack : ∀ hist h, (data hist h).blank = (data' hist h).blank)
    (test : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      List (KeyGrowth.View (((d+1) + v) + (w+1)) m (w+1)) → List (KeyUse.Seen (d+1) v) → Bool) :
    (WC.matrixKeys w₀ (g₀+1)).length *
        (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
            (2^((d+1) + v))^r *
          ((2^(g₀+1))^r₀ * (bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (matrixSeed size)
            (fun hist kd k pad => KeyUse.pairW bitHash
              (fun h a b => KeyUse.dataForged (bitHash kd) (data hist h) a b)
              (plan hist) [] [] [] k pad pad) plan₀ +
            (roundSize (((d+1) + v) + (w+1)) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀))) ≤
      ((WC.matrixKeys w₀ (g₀+1)).length *
          (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
              (r * (2^v)^d * ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(w+1) *
                (roundSize (((d+1) + v) + (w+1)) m * 2^((d+1) + v))^r)) +
            (WC.matrixKeys v (d+1)).length *
              KeyUse.agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
                ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r) +
        ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
            (2^((d+1) + v))^r *
          ((2^(g₀+1))^r₀ * ((roundSize (((d+1) + v) + (w+1)) m)^r * (r₀ * (2^w₀)^g₀)))) *
        (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ ∧
    ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
          (2^((d+1) + v))^r *
        ((2^(g₀+1))^r₀ * bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (matrixSeed size)
          (fun hist kd k pad => KeyUse.pairW bitHash
            (fun h a b => test hist h (KeyUse.dataViews (bitHash kd) (data hist h) a b))
            (plan hist) [] [] [] k pad pad) plan₀) ≤
      ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
            (2^((d+1) + v))^r *
          ((2^(g₀+1))^r₀ * (bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (matrixSeed size)
            (fun hist kd k pad => KeyUse.pairW bitHash
              (fun h a b => test hist h (KeyUse.dataViews (bitHash kd) (data' hist h) a b))
              (plan hist) [] [] [] k pad pad) plan₀ +
            (roundSize (((d+1) + v) + (w+1)) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀)) +
        2 * ((WC.matrixKeys v (d+1)).length *
          KeyUse.agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
            ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r) *
          (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ ∧
    (WC.matrixKeys w₀ (g₀+1)).length = (2^w₀)^g₀ * 2^w₀ :=
  have axu : WC.AXU (WC.matrixKeys v (d+1)) (bitHash (w := v) (n := d+1)) ((2^v)^d) :=
    fun msg x ne delta => Nat.le_of_eq ((matrix_exact_xu v d).2 msg x ne delta)
  have lin : PD.Linear (bitHash (w := w₀) (n := g₀+1)) := fun k x y => PD.bitHash_linear k x y
  ⟨boot_wrong_text_bound (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrix_exact_xu w₀ g₀) (matrixSeed_fair size) (matrix_exact_xu (w+1) (((d+1) + v) + w))
      axu plan incomplete data,
    boot_data_secrecy (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrixSeed_fair size) bitHash (matrix_exact_xu (w+1) (((d+1) + v) + w)) plan incomplete
      data data' sameAttack test,
    (matrix_exact_xu w₀ g₀).1⟩

/-! ## Boundaries of the assumptions and examples -/

/-- An initial session for an example: one round, one closed channel, output of 1 bit, check
string of 1 bit; the packet is shifted so that the output is flipped (`PD.demoFlip`). The
adversary does not read the channel: the condition `Plan.Incomplete` holds. -/
def demoBoot : PD.Plan (Tape (BitVec 1) 1) 1 1 0 1 := .round PD.demoFlip (fun _ => .done)

theorem demoBoot_incomplete : demoBoot.Incomplete := ⟨by decide, fun _ => trivial⟩

/-- The parties' secrets can diverge, and the addition for a forgery in `agreed_seed_lower`
cannot be removed. With `demoBoot` the session passes in 4 variants out of 8, and in all four
Bob's output differs from Alice's: there are no variants "the session passed and the secrets
agree". The count of the comparison world is `2 · 4 = 8`, and the right-hand side of
`agreed_seed_lower` with `C = 1` is `2 · (0 + 1 · 4) = 8`: the bound is attained. -/
theorem demoBoot_counts :
    pairN (WC.matrixKeys 1 1) bitHash (gate 1 (fun _ _ => 1)) demoBoot [] [] [] = 0 ∧
    idealN (WC.matrixKeys 1 1) bitHash (gate1 1 (fun _ _ => 1)) demoBoot [] [] = 8 ∧
    PD.forgeW (WC.matrixKeys 1 1) bitHash demoBoot = 4 ∧
    PD.roundCount (WC.matrixKeys 1 1) 1 1 0 = 8 := by
  decide

/-- An initial session for an example: the adversary reads the only channel and changes
nothing. -/
def demoTapped : PD.Plan (Tape (BitVec 1) 1) 1 1 0 1 :=
  PD.passivePlan (Tape (BitVec 1) 1) 1 1 (.cons true .nil) 1

/-- A weight for an example: "the secret equals the output of the packet that the adversary
saw in the channel". -/
def demoSeen : List (PD.View (Tape (BitVec 1) 1) 1 1 0) → Tape (BitVec 1) 1 → Nat
  | [(.cons (some packet) .nil, _, _, _)], .cons u .nil =>
    if u = outOf (g := 1) (w := 1) packet then 1 else 0
  | _, _ => 0

/-- The condition "in the initial session the adversary does not read all the channels" in
`agreed_seed_upper` cannot be dropped. If it reads the only channel, the secret is known to it:
the weight `demoSeen` is collected in all 8 variants, and in the comparison world in 8 out of
16. The inequality `2 · 8 ≤ 8` is false. -/
theorem demoTapped_counts :
    pairN (WC.matrixKeys 1 1) bitHash (gate 1 demoSeen) demoTapped [] [] [] = 8 ∧
    idealN (WC.matrixKeys 1 1) bitHash (gate1 1 demoSeen) demoTapped [] [] = 8 ∧
    PD.roundCount (WC.matrixKeys 1 1) 1 1 0 = 8 := by
  decide

/-- The fairness of the parsing in `bootstrap_transfer` cannot be dropped. A constant parsing
yields a secret with a zero mask, whatever the output of the initial session. The event "the
mask is zero" occurs for an ideal secret in 1 case out of 2, and here in all 8 variants of the
honest initial session: the transfer of the bound `1 · Σ ≤ 1` would give `2 · 8 ≤ 8`. -/
theorem demoUnfair_counts :
    bootW (WC.matrixKeys 1 1) bitHash (fun _ => ((), (), (0 : BitVec 1)))
      (fun _ _ _ pad => if pad = 0 then 1 else 0)
      (PD.passivePlan (Tape (BitVec 1) 1) 1 1 (.cons false .nil) 1) = 8 ∧
    seedSum [()] [()] 1 (fun _ _ pad => if pad = 0 then 1 else 0) = 1 ∧
    PD.roundCount (WC.matrixKeys 1 1) 1 1 0 = 8 := by
  decide


end Boot
