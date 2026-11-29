import IdealCrypto

/-!
# How much shared secret can be obtained from a short key and open communication

In the public-channel model, Alice and Bob start with the same `s`-bit secret. For each of its
values they run an arbitrary protocol from `IdealCrypto.lean`.
Private coins are independent; Eve is passive and sees all classical communication.

* `exact_transcript_list` gives at most `2^s` distinct key candidates for each transcript
  under exact agreement, for arbitrary types of coins.
* `approximate_bound` gives P[agreement] ≤ 2^s / 2^n + ε, where ε bounds the
  total variation distance between (transcript, Bob's key) and
  (the same transcript, an independent uniform n-bit key).
* `perfect_cannot_grow` derives n ≤ s under exact agreement and ε = 0.

The last section proves a positive example of key delivery over two
routes, where Bob receives both packets and a passive Eve observes one.

In a finite experiment, repetitions in lists define rational weights.
The empty experiment is excluded from statements about normalized probabilities.
In the model each party always outputs a key of fixed length.

To check with Lean 4.36.0, put both source files in one directory.

```sh
lean -DwarningAsError=true -o IdealCrypto.olean IdealCrypto.lean
LEAN_PATH=. lean -DwarningAsError=true PublicKeyGrowth.lean
```
-/

set_option autoImplicit false
namespace PublicKeyGrowth

/-- All bit strings of a given length, each once. -/
def words (w : Nat) := (List.finRange (2^w)).map BitVec.ofFin

@[simp] private theorem words_length (w : Nat) : (words w).length = 2^w := by simp [words]

private theorem mem_words {w : Nat} (z : BitVec w) : z ∈ words w :=
  List.mem_map.mpr ⟨z.toFin, List.mem_finRange _, rfl⟩

private theorem words_nodup (w : Nat) : (words w).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp
    (fun {_ _} ne eq => ne (congrArg BitVec.toFin eq)))

/-- For a given transcript, Bob's key lies in a publicly determined
list. It has one position per possible value of the initial secret. The list
may contain repeats. There is no restriction on the amount of private randomness. -/
theorem exact_transcript_list {s n : Nat} {A B Msg : Type}
    (P : BitVec s → KeyAgreement A B Msg (BitVec n)) :
    ∃ candidates : List Msg → List (BitVec n),
      (∀ t, (candidates t).length = 2^s) ∧ ∀ z a b,
      (P z).keyB b ((P z).tr a b) ∈ candidates ((P z).tr a b) := by
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice (fun z => eve_computes_key_exact (P z))
  refine ⟨fun t => (words s).map (fun z => g z t), fun _ => by simp, ?_⟩
  intro z a b
  exact List.mem_map.mpr ⟨z, mem_words z, (hg z a b).trans ((P z).agree a b)⟩

/-- One outcome of the protocol. In the secrecy game the verifier sees the transcript
and either Bob's real key or an independent uniform string. -/
structure Outcome (Msg : Type) (n : Nat) where
  transcript : List Msg
  aliceKey : BitVec n
  bobKey : BitVec n

private def execute {A B Msg : Type} {n : Nat} (P : KeyProtocol A B Msg (BitVec n))
    (a : A) (b : B) : Outcome Msg n :=
  let t := P.tr a b
  ⟨t, P.keyA a t, P.keyB b t⟩

private def block {A B Msg : Type} {n : Nat} (P : KeyProtocol A B Msg (BitVec n))
    (as : List A) (bs : List B) : List (Outcome Msg n) :=
  as.flatMap fun a => bs.map (execute P a)

/-- Three independent uniform indices into lists give the shared initial
secret and the parties' private inputs. The protocol may depend on the whole secret. -/
def experiment {A B Msg : Type} {s n : Nat} (P : BitVec s → KeyProtocol A B Msg (BitVec n))
    (seeds : List (BitVec s)) (as : List A) (bs : List B) : List (Outcome Msg n) :=
  seeds.flatMap fun z => block (P z) as bs

private theorem block_count {A B Msg : Type} {n : Nat} (P : KeyProtocol A B Msg (BitVec n))
    (as : List A) (bs : List B) (f : Outcome Msg n → Bool) :
    (block P as bs).countP f = pairCount (fun a b => f (execute P a b)) as bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change ((bs.map (execute P a)) ++ block P as bs).countP f = _
    rw [List.countP_append, List.countP_map, ih]
    rfl

def agreementCount {Msg : Type} {n : Nat} (xs : List (Outcome Msg n)) : Nat :=
  xs.countP (fun r => decide (r.aliceKey = r.bobKey))

def realCount {Msg : Type} {n : Nat} (xs : List (Outcome Msg n))
    (test : List Msg → BitVec n → Bool) : Nat :=
  xs.countP (fun r => test r.transcript r.bobKey)

/-- In the ideal experiment, for each real transcript all equiprobable keys are enumerated.
The ideal experiment has xs.length * 2^n elementary outcomes. -/
def idealCount {Msg : Type} {n : Nat} (xs : List (Outcome Msg n))
    (test : List Msg → BitVec n → Bool) : Nat :=
  (xs.map (fun r => (words n).countP (test r.transcript))).sum

/-- Total variation distance ≤ e/q, written without division.
All events are tested. Their complements give the reverse inequality.
For a probabilistic reading the list of outcomes must be nonempty. -/
def SecretWithin {Msg : Type} {n : Nat} (xs : List (Outcome Msg n)) (e q : Nat) : Prop :=
  0 < q ∧ ∀ test, q * (2^n * realCount xs test) ≤
    q * idealCount xs test + e * (2^n * xs.length)

/-- Even with agreement errors one can exhibit a list of 2^s candidates
that Bob's key falls into at least as often as it coincides with Alice's key. -/
theorem list_covers_agreement {A B Msg : Type} [DecidableEq Msg] {s n : Nat}
    (P : BitVec s → KeyProtocol A B Msg (BitVec n))
    (seeds : List (BitVec s)) (as : List A) (bs : List B) :
    let xs := experiment P seeds as bs
    ∃ candidates : List Msg → List (BitVec n), (∀ t, (candidates t).length = 2^s) ∧
      agreementCount xs ≤ realCount xs (fun t k => decide (k ∈ candidates t)) := by
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice (fun z => eve_at_least_as_good_as_alice (P z) as bs)
  let candidates := fun t : List Msg => (words s).map (fun z => g z t)
  have member (z : BitVec s) (t : List Msg) : g z t ∈ candidates t :=
    List.mem_map.mpr ⟨z, mem_words z, rfl⟩
  refine ⟨candidates, fun _ => by simp [candidates], ?_⟩
  unfold agreementCount realCount experiment
  induction seeds with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_append]
    apply Nat.add_le_add _ ih
    rw [block_count, block_count]
    apply Nat.le_trans (hg z)
    apply pairCount_mono
    intro a _
    apply List.countP_mono_left
    intro b _ hb
    have eq := of_decide_eq_true hb
    apply decide_eq_true
    change (P z).keyB b ((P z).tr a b) ∈ candidates ((P z).tr a b)
    rw [← eq]
    exact member z _

private theorem ideal_list_bound {Msg : Type} {n cap : Nat} (xs : List (Outcome Msg n))
    (candidates : List Msg → List (BitVec n)) (len : ∀ t, (candidates t).length = cap) :
    idealCount xs (fun t k => decide (k ∈ candidates t)) ≤ xs.length * cap := by
  have local_bound (t : List Msg) : (words n).countP (fun k => decide (k ∈ candidates t)) ≤ cap := by
    rw [List.countP_eq_length_filter, ← len t]
    apply List.Nodup.length_le_of_subset ((words_nodup n).filter _)
    intro k hk
    exact of_decide_eq_true (List.mem_filter.mp hk).2
  induction xs with
  | nil => exact Nat.zero_le _
  | cons r xs ih =>
    simp only [idealCount, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (xs.length * cap) cap]
    exact Nat.add_le_add (local_bound r.transcript) ih

/-- For N nonempty outcomes, dividing this inequality by q * 2^n * N gives
P[agreement] ≤ 2^s / 2^n + e/q. The hypothesis allows a secrecy error,
and correctness of the protocol is not assumed at all. -/
theorem approximate_bound {A B Msg : Type} [DecidableEq Msg] {s n e q : Nat}
    (P : BitVec s → KeyProtocol A B Msg (BitVec n))
    (seeds : List (BitVec s)) (as : List A) (bs : List B)
    (secure : SecretWithin (experiment P seeds as bs) e q) :
    let xs := experiment P seeds as bs
    q * (2^n * agreementCount xs) ≤ q * (xs.length * 2^s) + e * (2^n * xs.length) := by
  obtain ⟨candidates, len, cover⟩ := list_covers_agreement P seeds as bs
  have hsec := secure.2 (fun t k => decide (k ∈ candidates t))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cover)) (Nat.le_trans hsec
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ideal_list_bound _ candidates len)) _))

/-- With a perfectly secret uniform result and error-free agreement,
the length of the output key does not exceed the length of the initial shared secret. -/
theorem perfect_cannot_grow {A B Msg : Type} [DecidableEq Msg] {s n : Nat}
    (P : BitVec s → KeyProtocol A B Msg (BitVec n))
    (seeds : List (BitVec s)) (as : List A) (bs : List B)
    (positive : 0 < (experiment P seeds as bs).length)
    (correct : agreementCount (experiment P seeds as bs) = (experiment P seeds as bs).length)
    (secure : SecretWithin (experiment P seeds as bs) 0 1) : n ≤ s := by
  have h := approximate_bound P seeds as bs secure
  dsimp only at h
  rw [correct] at h
  simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h
  rw [Nat.mul_comm (experiment P seeds as bs).length (2^s)] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_mul_le_mul_right h positive)

/-- For one extra bit the probability of agreement is ≤ 1/2 + e/q.
Hence the sum of the disagreement probability and the secrecy tolerance is ≥ 1/2. -/
theorem one_extra_bit {A B Msg : Type} [DecidableEq Msg] {s e q : Nat}
    (P : BitVec s → KeyProtocol A B Msg (BitVec (s+1)))
    (seeds : List (BitVec s)) (as : List A) (bs : List B)
    (secure : SecretWithin (experiment P seeds as bs) e q) :
    let xs := experiment P seeds as bs
    q * (2 * agreementCount xs) ≤ q * xs.length + e * (2 * xs.length) := by
  apply Nat.le_of_mul_le_mul_right (c := 2^s) _ (Nat.two_pow_pos _)
  have h := approximate_bound P seeds as bs secure
  dsimp only at h ⊢
  rw [Nat.add_mul]
  simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-! ## Two routes, one observed

Alice chooses a secret key and a uniform local mask independently of each
other. Both routes deliver the packets to Bob unchanged. Eve may
choose any one route and record its packet in full. The restriction applies
to the whole transmission of this key. Joint observation of the packets makes it possible
to compute the same result as Bob.
-/

namespace TwoPaths

inductive Path where | left | right

/-- Alice's inputs. Bob does not know the original mask in advance. -/
def send {n : Nat} (key mask : BitVec n) : BitVec n × BitVec n :=
  (mask, key ^^^ mask)

def recover {n : Nat} (packets : BitVec n × BitVec n) : BitVec n :=
  packets.2 ^^^ packets.1

def observe {n : Nat} (path : Path) (packets : BitVec n × BitVec n) : BitVec n :=
  match path with | .left => packets.1 | .right => packets.2

theorem delivery {n : Nat} (key mask : BitVec n) : recover (send key mask) = key :=
  OTP.dec_enc mask key

/-- For each chosen route, key and observation there is exactly
one mask producing that observation. A uniform mask gives the same
distribution of observations for all keys, however long. -/
theorem one_path_perfect_secrecy {n : Nat} (path : Path) (key view : BitVec n) :
    ∃ mask, observe path (send key mask) = view ∧
      ∀ other, observe path (send key other) = view → other = mask := by
  cases path with
  | left => exact ⟨view, rfl, fun _ h => h⟩
  | right => exact OTP.perfect_secrecy key view

end TwoPaths
end PublicKeyGrowth
