/-!
# Ideal cryptography: what is provable and what is impossible

Lean 4 core only, no Mathlib.

1. `OTP.perfect_secrecy`: the one-time pad is perfectly secret.
2. `key_not_shorter` (Shannon bound): a perfectly secret cipher needs a key no shorter than the
   message. Corollary `wrap_no_gain`: wrapping a key in a key, in any number of layers and with
   any added randomness, does not reduce the amount of secret that must be delivered in advance.
3. Key agreement over a public channel when the parties' private data are independent:
   * `eve_computes_key_exact`: if the parties' keys always coincide, the key is uniquely
     computable from the transcript alone;
   * `eve_at_least_as_good_as_alice`: with no correctness requirement at all, the adversary
     guesses Bob's key at least as often as Alice's key coincides with it.
4. `shared_secret_escapes`: a limit of applicability: for dependent private data
   (a shared secret) the statements of item 3 are false.

What item 3 assumes and where this is recorded:
* the parties' private data are independent: correctness is required for all pairs `(a, b)`
  (`KeyAgreement.agree`), and the count runs over all pairs of `as × bs` (`pairCount`);
* the channel is public and exact: the adversary receives the same `transcript` as the parties,
  without noise and without loss;
* the adversary is computationally unbounded: `eve` is an arbitrary function of the transcript;
* the adversary is passive: messages arrive unchanged.

What item 3 does not claim: nothing about dependent private data (a shared secret, shared noise),
about noisy and quantum channels, about an adversary with bounded computation or memory.

All the facts are known (Shannon, 1949; the rectangle property from communication complexity;
Maurer, 1993). Here they are checked by the Lean kernel.
-/

/-! ## 1. The one-time pad -/

namespace OTP

/-- Encryption: `C = M ⊕ K`. -/
def enc {n : Nat} (k m : BitVec n) : BitVec n := m ^^^ k

/-- Decryption: `M = C ⊕ K`. -/
def dec {n : Nat} (k c : BitVec n) : BitVec n := c ^^^ k

theorem xor_cancel_left {n : Nat} (a b : BitVec n) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem dec_enc {n : Nat} (k m : BitVec n) : dec k (enc k m) = m := by
  simp [enc, dec, BitVec.xor_assoc]

/-- Perfect secrecy in counting form: for any message `m` and any ciphertext `c` there is
exactly one key that maps `m` to `c`. With a uniform key, the probability of each ciphertext
equals `2⁻ⁿ` and does not depend on the message. -/
theorem perfect_secrecy {n : Nat} (m c : BitVec n) :
    ∃ k, enc k m = c ∧ ∀ k', enc k' m = c → k' = k := by
  refine ⟨m ^^^ c, ?_, ?_⟩
  · simp [enc, ← BitVec.xor_assoc]
  · intro k' h
    subst h
    simp [enc, ← BitVec.xor_assoc]

/-- Malleability: without knowing the key, the adversary flips any chosen plaintext bits.
There is secrecy, but no protection against tampering. -/
theorem malleable {n : Nat} (k m d : BitVec n) : dec k (enc k m ^^^ d) = m ^^^ d := by
  simp [enc, dec, BitVec.xor_assoc, BitVec.xor_comm d k, xor_cancel_left]

/-- Pad reuse: the key cancels, and `M₁ ⊕ M₂` comes out. -/
theorem two_time_pad {n : Nat} (k m₁ m₂ : BitVec n) :
    enc k m₁ ^^^ enc k m₂ = m₁ ^^^ m₂ := by
  simp [enc, BitVec.xor_assoc, BitVec.xor_comm m₂ k, xor_cancel_left]

end OTP

/-! ## 2. Shannon bound: the key is no shorter than the message -/

/-- An arbitrary cipher: shared keys `K`, messages `M`, ciphertexts `C`.
`R` is the sender's randomness, which the sender shares with nobody in advance
(encryption may be randomized). -/
structure Cipher (K R M C : Type) where
  enc : K → R → M → C
  dec : K → C → M
  correct : ∀ k r m, dec k (enc k r m) = m

/-- A necessary condition for perfect secrecy: a ciphertext possible for one message is
possible for every other message. If some ciphertext rules out at least one message, that is
already a leak. The condition is weaker than full perfect secrecy, so the theorems below
hold for it as well. -/
def Cipher.NoLeak {K R M C : Type} (S : Cipher K R M C) : Prop :=
  ∀ (k : K) (r : R) (m m' : M), ∃ k' r', S.enc k' r' m' = S.enc k r m

/-- There are at least as many keys as messages: an injection `M → K` exists. -/
theorem shannon_bound {K R M C : Type} (S : Cipher K R M C) (h : S.NoLeak)
    (k₀ : K) (r₀ : R) (m₀ : M) :
    ∃ f : M → K, ∀ a b, f a = f b → a = b := by
  have H : ∀ m, ∃ k, ∃ r, S.enc k r m = S.enc k₀ r₀ m₀ := fun m => h k₀ r₀ m₀ m
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice H
  refine ⟨f, fun a b hab => ?_⟩
  obtain ⟨ra, ha⟩ := hf a
  obtain ⟨rb, hb⟩ := hf b
  calc a = S.dec (f a) (S.enc (f a) ra a) := (S.correct _ _ _).symm
    _ = S.dec (f a) (S.enc k₀ r₀ m₀) := by rw [ha]
    _ = S.dec (f b) (S.enc k₀ r₀ m₀) := by rw [hab]
    _ = S.dec (f b) (S.enc (f b) rb b) := by rw [hb]
    _ = b := S.correct _ _ _

/-- Pigeonhole principle: an injection from `{0,…,n-1}` into `{0,…,m-1}` exists only if
`n ≤ m`. -/
theorem pigeonhole : ∀ (m n : Nat) (f : Nat → Nat),
    (∀ i, i < n → f i < m) → (∀ i j, i < n → j < n → f i = f j → i = j) → n ≤ m := by
  intro m
  induction m with
  | zero =>
    intro n f hlt _
    cases n with
    | zero => exact Nat.le_refl 0
    | succ n => exact absurd (hlt 0 (Nat.succ_pos n)) (Nat.not_lt_zero _)
  | succ m ih =>
    intro n f hlt hinj
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      apply Nat.succ_le_succ
      have hn : n < n + 1 := Nat.lt_succ_self n
      have hne : ∀ i, i < n → f i ≠ f n := fun i hi e => by
        have := hinj i n (Nat.lt_succ_of_lt hi) hn e
        omega
      apply ih n (fun i => if f i < f n then f i else f i - 1)
      · intro i hi
        have h1 := hlt i (Nat.lt_succ_of_lt hi)
        have h2 := hlt n hn
        have h3 := hne i hi
        show (if f i < f n then f i else f i - 1) < m
        split <;> omega
      · intro i j hi hj hg
        have h3 := hne i hi
        have h4 := hne j hj
        apply hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
        have hg' : (if f i < f n then f i else f i - 1) = (if f j < f n then f j else f j - 1) := hg
        split at hg' <;> split at hg' <;> omega

/-- Shannon bound for bit strings: a cipher for `n`-bit messages with a `w`-bit shared
key can be perfectly secret only if `n ≤ w`. -/
theorem key_not_shorter {n w : Nat} {R C : Type} [Inhabited R]
    (S : Cipher (BitVec w) R (BitVec n) C) (h : S.NoLeak) : n ≤ w := by
  obtain ⟨f, hf⟩ := shannon_bound S h 0 default 0
  have h2 : 2 ^ n ≤ 2 ^ w := by
    apply pigeonhole (2 ^ w) (2 ^ n) (fun i => (f (BitVec.ofNat n i)).toNat)
    · intro i _
      exact (f (BitVec.ofNat n i)).isLt
    · intro i j hi hj hij
      have e1 : f (BitVec.ofNat n i) = f (BitVec.ofNat n j) := BitVec.eq_of_toNat_eq hij
      have e3 := congrArg BitVec.toNat (hf _ _ e1)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e3
      exact e3
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2

/-- Wrapping a key in a key. A wrapper is a cipher whose message is an `n`-bit key and whose
shared key is a `w`-bit wrapping key; everything intermediate (keys of the inner layers, added
noise) goes into `R`. A perfectly secret wrapper requires `w ≥ n`: at least as many secret
bits must be delivered in advance as the key itself weighs. -/
theorem wrap_no_gain {n w : Nat} {R C : Type} [Inhabited R]
    (W : Cipher (BitVec w) R (BitVec n) C) (h : W.NoLeak) : n ≤ w :=
  key_not_shorter W h

/-- The pad as a cipher (without additional randomness). -/
def OTP.cipher (n : Nat) : Cipher (BitVec n) Unit (BitVec n) (BitVec n) where
  enc k _ m := OTP.enc k m
  dec := OTP.dec
  correct k _ m := OTP.dec_enc k m

/-- The bound is attained: the pad satisfies the condition with `w = n`. -/
theorem OTP.noLeak (n : Nat) : (OTP.cipher n).NoLeak := by
  intro k _ m m'
  obtain ⟨k', hk', _⟩ := OTP.perfect_secrecy m' (OTP.enc k m)
  exact ⟨k', (), hk'⟩

/-- Double wrapping: the key `k` is covered by the one-time `k₂`, and `k₂` is covered by the
one-time `k₃`. Both ciphertexts travel over a public channel. Only `k₃` must be shared in
advance; `k₂` is the sender's randomness. -/
def wrap2 (n : Nat) : Cipher (BitVec n) (BitVec n) (BitVec n) (BitVec n × BitVec n) where
  enc k₃ k₂ k := (k ^^^ k₂, k₂ ^^^ k₃)
  dec k₃ c := c.1 ^^^ (c.2 ^^^ k₃)
  correct := by
    intro k₃ k₂ k
    simp [BitVec.xor_assoc]

/-- The double wrapping is secret, but the shared key `k₃` has the same length `n` as the
transmitted one. A shorter one is impossible by `wrap_no_gain`. -/
theorem wrap2_noLeak (n : Nat) : (wrap2 n).NoLeak := by
  intro k₃ k₂ k k'
  refine ⟨(k' ^^^ (k ^^^ k₂)) ^^^ (k₂ ^^^ k₃), k' ^^^ (k ^^^ k₂), ?_⟩
  show (k' ^^^ (k' ^^^ (k ^^^ k₂)),
      (k' ^^^ (k ^^^ k₂)) ^^^ ((k' ^^^ (k ^^^ k₂)) ^^^ (k₂ ^^^ k₃))) = (k ^^^ k₂, k₂ ^^^ k₃)
  rw [OTP.xor_cancel_left, OTP.xor_cancel_left]

/-! ## 3. Key agreement over a public channel: the model -/

/-- A public discussion protocol. Alice has private data `a : A` (including her randomness),
Bob has `b : B`. Messages go over a channel that the adversary hears entirely and without
distortion; each message depends only on the sender's private data and on what has already
been said. -/
structure Protocol (A B Msg : Type) where
  alice : A → List Msg → Msg
  bob : B → List Msg → Msg

/-- The transcript after `r` rounds (the last message is at the head of the list).
In even rounds Alice speaks, in odd rounds Bob. -/
def Protocol.transcript {A B Msg : Type} (P : Protocol A B Msg) (a : A) (b : B) :
    Nat → List Msg
  | 0 => []
  | r + 1 =>
    (if r % 2 = 0 then P.alice a (P.transcript a b r) else P.bob b (P.transcript a b r))
      :: P.transcript a b r

/-- Rectangle property: if the pairs `(a, b)` and `(a', b')` give the same transcript,
then the mixed pair `(a', b)` gives that same transcript too. -/
theorem Protocol.rectangle {A B Msg : Type} (P : Protocol A B Msg) (a a' : A) (b b' : B) :
    ∀ r, P.transcript a b r = P.transcript a' b' r →
      P.transcript a' b r = P.transcript a b r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    simp only [Protocol.transcript] at h ⊢
    injection h with hmsg htail
    have ih' := ih htail
    rw [ih']
    rw [← htail] at hmsg
    by_cases hr : r % 2 = 0
    · simp only [hr, ↓reduceIte] at hmsg ⊢
      rw [hmsg]
    · simp only [hr, ↓reduceIte]

/-- A key generation protocol: after `rounds` rounds each party computes a key from its
private data and the transcript. No correctness is required here. -/
structure KeyProtocol (A B Msg Key : Type) extends Protocol A B Msg where
  rounds : Nat
  keyA : A → List Msg → Key
  keyB : B → List Msg → Key

/-- The final transcript: everything said on the channel. Alice, Bob and the adversary
see it. -/
def KeyProtocol.tr {A B Msg Key : Type} (S : KeyProtocol A B Msg Key) (a : A) (b : B) :
    List Msg :=
  S.transcript a b S.rounds

theorem KeyProtocol.rect {A B Msg Key : Type} (S : KeyProtocol A B Msg Key)
    {a a' : A} {b b' : B} {t : List Msg} (h : S.tr a b = t) (h' : S.tr a' b' = t) :
    S.tr a' b = t :=
  (S.toProtocol.rectangle a a' b b' S.rounds (h.trans h'.symm)).trans h

/-! ## 3a. Exact agreement: the key is a function of the transcript -/

/-- Key agreement without errors. `agree` requires the keys to coincide for ALL pairs
`(a, b)`: this is exactly the condition "the private data are independent, there is no
shared secret". -/
structure KeyAgreement (A B Msg Key : Type) extends KeyProtocol A B Msg Key where
  agree : ∀ a b, keyA a (toKeyProtocol.tr a b) = keyB b (toKeyProtocol.tr a b)

/-- The key is uniquely determined by the transcript: any private data compatible with what
was said on the channel give the same key. -/
theorem key_determined_by_transcript {A B Msg Key : Type} (S : KeyAgreement A B Msg Key)
    (a a' : A) (b b' : B) (h : S.tr a b = S.tr a' b') :
    S.keyA a (S.tr a b) = S.keyA a' (S.tr a' b') := by
  have rect : S.tr a' b = S.tr a b := S.toKeyProtocol.rect rfl h.symm
  calc S.keyA a (S.tr a b)
      = S.keyB b (S.tr a b) := S.agree a b
    _ = S.keyB b (S.tr a' b) := by rw [rect]
    _ = S.keyA a' (S.tr a' b) := (S.agree a' b).symm
    _ = S.keyA a' (S.tr a b) := by rw [rect]
    _ = S.keyA a' (S.tr a' b') := by rw [h]

open Classical in
/-- Exact agreement with independent private data: there is a function of the transcript
alone that always outputs the key. An adversary that hears the channel and is computationally
unbounded knows the key for certain. -/
theorem eve_computes_key_exact {A B Msg Key : Type} [Inhabited Key]
    (S : KeyAgreement A B Msg Key) :
    ∃ eve : List Msg → Key, ∀ a b, eve (S.tr a b) = S.keyA a (S.tr a b) := by
  refine ⟨fun t =>
    if h : ∃ p : A × B, S.tr p.1 p.2 = t
    then S.keyA (Classical.choose h).1 t else default, ?_⟩
  intro a b
  have h : ∃ p : A × B, S.tr p.1 p.2 = S.tr a b := ⟨(a, b), rfl⟩
  have spec := Classical.choose_spec h
  have e := key_determined_by_transcript S a (Classical.choose h).1 b (Classical.choose h).2
    spec.symm
  show (if h : ∃ p : A × B, S.tr p.1 p.2 = S.tr a b
    then S.keyA (Classical.choose h).1 (S.tr a b) else default) = _
  simp only [h, ↓reduceDIte]
  rw [e, spec]

/-! ## 3b. Quantitative version: the adversary guesses at least as well as Alice -/

/-- The number of pairs `(a, b)` from `as × bs` on which `P` holds. The lists give the
distributions of the private data (a repeated element in a list is a larger weight). All
pairs are counted: Alice's and Bob's private data are independent. -/
def pairCount {A B : Type} (P : A → B → Bool) : List A → List B → Nat
  | [], _ => 0
  | a :: as, bs => bs.countP (P a) + pairCount P as bs

theorem pairCount_mono {A B : Type} (P Q : A → B → Bool) (bs : List B) :
    ∀ (as : List A), (∀ a, a ∈ as → bs.countP (P a) ≤ bs.countP (Q a)) →
      pairCount P as bs ≤ pairCount Q as bs := by
  intro as
  induction as with
  | nil => intro _; exact Nat.le_refl _
  | cons a as ih =>
    intro h
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show bs.countP (P a) + pairCount P as bs ≤ bs.countP (Q a) + pairCount Q as bs
    omega

theorem countP_split {α : Type} (p q : α → Bool) :
    ∀ (l : List α),
      l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x) := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp <;> omega

/-- Counting by classes: if the inequality holds inside each class `f b = t`,
it holds as a whole. -/
theorem count_by_class {β τ : Type} [DecidableEq τ] (f : β → τ) (P Q : τ → β → Bool) :
    ∀ (n : Nat) (bs : List β), bs.length ≤ n →
      (∀ t, bs.countP (fun b => decide (f b = t) && P t b) ≤
            bs.countP (fun b => decide (f b = t) && Q t b)) →
      bs.countP (fun b => P (f b) b) ≤ bs.countP (fun b => Q (f b) b) := by
  intro n
  induction n with
  | zero =>
    intro bs hlen _
    have : bs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst this
    exact Nat.le_refl _
  | succ n ih =>
    intro bs hlen H
    cases bs with
    | nil => exact Nat.le_refl _
    | cons b₀ rest =>
      -- the class of the first element and the rest
      have hO : ((b₀ :: rest).filter (fun b => !decide (f b = f b₀))).length ≤ n := by
        have e : (b₀ :: rest).filter (fun b => !decide (f b = f b₀))
            = rest.filter (fun b => !decide (f b = f b₀)) := by simp
        rw [e]
        have := List.length_filter_le (fun b => !decide (f b = f b₀)) rest
        simp only [List.length_cons] at hlen
        omega
      -- inside the rest the per-class inequality is preserved
      have HO : ∀ t,
          ((b₀ :: rest).filter (fun b => !decide (f b = f b₀))).countP
              (fun b => decide (f b = t) && P t b) ≤
          ((b₀ :: rest).filter (fun b => !decide (f b = f b₀))).countP
              (fun b => decide (f b = t) && Q t b) := by
        intro t
        rw [List.countP_filter, List.countP_filter]
        by_cases ht : t = f b₀
        · subst ht
          have z : ∀ X : τ → β → Bool,
              (fun b => (decide (f b = f b₀) && X (f b₀) b) && !decide (f b = f b₀))
                = (fun _ => false) := by
            intro X
            funext b
            cases decide (f b = f b₀) <;> simp
          rw [z P, z Q]
          exact Nat.le_refl _
        · have z : ∀ X : τ → β → Bool,
              (fun b => (decide (f b = t) && X t b) && !decide (f b = f b₀))
                = (fun b => decide (f b = t) && X t b) := by
            intro X
            funext b
            by_cases hb : f b = t
            · simp [hb, ht]
            · simp [hb]
          rw [z P, z Q]
          exact H t
      have ihO := ih _ hO HO
      rw [List.countP_filter, List.countP_filter] at ihO
      -- the class of the first element
      have hC := H (f b₀)
      have eC : ∀ X : τ → β → Bool,
          (fun b => X (f b) b && decide (f b = f b₀))
            = (fun b => decide (f b = f b₀) && X (f b₀) b) := by
        intro X
        funext b
        by_cases hb : f b = f b₀
        · simp [hb]
        · simp [hb]
      have sP := countP_split (fun b => P (f b) b) (fun b => decide (f b = f b₀)) (b₀ :: rest)
      have sQ := countP_split (fun b => Q (f b) b) (fun b => decide (f b = f b₀)) (b₀ :: rest)
      rw [eC P] at sP
      rw [eC Q] at sQ
      omega

theorem exists_argmax {α : Type} (g : α → Nat) :
    ∀ (l : List α), l ≠ [] → ∃ x, x ∈ l ∧ ∀ y, y ∈ l → g y ≤ g x := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    by_cases hl : l = []
    · subst hl
      refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
      have : y = a := by simpa using hy
      subst this
      exact Nat.le_refl _
    · obtain ⟨x, hx, hmax⟩ := ih hl
      by_cases h : g x ≤ g a
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax y hy') h
      · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hmax y hy'

/-- Quantitative impossibility. Alice's private data are drawn from `as`, Bob's from `bs`,
independently. No correctness is required of the protocol. Then the adversary has a
function of the transcript alone that coincides with Bob's key at least as often as
Alice's key coincides with it: the number of pairs where the adversary guessed is at least
the number of pairs where the parties agreed. Alice has no secret advantage over the
adversary. -/
theorem eve_at_least_as_good_as_alice {A B Msg Key : Type}
    [DecidableEq Msg] [DecidableEq Key] [Inhabited Key]
    (S : KeyProtocol A B Msg Key) (as : List A) (bs : List B) :
    ∃ eve : List Msg → Key,
      pairCount (fun a b => decide (S.keyA a (S.tr a b) = S.keyB b (S.tr a b))) as bs ≤
      pairCount (fun a b => decide (eve (S.tr a b) = S.keyB b (S.tr a b))) as bs := by
  by_cases hne : as = []
  · subst hne
    exact ⟨fun _ => default, Nat.le_refl _⟩
  · -- for each transcript `t` take the candidate `a` whose key is correct most often
    have hbest : ∀ t : List Msg, ∃ x, x ∈ as ∧ ∀ y, y ∈ as →
        bs.countP (fun b => decide (S.tr y b = t) && decide (S.keyA y t = S.keyB b t)) ≤
        bs.countP (fun b => decide (S.tr x b = t) && decide (S.keyA x t = S.keyB b t)) :=
      fun t => exists_argmax
        (fun a => bs.countP (fun b => decide (S.tr a b = t) && decide (S.keyA a t = S.keyB b t)))
        as hne
    obtain ⟨astar, hstar⟩ := Classical.axiomOfChoice hbest
    refine ⟨fun t => S.keyA (astar t) t, ?_⟩
    apply pairCount_mono
    intro a ha
    apply count_by_class (fun b => S.tr a b) (fun t b => decide (S.keyA a t = S.keyB b t))
      (fun t b => decide (S.keyA (astar t) t = S.keyB b t)) bs.length bs (Nat.le_refl _)
    intro t
    have hmax := (hstar t).2 a ha
    by_cases hz : bs.countP
        (fun b => decide (S.tr a b = t) && decide (S.keyA a t = S.keyB b t)) = 0
    · rw [hz]
      exact Nat.zero_le _
    · have hpos := Nat.pos_of_ne_zero hz
      obtain ⟨b₁, _, hb₁⟩ := List.countP_pos_iff.mp hpos
      obtain ⟨b₂, _, hb₂⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le hpos hmax)
      have e₁ : S.tr a b₁ = t := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb₁
        exact hb₁.1
      have e₂ : S.tr (astar t) b₂ = t := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb₂
        exact hb₂.1
      have key : (fun b => decide (S.tr a b = t) && decide (S.keyA (astar t) t = S.keyB b t))
          = (fun b => decide (S.tr (astar t) b = t) &&
              decide (S.keyA (astar t) t = S.keyB b t)) := by
        funext b
        have hiff : (S.tr a b = t) ↔ (S.tr (astar t) b = t) :=
          ⟨fun h => S.rect h e₂, fun h => S.rect h e₁⟩
        rw [decide_eq_decide.mpr hiff]
      rw [key]
      exact hmax

/-! ## 4. Limit of applicability: dependent private data -/

/-- A protocol with no messages at all: the private data themselves serve as the key. -/
def silent : KeyProtocol Bool Bool Unit Bool where
  alice := fun _ _ => ()
  bob := fun _ _ => ()
  rounds := 0
  keyA := fun a _ => a
  keyB := fun b _ => b

/-- If the parties' private data are dependent (here a shared secret bit: only the pairs
`(false, false)` and `(true, true)` are possible), the theorems of section 3 do not apply:
the parties agree on the key always, while any adversary guesses it in exactly one case out
of two. Independence of the private data is an essential condition, not a technical one. -/
theorem shared_secret_escapes :
    [(false, false), (true, true)].countP
      (fun p => decide (silent.keyA p.1 (silent.tr p.1 p.2) = silent.keyB p.2 (silent.tr p.1 p.2)))
      = 2 ∧
    ∀ eve : List Unit → Bool,
      [(false, false), (true, true)].countP
        (fun p => decide (eve (silent.tr p.1 p.2) = silent.keyB p.2 (silent.tr p.1 p.2))) = 1 := by
  refine ⟨by decide, ?_⟩
  intro eve
  have htr : ∀ a b, silent.tr a b = [] := fun _ _ => rfl
  simp only [htr]
  cases eve [] <;> decide
