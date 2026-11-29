import KeyGrowth

set_option autoImplicit false

/-!
# Key agreement without a shared secret: an authentic open channel

A variant of the protocol in which the shared secret A3 is replaced by the assumption A4 of
`docs/REQUIREMENTS.md`: there is an open channel whose messages the adversary reads but cannot
change. Such a channel is provided by a broker that keeps no secrets and does not see
the key.

A round. Alice chooses a key of `g + w` bits and splits it into `m + 1` packets, as in
`Multipath.lean`. When Bob has confirmed over the open channel that the packets are received,
Alice chooses a random hash key `k` and publishes it together with a check string: the hash of
the high `g` bits of the key, added to the low `w` bits. Bob computes the same string from the
assembled key and publishes the answer "accepted" or "rejected". The output of the round is the
high `g` bits. The rounds are not linked with one another.

## What is proved

* `forgery_bound`, `session_forgery_bound`: authenticity: Bob accepts a key with a foreign
  output no more often than `1 / 2^w` per round and `r / 2^w` per session. There is no shared
  secret.
* `round_exact`, `session_secrecy`: the secrecy of the outputs is perfect, with no tolerance.
* `blind_shift`: a change of variables on which the secrecy rests.
* `honest_round`, `honest_session`, `honest_session_no_forgery`: correctness.
* `impersonation`: without a shared secret and without an authentic channel, authenticity is
  unattainable.
* `early_hash_key_forges`, `nonlinear_hash_leaks`, `demoFlip_forgery_count`: limits of the
  assumptions.
* `matrix_public_discussion`, `bitHash_linear`, `pd_accounting`: the matrix hash and the
  accounting of expenditure.

## Assumptions

What is assumed and where it is recorded:
* A4, an authentic open channel. In the type `Blind` the adversary has no way to change the hash
  key, the check string and Bob's answer. This is an assumption about the world, like A1.
* The order of publication. The hash key and the check string are published after the packets
  are delivered: the adversary's edits `Blind.act` are a function of the packets read only.
  Without this the forgery always succeeds (`early_hash_key_forges`).
* A1 (`Plan.Incomplete`) is needed only for secrecy. A2: the key, the masks and the hash key
  are enumerated in `realW`, each variant once.
* A closed packet is shifted or replaced by the adversary only as a whole (`AuthRound.Edit`).
* For secrecy the hash is linear (`Linear`); for authenticity it is an exact XOR-universal
  family. The matrix hash satisfies both conditions.
* The parties stop at the first refusal. Bob's answer goes over the open channel and cannot be
  substituted.
* The adversary is computationally unbounded.

## What is not here

The use of such a key for data: `KeyUse.lean` is written for the variant with A3, and the hash
key of the data tag there is part of the shared secret. A partial replacement of a closed
packet. Packet loss. A way to build the authentic channel itself.
-/

namespace PD

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped combine_split)
open Counting
open AuthRound (Edit deliver ExactXU bitHash matrix_exact_xu untouched)
open KeyGrowth (padOf outOf joinKey padOf_joinKey outOf_joinKey joinKey_split mass_split roundSize)

/-! ## Auxiliary lemmas -/

/-- The high bits of the XOR of two keys are the XOR of their high bits. -/
theorem outOf_xor {g w : Nat} (a b : BitVec (g + w)) : outOf (a ^^^ b) = outOf a ^^^ outOf b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [outOf, hi]

/-- The low bits of the XOR of two keys are the XOR of their low bits. -/
theorem padOf_xor {g w : Nat} (a b : BitVec (g + w)) : padOf (a ^^^ b) = padOf a ^^^ padOf b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [padOf, hi]

private theorem split_cons {L n : Nat} (key a : BitVec L) (rest : Tape (BitVec L) n) :
    split key (.cons a rest) = .cons a (split (key ^^^ a) rest) := by
  simp [split, Multipath.snoc, combine, BitVec.xor_assoc]

private def edHead {L n : Nat} : Tape (Edit L) (n+1) → Edit L
  | .cons e _ => e

private def edTail {L n : Nat} : Tape (Edit L) (n+1) → Tape (Edit L) n
  | .cons _ es => es

private theorem deliver_cons {L n : Nat} (es : Tape (Edit L) (n+1)) (a : BitVec L)
    (S : Tape (BitVec L) n) :
    deliver es (.cons a S) = .cons ((edHead es).apply a) (deliver (edTail es) S) := by
  cases es with | cons e es => rfl

private theorem deliver_nil {L : Nat} (es : Tape (Edit L) 0) : deliver es .nil = .nil := by
  cases es
  rfl

private theorem deliver_untouched {L n : Nat} (packets : Tape (BitVec L) n) :
    deliver (untouched L n) packets = packets := by
  induction packets with
  | nil => rfl
  | cons p ps ih => simp [untouched, deliver, Edit.apply, ih]

/-- The edit of a packet shifted by `κ`: a shift carries `κ` over to the result, a replacement
erases it. -/
private theorem apply_xor {L : Nat} (e : Edit L) (a κ : BitVec L) :
    e.apply (κ ^^^ a) = e.apply a ^^^ κ ∨ e.apply (κ ^^^ a) = e.apply a := by
  cases e with
  | shift delta =>
    left
    show (κ ^^^ a) ^^^ delta = (a ^^^ delta) ^^^ κ
    ac_rfl
  | overwrite value =>
    right
    rfl

private theorem xor_pair_cancel {L : Nat} (κ key a : BitVec L) :
    (κ ^^^ key) ^^^ (κ ^^^ a) = key ^^^ a := by
  calc _ = (κ ^^^ κ) ^^^ (key ^^^ a) := by ac_rfl
    _ = _ := by simp

private theorem mass_recenter {L : Nat} (a : BitVec L) (Θ : BitVec L → BitVec L → Nat) :
    mass (words L) (fun key => Θ (key ^^^ a) key) = mass (words L) (fun p => Θ p (a ^^^ p)) := by
  refine Eq.trans ?_ (xor_mass a (fun p => Θ p (a ^^^ p)))
  apply mass_congr
  intro key
  show Θ (key ^^^ a) key = Θ (a ^^^ key) (a ^^^ (a ^^^ key))
  rw [xor_cancel_left, BitVec.xor_comm key a]

/-! ## A change of variables invisible to the adversary -/

/-- The main lemma. The adversary reads at most `m` channels out of `m + 1` and edits the
packets looking only at what it has read; each edit is a shift or a replacement of a packet as
a whole. Let a function `Ψ` of the observation, Bob's key and Alice's key not change when Bob's
key is shifted by `κ`. Then the sum of `Ψ` over all keys and masks does not change if Alice's
key in the last argument is shifted by `κ`. In other words, a shift of Alice's key by `κ` can be
hidden in a closed channel so that the observation does not change, while Bob's key either
shifts by the same `κ` or stays as it was. -/
theorem blind_shift {L : Nat} (κ : BitVec L) :
    ∀ {m : Nat} (taps : Tape Bool (m+1)), tapped taps ≤ m →
    ∀ (E : Tape (Option (BitVec L)) (m+1) → Tape (Edit L) (m+1))
      (Ψ : Tape (Option (BitVec L)) (m+1) → BitVec L → BitVec L → Nat),
      (∀ o b key, Ψ o (b ^^^ κ) key = Ψ o b key) →
      mass (words L) (fun key => mass (tapes (words L) m) (fun masks =>
        Ψ (observe taps (split key masks))
          (combine (deliver (E (observe taps (split key masks))) (split key masks))) key)) =
      mass (words L) (fun key => mass (tapes (words L) m) (fun masks =>
        Ψ (observe taps (split key masks))
          (combine (deliver (E (observe taps (split key masks))) (split key masks)))
          (key ^^^ κ))) := by
  intro m
  induction m with
  | zero =>
    intro taps closed E Ψ inv
    cases taps with | cons tap rest =>
    cases rest
    cases tap
    · simp only [mass_tapes_zero]
      have form : ∀ (key x : BitVec L),
          Ψ (observe (.cons false .nil) (split key (.nil : Tape (BitVec L) 0)))
            (combine (deliver (E (observe (.cons false .nil)
              (split key (.nil : Tape (BitVec L) 0)))) (split key .nil))) x =
          Ψ (.cons none .nil) ((edHead (E (.cons none .nil))).apply key) x := by
        intro key x
        have sp : split key (.nil : Tape (BitVec L) 0) = .cons key .nil := by
          simp [split, Multipath.snoc, combine]
        rw [sp]
        show Ψ (.cons none .nil) (combine (deliver (E (.cons none .nil)) (.cons key .nil))) x = _
        rw [deliver_cons, deliver_nil]
        simp [combine]
      simp only [form]
      refine Eq.trans (xor_mass κ (fun key =>
        Ψ (.cons none .nil) ((edHead (E (.cons none .nil))).apply key) key)).symm ?_
      apply mass_congr
      intro key
      show Ψ (.cons none .nil) ((edHead (E (.cons none .nil))).apply (κ ^^^ key)) (κ ^^^ key) = _
      rw [BitVec.xor_comm κ key]
      rcases apply_xor (edHead (E (.cons none .nil))) key κ with h | h
      · rw [BitVec.xor_comm key κ, h, inv]
      · rw [BitVec.xor_comm key κ, h]
    · simp [tapped] at closed
  | succ m ih =>
    intro taps closed E Ψ inv
    cases taps with | cons tap rest =>
    have form : ∀ (key a x : BitVec L) (ms : Tape (BitVec L) m),
        Ψ (observe (.cons tap rest) (split key (.cons a ms)))
          (combine (deliver (E (observe (.cons tap rest) (split key (.cons a ms))))
            (split key (.cons a ms)))) x =
        Ψ (.cons (if tap then some a else none) (observe rest (split (key ^^^ a) ms)))
          ((edHead (E (.cons (if tap then some a else none)
              (observe rest (split (key ^^^ a) ms))))).apply a ^^^
            combine (deliver (edTail (E (.cons (if tap then some a else none)
              (observe rest (split (key ^^^ a) ms))))) (split (key ^^^ a) ms))) x := by
      intro key a x ms
      rw [split_cons]
      show Ψ (.cons (if tap then some a else none) (observe rest (split (key ^^^ a) ms)))
        (combine (deliver (E (.cons (if tap then some a else none)
          (observe rest (split (key ^^^ a) ms)))) (.cons a (split (key ^^^ a) ms)))) x = _
      rw [deliver_cons]
      rfl
    simp only [mass_tapes, form]
    cases tap
    · -- the first channel is closed: shift the key and the first mask by `κ`
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Eq.trans (xor_mass κ (fun key => mass (words L) (fun a =>
        mass (tapes (words L) m) (fun ms =>
          Ψ (.cons none (observe rest (split (key ^^^ a) ms)))
            ((edHead (E (.cons none (observe rest (split (key ^^^ a) ms))))).apply a ^^^
              combine (deliver (edTail (E (.cons none (observe rest (split (key ^^^ a) ms)))))
                (split (key ^^^ a) ms))) key)))).symm ?_
      apply mass_congr
      intro key
      refine Eq.trans (xor_mass κ (fun a => mass (tapes (words L) m) (fun ms =>
          Ψ (.cons none (observe rest (split ((κ ^^^ key) ^^^ a) ms)))
            ((edHead (E (.cons none (observe rest (split ((κ ^^^ key) ^^^ a) ms))))).apply a ^^^
              combine (deliver (edTail (E (.cons none
                (observe rest (split ((κ ^^^ key) ^^^ a) ms))))) (split ((κ ^^^ key) ^^^ a) ms)))
            (κ ^^^ key)))).symm ?_
      apply mass_congr
      intro a
      apply mass_congr
      intro ms
      show Ψ (.cons none (observe rest (split ((κ ^^^ key) ^^^ (κ ^^^ a)) ms)))
          ((edHead (E (.cons none
              (observe rest (split ((κ ^^^ key) ^^^ (κ ^^^ a)) ms))))).apply (κ ^^^ a) ^^^
            combine (deliver (edTail (E (.cons none
              (observe rest (split ((κ ^^^ key) ^^^ (κ ^^^ a)) ms)))))
              (split ((κ ^^^ key) ^^^ (κ ^^^ a)) ms))) (κ ^^^ key) = _
      rw [xor_pair_cancel, BitVec.xor_comm κ key]
      rcases apply_xor (edHead (E (.cons none (observe rest (split (key ^^^ a) ms))))) a κ
        with h | h
      · rw [h]
        have move : ∀ (x y : BitVec L), (x ^^^ κ) ^^^ y = (x ^^^ y) ^^^ κ := by
          intro x y
          ac_rfl
        rw [move, inv]
      · rw [h]
    · -- the first channel is open: a closed channel is among the others
      simp only [↓reduceIte]
      have closed' : tapped rest ≤ m := by
        simp [tapped] at closed
        omega
      refine (mass_swap _ _ _).trans (Eq.trans ?_ (mass_swap _ _ _).symm)
      apply mass_congr
      intro a
      have step := ih rest closed' (fun o' => edTail (E (.cons (some a) o')))
        (fun o' b' K => Ψ (.cons (some a) o')
          ((edHead (E (.cons (some a) o'))).apply a ^^^ b') (a ^^^ K))
        (by
          intro o' b' K
          show Ψ (.cons (some a) o')
            ((edHead (E (.cons (some a) o'))).apply a ^^^ (b' ^^^ κ)) (a ^^^ K) = _
          rw [← BitVec.xor_assoc, inv])
      refine (mass_recenter a (fun p key => mass (tapes (words L) m) (fun ms =>
        Ψ (.cons (some a) (observe rest (split p ms)))
          ((edHead (E (.cons (some a) (observe rest (split p ms))))).apply a ^^^
            combine (deliver (edTail (E (.cons (some a) (observe rest (split p ms)))))
              (split p ms))) key))).trans ?_
      refine Eq.trans ?_ (mass_recenter a (fun p key => mass (tapes (words L) m) (fun ms =>
        Ψ (.cons (some a) (observe rest (split p ms)))
          ((edHead (E (.cons (some a) (observe rest (split p ms))))).apply a ^^^
            combine (deliver (edTail (E (.cons (some a) (observe rest (split p ms)))))
              (split p ms))) (key ^^^ κ)))).symm
      refine step.trans ?_
      apply mass_congr
      intro p
      apply mass_congr
      intro ms
      show Ψ _ _ (a ^^^ (p ^^^ κ)) = Ψ _ _ ((a ^^^ p) ^^^ κ)
      rw [BitVec.xor_assoc]


/-! ## A round with an authentic open channel -/

/-- The adversary in a round with an open channel. It reads the channels `taps` and, from the
packets read, chooses the edit of each packet: a shift or a replacement as a whole. The type
forbids it three things, and all three are assumptions of the model: seeing the hash key and the
check string before choosing the edits (they are published after the packets are delivered),
changing the open messages, and changing part of the bits of a packet. -/
structure Blind (L m : Nat) where
  taps : Tape Bool (m+1)
  act : Tape (Option (BitVec L)) (m+1) → Tape (Edit L) (m+1)

/-- An adversary that only reads the channels `taps`. -/
def Blind.passive {L m : Nat} (taps : Tape Bool (m+1)) : Blind L m :=
  ⟨taps, fun _ => untouched L (m+1)⟩

section Round

variable {KH : Type} {g w m : Nat}

/-- The key that Bob assembles from the packets that arrived. -/
def bobKey (A : Blind (g + w) m) (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m) :
    BitVec (g + w) :=
  combine (deliver (A.act (observe A.taps (split key masks))) (split key masks))

/-- The check string of a key for hash key `k`: the hash of the output (the high `g` bits),
covered by the low `w` bits of the key. Alice publishes it over the open channel together
with `k`. -/
def check (hash : KH → BitVec g → BitVec w) (k : KH) (key : BitVec (g + w)) : BitVec w :=
  hash k (outOf key) ^^^ padOf key

/-- Bob's answer: the check string of his key coincided with the published one. -/
def accepted (hash : KH → BitVec g → BitVec w) (A : Blind (g + w) m) (k : KH)
    (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m) : Bool :=
  decide (check hash k (bobKey A key masks) = check hash k key)

/-- Everything the adversary sees in a round: the packets of the accessible channels, the
published hash key and check string, Bob's answer. -/
abbrev View (KH : Type) (g w m : Nat) : Type :=
  Tape (Option (BitVec (g + w))) (m+1) × KH × BitVec w × Bool

/-- The adversary's observation in a round. -/
def view (hash : KH → BitVec g → BitVec w) (A : Blind (g + w) m) (k : KH)
    (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m) : View KH g w m :=
  (observe A.taps (split key masks), k, check hash k key, accepted hash A k key masks)

/-- A linear family of hashes: the hash of the XOR of two strings is the XOR of the hashes. -/
def Linear (hash : KH → BitVec g → BitVec w) : Prop :=
  ∀ k x y, hash k (x ^^^ y) = hash k x ^^^ hash k y

/-- For a linear hash, the check string of the XOR of two keys is the XOR of their check
strings. -/
theorem check_xor (hash : KH → BitVec g → BitVec w) (lin : Linear hash) (k : KH)
    (a b : BitVec (g + w)) :
    check hash k (a ^^^ b) = check hash k a ^^^ check hash k b := by
  unfold check
  rw [outOf_xor, padOf_xor, lin]
  ac_rfl

/-- A shift of the key invisible to the check: the output changes by `ξ`, the low bits by the
hash of `ξ`. -/
theorem check_kernel (hash : KH → BitVec g → BitVec w) (k : KH) (ξ : BitVec g) :
    check hash k (joinKey ξ (hash k ξ)) = 0#w := by
  unfold check
  rw [outOf_joinKey, padOf_joinKey, BitVec.xor_self]

/-- Correctness of a round. If the adversary changes nothing, Bob assembles Alice's key and
answers "accepted" for any hash key, key and masks. Nothing is required of the hash. -/
theorem honest_round (hash : KH → BitVec g → BitVec w) (taps : Tape Bool (m+1)) (k : KH)
    (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m) :
    bobKey (Blind.passive taps) key masks = key ∧
      accepted hash (Blind.passive taps) k key masks = true := by
  have delivered : bobKey (Blind.passive taps) key masks = key := by
    simp [bobKey, Blind.passive, deliver_untouched, combine_split]
  refine ⟨delivered, ?_⟩
  unfold accepted
  rw [delivered]
  simp

private theorem xor_swap {n : Nat} (a b c d : BitVec n) (h : a ^^^ b = c ^^^ d) :
    a ^^^ c = b ^^^ d := by
  have h1 := (xor_eq_iff a b (c ^^^ d)).mp h
  rw [h1]
  calc ((c ^^^ d) ^^^ b) ^^^ c = (c ^^^ c) ^^^ (b ^^^ d) := by ac_rfl
    _ = _ := by simp

/-- Authenticity of a round without a shared secret (T7). The hash key is chosen uniformly from
`keys` after the packets are delivered, so the adversary's edits do not depend on it; the
adversary cannot change the open messages. Then, for any key, masks and edits, the number of
hash keys for which Bob accepts a key whose output differs from Alice's output is at most
`share`: a fraction of `1 / 2^w`. The adversary may read any channels, even all of them. -/
theorem forgery_bound {share : Nat} {keys : List KH} {hash : KH → BitVec g → BitVec w}
    (xu : ExactXU keys hash share) (A : Blind (g + w) m) (key : BitVec (g + w))
    (masks : Tape (BitVec (g + w)) m) :
    mass keys (fun k =>
      if accepted hash A k key masks = true ∧ outOf (bobKey A key masks) ≠ outOf key
        then 1 else 0) ≤ share := by
  by_cases same : outOf (bobKey A key masks) = outOf key
  · have zero : ∀ k : KH,
        (if accepted hash A k key masks = true ∧ outOf (bobKey A key masks) ≠ outOf key
          then 1 else 0) = 0 := by
      intro k
      exact ite_eq_right (fun h => h.2 same)
    rw [mass_congr _ zero, mass_const, Nat.mul_zero]
    exact Nat.zero_le _
  · have e : ∀ k : KH,
        (if accepted hash A k key masks = true ∧ outOf (bobKey A key masks) ≠ outOf key
          then 1 else 0) =
        (if hash k (outOf (bobKey A key masks)) ^^^ hash k (outOf key) =
            padOf (bobKey A key masks) ^^^ padOf key then 1 else 0) := by
      intro k
      have iff : accepted hash A k key masks = true ↔
          hash k (outOf (bobKey A key masks)) ^^^ hash k (outOf key) =
            padOf (bobKey A key masks) ^^^ padOf key := by
        unfold accepted check
        rw [decide_eq_true_eq]
        exact ⟨xor_swap _ _ _ _, xor_swap _ _ _ _⟩
      by_cases h : accepted hash A k key masks = true
      · rw [ite_eq_left ⟨h, same⟩, ite_eq_left (iff.mp h)]
      · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right (fun hh => h (iff.mpr hh))]
    rw [mass_congr _ e]
    exact Nat.le_of_eq (xu.2 (outOf key) (outOf (bobKey A key masks)) same _)

/-- Perfect secrecy of a round without a shared secret (T7). The adversary reads at most `m`
channels out of `m + 1`, edits the packets by a shift or a replacement as a whole, and sees
the hash key, the check string and Bob's answer; the hash is linear. Then, for any weight `Γ`
of the observation and the output, the sum at Alice's actual output, multiplied by `2^g`, equals
the sum over all values of the output: the output does not depend on the observation. There is
no tolerance. The hash key `k` is arbitrary: it is public. -/
theorem round_exact (hash : KH → BitVec g → BitVec w) (lin : Linear hash)
    (A : Blind (g + w) m) (closed : tapped A.taps ≤ m)
    (Γ : View KH g w m → BitVec g → Nat) (k : KH) :
    2^g * mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
        Γ (view hash A k key masks) (outOf key))) =
      mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
        mass (words g) (fun u => Γ (view hash A k key masks) u))) := by
  have shift : ∀ ξ : BitVec g,
      mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
        Γ (view hash A k key masks) (outOf key))) =
      mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
        Γ (view hash A k key masks) (outOf key ^^^ ξ))) := by
    intro ξ
    have kz := check_kernel hash k ξ
    have h := blind_shift (joinKey ξ (hash k ξ)) A.taps closed A.act
      (fun o b key =>
        Γ (o, k, check hash k key, decide (check hash k b = check hash k key)) (outOf key))
      (by
        intro o b key
        show Γ (o, k, check hash k key,
          decide (check hash k (b ^^^ joinKey ξ (hash k ξ)) = check hash k key)) (outOf key) = _
        rw [check_xor hash lin, kz, BitVec.xor_zero])
    refine h.trans ?_
    apply mass_congr
    intro key
    apply mass_congr
    intro masks
    show Γ (observe A.taps (split key masks), k,
        check hash k (key ^^^ joinKey ξ (hash k ξ)),
        decide (check hash k (bobKey A key masks) =
          check hash k (key ^^^ joinKey ξ (hash k ξ))))
        (outOf (key ^^^ joinKey ξ (hash k ξ))) = _
    rw [check_xor hash lin, kz, BitVec.xor_zero, outOf_xor, outOf_joinKey]
    rfl
  calc 2^g * mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
          Γ (view hash A k key masks) (outOf key)))
      = mass (words g) (fun _ => mass (words (g + w)) (fun key =>
          mass (tapes (words (g + w)) m) (fun masks =>
            Γ (view hash A k key masks) (outOf key)))) := by
        rw [mass_const, WC.words_length]
    _ = mass (words g) (fun ξ => mass (words (g + w)) (fun key =>
          mass (tapes (words (g + w)) m) (fun masks =>
            Γ (view hash A k key masks) (outOf key ^^^ ξ)))) := mass_congr _ shift
    _ = mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
          mass (words g) (fun ξ => Γ (view hash A k key masks) (outOf key ^^^ ξ)))) := by
        refine (mass_swap _ _ _).trans ?_
        apply mass_congr
        intro key
        exact mass_swap _ _ _
    _ = _ := by
        apply mass_congr
        intro key
        apply mass_congr
        intro masks
        exact xor_mass (outOf key) (fun u => Γ (view hash A k key masks) u)

end Round


/-! ## A session of many rounds -/

section Session

variable {KH : Type} {g w m : Nat}

/-- The adversary's strategy for a session of `r` rounds. In each round it acts as a `Blind`,
and chooses the next step from everything it has seen, including the hash key, the check string
and Bob's answer. The rounds are not linked with one another in any way: there is no shared
secret and no masks carried over. -/
inductive Plan (KH : Type) (g w m : Nat) : Nat → Type where
  | done : Plan KH g w m 0
  | round {r : Nat} (attack : Blind (g + w) m) (next : View KH g w m → Plan KH g w m r) :
      Plan KH g w m (r+1)

/-- In each round the adversary reads at most `m` channels out of `m + 1`. -/
def Plan.Incomplete : {r : Nat} → Plan KH g w m r → Prop
  | _, .done => True
  | _, .round attack next => tapped attack.taps ≤ m ∧ ∀ v, (next v).Incomplete

/-- The number of variants of the randomness of one round: hash key, round key and masks. -/
def roundCount (keys : List KH) (g w m : Nat) : Nat := keys.length * roundSize (g + w) m

/-- The real world. The number of variants of the randomness of all rounds for which the check
`test` triggers on the history of observations and on Alice's outputs. On the answer "accepted"
the output of the round is appended to the outputs; on the answer "rejected" the session ends,
and the count is multiplied by the number of unplayed variants. -/
def realW (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (test : List (View KH g w m) → List (BitVec g) → Bool) :
    {r : Nat} → Plan KH g w m r → List (View KH g w m) → List (BitVec g) → Nat
  | _, .done, hist, outs => if test hist outs then 1 else 0
  | r+1, .round attack next, hist, outs =>
    mass keys fun k => mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if accepted hash attack k key masks then
        realW keys hash test (next (view hash attack k key masks))
          (view hash attack k key masks :: hist) (outOf key :: outs)
      else
        (if test (view hash attack k key masks :: hist) outs then 1 else 0) *
          (roundCount keys g w m)^r

/-- The ideal world. The observations are generated in the same way, but instead of the output
of each accepted round all possible values are substituted: the outputs are uniform and do not
depend on the observations. -/
def idealW (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (test : List (View KH g w m) → List (BitVec g) → Bool) :
    {r : Nat} → Plan KH g w m r → List (View KH g w m) → List (BitVec g) → Nat
  | _, .done, hist, outs => if test hist outs then 1 else 0
  | r+1, .round attack next, hist, outs =>
    mass keys fun k => mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if accepted hash attack k key masks then
        mass (words g) fun u =>
          idealW keys hash test (next (view hash attack k key masks))
            (view hash attack k key masks :: hist) (u :: outs)
      else
        (if test (view hash attack k key masks :: hist) outs then 1 else 0) *
          (2^g * (roundCount keys g w m * 2^g)^r)

/-- The number of variants in which Bob, in at least one round, accepted a key whose output
differs from Alice's output. After the first forgery all continuations are counted. -/
def forgeW (keys : List KH) (hash : KH → BitVec g → BitVec w) :
    {r : Nat} → Plan KH g w m r → Nat
  | _, .done => 0
  | r+1, .round attack next =>
    mass keys fun k => mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if accepted hash attack k key masks then
        if outOf (bobKey attack key masks) = outOf key then
          forgeW keys hash (next (view hash attack k key masks))
        else (roundCount keys g w m)^r
      else 0

private theorem round_count (keys : List KH) (g w m : Nat) :
    keys.length * ((words (g + w)).length * (tapes (words (g + w)) m).length) =
      roundCount keys g w m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

private theorem sum_le_const {X : Type} (xs : List X) (c d : Nat) (F : X → Nat)
    (h : ∀ x, c * F x ≤ d) : c * mass xs F ≤ xs.length * d := by
  rw [← mass_scale_left, ← mass_const xs d]
  exact mass_mono xs h

/-- Secrecy of the accumulated key without a shared secret (T7). A session of `r` rounds; in
each, the adversary reads at most `m` channels out of `m + 1`, edits the packets by a shift or a
replacement as a whole, sees the hash key, the check string and Bob's answer, and chooses the
next step from everything it has seen. The hash is linear; the hash key is chosen anew in each
round and published after the packets are delivered; the adversary cannot change the open
messages. The parties stop at the first refusal. Then any check on the observations and Alice's
outputs triggers in the real world exactly as often as in the ideal one. The secrecy is
perfect: there is no tolerance. -/
theorem session_secrecy (keys : List KH) (hash : KH → BitVec g → BitVec w) (lin : Linear hash)
    (test : List (View KH g w m) → List (BitVec g) → Bool) {r : Nat}
    (plan : Plan KH g w m r) :
    plan.Incomplete → ∀ (hist : List (View KH g w m)) (outs : List (BitVec g)),
      (2^g)^r * realW keys hash test plan hist outs = idealW keys hash test plan hist outs := by
  induction plan with
  | done =>
    intro _ hist outs
    simp [realW, idealW]
  | @round r attack next ih =>
    intro inc hist outs
    obtain ⟨hA, hnext⟩ := inc
    rw [realW, idealW, ← mass_scale_left]
    apply mass_congr
    intro k
    have pointR : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        (2^g)^(r+1) * (if accepted hash attack k key masks = true then
            realW keys hash test (next (view hash attack k key masks))
              (view hash attack k key masks :: hist) (outOf key :: outs)
          else (if test (view hash attack k key masks :: hist) outs = true then 1 else 0) *
            (roundCount keys g w m)^r) =
        2^g * (fun (v : View KH g w m) (o : BitVec g) =>
          if v.2.2.2 = true then idealW keys hash test (next v) (v :: hist) (o :: outs)
          else (if test (v :: hist) outs = true then 1 else 0) *
            (roundCount keys g w m * 2^g)^r) (view hash attack k key masks) (outOf key) := by
      intro key masks
      show _ = 2^g * (if accepted hash attack k key masks = true then
          idealW keys hash test (next (view hash attack k key masks))
            (view hash attack k key masks :: hist) (outOf key :: outs)
        else (if test (view hash attack k key masks :: hist) outs = true then 1 else 0) *
          (roundCount keys g w m * 2^g)^r)
      by_cases ha : accepted hash attack k key masks = true
      · rw [ite_eq_left ha, ite_eq_left ha, ← ih _ (hnext _), Nat.pow_succ]
        ac_rfl
      · rw [ite_eq_right ha, ite_eq_right ha, Nat.pow_succ,
          Nat.mul_pow (roundCount keys g w m) (2^g) r]
        ac_rfl
    have pointI : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        mass (words g) (fun u => (fun (v : View KH g w m) (o : BitVec g) =>
          if v.2.2.2 = true then idealW keys hash test (next v) (v :: hist) (o :: outs)
          else (if test (v :: hist) outs = true then 1 else 0) *
            (roundCount keys g w m * 2^g)^r) (view hash attack k key masks) u) =
        (if accepted hash attack k key masks = true then
            mass (words g) fun u =>
              idealW keys hash test (next (view hash attack k key masks))
                (view hash attack k key masks :: hist) (u :: outs)
          else (if test (view hash attack k key masks :: hist) outs = true then 1 else 0) *
            (2^g * (roundCount keys g w m * 2^g)^r)) := by
      intro key masks
      show mass (words g) (fun u => if accepted hash attack k key masks = true then
          idealW keys hash test (next (view hash attack k key masks))
            (view hash attack k key masks :: hist) (u :: outs)
        else (if test (view hash attack k key masks :: hist) outs = true then 1 else 0) *
          (roundCount keys g w m * 2^g)^r) = _
      by_cases ha : accepted hash attack k key masks = true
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
    exact round_exact hash lin attack hA (fun (v : View KH g w m) (o : BitVec g) =>
      if v.2.2.2 = true then idealW keys hash test (next v) (v :: hist) (o :: outs)
      else (if test (v :: hist) outs = true then 1 else 0) *
        (roundCount keys g w m * 2^g)^r) k

/-- Authenticity over the whole session without a shared secret (T7). The model is the same as
in `session_secrecy`, but the hash is required to be exactly XOR-universal, and the adversary
may read any channels. The number of variants in which Bob at least once accepted a key whose
output differs from Alice's output is, in fractions, at most `r · share / keys.length`, that is,
`r / 2^w`. -/
theorem session_forgery_bound {share : Nat} {keys : List KH} {hash : KH → BitVec g → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat} (plan : Plan KH g w m r) :
    keys.length * forgeW keys hash plan ≤ r * share * (roundCount keys g w m)^r := by
  induction plan with
  | done => simp [forgeW]
  | @round r attack next ih =>
    rw [forgeW]
    have pointwise : ∀ (k : KH) (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        (if accepted hash attack k key masks = true then
            if outOf (bobKey attack key masks) = outOf key then
              forgeW keys hash (next (view hash attack k key masks))
            else (roundCount keys g w m)^r
          else 0) ≤
        (if accepted hash attack k key masks = true ∧
            outOf (bobKey attack key masks) ≠ outOf key then 1 else 0) *
          (roundCount keys g w m)^r +
        forgeW keys hash (next (view hash attack k key masks)) := by
      intro k key masks
      by_cases ha : accepted hash attack k key masks = true
      · by_cases hb : outOf (bobKey attack key masks) = outOf key
        · rw [ite_eq_left ha, ite_eq_left hb]
          exact Nat.le_add_left _ _
        · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ⟨ha, hb⟩, Nat.one_mul]
          exact Nat.le_add_right _ _
      · rw [ite_eq_right ha]
        exact Nat.zero_le _
    have first : mass keys (fun k => mass (words (g + w)) (fun key =>
        mass (tapes (words (g + w)) m) (fun masks =>
          (if accepted hash attack k key masks = true ∧
              outOf (bobKey attack key masks) ≠ outOf key then 1 else 0) *
            (roundCount keys g w m)^r))) ≤
        (words (g + w)).length * ((tapes (words (g + w)) m).length *
          (share * (roundCount keys g w m)^r)) := by
      rw [mass_swap]
      rw [← mass_const (words (g + w))
        ((tapes (words (g + w)) m).length * (share * (roundCount keys g w m)^r))]
      apply mass_mono
      intro key
      rw [mass_swap, ← mass_const (tapes (words (g + w)) m) (share * (roundCount keys g w m)^r)]
      apply mass_mono
      intro masks
      rw [mass_scale]
      exact Nat.mul_le_mul_right _ (forgery_bound xu attack key masks)
    have second : keys.length * mass keys (fun k => mass (words (g + w)) (fun key =>
        mass (tapes (words (g + w)) m) (fun masks =>
          forgeW keys hash (next (view hash attack k key masks))))) ≤
        keys.length * ((words (g + w)).length * ((tapes (words (g + w)) m).length *
          (r * share * (roundCount keys g w m)^r))) :=
      sum_le_const keys _ _ _ (fun k => sum_le_const (words (g + w)) _ _ _ (fun key =>
        sum_le_const (tapes (words (g + w)) m) _ _ _ (fun masks => ih _)))
    have total : mass keys (fun k => mass (words (g + w)) (fun key =>
        mass (tapes (words (g + w)) m) (fun masks =>
          if accepted hash attack k key masks = true then
            if outOf (bobKey attack key masks) = outOf key then
              forgeW keys hash (next (view hash attack k key masks))
            else (roundCount keys g w m)^r
          else 0))) ≤
        mass keys (fun k => mass (words (g + w)) (fun key =>
          mass (tapes (words (g + w)) m) (fun masks =>
            (if accepted hash attack k key masks = true ∧
                outOf (bobKey attack key masks) ≠ outOf key then 1 else 0) *
              (roundCount keys g w m)^r))) +
        mass keys (fun k => mass (words (g + w)) (fun key =>
          mass (tapes (words (g + w)) m) (fun masks =>
            forgeW keys hash (next (view hash attack k key masks))))) := by
      rw [← mass_add]
      apply mass_mono
      intro k
      rw [← mass_add]
      apply mass_mono
      intro key
      rw [← mass_add]
      apply mass_mono
      intro masks
      exact pointwise k key masks
    have rc := round_count keys g w m
    have e1 : keys.length * ((words (g + w)).length * ((tapes (words (g + w)) m).length *
        (share * (roundCount keys g w m)^r))) =
        share * (roundCount keys g w m)^(r+1) := by
      rw [Nat.pow_succ, ← rc]
      ac_rfl
    have e2 : keys.length * ((words (g + w)).length * ((tapes (words (g + w)) m).length *
        (r * share * (roundCount keys g w m)^r))) =
        r * share * (roundCount keys g w m)^(r+1) := by
      rw [Nat.pow_succ, ← rc]
      ac_rfl
    have s1 := Nat.mul_le_mul_left keys.length total
    have s2 := Nat.mul_le_mul_left keys.length first
    rw [Nat.mul_add] at s1
    rw [e1] at s2
    rw [e2] at second
    have e3 : (r + 1) * share * (roundCount keys g w m)^(r+1) =
        share * (roundCount keys g w m)^(r+1) + r * share * (roundCount keys g w m)^(r+1) := by
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.mul_assoc]
    rw [e3]
    omega

/-- An adversary that in each round only reads the channels `taps`. -/
def passivePlan (KH : Type) (g w : Nat) {m : Nat} (taps : Tape Bool (m+1)) :
    (r : Nat) → Plan KH g w m r
  | 0 => .done
  | r+1 => .round (Blind.passive taps) (fun _ => passivePlan KH g w taps r)

/-- A reading adversary with an incomplete set of channels is an admissible strategy for any
number of rounds: the conditions of the theorems on the session are not empty. -/
theorem passivePlan_incomplete {m : Nat} (taps : Tape Bool (m+1)) (closed : tapped taps ≤ m) :
    ∀ r : Nat, (passivePlan KH g w taps r).Incomplete
  | 0 => trivial
  | r+1 => ⟨closed, fun _ => passivePlan_incomplete taps closed r⟩

/-- The total number of variants of the real world: `roundCount` per round, whatever the course
of the session. -/
theorem realW_total (keys : List KH) (hash : KH → BitVec g → BitVec w) {r : Nat}
    (plan : Plan KH g w m r) :
    ∀ (hist : List (View KH g w m)) (outs : List (BitVec g)),
      realW keys hash (fun _ _ => true) plan hist outs = (roundCount keys g w m)^r := by
  induction plan with
  | done =>
    intro hist outs
    simp [realW]
  | @round r attack next ih =>
    intro hist outs
    rw [realW]
    refine Eq.trans (mass_congr (g := fun _ => mass (words (g + w)) (fun _ =>
      mass (tapes (words (g + w)) m) (fun _ => (roundCount keys g w m)^r))) _
      (fun k => mass_congr (g := fun _ => mass (tapes (words (g + w)) m)
        (fun _ => (roundCount keys g w m)^r)) _
        (fun key => mass_congr (g := fun _ => (roundCount keys g w m)^r) _
          (fun masks => ?_)))) ?_
    · split
      · exact ih _ _ _
      · simp
    · rw [mass_const, mass_const, mass_const, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_assoc keys.length, round_count, Nat.pow_succ, Nat.mul_comm]

/-- An honest session. If the adversary only reads the channels, all `r` rounds are accepted:
for any randomness Alice ends up with exactly `r` outputs of `g` bits. -/
theorem honest_session (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (taps : Tape Bool (m+1)) (n : Nat) :
    ∀ (r : Nat) (hist : List (View KH g w m)) (outs : List (BitVec g)),
      realW keys hash (fun _ o => decide (o.length = n)) (passivePlan KH g w taps r) hist outs =
        if outs.length + r = n then (roundCount keys g w m)^r else 0 := by
  intro r
  induction r with
  | zero =>
    intro hist outs
    simp [passivePlan, realW]
  | succ r ih =>
    intro hist outs
    rw [passivePlan, realW]
    refine Eq.trans (mass_congr (g := fun _ => mass (words (g + w)) (fun _ =>
      mass (tapes (words (g + w)) m) (fun _ =>
        if outs.length + (r + 1) = n then (roundCount keys g w m)^r else 0))) _
      (fun k => mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
        if outs.length + (r + 1) = n then (roundCount keys g w m)^r else 0)) _
        (fun key => mass_congr
          (g := fun _ => if outs.length + (r + 1) = n then (roundCount keys g w m)^r else 0) _
          (fun masks => ?_)))) ?_
    · have ok : accepted hash (Blind.passive taps) k key masks = true :=
        (honest_round hash taps k key masks).2
      rw [ite_eq_left ok, ih]
      have len : (outOf key :: outs).length + r = outs.length + (r + 1) := by
        simp only [List.length_cons]
        omega
      rw [len]
    · rw [mass_const, mass_const, mass_const, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_assoc keys.length, round_count]
      split
      · rw [Nat.pow_succ, Nat.mul_comm]
      · rw [Nat.mul_zero]

/-- In an honest session there are no forgeries: in no round does Bob accept a key with a
different output. Together with `honest_session` this means that the parties' keys coincide in
all `r` rounds. -/
theorem honest_session_no_forgery (keys : List KH) (hash : KH → BitVec g → BitVec w)
    (taps : Tape Bool (m+1)) :
    ∀ r : Nat, forgeW keys hash (passivePlan KH g w taps r) = 0 := by
  intro r
  induction r with
  | zero => simp [passivePlan, forgeW]
  | succ r ih =>
    rw [passivePlan, forgeW]
    refine Eq.trans (mass_congr (g := fun _ => mass (words (g + w)) (fun _ =>
      mass (tapes (words (g + w)) m) (fun _ => 0))) _
      (fun k => mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => 0)) _
        (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_)))) ?_
    · have honest := honest_round hash taps k key masks
      rw [ite_eq_left honest.2, ite_eq_left (congrArg outOf honest.1)]
      exact ih
    · rw [mass_const, mass_const, mass_const, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]

end Session


/-! ## Matrix hash -/

/-- The matrix hash from `WegmanCarter.lean` is linear: the hash of the XOR of two strings is
the XOR of the hashes. -/
theorem bitHash_linear {w : Nat} : ∀ {n : Nat} (k : Tape (BitVec w) n) (x y : BitVec n),
    bitHash k (x ^^^ y) = bitHash k x ^^^ bitHash k y
  | 0, .nil, x, y => by simp [bitHash, AuthRound.bits, WC.matrixHash]
  | n+1, .cons c cs, x, y => by
    have ih := bitHash_linear cs (x.setWidth n) (y.setWidth n)
    unfold bitHash at ih ⊢
    simp only [AuthRound.bits, WC.matrixHash, BitVec.msb_xor, BitVec.setWidth_xor, ih]
    cases x.msb <;> cases y.msb <;> simp [xor_pair_cancel] <;> ac_rfl

/-- Key agreement without a shared secret with the matrix hash: the output of a round is
`d + 1` bits, the check string is `w` bits. For any adversary strategy: perfect secrecy if in
each round it reads not all channels; a forgery bound of `r / 2^w` for any accessible channels.
The third equality shows that `share / keys.length = 1 / 2^w`. -/
theorem matrix_public_discussion {d w m r : Nat}
    (plan : Plan (Tape (BitVec w) (d+1)) (d+1) w m r)
    (test : List (View (Tape (BitVec w) (d+1)) (d+1) w m) → List (BitVec (d+1)) → Bool) :
    (plan.Incomplete → ∀ (hist : List (View (Tape (BitVec w) (d+1)) (d+1) w m))
        (outs : List (BitVec (d+1))),
      (2^(d+1))^r * realW (WC.matrixKeys w (d+1)) bitHash test plan hist outs =
        idealW (WC.matrixKeys w (d+1)) bitHash test plan hist outs) ∧
    (WC.matrixKeys w (d+1)).length * forgeW (WC.matrixKeys w (d+1)) bitHash plan ≤
      r * (2^w)^d * (roundCount (WC.matrixKeys w (d+1)) (d+1) w m)^r ∧
    (WC.matrixKeys w (d+1)).length = (2^w)^d * 2^w :=
  ⟨session_secrecy (WC.matrixKeys w (d+1)) bitHash (fun k x y => bitHash_linear k x y) test plan,
    session_forgery_bound (matrix_exact_xu w d) plan, (matrix_exact_xu w d).1⟩

/-- Accounting of expenditure in the variant without a shared secret, two equalities about
sizes. Alice's randomness per round with the matrix hash is a hash key of `d·w` bits, a round
key, and `m` masks of `d + w` bits. Over the open channel in a round go the hash key, the check
string of `w` bits and the answer bit: `d·w + w + 1` bits. There is no shared secret: the counts
`realW`, `idealW`, `forgeW` enumerate nothing except the randomness of the rounds. -/
theorem pd_accounting (d w m : Nat) :
    roundCount (WC.matrixKeys w d) d w m = 2^(d * w + (m + 1) * (d + w)) ∧
    (WC.matrixKeys w d).length * (words w).length * [false, true].length = 2^(d * w + w + 1) := by
  refine ⟨?_, ?_⟩
  · have e : w * d + ((d + w) + (d + w) * m) = d * w + (m + 1) * (d + w) := by
      rw [Nat.mul_comm w d, Nat.succ_mul, Nat.mul_comm (d + w) m]
      omega
    unfold roundCount roundSize
    rw [WC.tapes_length, WC.words_length, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add,
      ← Nat.pow_add, e]
  · rw [WC.tapes_length, WC.words_length, ← Nat.pow_mul, ← Nat.pow_add]
    show 2^(w * d + w) * 2 = _
    rw [Nat.pow_succ, Nat.mul_comm w d]

/-! ## Necessity of the assumptions -/

private theorem max_ge_avg {A B : Type} (P : A → B → Bool) (bs : List B) :
    ∀ (a0 : A) (as : List A), ∃ a', a' ∈ a0 :: as ∧
      pairCount P (a0 :: as) bs ≤ (a0 :: as).length * bs.countP (P a')
  | a0, [] => ⟨a0, List.mem_cons_self, by simp [pairCount]⟩
  | a0, a1 :: rest => by
    obtain ⟨a2, mem, bound⟩ := max_ge_avg P bs a1 rest
    have unfold_count : pairCount P (a0 :: a1 :: rest) bs =
        bs.countP (P a0) + pairCount P (a1 :: rest) bs := rfl
    have len : (a0 :: a1 :: rest).length = (a1 :: rest).length + 1 := rfl
    by_cases h : bs.countP (P a0) ≤ bs.countP (P a2)
    · refine ⟨a2, List.mem_cons_of_mem _ mem, ?_⟩
      rw [unfold_count, len, Nat.succ_mul]
      omega
    · refine ⟨a0, List.mem_cons_self, ?_⟩
      have weaker : (a1 :: rest).length * bs.countP (P a2) ≤
          (a1 :: rest).length * bs.countP (P a0) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_le h))
      rw [unfold_count, len, Nat.succ_mul]
      omega

/-- Necessity of a shared secret or an authentic channel (T7). Any key generation protocol
from `IdealCrypto.lean` in which the parties have no shared secret: the private data are
independent. Suppose the adversary can replace all of Alice's messages. Then it runs the
protocol with Bob itself, with private data `a'`: the transcript is generated by the same
algorithm, and Bob has nothing to distinguish it from Alice. There is an `a'` for which Bob's
key coincides with the key computed by the adversary no less often than the honest parties'
keys coincide on average. The adversary does not need to read the channels for this. -/
theorem impersonation {A B Msg Key : Type} [DecidableEq Key] (S : KeyProtocol A B Msg Key)
    (a0 : A) (as : List A) (bs : List B) :
    ∃ a', a' ∈ a0 :: as ∧
      pairCount (fun a b => decide (S.keyA a (S.tr a b) = S.keyB b (S.tr a b))) (a0 :: as) bs ≤
        (a0 :: as).length *
          bs.countP (fun b => decide (S.keyA a' (S.tr a' b) = S.keyB b (S.tr a' b))) :=
  max_ge_avg _ bs a0 as

section Boundaries

variable {KH : Type} {g w : Nat}

/-- The order of publication is essential. If the hash key is known to the adversary before the
packets are delivered, it shifts the key by `joinKey ξ (hash k ξ)`: the check string does not
change, and Bob accepts a key whose output differs from Alice's output by any chosen `ξ`. -/
theorem early_hash_key_forges (hash : KH → BitVec g → BitVec w) (lin : Linear hash) (k : KH)
    (key : BitVec (g + w)) (ξ : BitVec g) :
    check hash k (key ^^^ joinKey ξ (hash k ξ)) = check hash k key ∧
      outOf (key ^^^ joinKey ξ (hash k ξ)) = outOf key ^^^ ξ := by
  constructor
  · rw [check_xor hash lin, check_kernel, BitVec.xor_zero]
  · rw [outOf_xor, outOf_joinKey]

end Boundaries

/-- A nonlinear hash for an example: the conjunction of two message bits, with no hash key. -/
def andHash : Unit → BitVec 2 → BitVec 1 :=
  fun _ x => BitVec.ofBool (x.getLsbD 0 && x.getLsbD 1)

/-- An attack for the examples on one closed channel: the packet is shifted so that the low bit
of the output is flipped. -/
def demoShift : Blind (2 + 1) 0 :=
  ⟨.cons false .nil, fun _ => .cons (.shift (joinKey (g := 2) (w := 1) 1 0)) .nil⟩

/-- A check for `nonlinear_hash_leaks`: "the high bit of the output is opposite to Bob's
answer". -/
def demoGuess : View Unit 2 1 0 → BitVec 2 → Bool
  | (_, _, _, ok), u => u.getLsbD 1 == !ok

/-- The linearity of the hash in `round_exact` cannot be dropped. With the hash `andHash` and
the shift `demoShift`, Bob's answer equals the negation of the high bit of the output. The
check `demoGuess` triggers on the actual output in all 8 variants, and when all outputs are
enumerated, in 16 cases out of 32: the equality of `round_exact` would have given `4 · 8 = 16`. -/
theorem nonlinear_hash_leaks :
    mass [()] (fun k => mass (words (2 + 1)) (fun key => mass (tapes (words (2 + 1)) 0)
      (fun masks => if demoGuess (view andHash demoShift k key masks) (outOf key)
        then 1 else 0))) = 8 ∧
    mass [()] (fun k => mass (words (2 + 1)) (fun key => mass (tapes (words (2 + 1)) 0)
      (fun masks => (words 2).countP (demoGuess (view andHash demoShift k key masks))))) = 16 := by
  decide

/-- An attack for the forgery example: one closed channel, a 1-bit output, a 1-bit check
string; the packet is shifted so that the output is flipped. -/
def demoFlip : Blind (1 + 1) 0 :=
  ⟨.cons false .nil, fun _ => .cons (.shift (joinKey (g := 1) (w := 1) 1 0)) .nil⟩

/-- The bound of `session_forgery_bound` is attained, and the forgery event is not empty. With
the matrix hash and a check string of one bit, the shift `demoFlip` succeeds in 4 variants out
of 8: exactly the fraction `1 / 2^w`. -/
theorem demoFlip_forgery_count :
    forgeW (WC.matrixKeys 1 1) bitHash
      (Plan.round demoFlip (fun _ => Plan.done) : Plan (Tape (BitVec 1) 1) 1 1 0 1) = 4 ∧
    roundCount (WC.matrixKeys 1 1) 1 1 0 = 8 := by
  decide

end PD
