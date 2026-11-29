import Multipath

set_option autoImplicit false

/-!
# Necessity of assumptions A1 and A2

A1, incomplete observation. A protocol over `c` channels is a public-discussion protocol
from `IdealCrypto.lean` in which each message is a set of `c` packets of `L` bits, one per
channel. The only difference from a public channel: the adversary sees not the whole
transcript but a part of it, `seen taps`. If all channels are available to it, the visible part
determines the whole transcript, and the public-channel bounds hold verbatim:

* `all_tapped_eve_at_least_as_good_as_alice`: without a shared secret, the adversary guesses
  Bob's key at least as often as Alice's key agrees with it;
* `all_tapped_approximate_bound` and `all_tapped_cannot_grow`: a shared secret of `s` bits
  does not turn into a secret key longer than `s` bits.

There are no new substantive proofs here, only a reduction to `IdealCrypto.lean` and
`PublicKeyGrowth.lean`. The example `closed_channel_escapes` shows that the condition "all
channels are available" is essential: with one closed channel the same bounds already fail.

A2, private randomness. `deterministic_split_leaks`: if the packets are a function of the key
alone and Bob recovers the key, then any two distinct keys are told apart by an adversary that
has access to one suitable channel.

The adversary is passive throughout and computationally unbounded. Secrecy within a tolerance is
understood as in `PublicKeyGrowth.SecretWithin`, except that the distinguisher is given not the
whole transcript but its visible part.
-/

namespace Necessity

open WC (Tape)
open Multipath (observe tapped split combine combine_split)
open PublicKeyGrowth (Outcome experiment agreementCount realCount idealCount SecretWithin
  approximate_bound perfect_cannot_grow)

/-! ## What the adversary sees of the transcript -/

/-- The part of the transcript visible to the adversary: each message is passed through
`observe`. The number of messages and their order are known to it for every `taps`. -/
def seen {L c : Nat} (taps : Tape Bool c) (transcript : List (Tape (BitVec L) c)) :
    List (Tape (Option (BitVec L)) c) :=
  transcript.map (observe taps)

/-- The experiment as the adversary sees it: in each outcome the transcript is replaced by its
visible part. The parties' keys stay in the outcome for counting; they are not given to the
adversary. -/
def seenOutcomes {L c n : Nat} (taps : Tape Bool c)
    (xs : List (Outcome (Tape (BitVec L) c) n)) :
    List (Outcome (Tape (Option (BitVec L)) c) n) :=
  xs.map (fun r => ⟨seen taps r.transcript, r.aliceKey, r.bobKey⟩)

private theorem tapped_le {n : Nat} (taps : Tape Bool n) : tapped taps ≤ n := by
  induction taps with
  | nil => exact Nat.le_refl 0
  | cons tap rest ih => cases tap <;> simp [tapped] <;> omega

/-- Closed places are filled with zeros. Needed only in proofs. -/
private def reveal {L : Nat} : {n : Nat} → Tape (Option (BitVec L)) n → Tape (BitVec L) n
  | _, .nil => .nil
  | _, .cons v view => .cons (v.getD 0) (reveal view)

private theorem reveal_observe {L n : Nat} (taps : Tape Bool n) :
    tapped taps = n → ∀ packets : Tape (BitVec L) n, reveal (observe taps packets) = packets := by
  induction taps with
  | nil =>
    intro _ packets
    cases packets
    rfl
  | @cons n tap rest ih =>
    intro all packets
    cases packets with | cons p ps =>
    have le := tapped_le rest
    cases tap
    · have bad : tapped rest = n + 1 := by simpa [tapped] using all
      omega
    · have rest_all : tapped rest = n := by
        have e : 1 + tapped rest = n + 1 := by simpa [tapped] using all
        omega
      simp [observe, reveal, ih rest_all ps]

private theorem reveal_seen {L c : Nat} (taps : Tape Bool c) (all : tapped taps = c)
    (transcript : List (Tape (BitVec L) c)) : (seen taps transcript).map reveal = transcript := by
  induction transcript with
  | nil => rfl
  | cons t ts ih =>
    show reveal (observe taps t) :: (seen taps ts).map reveal = t :: ts
    rw [reveal_observe taps all t, ih]

/-- If all channels are available to the adversary, the visible part determines the whole
transcript. -/
theorem seen_all_tapped_injective {L c : Nat} (taps : Tape Bool c) (all : tapped taps = c)
    (t t' : List (Tape (BitVec L) c)) (same : seen taps t = seen taps t') : t = t' := by
  rw [← reveal_seen taps all t, ← reveal_seen taps all t', same]

private theorem realCount_seen {L c n : Nat} (taps : Tape Bool c)
    (xs : List (Outcome (Tape (BitVec L) c) n))
    (test : List (Tape (Option (BitVec L)) c) → BitVec n → Bool) :
    realCount (seenOutcomes taps xs) test = realCount xs (fun t k => test (seen taps t) k) := by
  unfold realCount seenOutcomes
  rw [List.countP_map]
  rfl

private theorem idealCount_seen {L c n : Nat} (taps : Tape Bool c)
    (xs : List (Outcome (Tape (BitVec L) c) n))
    (test : List (Tape (Option (BitVec L)) c) → BitVec n → Bool) :
    idealCount (seenOutcomes taps xs) test = idealCount xs (fun t k => test (seen taps t) k) := by
  unfold idealCount seenOutcomes
  rw [List.map_map]
  rfl

private theorem length_seen {L c n : Nat} (taps : Tape Bool c)
    (xs : List (Outcome (Tape (BitVec L) c) n)) : (seenOutcomes taps xs).length = xs.length := by
  simp [seenOutcomes]

/-! ## A1: if all channels are available, the public-channel bounds apply -/

/-- Whoever sees only part of the transcript learns no more than whoever sees all of it:
secrecy within tolerance `e/q` with respect to the whole transcript implies the same secrecy
with respect to the visible part, for any set of available channels. The adversary is
passive. -/
theorem secret_for_any_view {L c n e q : Nat} (taps : Tape Bool c)
    (xs : List (Outcome (Tape (BitVec L) c) n)) (secure : SecretWithin xs e q) :
    SecretWithin (seenOutcomes taps xs) e q := by
  refine ⟨secure.1, fun test => ?_⟩
  rw [realCount_seen, idealCount_seen, length_seen]
  exact secure.2 _

/-- If all channels are available to the adversary, secrecy within tolerance `e/q` with respect
to the visible part implies the same secrecy with respect to the whole transcript. The
adversary is passive. -/
theorem secret_of_full_view {L c n e q : Nat} (taps : Tape Bool c) (all : tapped taps = c)
    (xs : List (Outcome (Tape (BitVec L) c) n))
    (secure : SecretWithin (seenOutcomes taps xs) e q) : SecretWithin xs e q := by
  refine ⟨secure.1, fun test => ?_⟩
  have h := secure.2 (fun v k => test (v.map reveal) k)
  rw [realCount_seen, idealCount_seen, length_seen] at h
  simpa only [reveal_seen taps all] using h

/-- T3 without a shared secret. A protocol over `c` channels, the parties' private data are
independent, no correctness is required. If all channels are available to a passive adversary,
it has a function of the visible part of the transcript that agrees with Bob's key at least as
often as Alice's key does. Reduction to `eve_at_least_as_good_as_alice`. -/
theorem all_tapped_eve_at_least_as_good_as_alice {A B Key : Type} [DecidableEq Key]
    [Inhabited Key] {L c : Nat} (S : KeyProtocol A B (Tape (BitVec L) c) Key)
    (taps : Tape Bool c) (all : tapped taps = c) (as : List A) (bs : List B) :
    ∃ eve : List (Tape (Option (BitVec L)) c) → Key,
      pairCount (fun a b => decide (S.keyA a (S.tr a b) = S.keyB b (S.tr a b))) as bs ≤
      pairCount (fun a b => decide (eve (seen taps (S.tr a b)) = S.keyB b (S.tr a b))) as bs := by
  obtain ⟨eve, h⟩ := eve_at_least_as_good_as_alice S as bs
  refine ⟨fun v => eve (v.map reveal), ?_⟩
  simpa only [reveal_seen taps all] using h

/-- T3 with a shared secret. The parties start from a shared secret of `s` bits and run a
protocol over `c` channels, their private coins are independent. If all channels are available
to a passive adversary and Bob's key is secret within tolerance `e/q` with respect to the
visible part of the transcript, then P[agreement] ≤ `2^s / 2^n + e/q`. Reduction to
`approximate_bound`. -/
theorem all_tapped_approximate_bound {A B : Type} {L c s n e q : Nat}
    (P : BitVec s → KeyProtocol A B (Tape (BitVec L) c) (BitVec n))
    (taps : Tape Bool c) (all : tapped taps = c)
    (seeds : List (BitVec s)) (as : List A) (bs : List B)
    (secure : SecretWithin (seenOutcomes taps (experiment P seeds as bs)) e q) :
    let xs := experiment P seeds as bs
    q * (2^n * agreementCount xs) ≤ q * (xs.length * 2^s) + e * (2^n * xs.length) :=
  approximate_bound P seeds as bs (secret_of_full_view taps all _ secure)

/-- T3, key growth. If all channels are available to a passive adversary and the parties always
agree on a key that is perfectly secret with respect to the visible part of the transcript,
then the key is no longer than the shared secret: `n ≤ s`. Reduction to
`perfect_cannot_grow`. -/
theorem all_tapped_cannot_grow {A B : Type} {L c s n : Nat}
    (P : BitVec s → KeyProtocol A B (Tape (BitVec L) c) (BitVec n))
    (taps : Tape Bool c) (all : tapped taps = c)
    (seeds : List (BitVec s)) (as : List A) (bs : List B)
    (positive : 0 < (experiment P seeds as bs).length)
    (correct : agreementCount (experiment P seeds as bs) = (experiment P seeds as bs).length)
    (secure : SecretWithin (seenOutcomes taps (experiment P seeds as bs)) 0 1) : n ≤ s :=
  perfect_cannot_grow P seeds as bs positive correct (secret_of_full_view taps all _ secure)

/-- Example of a protocol over one channel: there is no shared secret, Alice sends her random
bit as the single packet, as in the split from `Multipath` with `m = 0`, and both parties take
it as the key. -/
def oneBit : KeyProtocol (BitVec 1) Unit (Tape (BitVec 1) 1) (BitVec 1) where
  alice := fun a _ => .cons a .nil
  bob := fun _ _ => .cons 0 .nil
  rounds := 1
  keyA := fun a _ => a
  keyB := fun _ t => match t with
    | [.cons packet .nil] => packet
    | _ => 0

/-- Limit of applicability of T3. The only channel is closed to the passive adversary: it knows
only that a message was sent. Then, with a shared secret of 0 bits, the parties always agree on
a key of 1 bit, and this key is perfectly secret with respect to the visible part of the
transcript. `all_tapped_cannot_grow` without the condition `all` would give `1 ≤ 0` here. -/
theorem closed_channel_escapes :
    let xs := experiment (fun _ : BitVec 0 => oneBit) [0#0] [0#1, 1#1] [()]
    0 < xs.length ∧ agreementCount xs = xs.length ∧
      SecretWithin (seenOutcomes (.cons false .nil) xs) 0 1 := by
  intro xs
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro test
  have hx : seenOutcomes (.cons false .nil) xs =
      [⟨[.cons none .nil], 0#1, 0#1⟩, ⟨[.cons none .nil], 1#1, 1#1⟩] := rfl
  have hw : PublicKeyGrowth.words 1 = [0#1, 1#1] := by decide
  rw [hx]
  cases h0 : test [.cons none .nil] 0#1 <;> cases h1 : test [.cons none .nil] 1#1 <;>
    simp [realCount, idealCount, hw, h0, h1]

/-! ## A2: without the sender's private randomness there is no secrecy -/

/-- A set in which all channels are closed. -/
private def closedAll : (n : Nat) → Tape Bool n
  | 0 => .nil
  | n+1 => .cons false (closedAll n)

private theorem tapped_closedAll (n : Nat) : tapped (closedAll n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [closedAll, tapped, ih]

/-- Two different sets of packets are told apart by observing one suitable channel. -/
private theorem differ_somewhere {L n : Nat} (x : Tape (BitVec L) n) :
    ∀ y : Tape (BitVec L) n, x ≠ y →
      ∃ taps : Tape Bool n, tapped taps = 1 ∧ observe taps x ≠ observe taps y := by
  induction x with
  | nil =>
    intro y ne
    cases y
    exact absurd rfl ne
  | @cons n a x ih =>
    intro y ne
    cases y with | cons b y =>
    by_cases head : a = b
    · subst head
      have tail : x ≠ y := fun h => ne (by rw [h])
      obtain ⟨taps, one, differ⟩ := ih y tail
      refine ⟨.cons false taps, by simp [tapped, one], ?_⟩
      intro h
      simp only [observe, WC.Tape.cons.injEq] at h
      exact differ h.2
    · refine ⟨.cons true (closedAll n), by simp [tapped, tapped_closedAll], ?_⟩
      intro h
      simp only [observe, WC.Tape.cons.injEq] at h
      exact head (by simpa using h.1)

/-- T9, necessity of A2. One-way transmission without private randomness of the sender: the
packets `enc key` are a function of the key alone, and Bob recovers the key with the function
`dec`. Then for any two distinct keys there is a set of one available channel whose
observations for these keys differ. A passive adversary with access to that channel tells the
keys apart with certainty, so such a scheme has no perfect secrecy against any single channel.
Bob's randomness and protocols with reply messages are not considered here. -/
theorem deterministic_split_leaks {Key : Type} {L n : Nat}
    (enc : Key → Tape (BitVec L) n) (dec : Tape (BitVec L) n → Key)
    (correct : ∀ key, dec (enc key) = key) (key key' : Key) (different : key ≠ key') :
    ∃ taps : Tape Bool n, tapped taps = 1 ∧ observe taps (enc key) ≠ observe taps (enc key') := by
  apply differ_somewhere
  intro h
  exact different ((correct key).symm.trans ((congrArg dec h).trans (correct key')))

/-- Example for `deterministic_split_leaks`: the split from `Multipath` with masks fixed in
advance. The correctness condition holds by `combine_split`, so any two distinct keys are told
apart by observing one channel. -/
theorem fixed_masks_leak {L m : Nat} (masks : Tape (BitVec L) m) (key key' : BitVec L)
    (different : key ≠ key') :
    ∃ taps : Tape Bool (m+1), tapped taps = 1 ∧
      observe taps (split key masks) ≠ observe taps (split key' masks) :=
  deterministic_split_leaks (fun k => split k masks) combine (fun k => combine_split k masks)
    key key' different

end Necessity
