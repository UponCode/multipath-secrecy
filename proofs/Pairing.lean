import Necessity
import KeyUse

set_option autoImplicit false

/-!
# Pairing: key growth and the limits of a public channel

T6 is paired with `PublicKeyGrowth.approximate_bound`: over a public channel a shared secret of
`s` bits does not turn into a secret key longer than `s` bits, while under incomplete
observation the key grows. Here both sides are checked for one and the same protocol and in one
manner of counting.

The session from `KeyGrowth.lean` is written as a public discussion protocol from
`IdealCrypto.lean` over `m + 2` channels (`sessionProtocol`): the open channel carries the tags
and Bob's answers, the other `m + 1` channels carry key packets. The adversary is passive, its
observation is `Necessity.seen`, secrecy is `PublicKeyGrowth.SecretWithin`.

## What is proved

* `passive_session_perfect_secrecy`: the session against a reading adversary is perfectly
  secret, in the counts of `KeyGrowth`; `observe_sum_free`: the splitting of the key with a
  closed channel, in the form of sums.
* `session_transcript`, `session_agrees`: the transcript contains no refusals, and the parties'
  keys coincide.
* `session_real_count`, `session_ideal_count`: the count of the experiment equals the counts of
  `KeyGrowth`: this is the same protocol.
* `closed_channel_session_secret`: at least one key channel is closed: a key of `g · r` bits is
  perfectly secret for any `r`.
* `all_tapped_session_bound`, `all_tapped_session_leaks`: all channels are accessible:
  `approximate_bound` applies, and a key longer than the shared secret is secret only with a
  tolerance of at least `1/2`.
* `growth_pairing`: everything together.

## Assumptions

What is assumed and where it is recorded:
* The adversary is passive: it only reads. An active adversary is covered by
  `KeyGrowth.growth_secrecy`, where secrecy is no longer perfect.
* The set of accessible channels is fixed for the whole session (`Tape Bool`, as in
  `Necessity.seen`), and the open channel is always visible. A choice of channels during the
  session is covered in `growth_secrecy`.
* The shared secret is `sk + w` bits, uniform (`words (sk + w)`): `sk` bits of the hash key and
  `w` bits of the initial tag mask. The hash is arbitrary, nothing is required of it here:
  against a reading adversary the tag adds nothing.
* Alice's private randomness is uniform (`tapes (coins g w m) r`), and Bob has no randomness.

## What is not here

The parties' stopping at the first refusal: with a reading adversary there are no refusals
(`session_transcript`), so this branch is not written in `sessionProtocol`. A choice of channels
during the session. An active adversary.
-/

namespace Pairing

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped combine_split)
open Counting
open AuthRound
open KeyGrowth
open KeyUse (toList)
open PublicKeyGrowth (Outcome experiment agreementCount realCount idealCount SecretWithin)
open Necessity (seen seenOutcomes all_tapped_approximate_bound all_tapped_cannot_grow)

/-! ## The session against a reading adversary: perfect secrecy -/

section Passive

variable {K : Type} {g w m : Nat}

private theorem split_cons {L n : Nat} (key a : BitVec L) (rest : Tape (BitVec L) n) :
    split key (.cons a rest) = .cons a (split (key ^^^ a) rest) := by
  simp [split, Multipath.snoc, combine, BitVec.xor_assoc]

/-- Splitting of the key with a closed channel, in the form of sums. If the adversary reads at
most `m` channels out of `m + 1`, then the sum of any function of its observation over all
sets of masks does not depend on the key: it is the same as for the zero key. This is
`Multipath.partial_view_perfect_secrecy`, written for sums. -/
theorem observe_sum_free {L : Nat} : ∀ {m : Nat} (taps : Tape Bool (m+1)), tapped taps ≤ m →
    ∀ (key : BitVec L) (F : Tape (Option (BitVec L)) (m+1) → Nat),
      mass (tapes (words L) m) (fun masks => F (observe taps (split key masks))) =
        mass (tapes (words L) m) (fun masks => F (observe taps (split 0 masks))) := by
  intro m
  induction m with
  | zero =>
    intro taps closed key F
    cases taps with | cons tap rest =>
    cases rest
    cases tap
    · rw [mass_tapes_zero, mass_tapes_zero]
      rfl
    · simp [tapped] at closed
  | succ m ih =>
    intro taps closed key F
    cases taps with | cons tap rest =>
    rw [mass_tapes, mass_tapes]
    simp only [split_cons, observe]
    cases tap
    · exact (xor_mass key (fun b => mass (tapes (words L) m)
          (fun ms => F (.cons none (observe rest (split b ms)))))).trans
        (xor_mass 0 (fun b => mass (tapes (words L) m)
          (fun ms => F (.cons none (observe rest (split b ms)))))).symm
    · have closed' : tapped rest ≤ m := by
        simp [tapped] at closed
        omega
      apply mass_congr
      intro a
      exact (ih rest closed' (key ^^^ a) (fun v => F (.cons (some a) v))).trans
        (ih rest closed' (0 ^^^ a) (fun v => F (.cons (some a) v))).symm

private theorem sessView_passive (hash : K → BitVec (g + w) → BitVec w) (taps : Tape Bool (m+1))
    (k : K) (pad : BitVec w) (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m) :
    sessView hash (Attack.passive taps) k pad pad key masks =
      (observe taps (split key masks), tag (hash k) pad key, true) := by
  have ok : answer hash (Attack.passive taps) k pad pad key masks = true :=
    (honest_round hash taps k pad key masks).2
  unfold sessView
  rw [ok]
  rfl

private theorem realW_passive_succ (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) (taps : Tape Bool (m+1)) (r : Nat)
    (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K) (pad : BitVec w) :
    realW hash test (passivePlan (g + w) w taps (r+1)) hist outs k pad pad =
      mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
        realW hash test (passivePlan (g + w) w taps r)
          ((observe taps (split key masks), tag (hash k) pad key, true) :: hist)
          (outOf key :: outs) k (padOf key) (padOf key))) := by
  rw [passivePlan, realW]
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  have honest := honest_round hash taps k pad key masks
  have ok : answer hash (Attack.passive taps) k pad pad key masks = true := honest.2
  rw [ite_eq_left ok, honest.1, sessView_passive]

private theorem idealW_passive_succ (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) (taps : Tape Bool (m+1)) (r : Nat)
    (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (k : K) (pad : BitVec w) :
    idealW hash test (passivePlan (g + w) w taps (r+1)) hist outs k pad pad =
      mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
        mass (words g) (fun u =>
          idealW hash test (passivePlan (g + w) w taps r)
            ((observe taps (split key masks), tag (hash k) pad key, true) :: hist)
            (u :: outs) k (padOf key) (padOf key)))) := by
  rw [passivePlan, idealW]
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  have honest := honest_round hash taps k pad key masks
  have ok : answer hash (Attack.passive taps) k pad pad key masks = true := honest.2
  rw [ite_eq_left ok, honest.1, sessView_passive]

/-- A round without interference: the adversary's observation does not depend on the round
key. The sum of any function of the observation and the key over the tag mask, the key and the
masks equals the sum in which the observation is built from the zero key and an arbitrary tag.
The hash key is given and may be known. -/
private theorem passive_round_sum (hash : K → BitVec (g + w) → BitVec w)
    (taps : Tape Bool (m+1)) (closed : tapped taps ≤ m) (k : K)
    (Γ : View (g + w) m w → BitVec (g + w) → Nat) :
    mass (words w) (fun pad => mass (words (g + w)) (fun key =>
      mass (tapes (words (g + w)) m) (fun masks =>
        Γ (observe taps (split key masks), tag (hash k) pad key, true) key))) =
    mass (tapes (words (g + w)) m) (fun masks => mass (words w) (fun t =>
      mass (words (g + w)) (fun key =>
        Γ (observe taps (split 0 masks), t, true) key))) := by
  calc _ = mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
          mass (words w) (fun pad =>
            Γ (observe taps (split key masks), tag (hash k) pad key, true) key))) := by
        refine (mass_swap _ _ _).trans ?_
        apply mass_congr
        intro key
        exact mass_swap _ _ _
    _ = mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
          mass (words w) (fun t => Γ (observe taps (split key masks), t, true) key))) := by
        apply mass_congr
        intro key
        apply mass_congr
        intro masks
        exact xor_mass (hash k key) (fun t => Γ (observe taps (split key masks), t, true) key)
    _ = mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
          mass (words w) (fun t => Γ (observe taps (split 0 masks), t, true) key))) := by
        apply mass_congr
        intro key
        exact observe_sum_free taps closed key
          (fun o => mass (words w) (fun t => Γ (o, t, true) key))
    _ = _ := by
        refine (mass_swap _ _ _).trans ?_
        apply mass_congr
        intro masks
        exact mass_swap _ _ _

/-- Perfect secrecy of the session against a reading adversary. A session of `r` rounds as in
`KeyGrowth.lean`, the adversary only reads, in each round the same channels `taps`, at most
`m` out of `m + 1`; it sees the tags and Bob's answers. The hash is arbitrary, the hash key
`k` is given and may be known to the adversary; the initial tag mask is uniform. Then any check
on the adversary's observations and Alice's outputs triggers in the real world exactly as often
as in the ideal one, where the outputs are replaced by independent uniform strings. There is no
tolerance. -/
theorem passive_session_perfect_secrecy (hash : K → BitVec (g + w) → BitVec w)
    (taps : Tape Bool (m+1)) (closed : tapped taps ≤ m)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) (k : K) :
    ∀ (r : Nat) (hist : List (View (g + w) m w)) (outs : List (BitVec g)),
      (2^g)^r * mass (words w) (fun pad =>
          realW hash test (passivePlan (g + w) w taps r) hist outs k pad pad) =
        mass (words w) (fun pad =>
          idealW hash test (passivePlan (g + w) w taps r) hist outs k pad pad) := by
  intro r
  induction r with
  | zero =>
    intro hist outs
    simp [passivePlan, realW, idealW]
  | succ r ih =>
    intro hist outs
    have hR : mass (words w) (fun pad =>
          realW hash test (passivePlan (g + w) w taps (r+1)) hist outs k pad pad) =
        mass (tapes (words (g + w)) m) (fun masks => mass (words w) (fun t =>
          mass (words g) (fun o => mass (words w) (fun p =>
            realW hash test (passivePlan (g + w) w taps r)
              ((observe taps (split 0 masks), t, true) :: hist) (o :: outs) k p p)))) := by
      rw [mass_congr _ (fun pad => realW_passive_succ hash test taps r hist outs k pad),
        passive_round_sum hash taps closed k (fun v key =>
          realW hash test (passivePlan (g + w) w taps r) (v :: hist) (outOf key :: outs) k
            (padOf key) (padOf key))]
      apply mass_congr
      intro masks
      apply mass_congr
      intro t
      rw [mass_split]
      simp only [outOf_joinKey, padOf_joinKey]
    have hI : mass (words w) (fun pad =>
          idealW hash test (passivePlan (g + w) w taps (r+1)) hist outs k pad pad) =
        mass (tapes (words (g + w)) m) (fun masks => mass (words w) (fun t =>
          mass (words g) (fun _ => mass (words w) (fun p => mass (words g) (fun u =>
            idealW hash test (passivePlan (g + w) w taps r)
              ((observe taps (split 0 masks), t, true) :: hist) (u :: outs) k p p))))) := by
      rw [mass_congr _ (fun pad => idealW_passive_succ hash test taps r hist outs k pad),
        passive_round_sum hash taps closed k (fun v key => mass (words g) (fun u =>
          idealW hash test (passivePlan (g + w) w taps r) (v :: hist) (u :: outs) k
            (padOf key) (padOf key)))]
      apply mass_congr
      intro masks
      apply mass_congr
      intro t
      rw [mass_split]
      simp only [padOf_joinKey]
    rw [hR, hI, ← mass_scale_left]
    apply mass_congr
    intro masks
    rw [← mass_scale_left]
    apply mass_congr
    intro t
    rw [mass_const, WC.words_length]
    have step : ∀ o : BitVec g,
        (2^g)^r * mass (words w) (fun p =>
          realW hash test (passivePlan (g + w) w taps r)
            ((observe taps (split 0 masks), t, true) :: hist) (o :: outs) k p p) =
        mass (words w) (fun p =>
          idealW hash test (passivePlan (g + w) w taps r)
            ((observe taps (split 0 masks), t, true) :: hist) (o :: outs) k p p) :=
      fun o => ih _ _
    calc (2^g)^(r+1) * mass (words g) (fun o => mass (words w) (fun p =>
            realW hash test (passivePlan (g + w) w taps r)
              ((observe taps (split 0 masks), t, true) :: hist) (o :: outs) k p p))
        = 2^g * mass (words g) (fun o => (2^g)^r * mass (words w) (fun p =>
            realW hash test (passivePlan (g + w) w taps r)
              ((observe taps (split 0 masks), t, true) :: hist) (o :: outs) k p p)) := by
          rw [mass_scale_left, Nat.pow_succ]
          ac_rfl
      _ = 2^g * mass (words g) (fun o => mass (words w) (fun p =>
            idealW hash test (passivePlan (g + w) w taps r)
              ((observe taps (split 0 masks), t, true) :: hist) (o :: outs) k p p)) := by
          rw [mass_congr _ step]
      _ = _ := by
          rw [mass_swap]

end Passive


/-! ## The session without interference, unrolled -/

section Unrolled

variable {K : Type} {g w m : Nat}

/-- Alice's private randomness for one round: the round key and the splitting masks. -/
abbrev Coin (g w m : Nat) : Type := BitVec (g + w) × Tape (BitVec (g + w)) m

/-- All variants of the randomness of one round, each once. -/
def coins (g w m : Nat) : List (Coin g w m) :=
  (words (g + w)).flatMap (fun key => (tapes (words (g + w)) m).map (fun masks => (key, masks)))

/-- A sum over the randomness of a round is a sum over the key and over the masks. -/
theorem mass_coins (F : Coin g w m → Nat) :
    mass (coins g w m) F =
      mass (words (g + w)) (fun key =>
        mass (tapes (words (g + w)) m) (fun masks => F (key, masks))) := by
  unfold coins
  rw [mass_flatMap]
  apply mass_congr
  intro key
  exact mass_map _ _ _

/-- The number of variants of the randomness of a round. -/
theorem coins_length : (coins g w m).length = roundSize (g + w) m := by
  have h := mass_coins (g := g) (w := w) (m := m) (fun _ => 1)
  rw [mass_const, mass_const, mass_const, WC.words_length, WC.tapes_length, WC.words_length] at h
  simpa [roundSize] using h

/-- The adversary's observations of a session without interference, the last at the head of
the list. Each observation is the packets of the accessible channels, the tag and the answer
"accepted". -/
def histOf (hash : K → BitVec (g + w) → BitVec w) (taps : Tape Bool (m+1)) (k : K) :
    BitVec w → {r : Nat} → Tape (Coin g w m) r → List (View (g + w) m w) →
      List (View (g + w) m w)
  | _, _, .nil, acc => acc
  | pad, _, .cons c cs, acc =>
    histOf hash taps k (padOf c.1) cs
      ((observe taps (split c.1 c.2), tag (hash k) pad c.1, true) :: acc)

/-- Alice's outputs in a session without interference, the last at the head of the list. -/
def outsOf : {r : Nat} → Tape (Coin g w m) r → List (BitVec g) → List (BitVec g)
  | _, .nil, acc => acc
  | _, .cons c cs, acc => outsOf cs (outOf c.1 :: acc)

/-- The real-world count for a reading adversary is an enumeration of Alice's private
randomness: tapes of `r` pairs (round key, masks). -/
theorem realW_passive (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) (taps : Tape Bool (m+1)) (k : K) :
    ∀ (r : Nat) (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (pad : BitVec w),
      realW hash test (passivePlan (g + w) w taps r) hist outs k pad pad =
        mass (tapes (coins g w m) r) (fun cs =>
          if test (histOf hash taps k pad cs hist) (outsOf cs outs) then 1 else 0) := by
  intro r
  induction r with
  | zero =>
    intro hist outs pad
    rw [mass_tapes_zero]
    rfl
  | succ r ih =>
    intro hist outs pad
    rw [realW_passive_succ, mass_tapes, mass_coins]
    apply mass_congr
    intro key
    apply mass_congr
    intro masks
    exact ih _ _ _

/-- A sum over tapes of length `n + 1` in which the last symbol is separated. -/
theorem mass_tapes_snoc {T : Type} (alphabet : List T) :
    ∀ (n : Nat) (F : List T → Nat),
      mass (tapes alphabet (n+1)) (fun us => F (toList us)) =
        mass alphabet (fun u => mass (tapes alphabet n) (fun us => F (toList us ++ [u])))
  | 0, F => by
    rw [mass_tapes]
    apply mass_congr
    intro u
    rw [mass_tapes_zero, mass_tapes_zero]
    rfl
  | n+1, F => by
    rw [mass_tapes]
    have inner : ∀ x : T,
        mass (tapes alphabet (n+1)) (fun us => F (toList (Tape.cons x us))) =
          mass alphabet (fun u => mass (tapes alphabet n)
            (fun us => F (x :: (toList us ++ [u])))) :=
      fun x => mass_tapes_snoc alphabet n (fun l => F (x :: l))
    rw [mass_congr _ inner, mass_swap]
    apply mass_congr
    intro u
    rw [mass_tapes]
    rfl

/-- The ideal-world count for a reading adversary: to the enumeration of Alice's randomness an
enumeration of tapes of `r` independent outputs is added. -/
theorem idealW_passive (hash : K → BitVec (g + w) → BitVec w)
    (test : List (View (g + w) m w) → List (BitVec g) → Bool) (taps : Tape Bool (m+1)) (k : K) :
    ∀ (r : Nat) (hist : List (View (g + w) m w)) (outs : List (BitVec g)) (pad : BitVec w),
      idealW hash test (passivePlan (g + w) w taps r) hist outs k pad pad =
        mass (tapes (coins g w m) r) (fun cs => mass (tapes (words g) r) (fun us =>
          if test (histOf hash taps k pad cs hist) (toList us ++ outs) then 1 else 0)) := by
  intro r
  induction r with
  | zero =>
    intro hist outs pad
    rw [mass_tapes_zero, mass_tapes_zero]
    rfl
  | succ r ih =>
    intro hist outs pad
    rw [idealW_passive_succ, mass_tapes, mass_coins]
    apply mass_congr
    intro key
    apply mass_congr
    intro masks
    rw [mass_congr _ (fun u => ih
      ((observe taps (split key masks), tag (hash k) pad key, true) :: hist) (u :: outs)
      (padOf key)), mass_swap]
    apply mass_congr
    intro cs
    refine Eq.trans ?_ (mass_tapes_snoc (words g) r (fun l =>
      if test (histOf hash taps k (padOf key) cs
        ((observe taps (split key masks), tag (hash k) pad key, true) :: hist)) (l ++ outs)
      then 1 else 0)).symm
    apply mass_congr
    intro u
    apply mass_congr
    intro us
    have e : (toList us ++ [u]) ++ outs = toList us ++ (u :: outs) := by
      rw [List.append_assoc]
      rfl
    show _ = (if test _ ((toList us ++ [u]) ++ outs) then 1 else 0)
    rw [e]

end Unrolled

/-! ## The session as a public discussion protocol over channels -/

section Protocol

variable {g w m sk : Nat}

/-- A protocol message: one packet per channel. The first channel is open and carries the tag
and Bob's answer; the other `m + 1` channels carry the key packets. -/
abbrev Msg (g w m : Nat) : Type := Tape (BitVec (g + w)) ((m + 1) + 1)

/-- A set of zero packets. -/
def zeros (L : Nat) : (n : Nat) → Tape (BitVec L) n
  | 0 => .nil
  | n+1 => .cons 0 (zeros L n)

/-- Alice's message in a round: in the open channel the tag, padded with zeros to the packet
length, in the other channels the packets of the key splitting. -/
def aliceMsg (h : BitVec (g + w) → BitVec w) (pad : BitVec w) (c : Coin g w m) : Msg g w m :=
  .cons ((tag h pad c.1).setWidth (g + w)) (split c.1 c.2)

/-- Bob's answer: in the open channel a bit "accepted" or "rejected", the other channels are
empty. -/
def bobMsg (ok : Bool) : Msg g w m :=
  .cons (if ok then 1 else 0) (zeros (g + w) (m + 1))

/-- The key that Bob assembles from Alice's message. -/
def bobKeyOf : Msg g w m → BitVec (g + w)
  | .cons _ shares => combine shares

/-- Bob's check: the tag of the assembled key agrees with the tag from the open channel. -/
def check (h : BitVec (g + w) → BitVec w) (pad : BitVec w) : Msg g w m → Bool
  | .cons t shares => decide ((tag h pad (combine shares)).setWidth (g + w) = t)

/-- The randomness of round number `j`. Beyond the tape: zeros. -/
def coinAt : {r : Nat} → Tape (Coin g w m) r → Nat → Coin g w m
  | _, .nil, _ => (0, zeros (g + w) m)
  | _, .cons c _, 0 => c
  | _, .cons _ cs, j+1 => coinAt cs j

/-- Alice's tag mask in round `j`: the initial mask or the low bits of the previous round's
key. -/
def padAt (pad : BitVec w) {r : Nat} (cs : Tape (Coin g w m) r) : Nat → BitVec w
  | 0 => pad
  | j+1 => padOf (coinAt cs j).1

/-- Bob's answer to Alice's last message. He takes the tag mask from the key assembled from
her previous message, and in the first round from the shared secret. -/
def bobCheck (h : BitVec (g + w) → BitVec w) (pad : BitVec w) : List (Msg g w m) → Bool
  | [a] => check h pad a
  | a :: _ :: prev :: _ => check h (padOf (bobKeyOf prev)) a
  | _ => false

/-- Bob's outputs: the high bits of the keys assembled from Alice's messages, the last at the
head. -/
def bobOuts : List (Msg g w m) → List (BitVec g)
  | _ :: a :: rest => outOf (bobKeyOf a) :: bobOuts rest
  | _ => []

/-- The outputs of `r` rounds, concatenated into one string of `g · r` bits. -/
def packList : (r : Nat) → List (BitVec g) → BitVec (g * r)
  | 0, _ => 0
  | r+1, x :: xs => joinKey (packList r xs) x
  | _+1, [] => 0

/-- The session of `r` rounds as a public discussion protocol over `m + 2` channels. The shared
secret is a string of `sk + w` bits: the high `sk` bits give the hash key, the low `w` bits
the initial tag mask. Alice's private randomness is a tape of `r` pairs (round key, masks); Bob
has no randomness. In a round Alice sends the message `aliceMsg`, Bob checks the tag and
answers `bobMsg`. Alice's key is the outputs of her rounds, Bob's key is the outputs assembled
from the transcript.

Alice does not look at Bob's answers, and Bob outputs the assembled outputs of all rounds.
Stopping at the first refusal is not written here: with a reading adversary there are no
refusals, which `session_transcript` states. -/
def sessionProtocol (hash : BitVec sk → BitVec (g + w) → BitVec w) (r : Nat)
    (z : BitVec (sk + w)) :
    KeyProtocol (Tape (Coin g w m) r) Unit (Msg g w m) (BitVec (g * r)) where
  alice := fun cs hist =>
    aliceMsg (hash (outOf z)) (padAt (padOf z) cs (hist.length / 2)) (coinAt cs (hist.length / 2))
  bob := fun _ hist => bobMsg (bobCheck (hash (outOf z)) (padOf z) hist)
  rounds := 2 * r
  keyA := fun cs _ => packList r (outsOf cs [])
  keyB := fun _ tr => packList r (bobOuts tr)

/-- The experiment for the session: a uniform shared secret, uniform private randomness of
Alice. -/
def sessionExperiment (hash : BitVec sk → BitVec (g + w) → BitVec w) (m r : Nat) :
    List (Outcome (Msg g w m) (g * r)) :=
  experiment (sessionProtocol (m := m) hash r) (words (sk + w)) (tapes (coins g w m) r) [()]

/-- The first `j` rounds of the transcript without interference, the last message at the head:
for each round Alice's message and the answer "accepted". -/
def trPrefix (h : BitVec (g + w) → BitVec w) (pad : BitVec w) {r : Nat}
    (cs : Tape (Coin g w m) r) : Nat → List (Msg g w m)
  | 0 => []
  | j+1 => bobMsg true :: aliceMsg h (padAt pad cs j) (coinAt cs j) :: trPrefix h pad cs j

/-- The same transcript, written by recursion over the randomness tape. -/
def trOf (h : BitVec (g + w) → BitVec w) :
    BitVec w → {r : Nat} → Tape (Coin g w m) r → List (Msg g w m) → List (Msg g w m)
  | _, _, .nil, acc => acc
  | pad, _, .cons c cs, acc => trOf h (padOf c.1) cs (bobMsg true :: aliceMsg h pad c :: acc)

private theorem trPrefix_length (h : BitVec (g + w) → BitVec w) (pad : BitVec w) {r : Nat}
    (cs : Tape (Coin g w m) r) : ∀ j : Nat, (trPrefix h pad cs j).length = 2 * j
  | 0 => rfl
  | j+1 => by
    simp only [trPrefix, List.length_cons, trPrefix_length h pad cs j]
    omega

private theorem check_alice (h : BitVec (g + w) → BitVec w) (pad : BitVec w) (c : Coin g w m) :
    check h pad (aliceMsg h pad c) = true := by
  simp [check, aliceMsg, combine_split]

private theorem bobKeyOf_alice (h : BitVec (g + w) → BitVec w) (pad : BitVec w)
    (c : Coin g w m) : bobKeyOf (aliceMsg h pad c) = c.1 := by
  simp [bobKeyOf, aliceMsg, combine_split]

private theorem bobCheck_prefix (h : BitVec (g + w) → BitVec w) (pad0 : BitVec w) {r : Nat}
    (cs : Tape (Coin g w m) r) : ∀ j : Nat,
    bobCheck h pad0 (aliceMsg h (padAt pad0 cs j) (coinAt cs j) :: trPrefix h pad0 cs j) = true
  | 0 => check_alice h pad0 (coinAt cs 0)
  | j+1 => by
    show check h (padOf (bobKeyOf (aliceMsg h (padAt pad0 cs j) (coinAt cs j))))
      (aliceMsg h (padOf (coinAt cs j).1) (coinAt cs (j+1))) = true
    rw [bobKeyOf_alice]
    exact check_alice _ _ _

private theorem transcript_even (hash : BitVec sk → BitVec (g + w) → BitVec w) (r : Nat)
    (z : BitVec (sk + w)) (cs : Tape (Coin g w m) r) : ∀ j : Nat,
    (sessionProtocol (m := m) hash r z).toProtocol.transcript cs () (2 * j) =
      trPrefix (hash (outOf z)) (padOf z) cs j
  | 0 => rfl
  | j+1 => by
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    have odd : ¬((2 * j + 1) % 2 = 0) := by omega
    have even : (2 * j) % 2 = 0 := by omega
    have half : (trPrefix (hash (outOf z)) (padOf z) cs j).length / 2 = j := by
      rw [trPrefix_length]
      omega
    rw [e, Protocol.transcript, Protocol.transcript, transcript_even hash r z cs j,
      ite_eq_right odd, ite_eq_left even]
    show bobMsg (bobCheck (hash (outOf z)) (padOf z)
        (aliceMsg (hash (outOf z))
          (padAt (padOf z) cs ((trPrefix (hash (outOf z)) (padOf z) cs j).length / 2))
          (coinAt cs ((trPrefix (hash (outOf z)) (padOf z) cs j).length / 2)) ::
          trPrefix (hash (outOf z)) (padOf z) cs j)) ::
      aliceMsg (hash (outOf z))
          (padAt (padOf z) cs ((trPrefix (hash (outOf z)) (padOf z) cs j).length / 2))
          (coinAt cs ((trPrefix (hash (outOf z)) (padOf z) cs j).length / 2)) ::
        trPrefix (hash (outOf z)) (padOf z) cs j =
      trPrefix (hash (outOf z)) (padOf z) cs (j+1)
    rw [half, bobCheck_prefix]
    rfl

private theorem padAt_cons (pad : BitVec w) (c : Coin g w m) {r : Nat}
    (cs : Tape (Coin g w m) r) : ∀ j : Nat,
    padAt pad (.cons c cs) (j+1) = padAt (padOf c.1) cs j
  | 0 => rfl
  | _+1 => rfl

private theorem trPrefix_cons (h : BitVec (g + w) → BitVec w) (pad : BitVec w) (c : Coin g w m)
    {r : Nat} (cs : Tape (Coin g w m) r) : ∀ j : Nat,
    trPrefix h pad (.cons c cs) (j+1) =
      trPrefix h (padOf c.1) cs j ++ [bobMsg true, aliceMsg h pad c]
  | 0 => rfl
  | j+1 => by
    show bobMsg true :: aliceMsg h (padAt pad (.cons c cs) (j+1)) (coinAt cs j) ::
      trPrefix h pad (.cons c cs) (j+1) = _
    rw [trPrefix_cons h pad c cs j, padAt_cons]
    rfl

private theorem trOf_eq (h : BitVec (g + w) → BitVec w) :
    ∀ {r : Nat} (cs : Tape (Coin g w m) r) (pad : BitVec w) (acc : List (Msg g w m)),
      trOf h pad cs acc = trPrefix h pad cs r ++ acc
  | _, .nil, _, _ => rfl
  | _, .cons c cs, pad, acc => by
    show trOf h (padOf c.1) cs (bobMsg true :: aliceMsg h pad c :: acc) = _
    rw [trOf_eq h cs, trPrefix_cons, List.append_assoc]
    rfl

/-- The protocol transcript with a reading adversary: in each round Alice's message and Bob's
answer "accepted". There are no refusals for any shared secret and Alice's randomness. -/
theorem session_transcript (hash : BitVec sk → BitVec (g + w) → BitVec w) (r : Nat)
    (z : BitVec (sk + w)) (cs : Tape (Coin g w m) r) :
    (sessionProtocol (m := m) hash r z).tr cs () = trOf (hash (outOf z)) (padOf z) cs [] := by
  rw [trOf_eq, List.append_nil]
  exact transcript_even hash r z cs r

private theorem bobOuts_trOf (h : BitVec (g + w) → BitVec w) :
    ∀ {r : Nat} (cs : Tape (Coin g w m) r) (pad : BitVec w) (acc : List (Msg g w m)),
      bobOuts (trOf h pad cs acc) = outsOf cs (bobOuts acc)
  | _, .nil, _, _ => rfl
  | _, .cons c cs, pad, acc => by
    show bobOuts (trOf h (padOf c.1) cs (bobMsg true :: aliceMsg h pad c :: acc)) =
      outsOf cs (outOf c.1 :: bobOuts acc)
    rw [bobOuts_trOf h cs]
    show outsOf cs (outOf (bobKeyOf (aliceMsg h pad c)) :: bobOuts acc) = _
    rw [bobKeyOf_alice]

/-- The observation of a round from `KeyGrowth` in the form in which `Necessity.seen` gives
it: the open channel with the tag and the packets of the accessible key channels. -/
def encodeView (v : View (g + w) m w) : Tape (Option (BitVec (g + w))) ((m + 1) + 1) :=
  .cons (some (v.2.1.setWidth (g + w))) v.1

/-- The visible part of the transcript, built from the observations of the rounds: before the
observation of each round stands the visible answer "accepted". -/
def encodeHist (keyTaps : Tape Bool (m+1)) :
    List (View (g + w) m w) → List (Tape (Option (BitVec (g + w))) ((m + 1) + 1))
  | [] => []
  | v :: vs =>
    observe (.cons true keyTaps) (bobMsg true) :: encodeView v :: encodeHist keyTaps vs

private theorem seen_trOf {K : Type} (hash : K → BitVec (g + w) → BitVec w)
    (keyTaps : Tape Bool (m+1)) (k : K) :
    ∀ {r : Nat} (cs : Tape (Coin g w m) r) (pad : BitVec w) (acc : List (Msg g w m))
      (hacc : List (View (g + w) m w)),
      seen (.cons true keyTaps) acc = encodeHist keyTaps hacc →
        seen (.cons true keyTaps) (trOf (hash k) pad cs acc) =
          encodeHist keyTaps (histOf hash keyTaps k pad cs hacc)
  | _, .nil, _, _, _, hyp => hyp
  | _, .cons c cs, pad, acc, hacc, hyp => by
    show seen (.cons true keyTaps)
        (trOf (hash k) (padOf c.1) cs (bobMsg true :: aliceMsg (hash k) pad c :: acc)) =
      encodeHist keyTaps (histOf hash keyTaps k (padOf c.1) cs
        ((observe keyTaps (split c.1 c.2), tag (hash k) pad c.1, true) :: hacc))
    apply seen_trOf hash keyTaps k cs
    show observe (.cons true keyTaps) (bobMsg true) ::
        observe (.cons true keyTaps) (aliceMsg (hash k) pad c) ::
          seen (.cons true keyTaps) acc = _
    rw [hyp]
    rfl

end Protocol


/-! ## The count of the experiment -/

section Count

variable {g w m sk : Nat}

private theorem experiment_eq {A B Msg : Type} {s n : Nat}
    (P : BitVec s → KeyProtocol A B Msg (BitVec n))
    (seeds : List (BitVec s)) (as : List A) (bs : List B) :
    experiment P seeds as bs = seeds.flatMap (fun z => as.flatMap (fun a => bs.map (fun b =>
      (⟨(P z).tr a b, (P z).keyA a ((P z).tr a b), (P z).keyB b ((P z).tr a b)⟩ :
        Outcome Msg n)))) :=
  rfl

/-- Concatenation of the outputs is one-to-one: the sum over tapes of `r` strings of `g` bits
equals the sum over strings of `g · r` bits. -/
theorem mass_pack : ∀ (r : Nat) (G : BitVec (g * r) → Nat),
    mass (tapes (words g) r) (fun us => G (packList r (toList us))) = mass (words (g * r)) G
  | 0, G => by
    rw [mass_tapes_zero]
    show G 0 = mass (words 0) G
    rfl
  | r+1, G => by
    rw [mass_tapes]
    have inner : ∀ x : BitVec g,
        mass (tapes (words g) r) (fun us => G (packList (r+1) (toList (Tape.cons x us)))) =
          mass (words (g * r)) (fun o => G (joinKey o x)) :=
      fun x => mass_pack r (fun o => G (joinKey o x))
    rw [mass_congr _ inner, mass_swap]
    exact (mass_split (g := g * r) (w := g) G).symm

private theorem outcome_keyB (hash : BitVec sk → BitVec (g + w) → BitVec w) (r : Nat)
    (z : BitVec (sk + w)) (cs : Tape (Coin g w m) r) :
    (sessionProtocol (m := m) hash r z).keyB () ((sessionProtocol (m := m) hash r z).tr cs ()) =
      packList r (outsOf cs []) := by
  show packList r (bobOuts ((sessionProtocol (m := m) hash r z).tr cs ())) = _
  rw [session_transcript, bobOuts_trOf]
  rfl

/-- A sum over the outcomes of the session experiment is a sum over the hash key, the initial
mask and Alice's randomness. In each outcome the transcript equals `trOf`, and the parties'
keys coincide. -/
private theorem mass_experiment (hash : BitVec sk → BitVec (g + w) → BitVec w) (r : Nat)
    (F : Outcome (Msg g w m) (g * r) → Nat) :
    mass (sessionExperiment hash m r) F =
      mass (words sk) (fun kb => mass (words w) (fun pad =>
        mass (tapes (coins g w m) r) (fun cs =>
          F ⟨trOf (hash kb) pad cs [], packList r (outsOf cs []), packList r (outsOf cs [])⟩))) := by
  unfold sessionExperiment
  rw [experiment_eq, mass_flatMap, mass_split]
  apply mass_congr
  intro kb
  apply mass_congr
  intro pad
  rw [mass_flatMap]
  apply mass_congr
  intro cs
  rw [mass_map, mass_cons, mass_nil, Nat.add_zero, outcome_keyB, session_transcript,
    outOf_joinKey, padOf_joinKey]
  rfl

/-- The number of outcomes of the experiment. -/
theorem session_length (hash : BitVec sk → BitVec (g + w) → BitVec w) (m r : Nat) :
    (sessionExperiment hash m r).length = 2^(sk + w) * (roundSize (g + w) m)^r := by
  have h := mass_experiment (m := m) hash r (fun _ => 1)
  rw [mass_const, mass_const, mass_const, mass_const, WC.words_length, WC.words_length,
    WC.tapes_length, coins_length, Nat.mul_one, Nat.mul_one] at h
  rw [h, Nat.pow_add, Nat.mul_assoc]

/-- The experiment is not empty. -/
theorem session_nonempty (hash : BitVec sk → BitVec (g + w) → BitVec w) (m r : Nat) :
    0 < (sessionExperiment hash m r).length := by
  rw [session_length]
  exact Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))))

/-- Correctness of the session as a protocol: with a reading adversary the parties' keys
coincide in all outcomes of the experiment. Nothing is required of the hash. -/
theorem session_agrees (hash : BitVec sk → BitVec (g + w) → BitVec w) (m r : Nat) :
    agreementCount (sessionExperiment hash m r) = (sessionExperiment hash m r).length := by
  have h1 : agreementCount (sessionExperiment hash m r) =
      mass (sessionExperiment hash m r)
        (fun o => if decide (o.aliceKey = o.bobKey) then 1 else 0) := countP_eq_mass _ _
  have h2 : (sessionExperiment hash m r).length =
      mass (sessionExperiment hash m r) (fun _ => 1) := by
    rw [mass_const, Nat.mul_one]
  rw [h1, h2, mass_experiment, mass_experiment]
  apply mass_congr
  intro kb
  apply mass_congr
  intro pad
  apply mass_congr
  intro cs
  simp

/-- The real count of the experiment through the adversary's eyes equals the count
`KeyGrowth.realW` for a reading adversary: the open channel with the tags and answers is always
visible, the key channels are visible according to `keyTaps`. -/
theorem session_real_count (hash : BitVec sk → BitVec (g + w) → BitVec w) (r : Nat)
    (keyTaps : Tape Bool (m+1))
    (T : List (Tape (Option (BitVec (g + w))) ((m + 1) + 1)) → BitVec (g * r) → Bool) :
    realCount (seenOutcomes (.cons true keyTaps) (sessionExperiment hash m r)) T =
      mass (words sk) (fun kb => mass (words w) (fun pad =>
        realW hash (fun hist outs => T (encodeHist keyTaps hist) (packList r outs))
          (passivePlan (g + w) w keyTaps r) [] [] kb pad pad)) := by
  have e : realCount (seenOutcomes (.cons true keyTaps) (sessionExperiment hash m r)) T =
      mass (sessionExperiment hash m r)
        (fun o => if T (seen (.cons true keyTaps) o.transcript) o.bobKey then 1 else 0) := by
    unfold realCount seenOutcomes
    rw [List.countP_map, countP_eq_mass]
    rfl
  rw [e, mass_experiment]
  apply mass_congr
  intro kb
  apply mass_congr
  intro pad
  rw [realW_passive]
  apply mass_congr
  intro cs
  have s := seen_trOf hash keyTaps kb cs pad [] [] rfl
  show (if T (seen (.cons true keyTaps) (trOf (hash kb) pad cs []))
    (packList r (outsOf cs [])) then 1 else 0) = _
  rw [s]

/-- The ideal count of the experiment through the adversary's eyes equals the count
`KeyGrowth.idealW`. -/
theorem session_ideal_count (hash : BitVec sk → BitVec (g + w) → BitVec w) (r : Nat)
    (keyTaps : Tape Bool (m+1))
    (T : List (Tape (Option (BitVec (g + w))) ((m + 1) + 1)) → BitVec (g * r) → Bool) :
    idealCount (seenOutcomes (.cons true keyTaps) (sessionExperiment hash m r)) T =
      mass (words sk) (fun kb => mass (words w) (fun pad =>
        idealW hash (fun hist outs => T (encodeHist keyTaps hist) (packList r outs))
          (passivePlan (g + w) w keyTaps r) [] [] kb pad pad)) := by
  have e : idealCount (seenOutcomes (.cons true keyTaps) (sessionExperiment hash m r)) T =
      mass (sessionExperiment hash m r) (fun o => mass (words (g * r))
        (fun κ => if T (seen (.cons true keyTaps) o.transcript) κ then 1 else 0)) := by
    unfold idealCount seenOutcomes
    rw [List.map_map]
    show mass (sessionExperiment hash m r) _ = _
    apply mass_congr
    intro o
    exact countP_eq_mass _ _
  rw [e, mass_experiment]
  apply mass_congr
  intro kb
  apply mass_congr
  intro pad
  rw [idealW_passive]
  apply mass_congr
  intro cs
  have s := seen_trOf hash keyTaps kb cs pad [] [] rfl
  show mass (words (g * r)) (fun κ =>
    if T (seen (.cons true keyTaps) (trOf (hash kb) pad cs [])) κ then 1 else 0) = _
  rw [s, ← mass_pack r (fun κ =>
    if T (encodeHist keyTaps (histOf hash keyTaps kb pad cs [])) κ then 1 else 0)]
  apply mass_congr
  intro us
  rw [List.append_nil]

end Count

/-! ## Pairing -/

section Pair

variable {g w sk : Nat}

/-- Key growth under incomplete observation, in the manner of `PublicKeyGrowth.SecretWithin`.
The adversary reads the open channel with the tags and Bob's answers and at most `m` out of
`m + 1` key channels, the same in all rounds. Then the key of `g · r` bits is perfectly secret
relative to the visible part of the transcript for any number of rounds `r`, however short the
shared secret is. The hash is arbitrary; it is only required that the initial mask be uniform.
The adversary is passive. -/
theorem closed_channel_session_secret (hash : BitVec sk → BitVec (g + w) → BitVec w)
    {m : Nat} (r : Nat) (keyTaps : Tape Bool (m+1)) (closed : tapped keyTaps ≤ m) :
    SecretWithin (seenOutcomes (.cons true keyTaps) (sessionExperiment hash m r)) 0 1 := by
  refine ⟨Nat.one_pos, fun T => ?_⟩
  rw [session_real_count, session_ideal_count, Nat.one_mul, Nat.one_mul, Nat.zero_mul,
    Nat.add_zero]
  apply Nat.le_of_eq
  rw [← mass_scale_left]
  apply mass_congr
  intro kb
  rw [Nat.pow_mul]
  exact passive_session_perfect_secrecy hash keyTaps closed _ kb r [] []

/-- The same session with all channels accessible falls under `approximate_bound`. If a
passive adversary reads all `m + 2` channels and the key is secret with tolerance `e/q`
relative to the transcript, then `1 ≤ 2^(sk+w) / 2^(g·r) + e/q`: the probability of agreement
for the session equals one, so the secrecy tolerance is at least `1 − 2^(sk+w) / 2^(g·r)`.
A reduction to `Necessity.all_tapped_approximate_bound`. -/
theorem all_tapped_session_bound (hash : BitVec sk → BitVec (g + w) → BitVec w) {m : Nat}
    (r : Nat) (taps : Tape Bool ((m + 1) + 1)) (all : tapped taps = (m + 1) + 1) (e q : Nat)
    (secure : SecretWithin (seenOutcomes taps (sessionExperiment hash m r)) e q) :
    q * 2^(g * r) ≤ q * 2^(sk + w) + e * 2^(g * r) := by
  have h := all_tapped_approximate_bound (sessionProtocol (m := m) hash r) taps all
    (words (sk + w)) (tapes (coins g w m) r) [()] secure
  have ag : agreementCount (experiment (sessionProtocol (m := m) hash r) (words (sk + w))
      (tapes (coins g w m) r) [()]) =
      (experiment (sessionProtocol (m := m) hash r) (words (sk + w))
        (tapes (coins g w m) r) [()]).length := session_agrees hash m r
  have pos : 0 < (experiment (sessionProtocol (m := m) hash r) (words (sk + w))
      (tapes (coins g w m) r) [()]).length := session_nonempty hash m r
  dsimp only at h
  rw [ag] at h
  generalize (experiment (sessionProtocol (m := m) hash r) (words (sk + w))
    (tapes (coins g w m) r) [()]).length = len at h pos
  apply Nat.le_of_mul_le_mul_right _ pos
  have e1 : q * 2^(g * r) * len = q * (2^(g * r) * len) := Nat.mul_assoc _ _ _
  have e2 : (q * 2^(sk + w) + e * 2^(g * r)) * len =
      q * (len * 2^(sk + w)) + e * (2^(g * r) * len) := by
    rw [Nat.add_mul]
    ac_rfl
  rw [e1, e2]
  exact h

/-- With all channels accessible, a key longer than the shared secret is never secret: if
`sk + w < g · r` and the key is secret with tolerance `e/q`, then `q ≤ 2e`, that is, the
tolerance is at least `1/2`. -/
theorem all_tapped_session_leaks (hash : BitVec sk → BitVec (g + w) → BitVec w) {m : Nat}
    (r : Nat) (taps : Tape Bool ((m + 1) + 1)) (all : tapped taps = (m + 1) + 1) (e q : Nat)
    (longer : sk + w < g * r)
    (secure : SecretWithin (seenOutcomes taps (sessionExperiment hash m r)) e q) :
    q ≤ 2 * e := by
  have b := all_tapped_session_bound hash r taps all e q secure
  have p : 2 * 2^(sk + w) ≤ 2^(g * r) := by
    have step : 2^(sk + w + 1) ≤ 2^(g * r) := Nat.pow_le_pow_right (by decide) longer
    rw [Nat.pow_succ] at step
    omega
  have h1 : 2 * (q * 2^(sk + w)) ≤ q * 2^(g * r) := by
    have := Nat.mul_le_mul_left q p
    have e3 : q * (2 * 2^(sk + w)) = 2 * (q * 2^(sk + w)) := by ac_rfl
    rw [e3] at this
    exact this
  have h2 : q * 2^(g * r) ≤ 2 * e * 2^(g * r) := by
    have e4 : 2 * e * 2^(g * r) = 2 * (e * 2^(g * r)) := Nat.mul_assoc _ _ _
    rw [e4]
    omega
  exact Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos _)

/-- Pairing of key growth and the limits of a public channel (T6). One and the same protocol,
a session of `r` rounds written as a public discussion protocol over `m + 2` channels, and one
and the same experiment; the shared secret is `sk + w` bits, the key is `g · r` bits. The
adversary is passive.

1. The experiment is not empty, and the parties' keys coincide in all outcomes.
2. If at least one key channel is closed, the key is perfectly secret relative to the visible
   part of the transcript for any `r`: the key grows without limit.
3. If all channels are accessible, `approximate_bound` applies: secrecy with tolerance `e/q`
   requires `1 ≤ 2^(sk+w) / 2^(g·r) + e/q`.
4. If all channels are accessible, perfect secrecy is possible only for `g · r ≤ sk + w`:
   the key is no longer than the shared secret.

The statements about secrecy are written in one manner, through `PublicKeyGrowth.SecretWithin`
and `Necessity.seenOutcomes`; only the set of accessible channels differs. -/
theorem growth_pairing (hash : BitVec sk → BitVec (g + w) → BitVec w) (m r : Nat) :
    0 < (sessionExperiment hash m r).length ∧
    agreementCount (sessionExperiment hash m r) = (sessionExperiment hash m r).length ∧
    (∀ keyTaps : Tape Bool (m+1), tapped keyTaps ≤ m →
      SecretWithin (seenOutcomes (.cons true keyTaps) (sessionExperiment hash m r)) 0 1) ∧
    (∀ taps : Tape Bool ((m + 1) + 1), tapped taps = (m + 1) + 1 → ∀ e q : Nat,
      SecretWithin (seenOutcomes taps (sessionExperiment hash m r)) e q →
        q * 2^(g * r) ≤ q * 2^(sk + w) + e * 2^(g * r)) ∧
    (∀ taps : Tape Bool ((m + 1) + 1), tapped taps = (m + 1) + 1 →
      SecretWithin (seenOutcomes taps (sessionExperiment hash m r)) 0 1 → g * r ≤ sk + w) :=
  ⟨session_nonempty hash m r, session_agrees hash m r,
    fun keyTaps closed => closed_channel_session_secret hash r keyTaps closed,
    fun taps all e q secure => all_tapped_session_bound hash r taps all e q secure,
    fun taps all secure =>
      all_tapped_cannot_grow (sessionProtocol (m := m) hash r) taps all (words (sk + w))
        (tapes (coins g w m) r) [()] (session_nonempty hash m r) (session_agrees hash m r)
        secure⟩

end Pair


end Pairing
