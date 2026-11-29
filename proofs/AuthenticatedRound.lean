import Multipath
import Counting

set_option autoImplicit false

/-!
# A round with authentication under an active adversary

Alice chooses a key of length `L`, splits it into `m + 1` packets as in `Multipath.lean`, and
adds the tag `hash k key ⊕ pad`. The hash key `k` and the tag mask `pad` are the parties' shared
secret. Bob assembles the key from the packets that arrived, checks the tag that arrived, and
replies openly "accepted" or "rejected".

## What is proved

* `honest_round`: correctness: without interference Bob obtains Alice's key and accepts it.
* `forgery_bound`: authenticity (T5 for one round): Bob accepts a foreign key in at most the
  fraction `1 / 2^w` of the outcomes. A reduction to `WC.adaptive_bound`.
* `round_secrecy`: secrecy with a tolerance: given the packets of the available channels, the
  tag and Bob's reply, Alice's key is distinguishable from an independent one by no more than
  `2 / 2^L`.
* `shift_only_perfect_secrecy`: if the closed channels are only shifted, not replaced, secrecy
  is perfect; `passive_round_perfect_secrecy`: the same for a reading adversary.
* `round_refresh`: state refresh: after a round the hash key, Alice's key and the key accepted by
  Bob together are indistinguishable from fresh and agreed ones, with tolerance
  `2 / 2^L + 2 / 2^w`. This is the induction step for key growth.
* `matrix_round_guarantees`: the same for the matrix hash, with the amount of shared secret.

## Assumptions

What is assumed and where it is recorded:
* A3, shared secret. The hash key and the tag mask are enumerated over the lists `keys` and
  `words w`, each variant once: they are uniform, independent of each other, of the key and of
  the masks, and unknown to the adversary. The mask is used in one round. The hash family is
  required to satisfy `ExactXU`; the matrix hash satisfies this condition (`matrix_exact_xu`).
* A2, private randomness. Alice's key and masks are enumerated over `words L` and
  `tapes (words L) m`.
* A1, incomplete observation. The condition `tapped A.taps ≤ m` appears only in
  `round_secrecy`. Authenticity does not require it.
* The adversary (`Attack`) reads the channels in `taps` and sees the tag. From what it saw it
  chooses, for every channel, an edit `Edit`, a shift or a replacement of the whole packet, and
  the tag that will reach Bob. Then it sees Bob's reply. The strategy is deterministic: a
  randomized strategy is a mixture of deterministic ones, and the bounds hold for each of them.
  The adversary is computationally unbounded.

## What is not here

Partial replacement of a closed packet: `partial_overwrite_reveals_bit` shows that with it Bob's
reply reveals a bit of the key. Choosing channels in the course of a round. Several rounds with
one hash key and a mask taken from the previous key: this is stage M4. Replacement of Bob's reply
on its way to Alice: in a single round the reply is only observed.
-/

namespace AuthRound

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped)
open Counting

/-! ## A hash with an exact distribution of differences -/

/-- An exact XOR-universal family of hashes. There are `share * 2^w` keys in total, and for any
two distinct messages each XOR-difference of the hashes is attained on exactly `share` keys. With
a uniform key the difference of the hashes of two distinct messages is uniform. -/
def ExactXU {K M : Type} {w : Nat} (keys : List K) (hash : K → M → BitVec w) (share : Nat) :
    Prop :=
  keys.length = share * 2^w ∧ ∀ m x, x ≠ m → ∀ delta, WC.diffCount keys hash m x delta = share

/-- The bits of a string, most significant first. -/
def bits : {n : Nat} → BitVec n → Tape Bool n
  | 0, _ => .nil
  | n+1, x => .cons x.msb (bits (x.setWidth n))

/-- Different strings have different bit sets. -/
theorem bits_injective : ∀ {n : Nat} (x y : BitVec n), bits x = bits y → x = y
  | 0, x, y, _ => by rw [BitVec.eq_nil x, BitVec.eq_nil y]
  | n+1, x, y, h => by
    simp only [bits, WC.Tape.cons.injEq] at h
    have tail := bits_injective _ _ h.2
    calc x = BitVec.cons x.msb (x.setWidth n) := (BitVec.cons_msb_setWidth x).symm
      _ = BitVec.cons y.msb (y.setWidth n) := by rw [h.1, tail]
      _ = y := BitVec.cons_msb_setWidth y

/-- The matrix hash from `WegmanCarter.lean`, applied to the bits of a string. -/
def bitHash {w n : Nat} (k : Tape (BitVec w) n) (x : BitVec n) : BitVec w :=
  WC.matrixHash k (bits x)

/-- The matrix hash on strings of `d + 1` bits is an exact XOR-universal family: there are
`(2^w)^(d+1)` keys, and each difference is attained on `(2^w)^d` of them. -/
theorem matrix_exact_xu (w d : Nat) :
    ExactXU (WC.matrixKeys w (d+1)) (bitHash (w := w) (n := d+1)) ((2^w)^d) := by
  constructor
  · rw [WC.tapes_length, WC.words_length, Nat.pow_succ]
  · intro m x ne delta
    exact WC.matrix_diff_exact (bits m) (bits x) (fun h => ne (bits_injective x m h)) delta

/-! ## A round under an active adversary -/

/-- An edit of the packet in one channel that does not need to know its content: an XOR-shift by
a chosen difference or replacement of the whole packet. `shift 0` leaves the packet as it is.
A partial replacement, in which some bits are overwritten and the others are kept, is not
included. -/
inductive Edit (L : Nat) where
  | shift (delta : BitVec L)
  | overwrite (value : BitVec L)

/-- The packet after the edit. -/
def Edit.apply {L : Nat} : Edit L → BitVec L → BitVec L
  | .shift delta, packet => packet ^^^ delta
  | .overwrite value, _ => value

/-- Edits per channel: each packet gets its own edit. -/
def deliver {L : Nat} : {n : Nat} → Tape (Edit L) n → Tape (BitVec L) n → Tape (BitVec L) n
  | _, .nil, .nil => .nil
  | _, .cons e es, .cons p ps => .cons (e.apply p) (deliver es ps)

/-- The strategy of an active adversary in one round. It reads the channels in `taps`, sees the
honest tag, and from what it saw chooses an edit for each channel and the tag that will reach
Bob. -/
structure Attack (L m w : Nat) where
  taps : Tape Bool (m+1)
  act : Tape (Option (BitVec L)) (m+1) → BitVec w → Tape (Edit L) (m+1) × BitVec w

/-- The set of edits that changes nothing. -/
def untouched (L : Nat) : (n : Nat) → Tape (Edit L) n
  | 0 => .nil
  | n+1 => .cons (.shift 0) (untouched L n)

/-- An adversary that only reads: the packets and the tag arrive unchanged. -/
def Attack.passive {L m w : Nat} (taps : Tape Bool (m+1)) : Attack L m w :=
  ⟨taps, fun _ t => (untouched L (m+1), t)⟩

section Round

variable {K : Type} {L m w : Nat}

/-- What reaches Bob: the packets after the edits and the tag after replacement. -/
def received (hash : K → BitVec L → BitVec w) (A : Attack L m w) (k : K) (pad : BitVec w)
    (key : BitVec L) (masks : Tape (BitVec L) m) : Tape (BitVec L) (m+1) × BitVec w :=
  ((deliver (A.act (observe A.taps (split key masks)) (tag (hash k) pad key)).1
      (split key masks)),
    (A.act (observe A.taps (split key masks)) (tag (hash k) pad key)).2)

/-- The key that Bob assembles. -/
def bobKey (hash : K → BitVec L → BitVec w) (A : Attack L m w) (k : K) (pad : BitVec w)
    (key : BitVec L) (masks : Tape (BitVec L) m) : BitVec L :=
  combine (received hash A k pad key masks).1

/-- Bob's reply: the tag that arrived matches the tag of the assembled key. -/
def accepted (hash : K → BitVec L → BitVec w) (A : Attack L m w) (k : K) (pad : BitVec w)
    (key : BitVec L) (masks : Tape (BitVec L) m) : Bool :=
  decide (tag (hash k) pad (bobKey hash A k pad key masks) = (received hash A k pad key masks).2)

/-- Everything the adversary sees in a round: the packets of the available channels, the honest
tag, Bob's reply. -/
def view (hash : K → BitVec L → BitVec w) (A : Attack L m w) (k : K) (pad : BitVec w)
    (key : BitVec L) (masks : Tape (BitVec L) m) :
    Tape (Option (BitVec L)) (m+1) × BitVec w × Bool :=
  (observe A.taps (split key masks), tag (hash k) pad key, accepted hash A k pad key masks)

/-- The number of pairs (hash key, tag mask) for which Bob accepts a key different from Alice's. -/
def forgeries (keys : List K) (hash : K → BitVec L → BitVec w) (A : Attack L m w)
    (key : BitVec L) (masks : Tape (BitVec L) m) : Nat :=
  mass keys fun k => mass (words w) fun pad =>
    if accepted hash A k pad key masks = true ∧ bobKey hash A k pad key masks ≠ key then 1 else 0

/-- The number of outcomes of the round on which the check `test` fires on Alice's real key. An
outcome is a key, masks, a hash key and a tag mask; all are chosen uniformly and independently. -/
def realHits (keys : List K) (hash : K → BitVec L → BitVec w) (A : Attack L m w)
    (test : Tape (Option (BitVec L)) (m+1) × BitVec w × Bool → BitVec L → Bool) : Nat :=
  mass (words L) fun key => mass (tapes (words L) m) fun masks =>
    mass keys fun k => mass (words w) fun pad =>
      if test (view hash A k pad key masks) key then 1 else 0

/-- The same for a key that does not depend on the observation: in each outcome all keys are
enumerated. -/
def idealHits (keys : List K) (hash : K → BitVec L → BitVec w) (A : Attack L m w)
    (test : Tape (Option (BitVec L)) (m+1) × BitVec w × Bool → BitVec L → Bool) : Nat :=
  mass (words L) fun key => mass (tapes (words L) m) fun masks =>
    mass keys fun k => mass (words w) fun pad =>
      (words L).countP (test (view hash A k pad key masks))

/-- The number of outcomes of the round. -/
def outcomes (keys : List K) (L m w : Nat) : Nat := 2^L * (2^L)^m * keys.length * 2^w

end Round

/-! ## Correctness -/

private theorem deliver_untouched {L n : Nat} (packets : Tape (BitVec L) n) :
    deliver (untouched L n) packets = packets := by
  induction packets with
  | nil => rfl
  | cons p ps ih => simp [untouched, deliver, Edit.apply, ih]

/-- Correctness of the round. If the adversary changes nothing, Bob assembles Alice's key and
replies "accepted" for every hash key, tag mask, key and masks. Nothing is required of the
hash. -/
theorem honest_round {K : Type} {L m w : Nat} (hash : K → BitVec L → BitVec w)
    (taps : Tape Bool (m+1)) (k : K) (pad : BitVec w) (key : BitVec L)
    (masks : Tape (BitVec L) m) :
    bobKey hash (Attack.passive taps) k pad key masks = key ∧
      accepted hash (Attack.passive taps) k pad key masks = true := by
  have delivered : bobKey hash (Attack.passive taps) k pad key masks = key := by
    simp [bobKey, received, Attack.passive, deliver_untouched, Multipath.combine_split]
  refine ⟨delivered, ?_⟩
  unfold accepted
  rw [delivered]
  simp [received, Attack.passive]

/-! ## Authenticity -/

/-- The round with a fixed key and masks as a scenario from `WegmanCarter.lean`: the honest
message is Alice's key, and from the tag the adversary chooses the key that Bob will assemble and
a new tag. -/
private def asScript {L m w : Nat} (A : Attack L m w) (key : BitVec L)
    (masks : Tape (BitVec L) m) : WC.Script (BitVec L) (BitVec w) 1 :=
  .send key
    (fun t => (combine (deliver (A.act (observe A.taps (split key masks)) t).1 (split key masks)),
      (A.act (observe A.taps (split key masks)) t).2))
    (fun _ _ => .done)

private theorem run_asScript {K : Type} {L m w : Nat} (hash : K → BitVec L → BitVec w)
    (A : Attack L m w) (k : K) (pad : BitVec w) (key : BitVec L) (masks : Tape (BitVec L) m) :
    WC.run (hash k) (asScript A key masks) (.cons pad .nil) =
      (decide (bobKey hash A k pad key masks ≠ key) && accepted hash A k pad key masks) := by
  show (decide (bobKey hash A k pad key masks ≠ key) && accepted hash A k pad key masks ||
    false) = _
  rw [Bool.or_false]

/-- Authenticity of the round. The hash is an exact XOR-universal family, and the hash key and
the tag mask are uniform, independent and unknown to the adversary. Then for any key, masks and
any adversary strategy, the fraction of pairs (hash key, mask) for which Bob accepts a key
different from Alice's does not exceed `1 / 2^w`. The adversary may read any channels, including
all of them: the incomplete-observation condition is not needed here. A reduction to
`WC.adaptive_bound`. -/
theorem forgery_bound {K : Type} {L m w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) (A : Attack L m w)
    (key : BitVec L) (masks : Tape (BitVec L) m) :
    2^w * forgeries keys hash A key masks ≤ keys.length * 2^w := by
  have axu : WC.AXU keys hash share := fun m x ne delta => Nat.le_of_eq (xu.2 m x ne delta)
  have bound := WC.adaptive_bound axu (asScript A key masks) 1 (WC.within_rounds _)
  have same : forgeries keys hash A key masks = WC.winCount keys hash (asScript A key masks) := by
    unfold forgeries WC.winCount
    apply mass_congr
    intro k
    rw [WC.wins_counts_runs, mass_tapes]
    apply mass_congr
    intro pad
    rw [mass_tapes_zero, run_asScript]
    cases accepted hash A k pad key masks <;>
      by_cases ne : bobKey hash A k pad key masks = key <;> simp [ne]
  rw [same, xu.1]
  calc 2^w * WC.winCount keys hash (asScript A key masks)
      ≤ 2^w * (1 * share * (2^w)^1) := Nat.mul_le_mul_left _ bound
    _ = share * 2^w * 2^w := by rw [Nat.one_mul, Nat.pow_one, Nat.mul_comm]

/-! ## Secrecy with a tolerance: auxiliary lemmas -/

private def hd {T : Type} {n : Nat} : Tape T (n+1) → T
  | .cons x _ => x

private def tl {T : Type} {n : Nat} : Tape T (n+1) → Tape T n
  | .cons _ xs => xs

private theorem deliver_cons {L n : Nat} (es : Tape (Edit L) (n+1)) (p : BitVec L)
    (ps : Tape (BitVec L) n) :
    deliver es (.cons p ps) = .cons ((hd es).apply p) (deliver (tl es) ps) := by
  cases es with | cons e es => rfl

private theorem deliver_nil {L : Nat} (es : Tape (Edit L) 0) : deliver es .nil = .nil := by
  cases es
  rfl

private theorem split_cons {L m : Nat} (key a : BitVec L) (rest : Tape (BitVec L) m) :
    split key (.cons a rest) = .cons a (split (key ^^^ a) rest) := by
  simp [split, Multipath.snoc, combine, BitVec.xor_assoc]

private theorem split_peel {L m : Nat} (a k1 : BitVec L) (rest : Tape (BitVec L) m) :
    split (a ^^^ k1) (.cons a rest) = .cons a (split k1 rest) := by
  rw [split_cons, BitVec.xor_comm a k1, xor_cancel_right]

private theorem countP_xor {L : Nat} (a : BitVec L) (p : BitVec L → Bool) :
    (words L).countP (fun y => p (a ^^^ y)) = (words L).countP p := by
  rw [countP_eq_mass, countP_eq_mass]
  exact xor_mass a (fun y => if p y then 1 else 0)

private theorem countP_xor_right {L : Nat} (a : BitVec L) (p : BitVec L → Bool) :
    (words L).countP (fun y => p (y ^^^ a)) = (words L).countP p := by
  rw [← countP_xor a p]
  congr 1
  funext y
  rw [BitVec.xor_comm]

/-- A pointwise bound can be summed. -/
private theorem sum_bound {X : Type} (xs : List X) (c d : Nat) (F G : X → Nat)
    (h : ∀ x, c * F x ≤ G x + d) : c * mass xs F ≤ mass xs G + xs.length * d := by
  rw [← mass_scale_left, ← mass_const xs d, ← mass_add]
  exact mass_mono xs h

/-- The sum over the last of four independent choices can be taken outside. -/
private theorem pull_out {X Y Z W : Type} (xs : List X) (ys : List Y) (zs : List Z) (ts : List W)
    (G : X → Y → Z → W → Nat) :
    mass xs (fun x => mass ys (fun y => mass zs (fun z => mass ts (fun t => G x y z t)))) =
      mass ts (fun t => mass xs (fun x => mass ys (fun y => mass zs (fun z => G x y z t)))) := by
  calc mass xs (fun x => mass ys (fun y => mass zs (fun z => mass ts (fun t => G x y z t))))
      = mass xs (fun x => mass ys (fun y => mass ts (fun t => mass zs (fun z => G x y z t)))) :=
        mass_congr _ (fun x => mass_congr _ (fun y => mass_swap zs ts _))
    _ = mass xs (fun x => mass ts (fun t => mass ys (fun y => mass zs (fun z => G x y z t)))) :=
        mass_congr _ (fun x => mass_swap ys ts _)
    _ = _ := mass_swap xs ts _

/-- The sum over the key and masks: the first mask is taken outside, and the key is shifted by
it. -/
private theorem sum_peel {L m : Nat} (F : BitVec L → Tape (BitVec L) (m+1) → Nat) :
    mass (words L) (fun key => mass (tapes (words L) (m+1)) (fun masks => F key masks)) =
      mass (words L) (fun a => mass (words L) (fun k1 => mass (tapes (words L) m)
        (fun rest => F (a ^^^ k1) (.cons a rest)))) := by
  calc mass (words L) (fun key => mass (tapes (words L) (m+1)) (fun masks => F key masks))
      = mass (words L) (fun key => mass (words L) (fun a => mass (tapes (words L) m)
          (fun rest => F key (.cons a rest)))) :=
        mass_congr _ (fun key => mass_tapes _ _ _)
    _ = mass (words L) (fun a => mass (words L) (fun key => mass (tapes (words L) m)
          (fun rest => F key (.cons a rest)))) := mass_swap _ _ _
    _ = _ := mass_congr _ (fun a => (xor_mass a (fun key => mass (tapes (words L) m)
          (fun rest => F key (.cons a rest)))).symm)

/-- The same, but with the sum over the first mask kept inside. -/
private theorem sum_peel_inner {L m : Nat} (F : BitVec L → Tape (BitVec L) (m+1) → Nat) :
    mass (words L) (fun key => mass (tapes (words L) (m+1)) (fun masks => F key masks)) =
      mass (words L) (fun k1 => mass (tapes (words L) m) (fun rest => mass (words L)
        (fun a => F (a ^^^ k1) (.cons a rest)))) := by
  rw [sum_peel, mass_swap]
  exact mass_congr _ (fun k1 => mass_swap _ _ _)

/-- The number of hash keys with a given difference on two messages, including equal ones. -/
private theorem hash_count {K : Type} {L w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) (x x' : BitVec L)
    (tau : BitVec w) :
    mass keys (fun k => if hash k x ^^^ hash k x' = tau then 1 else 0) =
      if x = x' then (if tau = 0 then keys.length else 0) else share := by
  by_cases e : x = x'
  · subst e
    rw [ite_eq_left rfl]
    by_cases t : tau = 0
    · subst t
      simp [mass_const]
    · have never : ∀ k : K, (if hash k x ^^^ hash k x = tau then 1 else 0) = 0 := by
        intro k
        rw [BitVec.xor_self]
        exact ite_eq_right (fun h => t h.symm)
      rw [ite_eq_right t, mass_congr keys never, mass_const, Nat.mul_zero]
  · rw [ite_eq_right e]
    exact xu.2 x' x e tau

private theorem split_by_ok {K : Type} (keys : List K) (ok : K → Bool) (G : Bool → Nat) :
    mass keys (fun k => G (ok k)) =
      mass keys (fun k => if ok k then 1 else 0) * G true +
        mass keys (fun k => if ok k then 0 else 1) * G false := by
  rw [← mass_scale, ← mass_scale, ← mass_add]
  apply mass_congr
  intro k
  cases ok k <;> simp

private theorem ok_total {K : Type} (keys : List K) (ok : K → Bool) :
    mass keys (fun k => if ok k then 1 else 0) + mass keys (fun k => if ok k then 0 else 1) =
      keys.length := by
  rw [← mass_add]
  have one : ∀ k : K, (if ok k then 1 else 0) + (if ok k then 0 else 1) = 1 := by
    intro k
    cases ok k <;> rfl
  rw [mass_congr keys one, mass_const, Nat.mul_one]

/-- The core of the bound. Bob's reply `ok y k` depends on the key `y` and the hash key `k`. If
the number of hash keys giving "accepted" is the same for all `y` except one value `kappa`, then
any check distinguishes the real key from an independent one by no more than `2 / 2^L`. -/
private theorem one_exception {K : Type} {L : Nat} (keys : List K) (ok : BitVec L → K → Bool)
    (kappa : BitVec L) (c : Nat) (hc : c ≤ keys.length)
    (regular : ∀ y, y ≠ kappa → mass keys (fun k => if ok y k then 1 else 0) = c)
    (T : Bool → BitVec L → Bool) :
    2^L * mass (words L) (fun y => mass keys (fun k => if T (ok y k) y then 1 else 0)) ≤
      mass (words L) (fun y => mass keys (fun k => (words L).countP (T (ok y k)))) +
        2 * (2^L * keys.length) := by
  have off : ∀ y, y ≠ kappa →
      mass keys (fun k => if ok y k then 0 else 1) = keys.length - c := by
    intro y hy
    have tot := ok_total keys (ok y)
    rw [regular y hy] at tot
    omega
  have r_reg : ∀ y, y ≠ kappa →
      mass keys (fun k => if T (ok y k) y then 1 else 0) =
        c * (if T true y then 1 else 0) + (keys.length - c) * (if T false y then 1 else 0) := by
    intro y hy
    have s := split_by_ok keys (ok y) (fun b => if T b y then 1 else 0)
    rw [regular y hy, off y hy] at s
    exact s
  have i_reg : ∀ y, y ≠ kappa →
      mass keys (fun k => (words L).countP (T (ok y k))) =
        c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false) := by
    intro y hy
    have s := split_by_ok keys (ok y) (fun b => (words L).countP (T b))
    rw [regular y hy, off y hy] at s
    exact s
  have hS1 : (words L).countP (T true) ≤ 2^L := by
    have h := List.countP_le_length (p := T true) (l := words L)
    rwa [WC.words_length] at h
  have hS0 : (words L).countP (T false) ≤ 2^L := by
    have h := List.countP_le_length (p := T false) (l := words L)
    rwa [WC.words_length] at h
  have r_kappa : mass keys (fun k => if T (ok kappa k) kappa then 1 else 0) ≤ keys.length := by
    calc mass keys (fun k => if T (ok kappa k) kappa then 1 else 0)
        ≤ mass keys (fun _ => 1) := mass_mono keys (fun k => by split <;> omega)
      _ = keys.length := by rw [mass_const, Nat.mul_one]
  have hX : mass (words L) (fun y => if y = kappa then 0 else
        mass keys (fun k => if T (ok y k) y then 1 else 0)) ≤
      c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false) := by
    calc mass (words L) (fun y => if y = kappa then 0 else
            mass keys (fun k => if T (ok y k) y then 1 else 0))
        ≤ mass (words L) (fun y => c * (if T true y then 1 else 0) +
            (keys.length - c) * (if T false y then 1 else 0)) := by
          apply mass_mono
          intro y
          by_cases h : y = kappa
          · rw [ite_eq_left h]
            exact Nat.zero_le _
          · rw [ite_eq_right h, r_reg y h]
            exact Nat.le_refl _
      _ = c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false) := by
          rw [mass_add, mass_scale_left, mass_scale_left, ← countP_eq_mass, ← countP_eq_mass]
  have hY : mass (words L) (fun y => if y = kappa then 0 else
        mass keys (fun k => (words L).countP (T (ok y k)))) +
        (c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false)) =
      2^L * (c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false)) := by
    have e : (fun y => if y = kappa then 0 else
          mass keys (fun k => (words L).countP (T (ok y k)))) =
        (fun y : BitVec L => if y = kappa then 0 else
          (c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false))) := by
      funext y
      by_cases h : y = kappa
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, i_reg y h]
    have d := mass_except kappa (fun _ : BitVec L =>
      c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false))
    rw [mass_const, WC.words_length] at d
    rw [e]
    omega
  have hI0 : c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false) ≤
      2^L * keys.length := by
    have whole : c + (keys.length - c) = keys.length := by omega
    calc c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false)
        ≤ c * 2^L + (keys.length - c) * 2^L :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hS1) (Nat.mul_le_mul_left _ hS0)
      _ = 2^L * keys.length := by rw [← Nat.add_mul, whole, Nat.mul_comm]
  rw [mass_except kappa (fun y => mass keys (fun k => if T (ok y k) y then 1 else 0)),
    mass_except kappa (fun y => mass keys (fun k => (words L).countP (T (ok y k)))), Nat.mul_add]
  have h1 := Nat.mul_le_mul_left (2^L) r_kappa
  have h2 := Nat.mul_le_mul_left (2^L) hX
  omega

/-- The form of the key that Bob will assemble, as a function of the closed packet `y`: for a
shift it is `v ⊕ y`, for a replacement it is a constant. -/
private theorem head_form {L : Nat} (e : Edit L) (b c : BitVec L) :
    (∃ v, ∀ y, b ^^^ (e.apply y ^^^ c) = v ^^^ y) ∨ (∃ v, ∀ y, b ^^^ (e.apply y ^^^ c) = v) := by
  cases e with
  | shift delta =>
    refine Or.inl ⟨b ^^^ delta ^^^ c, fun y => ?_⟩
    show b ^^^ (y ^^^ delta ^^^ c) = b ^^^ delta ^^^ c ^^^ y
    ac_rfl
  | overwrite value => exact Or.inr ⟨b ^^^ (value ^^^ c), fun _ => rfl⟩

/-- The contribution of one closed channel when everything else is fixed. Alice's key is
`u ⊕ y`, Bob's key is `g y`, where `y` is the closed packet, uniform and independent of the hash
key. -/
private theorem closed_channel_bound {K : Type} {L w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share)
    (u : BitVec L) (g : BitVec L → BitVec L) (tau : BitVec w)
    (form : (∃ v, ∀ y, g y = v ^^^ y) ∨ (∃ v, ∀ y, g y = v))
    (T : Bool → BitVec L → Bool) :
    2^L * mass (words L) (fun y => mass keys (fun k =>
        if T (decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) y then 1 else 0)) ≤
      mass (words L) (fun y => mass keys (fun k =>
        (words L).countP (T (decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau))))) +
        2 * (2^L * keys.length) := by
  have share_le : share ≤ keys.length := by
    rw [xu.1]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos w)
  have count : ∀ y, mass keys (fun k =>
        if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then 1 else 0) =
      if g y = u ^^^ y then (if tau = 0 then keys.length else 0) else share := by
    intro y
    simpa only [decide_eq_true_eq] using hash_count xu (g y) (u ^^^ y) tau
  rcases form with ⟨v, hv⟩ | ⟨v, hv⟩
  · -- shift: whether the parties' keys coincide does not depend on `y`
    have same : ∀ y, (v ^^^ y = u ^^^ y) ↔ v = u := by
      intro y
      constructor
      · intro h
        have h' := congrArg (· ^^^ y) h
        simpa only [xor_cancel_right] using h'
      · intro h
        rw [h]
    refine one_exception keys (fun y k => decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) 0
      (if v = u then (if tau = 0 then keys.length else 0) else share) ?_ (fun y _ => ?_) T
    · by_cases e : v = u
      · rw [ite_eq_left e]
        by_cases t : tau = 0
        · rw [ite_eq_left t]
          exact Nat.le_refl _
        · rw [ite_eq_right t]
          exact Nat.zero_le _
      · rw [ite_eq_right e]
        exact share_le
    · show mass keys (fun k =>
        if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then 1 else 0) = _
      rw [count y, hv y]
      by_cases e : v = u
      · rw [ite_eq_left e, ite_eq_left ((same y).mpr e)]
      · rw [ite_eq_right e, ite_eq_right (fun h => e ((same y).mp h))]
  · -- replacement: the parties' keys coincide for a single value of `y`
    refine one_exception keys (fun y k => decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau))
      (u ^^^ v) share share_le (fun y ne => ?_) T
    show mass keys (fun k =>
      if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then 1 else 0) = _
    have differ : ¬(v = u ^^^ y) := fun h => ne (by rw [h, xor_cancel_left])
    rw [count y, hv y, ite_eq_right differ]

/-- A generalized reply of Bob for induction over channels. Alice's key is `alpha ⊕ key`, Bob's
key is `beta ⊕` the assembly of the packets after the edits. The edits, `beta` and the threshold
`tau` depend only on the visible part of the packets. -/
private def gOk {K : Type} {L w m : Nat} (hash : K → BitVec L → BitVec w)
    (taps : Tape Bool (m+1))
    (edits : Tape (Option (BitVec L)) (m+1) → Tape (Edit L) (m+1))
    (beta : Tape (Option (BitVec L)) (m+1) → BitVec L)
    (tau : Tape (Option (BitVec L)) (m+1) → BitVec w) (alpha : BitVec L)
    (k : K) (key : BitVec L) (masks : Tape (BitVec L) m) : Bool :=
  decide (hash k (beta (observe taps (split key masks)) ^^^
      combine (deliver (edits (observe taps (split key masks))) (split key masks))) ^^^
    hash k (alpha ^^^ key) = tau (observe taps (split key masks)))

private theorem observe_peel {L m : Nat} (tap : Bool) (taps : Tape Bool (m+1)) (a k1 : BitVec L)
    (rest : Tape (BitVec L) m) :
    observe (.cons tap taps) (split (a ^^^ k1) (.cons a rest)) =
      .cons (if tap then some a else none) (observe taps (split k1 rest)) := by
  rw [split_peel]
  rfl

private theorem gOk_peel {K : Type} {L w m : Nat} (hash : K → BitVec L → BitVec w) (tap : Bool)
    (taps : Tape Bool (m+1))
    (edits : Tape (Option (BitVec L)) (m+1+1) → Tape (Edit L) (m+1+1))
    (beta : Tape (Option (BitVec L)) (m+1+1) → BitVec L)
    (tau : Tape (Option (BitVec L)) (m+1+1) → BitVec w) (alpha : BitVec L)
    (k : K) (a k1 : BitVec L) (rest : Tape (BitVec L) m) :
    gOk hash (.cons tap taps) edits beta tau alpha k (a ^^^ k1) (.cons a rest) =
      decide (hash k
          (beta (.cons (if tap then some a else none) (observe taps (split k1 rest))) ^^^
            ((hd (edits (.cons (if tap then some a else none)
                (observe taps (split k1 rest))))).apply a ^^^
              combine (deliver (tl (edits (.cons (if tap then some a else none)
                (observe taps (split k1 rest))))) (split k1 rest)))) ^^^
        hash k (alpha ^^^ (a ^^^ k1)) =
        tau (.cons (if tap then some a else none) (observe taps (split k1 rest)))) := by
  unfold gOk
  rw [observe_peel, split_peel, deliver_cons]
  rfl

/-- A bound for the generalized round by induction on the number of channels. Open channels are
peeled off one at a time; at the first closed channel `closed_channel_bound` is applied. -/
private theorem gen_bound {K : Type} {L w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) :
    ∀ (m : Nat) (taps : Tape Bool (m+1)), tapped taps ≤ m →
    ∀ (edits : Tape (Option (BitVec L)) (m+1) → Tape (Edit L) (m+1))
      (beta : Tape (Option (BitVec L)) (m+1) → BitVec L)
      (tau : Tape (Option (BitVec L)) (m+1) → BitVec w) (alpha : BitVec L)
      (T : Tape (Option (BitVec L)) (m+1) → Bool → BitVec L → Bool),
    2^L * mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
        if T (observe taps (split key masks)) (gOk hash taps edits beta tau alpha k key masks) key
          then 1 else 0))) ≤
      mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
        (words L).countP (T (observe taps (split key masks))
          (gOk hash taps edits beta tau alpha k key masks))))) +
        2 * (2^L * (2^L)^m * keys.length) := by
  intro m
  induction m with
  | zero =>
    intro taps closed edits beta tau alpha T
    cases taps with | cons tap none =>
    cases none
    have tap_closed : tap = false := by
      cases tap
      · rfl
      · simp [tapped] at closed
    subst tap_closed
    -- the only channel is closed, there are no masks
    have single : ∀ key : BitVec L,
        split key (Tape.nil : Tape (BitVec L) 0) = .cons key .nil := by
      intro key
      simp [split, Multipath.snoc, combine]
    have seen : ∀ key : BitVec L,
        observe (Tape.cons false Tape.nil) (split key (Tape.nil : Tape (BitVec L) 0)) =
          .cons none .nil := by
      intro key
      rw [single]
      rfl
    have answer : ∀ (k : K) (key : BitVec L),
        gOk hash (Tape.cons false Tape.nil) edits beta tau alpha k key Tape.nil =
          decide (hash k (beta (.cons none .nil) ^^^
              ((hd (edits (.cons none .nil))).apply key ^^^ 0)) ^^^
            hash k (alpha ^^^ key) = tau (.cons none .nil)) := by
      intro k key
      unfold gOk
      rw [seen, single, deliver_cons, deliver_nil]
      rfl
    simp only [mass_tapes_zero, seen, answer]
    have main := closed_channel_bound xu alpha
      (fun y => beta (.cons none .nil) ^^^ ((hd (edits (.cons none .nil))).apply y ^^^ 0))
      (tau (.cons none .nil)) (head_form _ _ _) (T (.cons none .nil))
    simpa using main
  | succ m ih =>
    intro taps closed edits beta tau alpha T
    cases taps with | cons tap taps' =>
    cases tap
    · -- the first channel is closed: its packet plays the role of `y` in `closed_channel_bound`
      rw [sum_peel_inner, sum_peel_inner]
      have each : ∀ (k1 : BitVec L) (rest : Tape (BitVec L) m),
          2^L * mass (words L) (fun a => mass keys (fun k =>
            if T (observe (Tape.cons false taps') (split (a ^^^ k1) (.cons a rest)))
              (gOk hash (Tape.cons false taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest))
              (a ^^^ k1) then 1 else 0)) ≤
          mass (words L) (fun a => mass keys (fun k =>
            (words L).countP (T (observe (Tape.cons false taps') (split (a ^^^ k1) (.cons a rest)))
              (gOk hash (Tape.cons false taps') edits beta tau alpha k (a ^^^ k1)
                (.cons a rest))))) +
          2 * (2^L * keys.length) := by
        intro k1 rest
        have see : ∀ a : BitVec L,
            observe (Tape.cons false taps') (split (a ^^^ k1) (.cons a rest)) =
              .cons none (observe taps' (split k1 rest)) :=
          fun a => observe_peel false taps' a k1 rest
        have ans : ∀ (k : K) (a : BitVec L),
            gOk hash (Tape.cons false taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest) =
              decide (hash k (beta (.cons none (observe taps' (split k1 rest))) ^^^
                  ((hd (edits (.cons none (observe taps' (split k1 rest))))).apply a ^^^
                    combine (deliver (tl (edits (.cons none (observe taps' (split k1 rest)))))
                      (split k1 rest)))) ^^^
                hash k ((alpha ^^^ k1) ^^^ a) =
                tau (.cons none (observe taps' (split k1 rest)))) := by
          intro k a
          have e : alpha ^^^ (a ^^^ k1) = (alpha ^^^ k1) ^^^ a := by ac_rfl
          rw [gOk_peel, e]
          rfl
        simp only [see, ans]
        generalize (Tape.cons none (observe taps' (split k1 rest)) :
          Tape (Option (BitVec L)) (m+1+1)) = s
        generalize combine (deliver (tl (edits s)) (split k1 rest)) = c
        have main := closed_channel_bound xu (alpha ^^^ k1)
          (fun y => beta s ^^^ ((hd (edits s)).apply y ^^^ c)) (tau s) (head_form _ _ _)
          (fun b y => T s b (y ^^^ k1))
        have cx : ∀ b : Bool,
            (words L).countP (fun y => T s b (y ^^^ k1)) = (words L).countP (T s b) :=
          fun b => countP_xor_right k1 (T s b)
        simp only [cx] at main
        exact main
      have outer := sum_bound (words L) (2^L) _ _ _
        (fun k1 => sum_bound (tapes (words L) m) (2^L) _ _ _ (fun rest => each k1 rest))
      have size : (words L).length * ((tapes (words L) m).length * (2 * (2^L * keys.length))) =
          2 * (2^L * (2^L)^(m+1) * keys.length) := by
        rw [WC.words_length, WC.tapes_length, WC.words_length, Nat.pow_succ]
        ac_rfl
      rw [size] at outer
      exact outer
    · -- the first channel is open: its packet is visible, a problem with one channel fewer remains
      have closed' : tapped taps' ≤ m := by
        have e : tapped (Tape.cons true taps') = 1 + tapped taps' := by simp [tapped]
        omega
      rw [sum_peel, sum_peel]
      have each : ∀ a : BitVec L,
          2^L * mass (words L) (fun k1 => mass (tapes (words L) m) (fun rest => mass keys (fun k =>
            if T (observe (Tape.cons true taps') (split (a ^^^ k1) (.cons a rest)))
              (gOk hash (Tape.cons true taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest))
              (a ^^^ k1) then 1 else 0))) ≤
          mass (words L) (fun k1 => mass (tapes (words L) m) (fun rest => mass keys (fun k =>
            (words L).countP (T (observe (Tape.cons true taps') (split (a ^^^ k1) (.cons a rest)))
              (gOk hash (Tape.cons true taps') edits beta tau alpha k (a ^^^ k1)
                (.cons a rest)))))) +
          2 * (2^L * (2^L)^m * keys.length) := by
        intro a
        have see : ∀ (k1 : BitVec L) (rest : Tape (BitVec L) m),
            observe (Tape.cons true taps') (split (a ^^^ k1) (.cons a rest)) =
              .cons (some a) (observe taps' (split k1 rest)) :=
          fun k1 rest => observe_peel true taps' a k1 rest
        have ans : ∀ (k : K) (k1 : BitVec L) (rest : Tape (BitVec L) m),
            gOk hash (Tape.cons true taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest) =
              gOk hash taps' (fun s => tl (edits (.cons (some a) s)))
                (fun s => beta (.cons (some a) s) ^^^ (hd (edits (.cons (some a) s))).apply a)
                (fun s => tau (.cons (some a) s)) (alpha ^^^ a) k k1 rest := by
          intro k k1 rest
          have e : alpha ^^^ (a ^^^ k1) = (alpha ^^^ a) ^^^ k1 := by ac_rfl
          rw [gOk_peel, e, ← BitVec.xor_assoc]
          rfl
        have cx : ∀ (s : Tape (Option (BitVec L)) (m+1)) (b : Bool),
            (words L).countP (T (.cons (some a) s) b) =
              (words L).countP (fun y => T (.cons (some a) s) b (a ^^^ y)) :=
          fun s b => (countP_xor a (T (.cons (some a) s) b)).symm
        simp only [see, ans, cx]
        exact ih taps' closed' (fun s => tl (edits (.cons (some a) s)))
          (fun s => beta (.cons (some a) s) ^^^ (hd (edits (.cons (some a) s))).apply a)
          (fun s => tau (.cons (some a) s)) (alpha ^^^ a)
          (fun s b y => T (.cons (some a) s) b (a ^^^ y))
      have outer := sum_bound (words L) (2^L) _ _ _ each
      have size : (words L).length * (2 * (2^L * (2^L)^m * keys.length)) =
          2 * (2^L * (2^L)^(m+1) * keys.length) := by
        rw [WC.words_length, Nat.pow_succ]
        ac_rfl
      rw [size] at outer
      exact outer

/-- A change of variable: the tag mask is expressed through the tag itself. In the new variables
Bob's reply has the form `gOk`. -/
private theorem view_retag {K : Type} {L m w : Nat} (hash : K → BitVec L → BitVec w)
    (A : Attack L m w) (k : K) (t : BitVec w) (key : BitVec L) (masks : Tape (BitVec L) m) :
    view hash A k (hash k key ^^^ t) key masks =
      (observe A.taps (split key masks), t,
        gOk hash A.taps (fun s => (A.act s t).1) (fun _ => 0) (fun s => (A.act s t).2 ^^^ t) 0
          k key masks) := by
  have tg : tag (hash k) (hash k key ^^^ t) key = t := xor_cancel_left _ _
  unfold view accepted bobKey received
  rw [tg]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show decide (hash k (combine (deliver (A.act (observe A.taps (split key masks)) t).1
      (split key masks))) ^^^ (hash k key ^^^ t) =
        (A.act (observe A.taps (split key masks)) t).2) =
    decide (hash k (0 ^^^ combine (deliver (A.act (observe A.taps (split key masks)) t).1
      (split key masks))) ^^^ hash k (0 ^^^ key) =
        (A.act (observe A.taps (split key masks)) t).2 ^^^ t)
  apply decide_eq_decide.mpr
  have zero_left : ∀ x : BitVec L, (0 : BitVec L) ^^^ x = x := fun _ => BitVec.zero_xor
  rw [zero_left, zero_left, ← BitVec.xor_assoc]
  exact xor_eq_iff _ _ _

/-- The sum over the outcomes of the round after replacing the tag mask by the tag itself. -/
private theorem retag_sum {K : Type} {L m w : Nat} (keys : List K)
    (hash : K → BitVec L → BitVec w) (A : Attack L m w)
    (F : Tape (Option (BitVec L)) (m+1) × BitVec w × Bool → BitVec L → Nat) :
    mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
      mass (words w) (fun pad => F (view hash A k pad key masks) key)))) =
    mass (words w) (fun t => mass (words L) (fun key => mass (tapes (words L) m) (fun masks =>
      mass keys (fun k => F (observe A.taps (split key masks), t,
        gOk hash A.taps (fun s => (A.act s t).1) (fun _ => 0) (fun s => (A.act s t).2 ^^^ t) 0
          k key masks) key)))) := by
  refine Eq.trans ?_ (pull_out (words L) (tapes (words L) m) keys (words w)
    (fun key masks k t => F (observe A.taps (split key masks), t,
      gOk hash A.taps (fun s => (A.act s t).1) (fun _ => 0) (fun s => (A.act s t).2 ^^^ t) 0
        k key masks) key))
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  apply mass_congr
  intro k
  refine (xor_mass (hash k key) (fun pad => F (view hash A k pad key masks) key)).symm.trans ?_
  apply mass_congr
  intro t
  show F (view hash A k (hash k key ^^^ t) key masks) key = _
  rw [view_retag]

/-! ## Secrecy with a tolerance -/

/-- Secrecy of the round under an active adversary. The hash is an exact XOR-universal family;
the key, masks, hash key and tag mask are uniform and independent. The adversary reads at most
`m` channels out of `m + 1`, sees the tag and Bob's open reply, and in any channel may shift the
packet or replace it entirely; it may also replace the tag. Then any check `test` fires on
Alice's real key no more often than on an independent uniform key, plus `2 / 2^L`:
`P[test on the key] ≤ P[test on an independent key] + 2 / 2^L`. The tolerance arises because
Bob's reply allows one guess about the key to be checked. A partial replacement of a closed
packet is not allowed to the adversary by the type `Edit`; the set `taps` is fixed for the whole
round. -/
theorem round_secrecy {K : Type} {L m w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) (A : Attack L m w)
    (incomplete : tapped A.taps ≤ m)
    (test : Tape (Option (BitVec L)) (m+1) × BitVec w × Bool → BitVec L → Bool) :
    2^L * realHits keys hash A test ≤ idealHits keys hash A test + 2 * outcomes keys L m w := by
  unfold realHits idealHits
  rw [retag_sum keys hash A (fun v y => if test v y then 1 else 0),
    retag_sum keys hash A (fun v _ => (words L).countP (test v))]
  have each : ∀ t : BitVec w,
      2^L * mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
        if test (observe A.taps (split key masks), t,
          gOk hash A.taps (fun s => (A.act s t).1) (fun _ => 0) (fun s => (A.act s t).2 ^^^ t) 0
            k key masks) key then 1 else 0))) ≤
      mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
        (words L).countP (test (observe A.taps (split key masks), t,
          gOk hash A.taps (fun s => (A.act s t).1) (fun _ => 0) (fun s => (A.act s t).2 ^^^ t) 0
            k key masks))))) +
      2 * (2^L * (2^L)^m * keys.length) :=
    fun t => gen_bound xu m A.taps incomplete (fun s => (A.act s t).1) (fun _ => 0)
      (fun s => (A.act s t).2 ^^^ t) 0 (fun s b y => test (s, t, b) y)
  have outer := sum_bound (words w) (2^L) _ _ _ each
  have size : (words w).length * (2 * (2^L * (2^L)^m * keys.length)) =
      2 * outcomes keys L m w := by
    unfold outcomes
    rw [WC.words_length]
    ac_rfl
  rw [size] at outer
  exact outer

/-! ## Shifts only: secrecy remains perfect -/

/-- On every closed channel the edit is a shift, not a replacement. On open channels the edit is
arbitrary. -/
def ShiftsOnClosed {L : Nat} : {n : Nat} → Tape Bool n → Tape (Edit L) n → Prop
  | _, .nil, .nil => True
  | _, .cons tap taps, .cons e es =>
    (tap = false → ∃ delta, e = .shift delta) ∧ ShiftsOnClosed taps es

private theorem shifts_uncons {L n : Nat} (tap : Bool) (taps : Tape Bool n)
    (es : Tape (Edit L) (n+1)) (h : ShiftsOnClosed (.cons tap taps) es) :
    (tap = false → ∃ delta, hd es = .shift delta) ∧ ShiftsOnClosed taps (tl es) := by
  cases es with | cons e es => exact h

private theorem shifts_untouched {L : Nat} :
    ∀ {n : Nat} (taps : Tape Bool n), ShiftsOnClosed taps (untouched L n)
  | _, .nil => trivial
  | _, .cons _ taps => ⟨fun _ => ⟨0, rfl⟩, shifts_untouched taps⟩

/-- If the number of hash keys giving "accepted" is the same for all values of `y`, the check
fires on the real key exactly as often as on an independent one. -/
private theorem no_exception {K : Type} {L : Nat} (keys : List K) (ok : BitVec L → K → Bool)
    (c : Nat) (regular : ∀ y, mass keys (fun k => if ok y k then 1 else 0) = c)
    (T : Bool → BitVec L → Bool) :
    2^L * mass (words L) (fun y => mass keys (fun k => if T (ok y k) y then 1 else 0)) =
      mass (words L) (fun y => mass keys (fun k => (words L).countP (T (ok y k)))) := by
  have off : ∀ y, mass keys (fun k => if ok y k then 0 else 1) = keys.length - c := by
    intro y
    have tot := ok_total keys (ok y)
    rw [regular y] at tot
    omega
  have r_reg : ∀ y, mass keys (fun k => if T (ok y k) y then 1 else 0) =
      c * (if T true y then 1 else 0) + (keys.length - c) * (if T false y then 1 else 0) := by
    intro y
    have s := split_by_ok keys (ok y) (fun b => if T b y then 1 else 0)
    rw [regular y, off y] at s
    exact s
  have i_reg : ∀ y, mass keys (fun k => (words L).countP (T (ok y k))) =
      c * (words L).countP (T true) + (keys.length - c) * (words L).countP (T false) := by
    intro y
    have s := split_by_ok keys (ok y) (fun b => (words L).countP (T b))
    rw [regular y, off y] at s
    exact s
  rw [mass_congr _ r_reg, mass_congr _ i_reg, mass_add, mass_scale_left, mass_scale_left,
    ← countP_eq_mass, ← countP_eq_mass, mass_const, WC.words_length]

/-- The contribution of a closed channel whose packet is only shifted: the parties' keys differ
by a constant difference, and Bob's reply does not depend on the key. -/
private theorem shifted_channel_exact {K : Type} {L w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share)
    (u v : BitVec L) (tau : BitVec w) (T : Bool → BitVec L → Bool) :
    2^L * mass (words L) (fun y => mass keys (fun k =>
        if T (decide (hash k (v ^^^ y) ^^^ hash k (u ^^^ y) = tau)) y then 1 else 0)) =
      mass (words L) (fun y => mass keys (fun k =>
        (words L).countP (T (decide (hash k (v ^^^ y) ^^^ hash k (u ^^^ y) = tau))))) := by
  refine no_exception keys (fun y k => decide (hash k (v ^^^ y) ^^^ hash k (u ^^^ y) = tau))
    (if v = u then (if tau = 0 then keys.length else 0) else share) (fun y => ?_) T
  show mass keys (fun k =>
    if decide (hash k (v ^^^ y) ^^^ hash k (u ^^^ y) = tau) = true then 1 else 0) = _
  have count := hash_count xu (v ^^^ y) (u ^^^ y) tau
  have same : (v ^^^ y = u ^^^ y) ↔ v = u := by
    constructor
    · intro h
      have h' := congrArg (· ^^^ y) h
      simpa only [xor_cancel_right] using h'
    · intro h
      rw [h]
  simp only [decide_eq_true_eq]
  rw [count]
  by_cases e : v = u
  · rw [ite_eq_left e, ite_eq_left (same.mpr e)]
  · rw [ite_eq_right e, ite_eq_right (fun h => e (same.mp h))]

/-- An exact equality for the generalized round when the closed channels are only shifted. The
induction is the same as in `gen_bound`. -/
private theorem gen_exact {K : Type} {L w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) :
    ∀ (m : Nat) (taps : Tape Bool (m+1)), tapped taps ≤ m →
    ∀ (edits : Tape (Option (BitVec L)) (m+1) → Tape (Edit L) (m+1)),
      (∀ s, ShiftsOnClosed taps (edits s)) →
    ∀ (beta : Tape (Option (BitVec L)) (m+1) → BitVec L)
      (tau : Tape (Option (BitVec L)) (m+1) → BitVec w) (alpha : BitVec L)
      (T : Tape (Option (BitVec L)) (m+1) → Bool → BitVec L → Bool),
    2^L * mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
        if T (observe taps (split key masks)) (gOk hash taps edits beta tau alpha k key masks) key
          then 1 else 0))) =
      mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
        (words L).countP (T (observe taps (split key masks))
          (gOk hash taps edits beta tau alpha k key masks))))) := by
  intro m
  induction m with
  | zero =>
    intro taps closed edits shifts beta tau alpha T
    cases taps with | cons tap none =>
    cases none
    have tap_closed : tap = false := by
      cases tap
      · rfl
      · simp [tapped] at closed
    subst tap_closed
    have single : ∀ key : BitVec L,
        split key (Tape.nil : Tape (BitVec L) 0) = .cons key .nil := by
      intro key
      simp [split, Multipath.snoc, combine]
    have seen : ∀ key : BitVec L,
        observe (Tape.cons false Tape.nil) (split key (Tape.nil : Tape (BitVec L) 0)) =
          .cons none .nil := by
      intro key
      rw [single]
      rfl
    have answer : ∀ (k : K) (key : BitVec L),
        gOk hash (Tape.cons false Tape.nil) edits beta tau alpha k key Tape.nil =
          decide (hash k (beta (.cons none .nil) ^^^
              ((hd (edits (.cons none .nil))).apply key ^^^ 0)) ^^^
            hash k (alpha ^^^ key) = tau (.cons none .nil)) := by
      intro k key
      unfold gOk
      rw [seen, single, deliver_cons, deliver_nil]
      rfl
    simp only [mass_tapes_zero, seen, answer]
    obtain ⟨delta, hδ⟩ := (shifts_uncons false .nil _ (shifts (.cons none .nil))).1 rfl
    have hv : ∀ y : BitVec L,
        beta (.cons none .nil) ^^^ ((hd (edits (.cons none .nil))).apply y ^^^ 0) =
          (beta (.cons none .nil) ^^^ delta ^^^ 0) ^^^ y := by
      intro y
      rw [hδ]
      show beta (.cons none .nil) ^^^ (y ^^^ delta ^^^ 0) = _
      ac_rfl
    simp only [hv]
    exact shifted_channel_exact xu alpha (beta (.cons none .nil) ^^^ delta ^^^ 0)
      (tau (.cons none .nil)) (T (.cons none .nil))
  | succ m ih =>
    intro taps closed edits shifts beta tau alpha T
    cases taps with | cons tap taps' =>
    cases tap
    · -- the first channel is closed and only shifted
      rw [sum_peel_inner, sum_peel_inner, ← mass_scale_left]
      apply mass_congr
      intro k1
      rw [← mass_scale_left]
      apply mass_congr
      intro rest
      have see : ∀ a : BitVec L,
          observe (Tape.cons false taps') (split (a ^^^ k1) (.cons a rest)) =
            .cons none (observe taps' (split k1 rest)) :=
        fun a => observe_peel false taps' a k1 rest
      have ans : ∀ (k : K) (a : BitVec L),
          gOk hash (Tape.cons false taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest) =
            decide (hash k (beta (.cons none (observe taps' (split k1 rest))) ^^^
                ((hd (edits (.cons none (observe taps' (split k1 rest))))).apply a ^^^
                  combine (deliver (tl (edits (.cons none (observe taps' (split k1 rest)))))
                    (split k1 rest)))) ^^^
              hash k ((alpha ^^^ k1) ^^^ a) =
              tau (.cons none (observe taps' (split k1 rest)))) := by
        intro k a
        have e : alpha ^^^ (a ^^^ k1) = (alpha ^^^ k1) ^^^ a := by ac_rfl
        rw [gOk_peel, e]
        rfl
      simp only [see, ans]
      generalize (Tape.cons none (observe taps' (split k1 rest)) :
        Tape (Option (BitVec L)) (m+1+1)) = s
      obtain ⟨delta, hδ⟩ := (shifts_uncons false taps' _ (shifts s)).1 rfl
      generalize combine (deliver (tl (edits s)) (split k1 rest)) = c
      have hv : ∀ y : BitVec L,
          beta s ^^^ ((hd (edits s)).apply y ^^^ c) = (beta s ^^^ delta ^^^ c) ^^^ y := by
        intro y
        rw [hδ]
        show beta s ^^^ (y ^^^ delta ^^^ c) = _
        ac_rfl
      simp only [hv]
      have main := shifted_channel_exact xu (alpha ^^^ k1) (beta s ^^^ delta ^^^ c) (tau s)
        (fun b y => T s b (y ^^^ k1))
      have cx : ∀ b : Bool,
          (words L).countP (fun y => T s b (y ^^^ k1)) = (words L).countP (T s b) :=
        fun b => countP_xor_right k1 (T s b)
      simp only [cx] at main
      exact main
    · -- the first channel is open: a problem with one channel fewer remains
      have closed' : tapped taps' ≤ m := by
        have e : tapped (Tape.cons true taps') = 1 + tapped taps' := by simp [tapped]
        omega
      rw [sum_peel, sum_peel, ← mass_scale_left]
      apply mass_congr
      intro a
      have see : ∀ (k1 : BitVec L) (rest : Tape (BitVec L) m),
          observe (Tape.cons true taps') (split (a ^^^ k1) (.cons a rest)) =
            .cons (some a) (observe taps' (split k1 rest)) :=
        fun k1 rest => observe_peel true taps' a k1 rest
      have ans : ∀ (k : K) (k1 : BitVec L) (rest : Tape (BitVec L) m),
          gOk hash (Tape.cons true taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest) =
            gOk hash taps' (fun s => tl (edits (.cons (some a) s)))
              (fun s => beta (.cons (some a) s) ^^^ (hd (edits (.cons (some a) s))).apply a)
              (fun s => tau (.cons (some a) s)) (alpha ^^^ a) k k1 rest := by
        intro k k1 rest
        have e : alpha ^^^ (a ^^^ k1) = (alpha ^^^ a) ^^^ k1 := by ac_rfl
        rw [gOk_peel, e, ← BitVec.xor_assoc]
        rfl
      have cx : ∀ (s : Tape (Option (BitVec L)) (m+1)) (b : Bool),
          (words L).countP (T (.cons (some a) s) b) =
            (words L).countP (fun y => T (.cons (some a) s) b (a ^^^ y)) :=
        fun s b => (countP_xor a (T (.cons (some a) s) b)).symm
      simp only [see, ans, cx]
      exact ih taps' closed' (fun s => tl (edits (.cons (some a) s)))
        (fun s => (shifts_uncons true taps' _ (shifts (.cons (some a) s))).2)
        (fun s => beta (.cons (some a) s) ^^^ (hd (edits (.cons (some a) s))).apply a)
        (fun s => tau (.cons (some a) s)) (alpha ^^^ a)
        (fun s b y => T (.cons (some a) s) b (a ^^^ y))

/-- If on the closed channels the adversary only shifts packets and replaces none, secrecy of the
round is perfect: any check fires on Alice's real key exactly as often as on an independent
uniform one. The adversary reads at most `m` channels out of `m + 1`, sees the tag and Bob's
reply; on the open channels and with the tag it does anything. A shift changes Bob's key by a
difference known to the adversary, and Bob's reply tells nothing about Alice's key. -/
theorem shift_only_perfect_secrecy {K : Type} {L m w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) (A : Attack L m w)
    (incomplete : tapped A.taps ≤ m)
    (shifts : ∀ seen t, ShiftsOnClosed A.taps (A.act seen t).1)
    (test : Tape (Option (BitVec L)) (m+1) × BitVec w × Bool → BitVec L → Bool) :
    2^L * realHits keys hash A test = idealHits keys hash A test := by
  unfold realHits idealHits
  rw [retag_sum keys hash A (fun v y => if test v y then 1 else 0),
    retag_sum keys hash A (fun v _ => (words L).countP (test v)), ← mass_scale_left]
  apply mass_congr
  intro t
  exact gen_exact xu m A.taps incomplete (fun s => (A.act s t).1) (fun s => shifts s t)
    (fun _ => 0) (fun s => (A.act s t).2 ^^^ t) 0 (fun s b y => test (s, t, b) y)

/-- An example for `shift_only_perfect_secrecy` and the connection with `Multipath.lean`. If the
adversary only reads at most `m` channels out of `m + 1`, then the tag and Bob's reply add
nothing to the packets seen: secrecy of the key remains perfect. -/
theorem passive_round_perfect_secrecy {K : Type} {L m w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) (taps : Tape Bool (m+1))
    (incomplete : tapped taps ≤ m)
    (test : Tape (Option (BitVec L)) (m+1) × BitVec w × Bool → BitVec L → Bool) :
    2^L * realHits keys hash (Attack.passive taps) test =
      idealHits keys hash (Attack.passive taps) test :=
  shift_only_perfect_secrecy xu (Attack.passive taps) incomplete
    (fun _ _ => shifts_untouched taps) test

/-! ## State refresh after a round: auxiliary lemmas -/

/-- The generalized key of Bob for induction over channels; `gOk` compares its hash with the hash
of Alice's key. -/
private def gBob {L m : Nat} (taps : Tape Bool (m+1))
    (edits : Tape (Option (BitVec L)) (m+1) → Tape (Edit L) (m+1))
    (beta : Tape (Option (BitVec L)) (m+1) → BitVec L)
    (key : BitVec L) (masks : Tape (BitVec L) m) : BitVec L :=
  beta (observe taps (split key masks)) ^^^
    combine (deliver (edits (observe taps (split key masks))) (split key masks))

private theorem gBob_peel {L m : Nat} (tap : Bool) (taps : Tape Bool (m+1))
    (edits : Tape (Option (BitVec L)) (m+1+1) → Tape (Edit L) (m+1+1))
    (beta : Tape (Option (BitVec L)) (m+1+1) → BitVec L)
    (a k1 : BitVec L) (rest : Tape (BitVec L) m) :
    gBob (.cons tap taps) edits beta (a ^^^ k1) (.cons a rest) =
      beta (.cons (if tap then some a else none) (observe taps (split k1 rest))) ^^^
        ((hd (edits (.cons (if tap then some a else none)
            (observe taps (split k1 rest))))).apply a ^^^
          combine (deliver (tl (edits (.cons (if tap then some a else none)
            (observe taps (split k1 rest))))) (split k1 rest))) := by
  unfold gBob
  rw [observe_peel, split_peel, deliver_cons]
  rfl

/-- The sum over the key with a shift and over the hash keys does not depend on the shift. -/
private theorem diag_sum {K : Type} {L : Nat} (keys : List K) (u : BitVec L)
    (F : K → BitVec L → Nat) :
    mass (words L) (fun y => mass keys (fun k => F k (u ^^^ y))) =
      mass keys (fun k => mass (words L) (fun y => F k y)) :=
  (xor_mass u (fun y => mass keys (fun k => F k y))).trans (mass_swap _ _ _)

/-- A rare event. If the real quantity `R` does not exceed `C` when the reply is "accepted" and
coincides with `D` when the reply is "rejected", then its sum differs from the sum over the
comparison world `Φ` by at most twice the fraction of outcomes with the reply "accepted". -/
private theorem rare_core {X K : Type} (xs : List X) (keys : List K) (ok : X → K → Bool)
    (R D : X → K → Nat) (Φ : Bool → Nat) (C M : Nat)
    (hR : ∀ x k, R x k ≤ C * (if ok x k then 1 else 0) + D x k)
    (hD : mass xs (fun x => mass keys (fun k => D x k)) = Φ false)
    (hΦ : Φ false ≤ C * M) (size : xs.length * keys.length = M) :
    M * mass xs (fun x => mass keys (fun k => R x k)) ≤
      mass xs (fun x => mass keys (fun k => Φ (ok x k))) +
        2 * C * M * mass xs (fun x => mass keys (fun k => if ok x k then 1 else 0)) := by
  have real : mass xs (fun x => mass keys (fun k => R x k)) ≤
      C * mass xs (fun x => mass keys (fun k => if ok x k then 1 else 0)) + Φ false := by
    calc mass xs (fun x => mass keys (fun k => R x k))
        ≤ mass xs (fun x => mass keys (fun k => C * (if ok x k then 1 else 0) + D x k)) :=
          mass_mono _ (fun x => mass_mono _ (fun k => hR x k))
      _ = C * mass xs (fun x => mass keys (fun k => if ok x k then 1 else 0)) + Φ false := by
          have inner : ∀ x, mass keys (fun k => C * (if ok x k then 1 else 0) + D x k) =
              C * mass keys (fun k => if ok x k then 1 else 0) + mass keys (fun k => D x k) := by
            intro x
            rw [mass_add, mass_scale_left]
          rw [mass_congr _ inner, mass_add, mass_scale_left, hD]
  have flat : mass xs (fun _ => mass keys (fun _ => Φ false)) = M * Φ false := by
    rw [mass_const, mass_const, ← Nat.mul_assoc, size]
  have cmp : M * Φ false ≤ mass xs (fun x => mass keys (fun k => Φ (ok x k))) +
      mass xs (fun x => mass keys (fun k => if ok x k then 1 else 0)) * Φ false := by
    have pt : ∀ (x : X) (k : K), Φ false ≤ Φ (ok x k) + (if ok x k then 1 else 0) * Φ false := by
      intro x k
      cases ok x k <;> simp
    have inner : ∀ x, mass keys (fun k => Φ (ok x k) + (if ok x k then 1 else 0) * Φ false) =
        mass keys (fun k => Φ (ok x k)) +
          mass keys (fun k => if ok x k then 1 else 0) * Φ false := by
      intro x
      rw [mass_add, mass_scale]
    calc M * Φ false = mass xs (fun _ => mass keys (fun _ => Φ false)) := flat.symm
      _ ≤ mass xs (fun x => mass keys (fun k =>
            Φ (ok x k) + (if ok x k then 1 else 0) * Φ false)) :=
          mass_mono _ (fun x => mass_mono _ (fun k => pt x k))
      _ = _ := by rw [mass_congr _ inner, mass_add, mass_scale]
  generalize mass xs (fun x => mass keys (fun k => R x k)) = real_sum at real ⊢
  generalize mass xs (fun x => mass keys (fun k => Φ (ok x k))) = cmp_sum at cmp ⊢
  generalize mass xs (fun x => mass keys (fun k => if ok x k then 1 else 0)) = a1 at real cmp ⊢
  generalize Φ false = phi at real cmp hΦ
  have s1 : M * real_sum ≤ M * (C * a1 + phi) := Nat.mul_le_mul_left _ real
  have s2 : M * (C * a1 + phi) = C * M * a1 + M * phi := by
    rw [Nat.mul_add]
    congr 1
    ac_rfl
  have s3 : a1 * phi ≤ C * M * a1 := by
    calc a1 * phi ≤ a1 * (C * M) := Nat.mul_le_mul_left _ hΦ
      _ = C * M * a1 := Nat.mul_comm _ _
  have s4 : 2 * C * M * a1 = C * M * a1 + C * M * a1 := by
    rw [Nat.mul_assoc 2 C M, Nat.mul_assoc 2 (C * M) a1, Nat.two_mul]
  omega

/-- If the reply "accepted" is rare for all values of `y` except, possibly, one, then its total
fraction is at most `1 / 2^L + share / |keys|`. -/
private theorem few_sum {K : Type} {L : Nat} (keys : List K) (share : Nat)
    (ok : BitVec L → K → Bool) (kappa : BitVec L)
    (few : ∀ y, mass keys (fun k => if ok y k then 1 else 0) ≤
      if y = kappa then keys.length else share) :
    mass (words L) (fun y => mass keys (fun k => if ok y k then 1 else 0)) ≤
      keys.length + 2^L * share := by
  have pick : mass (words L) (fun y => if y = kappa then keys.length else 0) = keys.length :=
    mass_pick kappa (fun _ => keys.length)
  calc mass (words L) (fun y => mass keys (fun k => if ok y k then 1 else 0))
      ≤ mass (words L) (fun y => (if y = kappa then keys.length else 0) + share) := by
        apply mass_mono
        intro y
        have h := few y
        by_cases e : y = kappa
        · rw [ite_eq_left e] at h ⊢
          omega
        · rw [ite_eq_right e] at h ⊢
          omega
    _ = keys.length + 2^L * share := by rw [mass_add, pick, mass_const, WC.words_length]

/-- State refresh in one context. The closed packet `y` and the hash key `k` are uniform;
Alice's key is `u ⊕ y`, Bob's key is `g y`. The weight `V` sees Bob's reply, the hash key,
Alice's key and Bob's key when the reply is "accepted". In the comparison world the hash key and
the parties' common key are fresh. -/
private theorem refresh_context {K : Type} {L w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share)
    (u : BitVec L) (g : BitVec L → BitVec L) (tau : BitVec w)
    (form : (∃ v, ∀ y, g y = v ^^^ y) ∨ (∃ v, ∀ y, g y = v))
    (C : Nat) (V : Bool → K → BitVec L → BitVec L → Nat) (bounded : ∀ b k y z, V b k y z ≤ C) :
    keys.length * 2^L * mass (words L) (fun y => mass keys (fun k =>
        V (decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) k (u ^^^ y)
          (if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then g y
            else u ^^^ y))) ≤
      mass (words L) (fun y => mass keys (fun k => mass keys (fun k' => mass (words L)
        (fun y' => V (decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) k' y' y')))) +
      2 * C * (2^L * keys.length) * (keys.length + 2^L * share) := by
  have share_le : share ≤ keys.length := by
    rw [xu.1]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos w)
  have count : ∀ y, mass keys (fun k =>
        if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then 1 else 0) =
      if g y = u ^^^ y then (if tau = 0 then keys.length else 0) else share := by
    intro y
    simpa only [decide_eq_true_eq] using hash_count xu (g y) (u ^^^ y) tau
  have all_le : ∀ y, mass keys (fun k =>
      if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then 1 else 0) ≤ keys.length := by
    intro y
    calc mass keys (fun k =>
          if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then 1 else 0)
        ≤ mass keys (fun _ => 1) := mass_mono keys (fun k => by split <;> omega)
      _ = keys.length := by rw [mass_const, Nat.mul_one]
  have phi_le : ∀ b : Bool,
      mass keys (fun k' => mass (words L) (fun y' => V b k' y' y')) ≤ C * (2^L * keys.length) := by
    intro b
    calc mass keys (fun k' => mass (words L) (fun y' => V b k' y' y'))
        ≤ mass keys (fun _ => mass (words L) (fun _ => C)) :=
          mass_mono _ (fun k' => mass_mono _ (fun y' => bounded b k' y' y'))
      _ = C * (2^L * keys.length) := by
          rw [mass_const, mass_const, WC.words_length]
          ac_rfl
  -- the general case of a rare reply
  have rare : ∀ kappa : BitVec L,
      (∀ y, mass keys (fun k =>
        if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then 1 else 0) ≤
          if y = kappa then keys.length else share) →
      keys.length * 2^L * mass (words L) (fun y => mass keys (fun k =>
        V (decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) k (u ^^^ y)
          (if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then g y
            else u ^^^ y))) ≤
      mass (words L) (fun y => mass keys (fun k => mass keys (fun k' => mass (words L)
        (fun y' => V (decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) k' y' y')))) +
      2 * C * (2^L * keys.length) * (keys.length + 2^L * share) := by
    intro kappa few
    have a1 := few_sum keys share
      (fun y k => decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) kappa few
    have core := rare_core (words L) keys
      (fun y k => decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau))
      (fun y k => V (decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) k (u ^^^ y)
        (if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then g y else u ^^^ y))
      (fun y k => V false k (u ^^^ y) (u ^^^ y))
      (fun b => mass keys (fun k' => mass (words L) (fun y' => V b k' y' y')))
      C (2^L * keys.length)
      (by
        intro y k
        cases h : decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)
        · simp
        · have b1 := bounded true k (u ^^^ y) (g y)
          simp only [↓reduceIte, Nat.mul_one]
          omega)
      (diag_sum keys u (fun k y => V false k y y))
      (phi_le false)
      (by rw [WC.words_length])
    have widen : 2 * C * (2^L * keys.length) *
        mass (words L) (fun y => mass keys (fun k =>
          if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then 1 else 0)) ≤
        2 * C * (2^L * keys.length) * (keys.length + 2^L * share) :=
      Nat.mul_le_mul_left _ a1
    have order : keys.length * 2^L = 2^L * keys.length := Nat.mul_comm _ _
    rw [order]
    exact Nat.le_trans core (Nat.add_le_add_left widen _)
  rcases form with ⟨v, hv⟩ | ⟨v, hv⟩
  · by_cases e : v = u
    · -- the parties' keys coincide for all `y`: the reply is constant, the equality is exact
      have gy : ∀ y, g y = u ^^^ y := by
        intro y
        rw [hv y, e]
      have real_eq : mass (words L) (fun y => mass keys (fun k =>
          V (decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) k (u ^^^ y)
            (if decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau) = true then g y
              else u ^^^ y))) =
          mass keys (fun k' => mass (words L) (fun y' => V (decide (0#w = tau)) k' y' y')) := by
        simp only [gy, BitVec.xor_self, ite_self]
        exact diag_sum keys u (fun k y => V (decide (0#w = tau)) k y y)
      have cmp_eq : mass (words L) (fun y => mass keys (fun k => mass keys (fun k' =>
          mass (words L) (fun y' =>
            V (decide (hash k (g y) ^^^ hash k (u ^^^ y) = tau)) k' y' y')))) =
          2^L * (keys.length *
            mass keys (fun k' => mass (words L) (fun y' => V (decide (0#w = tau)) k' y' y'))) := by
        simp only [gy, BitVec.xor_self]
        rw [mass_const, mass_const, WC.words_length]
      rw [real_eq, cmp_eq]
      have same : keys.length * 2^L *
          mass keys (fun k' => mass (words L) (fun y' => V (decide (0#w = tau)) k' y' y')) =
          2^L * (keys.length *
            mass keys (fun k' => mass (words L) (fun y' => V (decide (0#w = tau)) k' y' y'))) := by
        ac_rfl
      rw [same]
      exact Nat.le_add_right _ _
    · -- a shift by a nonzero difference: "accepted" only by luck with the hash key
      have differ : ∀ y, ¬(v ^^^ y = u ^^^ y) := by
        intro y h
        have h' := congrArg (· ^^^ y) h
        simp only [xor_cancel_right] at h'
        exact e h'
      refine rare 0 (fun y => ?_)
      rw [count y, hv y, ite_eq_right (differ y)]
      by_cases z : y = 0
      · rw [ite_eq_left z]
        exact share_le
      · rw [ite_eq_right z]
        exact Nat.le_refl _
  · -- replacement: the parties' keys coincide for a single value of `y`
    refine rare (u ^^^ v) (fun y => ?_)
    by_cases z : y = u ^^^ v
    · rw [ite_eq_left z]
      exact all_le y
    · have differ : ¬(v = u ^^^ y) := fun h => z (by rw [h, xor_cancel_left])
      rw [ite_eq_right z, count y, hv y, ite_eq_right differ]
      exact Nat.le_refl _

/-- State refresh for the generalized round, by induction on the number of channels. -/
private theorem gen_refresh {K : Type} {L w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) (C : Nat) :
    ∀ (m : Nat) (taps : Tape Bool (m+1)), tapped taps ≤ m →
    ∀ (edits : Tape (Option (BitVec L)) (m+1) → Tape (Edit L) (m+1))
      (beta : Tape (Option (BitVec L)) (m+1) → BitVec L)
      (tau : Tape (Option (BitVec L)) (m+1) → BitVec w) (alpha : BitVec L)
      (W : Tape (Option (BitVec L)) (m+1) → Bool → K → BitVec L → BitVec L → Nat),
      (∀ s b k y z, W s b k y z ≤ C) →
    keys.length * 2^L * mass (words L) (fun key => mass (tapes (words L) m) (fun masks =>
      mass keys (fun k =>
        W (observe taps (split key masks)) (gOk hash taps edits beta tau alpha k key masks) k
          (alpha ^^^ key)
          (if gOk hash taps edits beta tau alpha k key masks = true
            then gBob taps edits beta key masks else alpha ^^^ key)))) ≤
      mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
        mass keys (fun k' => mass (words L) (fun y' =>
          W (observe taps (split key masks)) (gOk hash taps edits beta tau alpha k key masks)
            k' y' y'))))) +
      2 * C * (2^L * (2^L)^m * keys.length) * (keys.length + 2^L * share) := by
  intro m
  induction m with
  | zero =>
    intro taps closed edits beta tau alpha W bounded
    cases taps with | cons tap none =>
    cases none
    have tap_closed : tap = false := by
      cases tap
      · rfl
      · simp [tapped] at closed
    subst tap_closed
    have single : ∀ key : BitVec L,
        split key (Tape.nil : Tape (BitVec L) 0) = .cons key .nil := by
      intro key
      simp [split, Multipath.snoc, combine]
    have seen : ∀ key : BitVec L,
        observe (Tape.cons false Tape.nil) (split key (Tape.nil : Tape (BitVec L) 0)) =
          .cons none .nil := by
      intro key
      rw [single]
      rfl
    have answer : ∀ (k : K) (key : BitVec L),
        gOk hash (Tape.cons false Tape.nil) edits beta tau alpha k key Tape.nil =
          decide (hash k (beta (.cons none .nil) ^^^
              ((hd (edits (.cons none .nil))).apply key ^^^ 0)) ^^^
            hash k (alpha ^^^ key) = tau (.cons none .nil)) := by
      intro k key
      unfold gOk
      rw [seen, single, deliver_cons, deliver_nil]
      rfl
    have bob : ∀ key : BitVec L,
        gBob (Tape.cons false Tape.nil) edits beta key Tape.nil =
          beta (.cons none .nil) ^^^ ((hd (edits (.cons none .nil))).apply key ^^^ 0) := by
      intro key
      unfold gBob
      rw [seen, single, deliver_cons, deliver_nil]
      rfl
    simp only [mass_tapes_zero, seen, answer, bob]
    have main := refresh_context xu alpha
      (fun y => beta (.cons none .nil) ^^^ ((hd (edits (.cons none .nil))).apply y ^^^ 0))
      (tau (.cons none .nil)) (head_form _ _ _) C (W (.cons none .nil))
      (bounded (.cons none .nil))
    simpa using main
  | succ m ih =>
    intro taps closed edits beta tau alpha W bounded
    cases taps with | cons tap taps' =>
    cases tap
    · -- the first channel is closed
      rw [sum_peel_inner, sum_peel_inner]
      have each : ∀ (k1 : BitVec L) (rest : Tape (BitVec L) m),
          keys.length * 2^L * mass (words L) (fun a => mass keys (fun k =>
            W (observe (Tape.cons false taps') (split (a ^^^ k1) (.cons a rest)))
              (gOk hash (Tape.cons false taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest))
              k (alpha ^^^ (a ^^^ k1))
              (if gOk hash (Tape.cons false taps') edits beta tau alpha k (a ^^^ k1)
                  (.cons a rest) = true
                then gBob (Tape.cons false taps') edits beta (a ^^^ k1) (.cons a rest)
                else alpha ^^^ (a ^^^ k1)))) ≤
          mass (words L) (fun a => mass keys (fun k => mass keys (fun k' => mass (words L)
            (fun y' => W (observe (Tape.cons false taps') (split (a ^^^ k1) (.cons a rest)))
              (gOk hash (Tape.cons false taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest))
              k' y' y')))) +
          2 * C * (2^L * keys.length) * (keys.length + 2^L * share) := by
        intro k1 rest
        have see : ∀ a : BitVec L,
            observe (Tape.cons false taps') (split (a ^^^ k1) (.cons a rest)) =
              .cons none (observe taps' (split k1 rest)) :=
          fun a => observe_peel false taps' a k1 rest
        have alice : ∀ a : BitVec L, alpha ^^^ (a ^^^ k1) = (alpha ^^^ k1) ^^^ a := by
          intro a
          ac_rfl
        have ans : ∀ (k : K) (a : BitVec L),
            gOk hash (Tape.cons false taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest) =
              decide (hash k (beta (.cons none (observe taps' (split k1 rest))) ^^^
                  ((hd (edits (.cons none (observe taps' (split k1 rest))))).apply a ^^^
                    combine (deliver (tl (edits (.cons none (observe taps' (split k1 rest)))))
                      (split k1 rest)))) ^^^
                hash k ((alpha ^^^ k1) ^^^ a) =
                tau (.cons none (observe taps' (split k1 rest)))) := by
          intro k a
          rw [gOk_peel, alice]
          rfl
        have bob : ∀ a : BitVec L,
            gBob (Tape.cons false taps') edits beta (a ^^^ k1) (.cons a rest) =
              beta (.cons none (observe taps' (split k1 rest))) ^^^
                ((hd (edits (.cons none (observe taps' (split k1 rest))))).apply a ^^^
                  combine (deliver (tl (edits (.cons none (observe taps' (split k1 rest)))))
                    (split k1 rest))) := by
          intro a
          rw [gBob_peel]
          rfl
        simp only [see, ans, bob, alice]
        generalize (Tape.cons none (observe taps' (split k1 rest)) :
          Tape (Option (BitVec L)) (m+1+1)) = s
        generalize combine (deliver (tl (edits s)) (split k1 rest)) = c
        exact refresh_context xu (alpha ^^^ k1)
          (fun y => beta s ^^^ ((hd (edits s)).apply y ^^^ c)) (tau s) (head_form _ _ _) C (W s)
          (bounded s)
      have outer := sum_bound (words L) (keys.length * 2^L) _ _ _
        (fun k1 => sum_bound (tapes (words L) m) (keys.length * 2^L) _ _ _
          (fun rest => each k1 rest))
      have size : (words L).length * ((tapes (words L) m).length *
          (2 * C * (2^L * keys.length) * (keys.length + 2^L * share))) =
          2 * C * (2^L * (2^L)^(m+1) * keys.length) * (keys.length + 2^L * share) := by
        rw [WC.words_length, WC.tapes_length, WC.words_length, Nat.pow_succ]
        ac_rfl
      rw [size] at outer
      exact outer
    · -- the first channel is open
      have closed' : tapped taps' ≤ m := by
        have e : tapped (Tape.cons true taps') = 1 + tapped taps' := by simp [tapped]
        omega
      rw [sum_peel, sum_peel]
      have each : ∀ a : BitVec L,
          keys.length * 2^L * mass (words L) (fun k1 => mass (tapes (words L) m) (fun rest =>
            mass keys (fun k =>
              W (observe (Tape.cons true taps') (split (a ^^^ k1) (.cons a rest)))
                (gOk hash (Tape.cons true taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest))
                k (alpha ^^^ (a ^^^ k1))
                (if gOk hash (Tape.cons true taps') edits beta tau alpha k (a ^^^ k1)
                    (.cons a rest) = true
                  then gBob (Tape.cons true taps') edits beta (a ^^^ k1) (.cons a rest)
                  else alpha ^^^ (a ^^^ k1))))) ≤
          mass (words L) (fun k1 => mass (tapes (words L) m) (fun rest => mass keys (fun k =>
            mass keys (fun k' => mass (words L) (fun y' =>
              W (observe (Tape.cons true taps') (split (a ^^^ k1) (.cons a rest)))
                (gOk hash (Tape.cons true taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest))
                k' y' y'))))) +
          2 * C * (2^L * (2^L)^m * keys.length) * (keys.length + 2^L * share) := by
        intro a
        have see : ∀ (k1 : BitVec L) (rest : Tape (BitVec L) m),
            observe (Tape.cons true taps') (split (a ^^^ k1) (.cons a rest)) =
              .cons (some a) (observe taps' (split k1 rest)) :=
          fun k1 rest => observe_peel true taps' a k1 rest
        have alice : ∀ k1 : BitVec L, alpha ^^^ (a ^^^ k1) = (alpha ^^^ a) ^^^ k1 := by
          intro k1
          ac_rfl
        have ans : ∀ (k : K) (k1 : BitVec L) (rest : Tape (BitVec L) m),
            gOk hash (Tape.cons true taps') edits beta tau alpha k (a ^^^ k1) (.cons a rest) =
              gOk hash taps' (fun s => tl (edits (.cons (some a) s)))
                (fun s => beta (.cons (some a) s) ^^^ (hd (edits (.cons (some a) s))).apply a)
                (fun s => tau (.cons (some a) s)) (alpha ^^^ a) k k1 rest := by
          intro k k1 rest
          rw [gOk_peel, alice, ← BitVec.xor_assoc]
          rfl
        have bob : ∀ (k1 : BitVec L) (rest : Tape (BitVec L) m),
            gBob (Tape.cons true taps') edits beta (a ^^^ k1) (.cons a rest) =
              gBob taps' (fun s => tl (edits (.cons (some a) s)))
                (fun s => beta (.cons (some a) s) ^^^ (hd (edits (.cons (some a) s))).apply a)
                k1 rest := by
          intro k1 rest
          rw [gBob_peel, ← BitVec.xor_assoc]
          rfl
        simp only [see, ans, bob, alice]
        exact ih taps' closed' (fun s => tl (edits (.cons (some a) s)))
          (fun s => beta (.cons (some a) s) ^^^ (hd (edits (.cons (some a) s))).apply a)
          (fun s => tau (.cons (some a) s)) (alpha ^^^ a)
          (fun s => W (.cons (some a) s)) (fun s => bounded (.cons (some a) s))
      have outer := sum_bound (words L) (keys.length * 2^L) _ _ _ each
      have size : (words L).length *
          (2 * C * (2^L * (2^L)^m * keys.length) * (keys.length + 2^L * share)) =
          2 * C * (2^L * (2^L)^(m+1) * keys.length) * (keys.length + 2^L * share) := by
        rw [WC.words_length, Nat.pow_succ]
        ac_rfl
      rw [size] at outer
      exact outer

/-- Interchange of summation: the tag mask is expressed through the tag, and the sum over the tag
is taken outside. -/
private theorem repad_sum {K : Type} {L m w : Nat} (keys : List K)
    (hash : K → BitVec L → BitVec w) (H : K → BitVec w → BitVec L → Tape (BitVec L) m → Nat) :
    mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
      mass (words w) (fun pad => H k pad key masks)))) =
    mass (words w) (fun t => mass (words L) (fun key => mass (tapes (words L) m) (fun masks =>
      mass keys (fun k => H k (hash k key ^^^ t) key masks)))) := by
  refine Eq.trans ?_ (pull_out (words L) (tapes (words L) m) keys (words w)
    (fun key masks k t => H k (hash k key ^^^ t) key masks))
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  apply mass_congr
  intro k
  exact (xor_mass (hash k key) (fun pad => H k pad key masks)).symm

private theorem accepted_retag {K : Type} {L m w : Nat} (hash : K → BitVec L → BitVec w)
    (A : Attack L m w) (k : K) (t : BitVec w) (key : BitVec L) (masks : Tape (BitVec L) m) :
    accepted hash A k (hash k key ^^^ t) key masks =
      gOk hash A.taps (fun s => (A.act s t).1) (fun _ => 0) (fun s => (A.act s t).2 ^^^ t) 0
        k key masks :=
  congrArg (fun v => v.2.2) (view_retag hash A k t key masks)

private theorem bobKey_retag {K : Type} {L m w : Nat} (hash : K → BitVec L → BitVec w)
    (A : Attack L m w) (k : K) (t : BitVec w) (key : BitVec L) (masks : Tape (BitVec L) m) :
    bobKey hash A k (hash k key ^^^ t) key masks =
      gBob A.taps (fun s => (A.act s t).1) (fun _ => 0) key masks := by
  have tg : tag (hash k) (hash k key ^^^ t) key = t := xor_cancel_left _ _
  have zero_left : ∀ x : BitVec L, (0 : BitVec L) ^^^ x = x := fun _ => BitVec.zero_xor
  unfold bobKey received gBob
  rw [tg, zero_left]

/-! ## State refresh after a round -/

/-- State refresh after a round: the induction step for key growth. The hash is an exact
XOR-universal family; the key, masks, hash key and tag mask are uniform and independent; the
adversary reads at most `m` channels out of `m + 1`, sees the tag and Bob's reply, and shifts
packets or replaces them entirely. The weight `W` does not exceed `C` and sees everything the
adversary saw, and in addition the hash key, Alice's key and the key accepted by Bob (on
rejection Alice's key stands in its place). In the comparison world the hash key and the key are
fresh and independent of the observation, and Bob's key equals Alice's key. Then the average of
`W` in the real world exceeds the average in the comparison world by at most
`2C · (1 / 2^L + 1 / 2^w)`. Hence the next round may start with the same hash key and with a mask
taken from the delivered key: with this tolerance the parties' state is indistinguishable from a
fresh and agreed one. -/
theorem round_refresh {K : Type} {L m w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) (A : Attack L m w)
    (incomplete : tapped A.taps ≤ m) (C : Nat)
    (W : Tape (Option (BitVec L)) (m+1) × BitVec w × Bool → K → BitVec L → BitVec L → Nat)
    (bounded : ∀ v k y z, W v k y z ≤ C) :
    keys.length * 2^L *
      (mass (words L) fun key => mass (tapes (words L) m) fun masks =>
        mass keys fun k => mass (words w) fun pad =>
          W (view hash A k pad key masks) k key
            (if accepted hash A k pad key masks = true then bobKey hash A k pad key masks
              else key)) ≤
      (mass (words L) fun key => mass (tapes (words L) m) fun masks =>
        mass keys fun k => mass (words w) fun pad =>
          mass keys fun k' => mass (words L) fun y' => W (view hash A k pad key masks) k' y' y') +
      2 * C * outcomes keys L m w * (keys.length + 2^L * share) := by
  have zero_left : ∀ x : BitVec L, (0 : BitVec L) ^^^ x = x := fun _ => BitVec.zero_xor
  rw [repad_sum keys hash (fun k pad key masks =>
      W (view hash A k pad key masks) k key
        (if accepted hash A k pad key masks = true then bobKey hash A k pad key masks else key)),
    repad_sum keys hash (fun k pad key masks =>
      mass keys fun k' => mass (words L) fun y' => W (view hash A k pad key masks) k' y' y')]
  simp only [view_retag, accepted_retag, bobKey_retag]
  have each : ∀ t : BitVec w,
      keys.length * 2^L * mass (words L) (fun key => mass (tapes (words L) m) (fun masks =>
        mass keys (fun k =>
          W (observe A.taps (split key masks), t,
              gOk hash A.taps (fun s => (A.act s t).1) (fun _ => 0)
                (fun s => (A.act s t).2 ^^^ t) 0 k key masks) k key
            (if gOk hash A.taps (fun s => (A.act s t).1) (fun _ => 0)
                (fun s => (A.act s t).2 ^^^ t) 0 k key masks = true
              then gBob A.taps (fun s => (A.act s t).1) (fun _ => 0) key masks else key)))) ≤
      mass (words L) (fun key => mass (tapes (words L) m) (fun masks => mass keys (fun k =>
        mass keys (fun k' => mass (words L) (fun y' =>
          W (observe A.taps (split key masks), t,
              gOk hash A.taps (fun s => (A.act s t).1) (fun _ => 0)
                (fun s => (A.act s t).2 ^^^ t) 0 k key masks) k' y' y'))))) +
      2 * C * (2^L * (2^L)^m * keys.length) * (keys.length + 2^L * share) := by
    intro t
    have h := gen_refresh xu C m A.taps incomplete (fun s => (A.act s t).1) (fun _ => 0)
      (fun s => (A.act s t).2 ^^^ t) 0 (fun s b k y z => W (s, t, b) k y z)
      (fun s b k y z => bounded (s, t, b) k y z)
    simpa only [zero_left] using h
  have outer := sum_bound (words w) (keys.length * 2^L) _ _ _ each
  have size : (words w).length *
      (2 * C * (2^L * (2^L)^m * keys.length) * (keys.length + 2^L * share)) =
      2 * C * outcomes keys L m w * (keys.length + 2^L * share) := by
    unfold outcomes
    rw [WC.words_length]
    ac_rfl
  rw [size] at outer
  exact outer

/-! ## A round with the matrix hash -/

/-- A round with the matrix hash from `WegmanCarter.lean`: a key of `d + 1` bits, a tag of `w`
bits. Authenticity: the fraction of pairs (hash key, mask) for which Bob accepts a foreign key
is at most `1 / 2^w` for any set of channels available to the adversary. Secrecy: if the
adversary has at most `m` channels out of `m + 1`, any check distinguishes Alice's key from an
independent one by no more than `2 / 2^(d+1)`. Cost: the parties' shared secret per round is
`(d+1)·w + w` bits. -/
theorem matrix_round_guarantees {d m w : Nat} (A : Attack (d+1) m w) :
    (∀ (key : BitVec (d+1)) (masks : Tape (BitVec (d+1)) m),
      2^w * forgeries (WC.matrixKeys w (d+1)) bitHash A key masks ≤
        (WC.matrixKeys w (d+1)).length * 2^w) ∧
    (tapped A.taps ≤ m → ∀ test,
      2^(d+1) * realHits (WC.matrixKeys w (d+1)) bitHash A test ≤
        idealHits (WC.matrixKeys w (d+1)) bitHash A test +
          2 * outcomes (WC.matrixKeys w (d+1)) (d+1) m w) ∧
    (WC.matrixKeys w (d+1)).length * (words w).length = 2^((d+1)*w + w) := by
  refine ⟨fun key masks => forgery_bound (matrix_exact_xu w d) A key masks,
    fun incomplete test => round_secrecy (matrix_exact_xu w d) A incomplete test, ?_⟩
  rw [WC.tapes_length, WC.words_length, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm w (d+1)]

/-! ## Examples -/

/-- An example of an attack: two channels of one bit each, a tag of one bit. The adversary reads
the second channel, replaces the packet of the first with zero, and leaves the tag alone. Bob
then assembles a key equal to the packet that the adversary saw. -/
def demoOverwrite : Attack 1 1 1 :=
  ⟨.cons false (.cons true .nil), fun _ t => (.cons (.overwrite 0) (.cons (.shift 0) .nil), t)⟩

/-- The check for `demoOverwrite`: "Bob accepted, and the key equals the packet seen". -/
def demoGuess : Tape (Option (BitVec 1)) 2 × BitVec 1 × Bool → BitVec 1 → Bool
  | (.cons _ (.cons (some packet) .nil), _, true), y => decide (y = packet)
  | _, _ => false

/-- In the active model secrecy is not perfect, and the definitions are not empty. The attack
`demoOverwrite` turns Bob's reply into a check of a guess about the key: the check `demoGuess`
fires on the real key in 8 outcomes out of 16, and on an independent one in 12 cases out of 32.
The difference `1/8` stays within the tolerance `2 / 2^L` of `round_secrecy`, but it cannot be
replaced by zero. -/
theorem overwrite_tests_a_guess :
    realHits (WC.matrixKeys 1 1) bitHash demoOverwrite demoGuess = 8 ∧
    idealHits (WC.matrixKeys 1 1) bitHash demoOverwrite demoGuess = 12 ∧
    outcomes (WC.matrixKeys 1 1) 1 1 1 = 16 := by
  decide

/-- The check for `all_tapped_round_leaks`: "the key equals the only packet". -/
def demoReadKey : Tape (Option (BitVec 2)) 1 × BitVec 1 × Bool → BitVec 2 → Bool
  | (.cons (some packet) .nil, _, _), y => decide (y = packet)
  | _, _ => false

/-- The condition `tapped A.taps ≤ m` in `round_secrecy` cannot be dropped. One channel, a key of
two bits, the adversary reads the channel and changes nothing. The check `demoReadKey` fires on
the real key in all 32 outcomes, and on an independent one in 32 cases out of 128. The
inequality of `round_secrecy` fails here: `4 · 32 > 32 + 2 · 32`. -/
theorem all_tapped_round_leaks :
    realHits (WC.matrixKeys 1 2) bitHash (Attack.passive (.cons true .nil) : Attack 2 0 1)
      demoReadKey = 32 ∧
    idealHits (WC.matrixKeys 1 2) bitHash (Attack.passive (.cons true .nil) : Attack 2 0 1)
      demoReadKey = 32 ∧
    outcomes (WC.matrixKeys 1 2) 2 0 1 = 32 := by
  decide

/-- Beyond the boundary of the model: a partial replacement of a closed packet. Two channels of
two bits each, a tag of one bit. The adversary reads the second channel, and in the first packet,
without reading it, zeroes the low bit and keeps the high bit; `Edit` has no such edit. If the low
bit of the packet was zero, Bob always accepts (the first number: there are no outcomes with a
rejection). If it was one, Bob accepts in only 32 outcomes out of 64. Bob's reply reveals this
bit, and together with the second packet seen, the low bit of the key. Hence the ban on partial
replacement in `round_secrecy` is essential. -/
theorem partial_overwrite_reveals_bit :
    (mass (words 2) fun key => mass (words 2) fun mask =>
      mass (WC.matrixKeys 1 2) fun k => mass (words 1) fun pad =>
        if mask &&& 1#2 = 0#2 ∧
          tag (bitHash k) pad (combine (.cons (mask &&& 2#2) (.cons (key ^^^ mask) .nil))) ≠
            tag (bitHash k) pad key then 1 else 0) = 0 ∧
    (mass (words 2) fun key => mass (words 2) fun mask =>
      mass (WC.matrixKeys 1 2) fun k => mass (words 1) fun pad =>
        if mask &&& 1#2 = 1#2 ∧
          tag (bitHash k) pad (combine (.cons (mask &&& 2#2) (.cons (key ^^^ mask) .nil))) =
            tag (bitHash k) pad key then 1 else 0) = 32 := by
  decide

end AuthRound
