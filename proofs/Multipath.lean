import WegmanCarter
import PublicKeyGrowth

set_option autoImplicit false

/-!
# Key delivery over several channels: the model and passive secrecy

Between Alice and Bob there are `m + 1` channels. Alice splits a key of length `L` bits into
`m + 1` packets of the same length and sends one packet per channel. Bob receives all the packets
exactly as sent and reassembles the key. The number of channels is written as `m + 1`: there is
always at least one channel, and there are exactly `m` masks.

* `combine_split` — correctness (T1): Bob reassembles Alice's key.
* `mask_count_exact` — the exact count: each observation of an incomplete set of channels is
  given by exactly `(2^L)^(m - t)` tuples of masks, where `t` is the number of channels
  accessible to the adversary.
* `partial_view_perfect_secrecy` — perfect secrecy in counting form (T2): the number of mask
  tuples giving a given observation does not depend on the key.
* `all_tapped_mask_count` — the bound: if all channels are accessible, the observation
  determines the key.
* Section "Two channels": for `m = 1` the definitions coincide with `PublicKeyGrowth.TwoPaths`.

What is assumed and where it is recorded:
* A2, private randomness. The masks are a tuple of `m` strings of `L` bits. The count in
  `maskCount` runs over the list `tapes (words L) m`, in which each tuple occurs exactly once:
  the masks are uniform and independent of each other and of the key.
* A1, incomplete observation. The channels marked in the set `taps` are accessible to the
  adversary. The condition of the secrecy theorems is `tapped taps ≤ m`: at most `m` channels
  out of `m + 1` are accessible. The set `taps` is arbitrary, and `split` does not depend on it:
  the parties do not know which channels are being tapped.
* The adversary is passive: it reads the packets of the accessible channels and changes nothing.
  It is computationally unbounded: the secrecy theorems are equalities of numbers, and the
  adversary's strategy does not enter into them.
* One round. The masks are used once. The set `taps` is fixed for the whole round and does not
  depend on the contents of the packets.

What is not here: an adversary that replaces, delays or destroys packets; an adversary that
chooses the next channel by the packets already read; several rounds. The module asserts
nothing about whether A1 holds in any network.
-/

namespace Multipath

open WC (Tape tapes words mass)
open PublicKeyGrowth (TwoPaths.Path TwoPaths.send TwoPaths.recover TwoPaths.observe)

/-! ## Splitting and reassembling the key -/

/-- Reassembling the key: the XOR of all packets of the tuple. For the empty tuple this is the
zero string. -/
def combine {L : Nat} : {n : Nat} → Tape (BitVec L) n → BitVec L
  | _, .nil => 0
  | _, .cons packet rest => packet ^^^ combine rest

/-- A tuple with an element appended at the end. -/
def snoc {T : Type} : {n : Nat} → Tape T n → T → Tape T (n+1)
  | _, .nil, x => .cons x .nil
  | _, .cons head tail, x => .cons head (snoc tail x)

/-- Splitting the key into `m + 1` packets. The first `m` packets are Alice's masks, the last
packet is the XOR of the key with all the masks. The masks are not known to Bob in advance. For
`m = 0` the only packet equals the key itself. -/
def split {L m : Nat} (key : BitVec L) (masks : Tape (BitVec L) m) : Tape (BitVec L) (m+1) :=
  snoc masks (key ^^^ combine masks)

private theorem combine_snoc {L n : Nat} (packets : Tape (BitVec L) n) (x : BitVec L) :
    combine (snoc packets x) = combine packets ^^^ x := by
  induction packets with
  | nil => simp [combine, snoc]
  | cons p ps ih => simp [combine, snoc, ih, BitVec.xor_assoc]

/-- Correctness (T1). Bob, having received all `m + 1` packets unchanged, reassembles Alice's key
for any masks. Delivery without loss or modification is recorded by `combine` being applied
directly to the result of `split`. -/
theorem combine_split {L m : Nat} (key : BitVec L) (masks : Tape (BitVec L) m) :
    combine (split key masks) = key := by
  rw [split, combine_snoc, BitVec.xor_comm key, OTP.xor_cancel_left]

private theorem split_cons {L m : Nat} (key a : BitVec L) (rest : Tape (BitVec L) m) :
    split key (.cons a rest) = .cons a (split (key ^^^ a) rest) := by
  simp [split, snoc, combine, BitVec.xor_assoc]

/-! ## What the adversary sees -/

/-- The number of channels accessible to the adversary: how many times `true` occurs in the
tuple. -/
def tapped : {n : Nat} → Tape Bool n → Nat
  | _, .nil => 0
  | _, .cons tap rest => (if tap then 1 else 0) + tapped rest

/-- The observation of a passive adversary. In a channel marked `true` it sees the whole packet,
in a channel marked `false` it sees nothing. The places are preserved: the adversary knows
which channel each seen packet came from. Beyond this it gets nothing: neither masks, nor the
key, nor the packets of closed channels. The set `taps` is a separate argument and does not
depend on the packets. -/
def observe {L : Nat} : {n : Nat} → Tape Bool n → Tape (BitVec L) n → Tape (Option (BitVec L)) n
  | _, .nil, .nil => .nil
  | _, .cons tap taps, .cons packet rest =>
    .cons (if tap then some packet else none) (observe taps rest)

/-- The number of mask tuples for which an adversary with access `taps` sees exactly `view` if
the key equals `key`. All tuples of `m` masks of `L` bits are enumerated, each once; there are
`(2^L)^m` of them. With uniform independent masks the ratio of `maskCount` to `(2^L)^m` is the
probability of observing `view` under the key `key`. -/
def maskCount {L m : Nat} (taps : Tape Bool (m+1)) (key : BitVec L)
    (view : Tape (Option (BitVec L)) (m+1)) : Nat :=
  (tapes (words L) m).countP (fun masks => decide (observe taps (split key masks) = view))

/-! ### Auxiliary counting lemmas -/

private theorem tapped_le {n : Nat} (taps : Tape Bool n) : tapped taps ≤ n := by
  induction taps with
  | nil => exact Nat.le_refl 0
  | cons tap rest ih => cases tap <;> simp [tapped] <;> omega

private theorem mass_congr {X : Type} (xs : List X) {f g : X → Nat}
    (h : ∀ x, f x = g x) : mass xs f = mass xs g := by
  rw [show f = g from funext h]

private theorem mass_const {X : Type} (xs : List X) (c : Nat) :
    mass xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simpa [mass, Nat.succ_mul, Nat.add_comm] using congrArg (c + ·) ih

private theorem mass_scale {X : Type} (xs : List X) (f : X → Nat) (c : Nat) :
    mass xs (fun x => f x * c) = mass xs f * c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    change f x * c + mass xs _ = (f x + mass xs f) * c
    rw [ih, Nat.add_mul]

private theorem mass_hit {X : Type} [DecidableEq X] (xs : List X) (y : X) :
    mass xs (fun x => if x = y then 1 else 0) = xs.count y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if x = y then 1 else 0) + mass xs _ = _
    rw [ih, List.count_cons]
    by_cases e : x = y <;> simp [e, Nat.add_comm]

private theorem words_mem {w : Nat} (x : BitVec w) : x ∈ words w :=
  List.mem_map.mpr ⟨x.toFin, List.mem_finRange _, rfl⟩

private theorem words_nodup (w : Nat) : (words w).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp
    (fun {_ _} ne eq => ne (congrArg BitVec.toFin eq)))

/-- Every string occurs in `words` exactly once. -/
private theorem one_word {w : Nat} (y : BitVec w) :
    mass (words w) (fun x => if x = y then 1 else 0) = 1 := by
  rw [mass_hit]
  exact (List.nodup_iff_count_of_mem.mp (words_nodup w)) y (words_mem y)

/-- A sum over all strings in which exactly one term is nonzero. -/
private theorem mass_pick {w : Nat} (y : BitVec w) (f : BitVec w → Nat) :
    mass (words w) (fun x => if x = y then f x else 0) = f y := by
  have e : (fun x => if x = y then f x else 0) = (fun x => (if x = y then 1 else 0) * f y) := by
    funext x
    by_cases h : x = y <;> simp [h]
  rw [e, mass_scale, one_word, Nat.one_mul]

private theorem xor_move {w : Nat} (p c k : BitVec w) : p ^^^ c = k ↔ c = k ^^^ p := by
  constructor
  · intro h
    rw [← h, BitVec.xor_comm p c, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · intro h
    rw [h, BitVec.xor_comm k p, OTP.xor_cancel_left]

/-- The equation `c = key ⊕ a` has exactly one solution `a`. -/
private theorem one_solution {w : Nat} (c key : BitVec w) :
    mass (words w) (fun a => if c = key ^^^ a then 1 else 0) = 1 := by
  have e : (fun a : BitVec w => if c = key ^^^ a then 1 else 0) =
      (fun a => if a = c ^^^ key then 1 else 0) := by
    funext a
    have iff := xor_move key a c
    by_cases h : a = c ^^^ key
    · rw [ite_eq_left h, ite_eq_left (iff.mpr h).symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (iff.mp h'.symm))]
  rw [e, one_word]

/-- Counting over tuples of length `n + 1`: first the first element, then the rest. -/
private theorem countP_tapes {T : Type} (alphabet : List T) (n : Nat) (p : Tape T (n+1) → Bool) :
    (tapes alphabet (n+1)).countP p =
      mass alphabet (fun a => (tapes alphabet n).countP (fun t => p (.cons a t))) := by
  rw [tapes]
  generalize tapes alphabet n = ys
  induction alphabet with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_map, ih]
    rfl

/-- The first channel is closed: the first mask can be anything. -/
private theorem maskCount_closed {L m : Nat} (taps : Tape Bool (m+1)) (key : BitVec L)
    (view : Tape (Option (BitVec L)) (m+1)) :
    maskCount (.cons false taps) key (.cons none view) =
      mass (words L) (fun a => maskCount taps (key ^^^ a) view) := by
  unfold maskCount
  rw [countP_tapes]
  apply mass_congr
  intro a
  congr 1
  funext rest
  simp [split_cons, observe]

/-- The first channel is open: the first mask equals the seen packet. -/
private theorem maskCount_open {L m : Nat} (taps : Tape Bool (m+1)) (key p : BitVec L)
    (view : Tape (Option (BitVec L)) (m+1)) :
    maskCount (.cons true taps) key (.cons (some p) view) = maskCount taps (key ^^^ p) view := by
  have pick : mass (words L) (fun a => if a = p then maskCount taps (key ^^^ a) view else 0) =
      maskCount taps (key ^^^ p) view := mass_pick p (fun a => maskCount taps (key ^^^ a) view)
  rw [← pick]
  unfold maskCount
  rw [countP_tapes]
  apply mass_congr
  intro a
  by_cases h : a = p
  · subst h
    rw [ite_eq_left rfl]
    congr 1
    funext rest
    simp [split_cons, observe]
  · rw [ite_eq_right h]
    apply List.countP_eq_zero.mpr
    intro rest _
    simp [split_cons, observe, h]

/-- The general counting formula. If at least one channel is closed, the count equals
`(2^L)^(m - t)`. If all are open, the observation is compatible with the key for exactly one
tuple of masks, and only when the reassembly of the seen packets gives this key. -/
private theorem mask_count_formula {L : Nat} : ∀ {m : Nat} (taps : Tape Bool (m+1))
    (key : BitVec L) (packets : Tape (BitVec L) (m+1)),
    maskCount taps key (observe taps packets) =
      if tapped taps ≤ m then (2^L)^(m - tapped taps)
      else if combine packets = key then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro taps key packets
    cases taps with | cons tap t =>
    cases t
    cases packets with | cons p q =>
    cases q
    cases tap
    · simp [maskCount, tapes, observe, split, snoc, combine, tapped]
    · simp [maskCount, tapes, observe, split, snoc, combine, tapped, eq_comm]
  | succ m ih =>
    intro taps key packets
    cases taps with | cons tap taps' =>
    cases packets with | cons p ps =>
    have le := tapped_le taps'
    cases tap
    · -- the first channel is closed
      have count : tapped (Tape.cons false taps') = tapped taps' := by simp [tapped]
      show maskCount (.cons false taps') key (.cons none (observe taps' ps)) = _
      rw [maskCount_closed, mass_congr _ (fun a => ih taps' (key ^^^ a) ps), count, ite_eq_left le]
      by_cases ht : tapped taps' ≤ m
      · simp only [ite_eq_left ht]
        rw [mass_const, WC.words_length]
        have e : m + 1 - tapped taps' = (m - tapped taps') + 1 := by omega
        rw [e, Nat.pow_succ, Nat.mul_comm]
      · have full : tapped taps' = m + 1 := by omega
        simp only [ite_eq_right ht]
        rw [one_solution, full, Nat.sub_self, Nat.pow_zero]
    · -- the first channel is open
      have count : tapped (Tape.cons true taps') = 1 + tapped taps' := by simp [tapped]
      show maskCount (.cons true taps') key (.cons (some p) (observe taps' ps)) = _
      rw [maskCount_open, ih, count]
      by_cases ht : tapped taps' ≤ m
      · have some_closed : 1 + tapped taps' ≤ m + 1 := by omega
        have e : m + 1 - (1 + tapped taps') = m - tapped taps' := by omega
        rw [ite_eq_left ht, ite_eq_left some_closed, e]
      · have all_open : ¬(1 + tapped taps' ≤ m + 1) := by omega
        have unfold_combine : combine (Tape.cons p ps) = p ^^^ combine ps := rfl
        have iff := xor_move p (combine ps) key
        rw [ite_eq_right ht, ite_eq_right all_open, unfold_combine]
        by_cases hc : combine ps = key ^^^ p
        · rw [ite_eq_left hc, ite_eq_left (iff.mpr hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (iff.mp h))]

/-- The exact count. The adversary is passive and at most `m` channels out of `m + 1` are
accessible to it. Then for any key and any contents of the accessible channels (the `true`
positions of the tuple `packets`; its other positions play no role) this observation is given by
exactly `(2^L)^(m - tapped taps)` mask tuples out of `(2^L)^m`. The number depends neither on
the key nor on the seen values. The length `L` is arbitrary. -/
theorem mask_count_exact {L m : Nat} (taps : Tape Bool (m+1)) (incomplete : tapped taps ≤ m)
    (key : BitVec L) (packets : Tape (BitVec L) (m+1)) :
    maskCount taps key (observe taps packets) = (2^L)^(m - tapped taps) := by
  rw [mask_count_formula, ite_eq_left incomplete]

/-- The limit of applicability. If all `m + 1` channels are accessible to the adversary, the
observation is compatible with the key only when the reassembly of the seen packets gives this
key: the count is one for the key `combine packets` and zero for any other. Such an observation
fully determines the key, that is, the condition `tapped taps ≤ m` in the secrecy theorems
cannot be dropped. -/
theorem all_tapped_mask_count {L m : Nat} (taps : Tape Bool (m+1)) (all : tapped taps = m + 1)
    (key : BitVec L) (packets : Tape (BitVec L) (m+1)) :
    maskCount taps key (observe taps packets) = if combine packets = key then 1 else 0 := by
  have none_closed : ¬(tapped taps ≤ m) := by omega
  rw [mask_count_formula, ite_eq_right none_closed]

/-- The closed places of an observation, filled with zeros. Needed only in the proof. -/
private def fill {L : Nat} : {n : Nat} → Tape (Option (BitVec L)) n → Tape (BitVec L) n
  | _, .nil => .nil
  | _, .cons v view => .cons (v.getD 0) (fill view)

/-- If the observation is possible at all, the tuple obtained by filling with zeros gives it
too. -/
private theorem observe_fill {L n : Nat} (taps : Tape Bool n) :
    ∀ (packets : Tape (BitVec L) n) (view : Tape (Option (BitVec L)) n),
      observe taps packets = view → observe taps (fill view) = view := by
  induction taps with
  | nil =>
    intro packets view _
    cases view
    rfl
  | cons tap taps ih =>
    intro packets view h
    cases packets with | cons p ps =>
    cases view with | cons v view' =>
    simp only [observe, WC.Tape.cons.injEq] at h
    obtain ⟨hv, htail⟩ := h
    subst hv
    simp only [fill, observe, WC.Tape.cons.injEq]
    refine ⟨?_, ih ps view' htail⟩
    cases tap <;> simp

/-- Perfect secrecy in counting form (T2). The adversary is passive, computationally unbounded,
and at most `m` channels out of `m + 1` are accessible to it; which ones is arbitrary. Then for
any two keys and any observation the number of mask tuples giving this observation is the same.
With uniform masks independent of the key, the probability of each observation does not depend
on the key, hence the observation does not change the distribution of the key, whatever it is.
The key length `L` is arbitrary. The observation `view` is arbitrary; for an impossible one both
numbers are zero. -/
theorem partial_view_perfect_secrecy {L m : Nat} (taps : Tape Bool (m+1))
    (incomplete : tapped taps ≤ m) (key key' : BitVec L)
    (view : Tape (Option (BitVec L)) (m+1)) :
    maskCount taps key view = maskCount taps key' view := by
  by_cases possible : observe taps (fill view) = view
  · have e := mask_count_exact taps incomplete key (fill view)
    have e' := mask_count_exact taps incomplete key' (fill view)
    rw [possible] at e e'
    exact e.trans e'.symm
  · have zero : ∀ k : BitVec L, maskCount taps k view = 0 := by
      intro k
      apply List.countP_eq_zero.mpr
      intro masks _ hit
      exact possible (observe_fill taps _ view (of_decide_eq_true hit))
    rw [zero key, zero key']

/-! ## Two channels: agreement with `TwoPaths` -/

/-- A tuple of two packets as a pair: the first channel is the left route, the second the right
route. -/
def toPair {L : Nat} : Tape (BitVec L) 2 → BitVec L × BitVec L
  | .cons first (.cons second .nil) => (first, second)

/-- A route from `TwoPaths` as a set of accessible channels: one of the two. -/
def pathTaps : TwoPaths.Path → Tape Bool 2
  | .left => .cons true (.cons false .nil)
  | .right => .cons false (.cons true .nil)

/-- The observation of one channel out of two: the value `seen` at the place of the route
`path`. -/
def pathView {L : Nat} (path : TwoPaths.Path) (seen : BitVec L) : Tape (Option (BitVec L)) 2 :=
  match path with
  | .left => .cons (some seen) (.cons none .nil)
  | .right => .cons none (.cons (some seen) .nil)

/-- For two channels the splitting coincides with `TwoPaths.send`. -/
theorem split_two_eq_send {L : Nat} (key mask : BitVec L) :
    toPair (split key (.cons mask .nil)) = TwoPaths.send key mask := by
  simp [split, snoc, combine, toPair, TwoPaths.send]

/-- For two channels the reassembly coincides with `TwoPaths.recover`. -/
theorem combine_two_eq_recover {L : Nat} (packets : Tape (BitVec L) 2) :
    combine packets = TwoPaths.recover (toPair packets) := by
  cases packets with | cons a rest =>
  cases rest with | cons b rest =>
  cases rest
  simp [combine, toPair, TwoPaths.recover, BitVec.xor_comm]

/-- For two channels the observation of one route contains exactly the same as
`TwoPaths.observe`. -/
theorem observe_one_of_two {L : Nat} (path : TwoPaths.Path) (packets : Tape (BitVec L) 2) :
    observe (pathTaps path) packets = pathView path (TwoPaths.observe path (toPair packets)) := by
  cases packets with | cons a rest =>
  cases rest with | cons b rest =>
  cases rest
  cases path <;> rfl

/-- With two channels and one accessible, for any key and seen value there is exactly one mask
tuple, that is, one mask. In `TwoPaths.one_path_perfect_secrecy` the same is said in words as
"there exists a unique mask". -/
theorem one_of_two_mask_count {L : Nat} (path : TwoPaths.Path) (key seen : BitVec L) :
    maskCount (pathTaps path) key (pathView path seen) = 1 := by
  have view_eq : pathView path seen = observe (pathTaps path) (.cons seen (.cons seen .nil)) := by
    cases path <;> rfl
  have one : tapped (pathTaps path) = 1 := by cases path <;> rfl
  rw [view_eq, mask_count_exact (pathTaps path) (Nat.le_of_eq one) key, one]
  rfl

/-! ## Example -/

/-- The key of the example: the three bits `101`. -/
def demoKey : BitVec 3 := 0b101#3

/-- The masks of the example: `011` and `100`. -/
def demoMasks : Tape (BitVec 3) 2 := .cons 0b011#3 (.cons 0b100#3 .nil)

/-- In the example the first and third channels out of three are accessible to the adversary. -/
def demoTaps : Tape Bool 3 := .cons true (.cons false (.cons true .nil))

/-- The definitions are nonempty. Three channels of three bits: the packets `011`, `100`, `010`;
Bob reassembles `101`; two channels out of three are accessible to the adversary, which sees
`011` and `010`; the same observation is given by the key `000` with the masks `011` and `001`;
for the key `101` this observation is given by exactly one mask tuple. -/
theorem demo :
    split demoKey demoMasks = .cons 0b011#3 (.cons 0b100#3 (.cons 0b010#3 .nil)) ∧
    combine (split demoKey demoMasks) = demoKey ∧
    tapped demoTaps ≤ 2 ∧
    observe demoTaps (split demoKey demoMasks) =
      .cons (some 0b011#3) (.cons none (.cons (some 0b010#3) .nil)) ∧
    observe demoTaps (split 0b000#3 (.cons 0b011#3 (.cons 0b001#3 .nil))) =
      observe demoTaps (split demoKey demoMasks) ∧
    maskCount demoTaps demoKey (observe demoTaps (split demoKey demoMasks)) = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact (mask_count_exact demoTaps (by decide) demoKey (split demoKey demoMasks)).trans (by decide)

/-- An example for `all_tapped_mask_count`. Two channels of one bit, both accessible to the
adversary: the observation `(0, 0)` is given by one mask under the key `0` and by none under the
key `1`. The count depends on the key; there is no perfect secrecy. -/
theorem both_channels_leak :
    maskCount (.cons true (.cons true .nil)) 0#1 (.cons (some 0#1) (.cons (some 0#1) .nil)) = 1 ∧
    maskCount (.cons true (.cons true .nil)) 1#1 (.cons (some 0#1) (.cons (some 0#1) .nil)) =
      0 := by
  constructor
  · exact (all_tapped_mask_count (.cons true (.cons true .nil)) (by decide) 0#1
      (.cons 0#1 (.cons 0#1 .nil))).trans (by decide)
  · exact (all_tapped_mask_count (.cons true (.cons true .nil)) (by decide) 1#1
      (.cons 0#1 (.cons 0#1 .nil))).trans (by decide)

end Multipath
