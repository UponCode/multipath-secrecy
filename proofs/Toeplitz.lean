import Fidelity

set_option autoImplicit false

/-!
# Toeplitz hash: short hash key

The matrix hash from `WegmanCarter.lean` takes a message of `n + 1` bits and a tag of `w` bits,
with a key of `w · (n + 1)` bits: one column per message bit. Here a tag of the same width is
computed with a key of `n + w` bits. The tag bit with index `p` (indices from zero, from the most
significant bit) is the sum modulo 2 of the products of the message bits (most significant
first) with the key bits at positions `p, p + 1, …, p + n`: the key window shifts by one position
for each tag bit. The matrix with entry `k_{p+i}` is Hankel; after reversing the order of the
message bits it is Toeplitz, and the distribution of differences does not change. This is a
known construction (the Toeplitz hash); it is not new, and the project needs it for the size of
the preload and the length of the data block.

What is proved.

* `Toeplitz.exact_xu`: for a key uniform over all lists of `n + w` bits, the XOR difference of
  the tags of two different messages of `n + 1` bits is uniform: each difference is attained on
  exactly `2^n` keys out of `2^(n+w)`. This is the same property `AuthRound.ExactXU` that the
  project's bounds require of the round hash; for the matrix hash it is proved in
  `AuthRound.matrix_exact_xu`.
* `Toeplitz.axu`: the corollary for the data-tag hash (`WC.AXU`).
* `Toeplitz.hash_xor`: the hash is linear in the message.
* `Toeplitz.lists_once`, `Toeplitz.lists_mem`, `Toeplitz.lists_length`: the key list consists
  of lists of length `n` and contains each such list exactly once, so a choice from it is
  equiprobable over all lists of `n` bits. In meaning this is `n` independent uniform bits;
  the independence of the bits is not recorded as a separate theorem in Lean.
* `Toeplitz.resume_forgery`, `Toeplitz.resume_secret`, `Toeplitz.false_issue`: the three bounds
  of V4.1–V4.2 (`Retry.Resume.resume_forgery_bound`, `Retry.Resume.resume_secrecy`,
  `Retry.Fidelity.false_issue_bound`) with this hash in place of the round hash, and in
  `resume_forgery` and `resume_secret` also in place of the data-tag hash (in `false_issue`
  the data-tag hash is arbitrary). The fractions in the bounds are the same as with the matrix
  hash; the adversary model is the same as in those theorems.

What is not here.

* The work with the initial session (`Retry.Resume.matrix_resume_boot`) is not carried over to
  this hash: there the hash keys are obtained from the output of the initial session by the
  parsing `Boot.matrixSeed`, which is written for the matrix hash. The bounds below are given
  for a ready shared secret, as in `Resume.lean`.
* `Retry.Resume.resume_false_ack_bound` (an event on the log, wider than the actual issue) is
  not repeated separately for this hash; it follows from `exact_xu` in the same way. The
  theorems about a run without interference (`honest_try_zero`, `data_zero`,
  `Retry.Pilot.honest_path`) are stated for any hash and need no new statements.
* The key type is `List Bool` of any length, but in the game the key is taken only from
  `lists (n + w)`. For a key of another length the function `hash` is defined (the scalar
  product is truncated at the shorter list), and nothing is claimed about it then. For this
  function, with a key one bit shorter the distribution of differences is no longer exact:
  the example `Toeplitz.short_key_gap` (messages and tag of two bits each). This is a property
  of `hash` with the truncation in `dot`, not a lower bound on the key length of an
  XOR-universal family.
* The layout of the key into bytes in `pilot/` (the key is stored in whole bytes, the last bit
  of the last byte is not read) is not modeled here.
* The hash key, as in the matrix variant, is one for the whole session and is unknown to the
  adversary; the tags are covered by one-time masks. This is an assumption of the bounds of
  `Resume.lean`; here it is neither weakened nor strengthened.
-/

namespace Toeplitz

open WC (mass)
open Counting
open AuthRound (ExactXU)
open Confirm.Loss (cellsSize)
open Retry
open Retry.Data
open Retry.Resume
open Retry.Fidelity

/-! ## Definitions -/

/-- The sum modulo 2 of the pairwise products of the bits of two lists. The tail of the longer
list is discarded. -/
def dot : List Bool → List Bool → Bool
  | x :: xs, s :: ss => ((x && s) ^^ dot xs ss)
  | _, _ => false

/-- The Toeplitz hash on bit lists: message `x`, key `s`, tag of `w` bits. The most significant
tag bit is the product of the message with the beginning of the key; each next bit is computed
with the key shifted by one position. The matrix entry in row `p` and column `i` is
`s_{p+i}`. -/
def tz : (w : Nat) → List Bool → List Bool → BitVec w
  | 0, _, _ => BitVec.nil
  | w+1, x, s => BitVec.cons (dot x s) (tz w x s.tail)

/-- All lists of `n` bits: every element has length `n` (`lists_mem`), every list of length
`n` occurs exactly once (`lists_once`), and there are `2^n` of them (`lists_length`). -/
def lists : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (lists n).flatMap fun l => [false :: l, true :: l]

/-- Bitwise XOR of two lists; the length of the result is that of the shorter one. -/
def xorL : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a ^^ b) :: xorL as bs
  | _, _ => []

/-- The bits of a string as a list, most significant first. -/
def blist : {n : Nat} → BitVec n → List Bool
  | 0, _ => []
  | n+1, x => x.msb :: blist (x.setWidth n)

/-- The Toeplitz hash of the string `x` with key `k`, tag of `w` bits. In the game, the key for
messages of `n + 1` bits is taken from `lists (n + w)`. -/
def hash {n : Nat} (w : Nat) (k : List Bool) (x : BitVec n) : BitVec w := tz w (blist x) k

/-- Example: message `101`, key `1011`, tag of two bits. The most significant tag bit is
`k₀ ⊕ k₂ = 0`, the least significant is `k₁ ⊕ k₃ = 1`. -/
theorem hash_example : hash 2 [true, false, true, true] (0b101#3) = 0b01#2 := by decide

/-! ## Key lists -/

/-- A sum over lists of `n + 1` bits splits by the first bit. -/
theorem lists_split (n : Nat) (f : List Bool → Nat) :
    mass (lists (n+1)) f = mass (lists n) (fun l => f (false :: l) + f (true :: l)) := by
  show mass ((lists n).flatMap fun l => [false :: l, true :: l]) f = _
  rw [mass_flatMap]
  exact mass_congr _ (fun _ => rfl)

/-- There are exactly `2^n` lists of `n` bits. -/
theorem lists_length (n : Nat) : (lists n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := lists_split n (fun _ => 1)
    rw [mass_const, mass_const, ih] at e
    rw [Nat.pow_succ]
    omega

/-- In the enumeration of the lists of `n` bits, all elements have length `n`. -/
theorem lists_mem : ∀ (n : Nat) (l : List Bool), l ∈ lists n → l.length = n
  | 0, l, h => by
    have e : l = [] := List.mem_singleton.mp h
    rw [e]
    rfl
  | n+1, l, h => by
    have h' : l ∈ (lists n).flatMap fun a => [false :: a, true :: a] := h
    obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp h'
    have len := lists_mem n a ha
    have two : l = false :: a ∨ l = true :: a := by simpa using hl
    rcases two with e | e <;> rw [e] <;> exact congrArg (· + 1) len

/-- Every bit list occurs in the enumeration of the lists of its length exactly once. -/
theorem lists_once : ∀ (k : List Bool),
    mass (lists k.length) (fun l => if l = k then 1 else 0) = 1
  | [] => by decide
  | b :: k => by
    refine Eq.trans ?_ (lists_once k)
    show mass (lists (k.length + 1)) (fun l => if l = b :: k then 1 else 0) = _
    rw [lists_split]
    apply mass_congr
    intro l
    cases b <;> simp

/-! ## Structure of the hash -/

/-- The product with the empty key is zero. -/
theorem dot_nil (z : List Bool) : dot z [] = false := by
  cases z <;> rfl

/-- A zero first message bit shifts the key by one position. -/
theorem dot_false (z k : List Bool) : dot (false :: z) k = dot z k.tail := by
  cases k with
  | nil => exact (dot_nil z).symm
  | cons s k => exact Bool.false_xor _

/-- A zero first message bit: the tag is the same as that of the rest of the message with the
key without its first bit. -/
theorem tz_false : ∀ (w : Nat) (z k : List Bool), tz w (false :: z) k = tz w z k.tail
  | 0, _, _ => rfl
  | w+1, z, k => by
    show BitVec.cons (dot (false :: z) k) (tz w (false :: z) k.tail) =
      BitVec.cons (dot z k.tail) (tz w z k.tail.tail)
    rw [dot_false, tz_false w z k.tail]

/-- The product is linear in the message (for messages of the same length). -/
theorem dot_xor : ∀ (a b k : List Bool), a.length = b.length →
    dot (xorL a b) k = (dot a k ^^ dot b k)
  | [], [], k, _ => by
    have e : dot [] k = false := by cases k <;> rfl
    show dot [] k = (dot [] k ^^ dot [] k)
    rw [e]
    rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, [], _ => rfl
  | x :: a, y :: b, s :: k, h => by
    have ih := dot_xor a b k (Nat.succ.inj h)
    show (((x ^^ y) && s) ^^ dot (xorL a b) k) = (((x && s) ^^ dot a k) ^^ ((y && s) ^^ dot b k))
    rw [ih]
    cases x <;> cases y <;> cases s <;> cases dot a k <;> cases dot b k <;> rfl

/-- The hash on lists is linear in the message (for messages of the same length). -/
theorem tz_xor : ∀ (w : Nat) (a b k : List Bool), a.length = b.length →
    tz w (xorL a b) k = tz w a k ^^^ tz w b k
  | 0, _, _, _, _ => (BitVec.eq_nil _).trans (BitVec.eq_nil _).symm
  | w+1, a, b, k, h => by
    show BitVec.cons (dot (xorL a b) k) (tz w (xorL a b) k.tail) =
      BitVec.cons (dot a k) (tz w a k.tail) ^^^ BitVec.cons (dot b k) (tz w b k.tail)
    rw [BitVec.cons_xor_cons, dot_xor a b k h, tz_xor w a b k.tail h]

/-! ## Counting keys -/

/-- A string with most significant bit `a` and rest `x` equals `y` if and only if the most
significant bit and the rest agree. -/
theorem cons_eq_iff {w : Nat} (a : Bool) (x : BitVec w) (y : BitVec (w+1)) :
    BitVec.cons a x = y ↔ a = y.msb ∧ x = y.setWidth w := by
  constructor
  · intro h
    rw [← h]
    exact ⟨BitVec.msb_cons.symm, BitVec.setWidth_cons.symm⟩
  · intro h
    rw [h.1, h.2]
    exact BitVec.cons_msb_setWidth y

/-- Of the two values of a bit, exactly one gives the required sum with `e`. -/
theorem two_bits (e d : Bool) (P : Prop) [Decidable P] :
    (if (false ^^ e) = d ∧ P then 1 else 0) + (if (true ^^ e) = d ∧ P then 1 else 0) =
      if P then 1 else 0 := by
  by_cases hP : P <;> cases e <;> cases d <;> simp [hP]

/-- A message with a one in the first bit: every tag is obtained on exactly `2^n` keys out of
`n + w` bits. The first key bit is uniquely determined by the most significant tag bit and the
remaining key bits; the same then holds for the key without its first bit. The number `n` here
is arbitrary and is not tied to the message length: if the message is longer than the key
window, the product is truncated. -/
theorem count_true (z : List Bool) (n : Nat) : ∀ (w : Nat) (delta : BitVec w),
    mass (lists (n + w)) (fun k => if tz w (true :: z) k = delta then 1 else 0) = 2^n
  | 0, delta => by
    show mass (lists n) (fun k => if tz 0 (true :: z) k = delta then 1 else 0) = 2^n
    have e : ∀ k : List Bool, (if tz 0 (true :: z) k = delta then 1 else 0) = 1 :=
      fun k => ite_eq_left ((BitVec.eq_nil _).trans (BitVec.eq_nil _).symm)
    rw [mass_congr _ e, mass_const, lists_length, Nat.mul_one]
  | w+1, delta => by
    show mass (lists ((n + w) + 1)) (fun k => if tz (w+1) (true :: z) k = delta then 1 else 0) =
      2^n
    rw [lists_split, ← count_true z n w (delta.setWidth w)]
    apply mass_congr
    intro l
    show (if BitVec.cons ((true && false) ^^ dot z l) (tz w (true :: z) l) = delta then 1 else 0) +
        (if BitVec.cons ((true && true) ^^ dot z l) (tz w (true :: z) l) = delta then 1 else 0) =
      if tz w (true :: z) l = delta.setWidth w then 1 else 0
    rw [← two_bits (dot z l) delta.msb (tz w (true :: z) l = delta.setWidth w)]
    simp only [cons_eq_iff, Bool.true_and]

/-- A nonzero message of `n + 1` bits: every tag is obtained on exactly `2^n` keys out of
`n + w` bits. -/
theorem count_tz : ∀ (z : List Bool) (n : Nat), z.length = n + 1 → z.any id = true →
    ∀ (w : Nat) (delta : BitVec w),
      mass (lists (n + w)) (fun k => if tz w z k = delta then 1 else 0) = 2^n
  | [], _, len, _ => nomatch len
  | true :: z, n, _, _ => count_true z n
  | false :: z, 0, len, hany => by
    have e : z = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
    rw [e] at hany
    exact nomatch hany
  | false :: z, n+1, len, hany => by
    intro w delta
    have ih := count_tz z n (Nat.succ.inj len) hany w delta
    rw [Nat.add_right_comm n 1 w, lists_split]
    have e : ∀ l : List Bool,
        (if tz w (false :: z) (false :: l) = delta then 1 else 0) +
          (if tz w (false :: z) (true :: l) = delta then 1 else 0) =
        (if tz w z l = delta then 1 else 0) + (if tz w z l = delta then 1 else 0) := by
      intro l
      rw [tz_false, tz_false]
      rfl
    rw [mass_congr _ e, mass_add, ih, Nat.pow_succ]
    omega

/-! ## Bits of a string -/

/-- For a string of `n` bits, the list of bits has length `n`. -/
theorem blist_length : ∀ {n : Nat} (x : BitVec n), (blist x).length = n
  | 0, _ => rfl
  | n+1, x => congrArg (· + 1) (blist_length (x.setWidth n))

/-- The bits of the XOR of two strings are the bitwise XOR of their bits. -/
theorem blist_xor : ∀ {n : Nat} (x y : BitVec n), blist (x ^^^ y) = xorL (blist x) (blist y)
  | 0, _, _ => rfl
  | n+1, x, y => by
    show (x ^^^ y).msb :: blist ((x ^^^ y).setWidth n) =
      (x.msb ^^ y.msb) :: xorL (blist (x.setWidth n)) (blist (y.setWidth n))
    rw [BitVec.msb_xor, BitVec.setWidth_xor, blist_xor]

/-- Different strings have different bit lists. -/
theorem blist_injective : ∀ {n : Nat} (x y : BitVec n), blist x = blist y → x = y
  | 0, x, y, _ => by rw [BitVec.eq_nil x, BitVec.eq_nil y]
  | n+1, x, y, h => by
    have hh : x.msb = y.msb ∧ blist (x.setWidth n) = blist (y.setWidth n) := List.cons.inj h
    have tail := blist_injective _ _ hh.2
    calc x = BitVec.cons x.msb (x.setWidth n) := (BitVec.cons_msb_setWidth x).symm
      _ = BitVec.cons y.msb (y.setWidth n) := by rw [hh.1, tail]
      _ = y := BitVec.cons_msb_setWidth y

/-- Two lists of the same length whose XOR contains no ones are equal. -/
theorem xorL_none : ∀ (a b : List Bool), a.length = b.length → (xorL a b).any id = false →
    a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | x :: a, y :: b, h, hnone => by
    have split : (x ^^ y) = false ∧ (xorL a b).any id = false := by
      have e : ((x ^^ y) || (xorL a b).any id) = false := hnone
      cases hx : (x ^^ y) <;> cases ha : (xorL a b).any id <;> rw [hx, ha] at e <;>
        first | exact ⟨rfl, rfl⟩ | exact nomatch e
    have tail := xorL_none a b (Nat.succ.inj h) split.2
    have head : x = y := by
      cases x <;> cases y <;> first | rfl | exact nomatch split.1
    rw [head, tail]

/-- The XOR of two lists of the same length has the same length. -/
theorem xorL_length : ∀ (a b : List Bool), a.length = b.length → (xorL a b).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: a, _ :: b, h => congrArg (· + 1) (xorL_length a b (Nat.succ.inj h))

/-! ## Properties of the family -/

/-- The Toeplitz hash is linear in the message for any key. -/
theorem hash_xor {n : Nat} (w : Nat) (k : List Bool) (x y : BitVec n) :
    hash w k (x ^^^ y) = hash w k x ^^^ hash w k y := by
  unfold hash
  rw [blist_xor, tz_xor w _ _ k ((blist_length x).trans (blist_length y).symm)]

/-- The Toeplitz hash on strings of `n + 1` bits with a key of `n + w` bits is an exact
XOR-universal family: there are `2^(n+w)` keys, and for any two different messages each XOR
difference of the tags is attained on exactly `2^n` of them. The key is any list of `n + w`
bits, each occurring once (`lists_once`). For comparison, the matrix hash
(`AuthRound.matrix_exact_xu`) on the same messages and with a tag of the same width has a key
of `w · (n + 1)` bits. -/
theorem exact_xu (w n : Nat) : ExactXU (lists (n + w)) (hash (n := n+1) w) (2^n) := by
  constructor
  · rw [lists_length, Nat.pow_add]
  · intro m x ne delta
    have len : (blist x).length = (blist m).length := (blist_length x).trans (blist_length m).symm
    have hany : (xorL (blist x) (blist m)).any id = true := by
      cases h : (xorL (blist x) (blist m)).any id with
      | true => rfl
      | false => exact absurd (blist_injective x m (xorL_none _ _ len h)) ne
    have e : ∀ k : List Bool,
        (if hash w k x ^^^ hash w k m = delta then 1 else 0) =
          if tz w (xorL (blist x) (blist m)) k = delta then 1 else 0 := by
      intro k
      rw [tz_xor w _ _ k len]
      rfl
    show mass (lists (n + w)) (fun k => if hash w k x ^^^ hash w k m = delta then 1 else 0) = 2^n
    rw [mass_congr _ e]
    exact count_tz _ n ((xorL_length _ _ len).trans (blist_length x)) hany w delta

/-- A corollary for the data-tag hash: each XOR difference of the tags of two different
messages is attained on at most `2^n` keys out of `2^(n+w)`. -/
theorem axu (w n : Nat) : WC.AXU (lists (n + w)) (hash (n := n+1) w) (2^n) :=
  fun m x ne delta => Nat.le_of_eq ((exact_xu w n).2 m x ne delta)

/-- A boundary example for this function: with a key one bit shorter, the distribution of
differences stops being exact. Messages of two bits, tag of two bits, key of two bits instead of
three: `dot` is truncated at the key, and for the messages `00` and `01` the tag difference `01`
is not obtained on any key. The example gives no general lower bound on the key length. -/
theorem short_key_gap :
    WC.diffCount (lists 2) (hash (n := 2) 2) (0b00#2) (0b01#2) (0b01#2) = 0 := by decide

/-! ## The V4.1–V4.2 bounds with the Toeplitz hash -/

/-- The message length of the round hash minus one bit. The message of the round hash is the
round output of `(d+1) + v + c + 2(w+1)` bits. -/
abbrev roundBits (d v w c : Nat) : Nat := (((d+1) + v) + c) + ((w+1) + w)

/-- The keys of the round hash: all lists of `(d+1) + v + c + 2(w+1) + w` bits. -/
abbrev roundKeys (d v w c : Nat) : List (List Bool) := lists (roundBits d v w c + (w+1))

/-- The keys of the data-tag hash: all lists of `d + v` bits (a message of `d + 1` bits, a tag
of `v` bits). -/
abbrev dataKeys (d v : Nat) : List (List Bool) := lists (d + v)

/-- Authenticity with a deferred acknowledgement and restarts, both hashes Toeplitz. The
model, the adversary strategy and the bad outcome are those of
`Retry.Resume.resume_forgery_bound`: Bob's answer reaches Alice at any time, any number of
times, or does not arrive; the devices restart between steps; the adversary fixes the content
of the answer to an attempt no later than Bob's answer to it. The bound is given for a ready
shared secret: the start is `p` shared spare masks; the work with the initial session is not
carried over to this hash. The round hash key is `(d+1) + v + c + 2(w+1) + w` uniform bits, the
data-tag hash key is `d + v` uniform bits; both are unknown to the adversary. The fraction of
variants with a bad outcome is at most
`r / 2^v + 4r · (1 / 2^((d+1)+v+c+2(w+1)) + 1 / 2^(w+1))`, the same fraction as with the matrix
hash. Here `r` is the number of attempts and adversary sendings; answers and restarts of steps
do not count. -/
theorem resume_forgery {d v w c m r : Nat} (dir : Nat → Bool) (p : Nat)
    (plan : APlan (d+1) v (w+1) c m r) (incomplete : plan.Incomplete) :
    ((roundKeys d v w c).length * 2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^(((d+1) + v) + c))^r *
        mass (dataKeys d v) (fun kd =>
          realSum (roundKeys d v w c) (hash (w+1)) (start p)
            (compile (hash v kd) dir badV State.start (play dir p plan))) ≤
      ((roundKeys d v w c).length * 2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
          ((roundKeys d v w c).length * (cellsSize (mconc (w+1)) (start p) *
            (r * 2^d * vol (d+1) v (w+1) c m r))) +
        (dataKeys d v).length * (cellsSize (mconc (w+1)) (start p) *
          slack (roundKeys d v w c) (2^(roundBits d v w c)) (((d+1) + v) + c) (w+1) m r) :=
  resume_forgery_bound (exact_xu (w+1) (roundBits d v w c)) (axu v d)
    (by rw [lists_length, Nat.pow_add]; exact Nat.le_refl _) dir p plan incomplete

/-- Data secrecy with a deferred acknowledgement and restarts, both hashes Toeplitz. The
model and the log given to the check are those of `Retry.Resume.resume_secrecy`: two strategies
differ only in their messages, and the check sees the game log from `RetryData.lean` and only
it. The bound is given for a ready shared secret: the start is `p` shared spare masks; the work
with the initial session is not carried over to this hash. The check fires on the first
strategy no more often than on the second, with a tolerance of
`8r · (1 / 2^((d+1)+v+c+2(w+1)) + 1 / 2^(w+1))` in fractions. The guarantee refers to this
log; secrecy against direct observation of events that are not in the log is not claimed. -/
theorem resume_secret {d v w c m r : Nat} (dir : Nat → Bool) (p : Nat)
    (plan0 plan1 : APlan (d+1) v (w+1) c m r) (inc0 : plan0.Incomplete)
    (inc1 : plan1.Incomplete) (same : plan0.blank = plan1.blank)
    (T : List (Event (d+1) v (w+1) c m) → Bool) :
    ((roundKeys d v w c).length * 2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^(((d+1) + v) + c))^r *
        mass (dataKeys d v) (fun kd =>
          realSum (roundKeys d v w c) (hash (w+1)) (start p)
            (compile (hash v kd) dir (logV T) State.start (play dir p plan0))) ≤
      ((roundKeys d v w c).length * 2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
          (2^(((d+1) + v) + c))^r *
          mass (dataKeys d v) (fun kd =>
            realSum (roundKeys d v w c) (hash (w+1)) (start p)
              (compile (hash v kd) dir (logV T) State.start (play dir p plan1))) +
        (dataKeys d v).length * (2 * (cellsSize (mconc (w+1)) (start p) *
          slack (roundKeys d v w c) (2^(roundBits d v w c)) (((d+1) + v) + c) (w+1) m r)) :=
  resume_secrecy (dataKeys d v) (hash v) (exact_xu (w+1) (roundBits d v w c)) dir p plan0 plan1
    inc0 inc1 same T

/-- An actual false key issue with a deferred acknowledgement and restarts, the round hash
Toeplitz, the data-tag hash arbitrary. The model and the event are those of
`Retry.Fidelity.false_issue_bound`: on delivery of an answer, Alice issued the key of an
attempt that Bob rejected. The fraction of variants with this event is at most
`r / 2^c + 4r · (1 / 2^((d+1)+v+c+2(w+1)) + 1 / 2^(w+1))`; the inequality is written
multiplied by `2^c`. The adversary chooses the string for an attempt no later than Bob's answer
to it. Issues after an adversary's own sending accepted by Bob are not counted: the game ends on it.
The bound is given for a ready shared secret: the start is `p` shared spare masks. -/
theorem false_issue {d v w c m r : Nat} (h : BitVec (d+1) → BitVec v) (dir : Nat → Bool)
    (p : Nat) (plan : APlan (d+1) v (w+1) c m r) (incomplete : plan.Incomplete) :
    2^c * (((roundKeys d v w c).length * 2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^(((d+1) + v) + c))^r *
        realSum (roundKeys d v w c) (hash (w+1)) (start p) (watch h dir wrongW p plan)) ≤
      ((roundKeys d v w c).length * 2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
          ((roundKeys d v w c).length * (cellsSize (mconc (w+1)) (start p) *
            (r * vol (d+1) v (w+1) c m r))) +
        2^c * (cellsSize (mconc (w+1)) (start p) *
          slack (roundKeys d v w c) (2^(roundBits d v w c)) (((d+1) + v) + c) (w+1) m r) :=
  false_issue_bound (exact_xu (w+1) (roundBits d v w c)) h dir p plan incomplete

end Toeplitz
