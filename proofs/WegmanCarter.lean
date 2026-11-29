import Std

/-!
# Wegman–Carter authentication with a visible receiver response

Lean 4.36.0. The module is self-contained. The tag is `hash seed message ^^^ pad`.
One secret hash key serves the whole session. Each sending gets a
fresh independent uniform mask, including after a rejection. In each
slot the receiver checks one pair. Eve's strategy sees the honest tag, chooses the
delivered pair and receives one bit of response. Success means that Bob accepted a modified
message at least once in a slot where Alice sent her own.

The number of substitutions is bounded on every path of the strategy. The bound is on the
probability over the whole session. The history of rejections may change the distribution of
the remaining keys.

Probabilities are expressed as integer counts of outcomes of a finite uniform experiment.
The main result is `WC.matrix_security_and_cost`. To read, start
with the definitions `Script`, `run` and `Within`. The theorems `sealed_perfect_secrecy`
and `sealed_substitution_count` combine a one-time pad and authentication
for a single packet. The command `lean WegmanCarter.lean` suffices for checking.

The construction goes back to
[Wegman and Carter (1981)](https://doi.org/10.1016/0022-0000(81)90033-7).
The effect of the public verification result was studied by
[Portmann (2014)](https://doi.org/10.1109/TIT.2014.2317312).
-/

set_option autoImplicit false
namespace WC

/-! ## Finite sums over independent uniform choices -/

/-- Sum of the number of outcomes over all list elements, counted with multiplicity. -/
def mass {X : Type} (xs : List X) (f : X → Nat) : Nat := (xs.map f).sum

private theorem mass_congr {X : Type} (xs : List X) {f g : X → Nat}
    (h : ∀ x, f x = g x) : mass xs f = mass xs g := by
  rw [show f = g from funext h]

private theorem mass_mono {X : Type} (xs : List X) {f g : X → Nat}
    (h : ∀ x, f x ≤ g x) : mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem mass_const {X : Type} (xs : List X) (c : Nat) :
    mass xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simpa [mass, Nat.succ_mul, Nat.add_comm] using congrArg (c + ·) ih

private theorem mass_add {X : Type} (xs : List X) (f g : X → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + mass xs _ = (f x + mass xs f) + (g x + mass xs g)
    rw [ih]
    omega

private theorem mass_scale {X : Type} (xs : List X) (f : X → Nat) (c : Nat) :
    mass xs (fun x => f x * c) = mass xs f * c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    change f x * c + mass xs _ = (f x + mass xs f) * c
    rw [ih, Nat.add_mul]

private theorem mass_swap {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = mass ys (fun _ => 0)
    rw [mass_const, Nat.mul_zero]
  | cons x xs ih =>
    change mass ys (f x) + mass xs _ = mass ys (fun y => f x y + mass xs (fun a => f a y))
    rw [ih, mass_add]

private theorem mass_map {X Y : Type} (xs : List X) (g : X → Y) (f : Y → Nat) :
    mass (xs.map g) f = mass xs (fun x => f (g x)) := by simp [mass, Function.comp_def]

private theorem mass_flatMap {X Y : Type} (xs : List X) (g : X → List Y) (f : Y → Nat) :
    mass (xs.flatMap g) f = mass xs (fun x => mass (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [mass] using congrArg (mass (g x) f + ·) ih

/-- All tags, once each. -/
def words (w : Nat) : List (BitVec w) := (List.finRange (2^w)).map BitVec.ofFin

@[simp] theorem words_length (w : Nat) : (words w).length = 2^w := by simp [words]

private theorem words_mem {w : Nat} (x : BitVec w) : x ∈ words w :=
  List.mem_map.mpr ⟨x.toFin, List.mem_finRange _, rfl⟩

private theorem nodup_map_inj {X Y : Type} {xs : List X} {f : X → Y}
    (h : xs.Nodup) (inj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp (fun {x y} ne e => ne (inj x y e)))

private theorem words_nodup (w : Nat) : (words w).Nodup :=
  nodup_map_inj (List.nodup_finRange _) (fun _ _ e => congrArg BitVec.toFin e)

private theorem undoLeft {w : Nat} (a b : BitVec w) : a ^^^ (a ^^^ b) = b := by
  simp [← BitVec.xor_assoc]

private theorem undoRight {w : Nat} (a b : BitVec w) : (a ^^^ b) ^^^ b = a := by
  simp [BitVec.xor_assoc]

private theorem xor_mass {w : Nat} (a : BitVec w) (f : BitVec w → Nat) :
    mass (words w) (fun p => f (a ^^^ p)) = mass (words w) f := by
  have perm : ((words w).map (a ^^^ ·)).Perm (words w) := by
    apply (List.perm_ext_iff_of_nodup _ (words_nodup w)).mpr
    · intro x
      exact ⟨fun _ => words_mem _, fun _ => List.mem_map.mpr ⟨a ^^^ x, words_mem _, undoLeft a x⟩⟩
    · apply nodup_map_inj (words_nodup w)
      intro x y e
      simpa only [undoLeft] using congrArg (a ^^^ ·) e
  rw [← mass_map]
  exact (perm.map f).sum_nat

private theorem mass_hit {X : Type} [DecidableEq X] (xs : List X) (y : X) :
    mass xs (fun x => if x = y then 1 else 0) = xs.count y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if x = y then 1 else 0) + mass xs _ = _
    rw [ih, List.count_cons]
    by_cases e : x = y <;> simp [e, Nat.add_comm]

private theorem one_word {w : Nat} (y : BitVec w) :
    mass (words w) (fun x => if x = y then 1 else 0) = 1 := by
  rw [mass_hit]
  exact (List.nodup_iff_count_of_mem.mp (words_nodup w)) y (words_mem y)

/-! ## The game with a public verification bit -/

/-- A branch chooses the honest message, the delivered pair after observing the tag,
and the further behavior after Bob's public response. The strategy's own independent
coins can be fixed before the game. -/
inductive Script (M T : Type) : Nat → Type where
  | done : Script M T 0
  | send {n : Nat} (message : M) (deliver : T → M × T)
      (next : T → Bool → Script M T n) : Script M T (n+1)

/-- The transmitted tag. `pad` belongs to this slot only. -/
def tag {M : Type} {w : Nat} (h : M → BitVec w) (pad : BitVec w) (m : M) : BitVec w :=
  h m ^^^ pad

private def row {M : Type} [DecidableEq M] {w : Nat} (h : M → BitVec w)
    (pad : BitVec w) (m : M) (packet : M × BitVec w) (hit : Nat) (later : Bool → Nat) : Nat :=
  let ok := decide (tag h pad packet.1 = packet.2)
  if packet.1 ≠ m ∧ ok = true then hit else later ok

/-- The number of mask tapes on which Bob accepted a modified message at least once.
After the first success all possible continuations of the tape qualify. -/
def wins {M : Type} [DecidableEq M] {w : Nat} (h : M → BitVec w) :
    {n : Nat} → Script M (BitVec w) n → Nat
  | _, .done => 0
  | n+1, .send m deliver next =>
    mass (words w) fun pad =>
      let t := tag h pad m
      row h pad m (deliver t) ((2^w)^n) (fun ok => wins h (next t ok))

/-- At most `a` replacements of content on any path, independently of the response bits.
Changing only the tag does not count as replacing the message. -/
def Within {M T : Type} [DecidableEq M] : {n : Nat} → Script M T n → Nat → Prop
  | _, .done, _ => True
  | _, .send m deliver next, a => ∀ t, ∃ b,
      (if (deliver t).1 = m then 0 else 1) + b ≤ a ∧ ∀ ok, Within (next t ok) b

theorem within_rounds {M T : Type} [DecidableEq M] {n : Nat} (s : Script M T n) :
    Within s n := by
  induction s with
  | done => trivial
  | @send n m deliver next ih =>
    intro t
    exact ⟨n, by split <;> omega, ih t⟩

/-- For a fixed hash key and message there is exactly one mask
that gives a given tag. With a uniform mask the honest tag hides the hash key. -/
theorem unique_pad {M : Type} {w : Nat} (h : M → BitVec w) (m : M) (t : BitVec w) :
    ∃ p, tag h p m = t ∧ ∀ p', tag h p' m = t → p' = p := by
  refine ⟨h m ^^^ t, undoLeft _ _, ?_⟩
  intro p e
  exact (undoLeft (h m) p).symm.trans (congrArg (h m ^^^ ·) e)

private theorem xor_eq_shift {w : Nat} (a b c : BitVec w) : a ^^^ b = c ↔ a = c ^^^ b :=
  ⟨fun e => (undoRight a b).symm.trans (congrArg (· ^^^ b) e),
   fun e => (congrArg (· ^^^ b) e).trans (undoRight c b)⟩

private theorem verify_iff_diff {M : Type} {w : Nat} (h : M → BitVec w)
    (m x : M) (t u : BitVec w) :
    tag h (h m ^^^ t) x = u ↔ h x ^^^ h m = u ^^^ t := by
  unfold tag
  rw [← BitVec.xor_assoc]
  exact xor_eq_shift _ _ _

/-- The condition for a successful substitution after normalizing by the public tag. -/
private def changedValid {M : Type} {w : Nat} (h : M → BitVec w)
    (m : M) (t : BitVec w) (y : M × BitVec w) : Prop :=
  y.1 ≠ m ∧ h y.1 ^^^ h m = y.2 ^^^ t

private instance {M : Type} [DecidableEq M] {w : Nat} (h : M → BitVec w)
    (m : M) (t : BitVec w) (y : M × BitVec w) : Decidable (changedValid h m t y) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem row_normal {M : Type} [DecidableEq M] {w : Nat} (h : M → BitVec w)
    (m : M) (t : BitVec w) (y : M × BitVec w) (hit : Nat) (later : Bool → Nat) :
    row h (h m ^^^ t) m y hit later =
      if changedValid h m t y then hit else later (decide (y = (m,t))) := by
  obtain ⟨x,u⟩ := y
  have eqv := verify_iff_diff h m x t u
  by_cases hm : x = m
  · subst x
    simp [row, changedValid, tag, undoLeft, eq_comm (a := t) (b := u)]
  · by_cases ok : tag h (h m ^^^ t) x = u
    · simp [row, changedValid, hm, ok, eqv.mp ok]
    · simp [row, changedValid, hm, ok, mt eqv.mpr ok]

private theorem wins_step {M : Type} [DecidableEq M] {n w : Nat} (h : M → BitVec w)
    (m : M) (deliver : BitVec w → M × BitVec w)
    (next : BitVec w → Bool → Script M (BitVec w) n) :
    wins h (.send m deliver next) = mass (words w) (fun t =>
      if changedValid h m t (deliver t) then (2^w)^n
      else wins h (next t (decide (deliver t = (m,t))))) := by
  change mass (words w) (fun pad => row h pad m (deliver (tag h pad m)) ((2^w)^n)
    (fun ok => wins h (next (tag h pad m) ok))) = _
  rw [← xor_mass (h m) (fun pad => row h pad m (deliver (tag h pad m)) ((2^w)^n)
    (fun ok => wins h (next (tag h pad m) ok)))]
  apply mass_congr
  intro t
  simpa only [tag, undoLeft] using
    row_normal h m t (deliver t) ((2^w)^n) (fun ok => wins h (next t ok))

/-- The number of hash keys with a given XOR difference on a pair of messages. -/
def diffCount {K M : Type} {w : Nat} (keys : List K) (hash : K → M → BitVec w)
    (m x : M) (delta : BitVec w) : Nat :=
  mass keys (fun k => if hash k x ^^^ hash k m = delta then 1 else 0)

/-- Among the listed hash keys, any given difference for distinct
messages is attained on at most `bound` keys. -/
def AXU {K M : Type} {w : Nat} (keys : List K) (hash : K → M → BitVec w) (bound : Nat) : Prop :=
  ∀ m x, x ≠ m → ∀ delta, diffCount keys hash m x delta ≤ bound

/-- The number of successful joint choices of the hash key and all fresh masks. -/
def winCount {K M : Type} [DecidableEq M] {w n : Nat} (keys : List K)
    (hash : K → M → BitVec w) (s : Script M (BitVec w) n) : Nat :=
  mass keys (fun k => wins (hash k) s)

private theorem row_count_le {K M : Type} [DecidableEq M] {w bound : Nat}
    {keys : List K} {hash : K → M → BitVec w} (axu : AXU keys hash bound)
    (m : M) (t : BitVec w) (y : M × BitVec w) :
    mass keys (fun k => if changedValid (hash k) m t y then 1 else 0)
      ≤ (if y.1 = m then 0 else 1) * bound := by
  by_cases hm : y.1 = m
  · simp [changedValid, hm, mass_const]
  · simpa [changedValid, hm, diffCount] using axu m y.1 hm (y.2 ^^^ t)

/-- A general bound for any AXU family. Of the `keys.length * (2^w)^n`
outcomes, at most `a * bound * (2^w)^n` are successful. The accept/reject bit is public.
In the proof, once the first success has occurred the game is already won. As long as there
is no success, Bob's response coincides with the public check of whether the original pair
was forwarded literally. -/
theorem adaptive_bound {K M : Type} [DecidableEq M] {w n bound : Nat}
    {keys : List K} {hash : K → M → BitVec w} (axu : AXU keys hash bound)
    (s : Script M (BitVec w) n) (a : Nat) (budget : Within s a) :
    winCount keys hash s ≤ a * bound * (2^w)^n := by
  induction s generalizing a with
  | done => simp [winCount, wins, mass_const]
  | @send n m deliver next ih =>
    let R := (2^w)^n
    let indicator := fun (k : K) (t : BitVec w) =>
      if changedValid (hash k) m t (deliver t) then 1 else 0
    let cont := fun (t : BitVec w) => next t (decide (deliver t = (m,t)))
    calc
      winCount keys hash (.send m deliver next)
        ≤ mass keys (fun k => mass (words w)
            (fun t => indicator k t * R + wins (hash k) (cont t))) := by
          apply mass_mono
          intro k
          rw [wins_step]
          apply mass_mono
          intro t
          by_cases hv : changedValid (hash k) m t (deliver t) <;> simp [indicator, R, cont, hv]
      _ = mass (words w) (fun t => mass keys
            (fun k => indicator k t * R + wins (hash k) (cont t))) := mass_swap _ _ _
      _ ≤ mass (words w) (fun _ => a * bound * R) := by
          apply mass_mono
          intro t
          obtain ⟨b, hab, tail⟩ := budget t
          let cost := if (deliver t).1 = m then 0 else 1
          have head : mass keys (fun k => indicator k t) ≤ cost * bound :=
            row_count_le axu m t (deliver t)
          have rest : winCount keys hash (cont t) ≤ b * bound * R := ih t _ b (tail _)
          rw [mass_add, mass_scale]
          calc
            _ ≤ cost * bound * R + b * bound * R := Nat.add_le_add (Nat.mul_le_mul_right _ head) rest
            _ = (cost + b) * bound * R := by simp [Nat.add_mul]
            _ ≤ a * bound * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hab)
      _ = a * bound * (2^w)^(n+1) := by
          rw [mass_const, words_length, Nat.pow_succ]
          dsimp [R]
          ac_rfl

/-! ## Uniform tapes, the actual run and a concrete hash family -/

/-- A word of fixed length with an explicitly accessible first symbol and tail. -/
inductive Tape (T : Type) : Nat → Type where
  | nil : Tape T 0
  | cons {n : Nat} (head : T) (tail : Tape T n) : Tape T (n+1)
deriving DecidableEq

/-- The Cartesian power of an alphabet. Each next symbol is chosen independently. -/
def tapes {T : Type} (alphabet : List T) : (n : Nat) → List (Tape T n)
  | 0 => [.nil]
  | n+1 => alphabet.flatMap (fun t => (tapes alphabet n).map (Tape.cons t))

private theorem mass_tapes {T : Type} (alphabet : List T) (n : Nat) (f : Tape T (n+1) → Nat) :
    mass (tapes alphabet (n+1)) f =
      mass alphabet (fun x => mass (tapes alphabet n) (fun xs => f (.cons x xs))) := by
  rw [tapes, mass_flatMap]
  apply mass_congr
  intro x
  exact mass_map _ _ _

@[simp] theorem tapes_length {T : Type} (alphabet : List T) (n : Nat) :
    (tapes alphabet n).length = alphabet.length^n := by
  induction n with
  | zero => simp [tapes]
  | succ n ih =>
    have e := mass_tapes alphabet n (fun _ => 1)
    calc
      _ = alphabet.length * (tapes alphabet n).length := by
          simpa only [mass_const, Nat.mul_one] using e
      _ = _ := by rw [ih, Nat.pow_succ]; exact Nat.mul_comm _ _

/-- Literal execution on a given mask tape. The comparison is with the message
of the current slot. The result is true if Bob accepted at least one modification. -/
def run {M : Type} [DecidableEq M] {w : Nat} (h : M → BitVec w) :
    {n : Nat} → Script M (BitVec w) n → Tape (BitVec w) n → Bool
  | _, .done, .nil => false
  | _, .send m deliver next, .cons pad pads =>
    let t := tag h pad m
    let y := deliver t
    let ok := decide (tag h pad y.1 = y.2)
    (decide (y.1 ≠ m) && ok) || run h (next t ok) pads

/-- The recursive counter equals the sum of indicators of actual runs. -/
theorem wins_counts_runs {M : Type} [DecidableEq M] {w n : Nat} (h : M → BitVec w)
    (s : Script M (BitVec w) n) :
    wins h s = mass (tapes (words w) n) (fun pads => if run h s pads then 1 else 0) := by
  induction s with
  | done => rfl
  | @send n m deliver next ih =>
    rw [mass_tapes, wins]
    apply mass_congr
    intro p
    let t := tag h p m
    let y := deliver t
    let ok := decide (tag h p y.1 = y.2)
    change (if y.1 ≠ m ∧ ok = true then (2^w)^n else wins h (next t ok)) =
      mass (tapes (words w) n) (fun ps =>
        if (decide (y.1 ≠ m) && ok) || run h (next t ok) ps then 1 else 0)
    by_cases hm : y.1 = m <;> cases ok <;> simp [hm, mass_const, ih]

/-- At each message position there is its own uniform secret column
of `w` bits. The hash is the XOR of the columns at positions where the message bit is one. -/
def matrixHash {w : Nat} : {d : Nat} → Tape (BitVec w) d → Tape Bool d → BitVec w
  | _, .nil, .nil => 0
  | _, .cons k ks, .cons b bs => (if b then k else 0) ^^^ matrixHash ks bs

abbrev matrixKeys (w d : Nat) : List (Tape (BitVec w) d) := tapes (words w) d

private theorem common_column {w : Nat} (k x y : BitVec w) :
    (k ^^^ x) ^^^ (k ^^^ y) = x ^^^ y := by
  calc
    _ = (k ^^^ k) ^^^ (x ^^^ y) := by ac_rfl
    _ = _ := by simp

private theorem head_diff {w : Nat} (a b : Bool) (k x y : BitVec w) :
    ((if b then k else 0) ^^^ x) ^^^ ((if a then k else 0) ^^^ y) =
      if b = a then x ^^^ y else (x ^^^ y) ^^^ k := by
  cases a <;> cases b <;> simp [common_column] <;> ac_rfl

private theorem diff_cons {w d : Nat} (a b : Bool) (u v : Tape Bool d) (delta : BitVec w) :
    diffCount (matrixKeys w (d+1)) matrixHash (.cons a u) (.cons b v) delta =
      mass (words w) (fun c => mass (matrixKeys w d) (fun k =>
        let diff := matrixHash k v ^^^ matrixHash k u
        if (if b = a then diff else diff ^^^ c) = delta then 1 else 0)) := by
  unfold diffCount matrixKeys
  rw [mass_tapes]
  simp only [matrixHash, head_diff]

/-- For any two distinct messages every XOR difference of hashes is attained
on the same fraction of keys. The proof picks a differing bit. -/
theorem matrix_diff_balanced {w d : Nat} (m x : Tape Bool d) (ne : x ≠ m) (delta : BitVec w) :
    diffCount (matrixKeys w d) matrixHash m x delta * (2^w) = (2^w)^d := by
  induction d with
  | zero => cases m; cases x; exact False.elim (ne rfl)
  | succ d ih =>
    cases m with | cons a u =>
    cases x with | cons b v =>
    rw [diff_cons]
    by_cases e : b = a
    · subst b
      have htail : v ≠ u := fun he => ne (congrArg (Tape.cons a) he)
      simp only [ite_true, mass_const, words_length]
      change ((2^w) * diffCount (matrixKeys w d) matrixHash u v delta) * (2^w) = _
      rw [Nat.mul_assoc, ih u v htail, Nat.pow_succ]
      exact Nat.mul_comm _ _
    · simp only [e, ite_false]
      rw [mass_swap]
      have each (k : Tape (BitVec w) d) :
          mass (words w) (fun c => if (matrixHash k v ^^^ matrixHash k u) ^^^ c = delta
            then 1 else 0) = 1 :=
        (xor_mass (matrixHash k v ^^^ matrixHash k u) (fun z => if z = delta then 1 else 0)).trans
          (one_word delta)
      rw [mass_congr _ each, mass_const, Nat.mul_one]
      simp [matrixKeys, Nat.pow_succ]

/-- The exact size of the layer, including the collision at `delta = 0`. -/
theorem matrix_diff_exact {w d : Nat} (m x : Tape Bool (d+1)) (ne : x ≠ m) (delta : BitVec w) :
    diffCount (matrixKeys w (d+1)) matrixHash m x delta = (2^w)^d := by
  have h := matrix_diff_balanced m x ne delta
  rw [Nat.pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h

/-- Even when the new message and the presented tag are chosen after seeing the
honest tag, one mandatory substitution succeeds in exactly one case out of 2^w. -/
theorem one_substitution_exact {w d : Nat} (m : Tape Bool (d+1))
    (deliver : BitVec w → Tape Bool (d+1) × BitVec w)
    (changed : ∀ t, (deliver t).1 ≠ m) :
    winCount (matrixKeys w (d+1)) matrixHash (.send m deliver (fun _ _ => .done)) =
      (2^w)^(d+1) := by
  calc
    _ = mass (matrixKeys w (d+1)) (fun k => mass (words w)
          (fun t => if changedValid (matrixHash k) m t (deliver t) then 1 else 0)) := by
      apply mass_congr
      intro k
      rw [wins_step]
      rfl
    _ = mass (words w) (fun t => mass (matrixKeys w (d+1))
          (fun k => if changedValid (matrixHash k) m t (deliver t) then 1 else 0)) := mass_swap _ _ _
    _ = mass (words w) (fun _ => (2^w)^d) := by
      apply mass_congr
      intro t
      simpa [changedValid, changed t, diffCount] using
        matrix_diff_exact m (deliver t).1 (changed t) ((deliver t).2 ^^^ t)
    _ = _ := by rw [mass_const, words_length, Nat.pow_succ]; exact Nat.mul_comm _ _

/-- In a separate empty slot with a new mask, one attempt to pass as the
sender before the honest tag is received succeeds for exactly one mask per key. -/
theorem impersonation_count {K M : Type} {w : Nat} (keys : List K) (hash : K → M → BitVec w)
    (x : M) (u : BitVec w) :
    mass keys (fun k => mass (words w) (fun p => if tag (hash k) p x = u then 1 else 0))
      = keys.length := by
  have per (k : K) : mass (words w) (fun p => if tag (hash k) p x = u then 1 else 0) = 1 :=
    (xor_mass (hash k x) (fun y => if y = u then 1 else 0)).trans (one_word u)
  rw [mass_congr _ per, mass_const, Nat.mul_one]

/-- The message has `d+1` bits, the tag has `w` bits. For all `n` slots one uniform matrix key
and `n` independent masks are taken. If there were at most `a` substitutions,
the probability of at least one accepted modification does not exceed `a / 2^w`.
The second equality gives the size of the space of joint keys and masks. -/
theorem matrix_security_and_cost {w d n a : Nat}
    (s : Script (Tape Bool (d+1)) (BitVec w) n) (budget : Within s a) :
    let keys := matrixKeys w (d+1)
    let outcomes := keys.length * (tapes (words w) n).length
    (2^w) * winCount keys matrixHash s ≤ a * outcomes ∧
      outcomes = 2 ^ ((d+1)*w + n*w) := by
  have axu : AXU (matrixKeys w (d+1)) matrixHash ((2^w)^d) :=
    fun m x ne delta => Nat.le_of_eq (matrix_diff_exact m x ne delta)
  constructor
  · calc
      _ ≤ (2^w) * (a * (2^w)^d * (2^w)^n) :=
        Nat.mul_le_mul_left _ (adaptive_bound axu s a budget)
      _ = _ := by simp only [matrixKeys, tapes_length, words_length, Nat.pow_succ]; ac_rfl
  · simp only [matrixKeys, tapes_length, words_length, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]

/-! ## One secret and authenticated packet

A one-time pad masks the message. A second, independent pad masks the
tag of the ciphertext. After observing both fields of the packet, an arbitrary
other ciphertext and tag can be chosen. The two guarantees below use one packet format.
-/

/-- Bitwise XOR for messages and pads of equal length. -/
def xorBits : {d : Nat} → Tape Bool d → Tape Bool d → Tape Bool d
  | _, .nil, .nil => .nil
  | _, .cons a x, .cons b y => .cons (a ^^ b) (xorBits x y)

private theorem undoBits {d : Nat} (m p : Tape Bool d) : xorBits m (xorBits m p) = p := by
  induction m with
  | nil => cases p; rfl
  | cons a m ih =>
    cases p with | cons b p =>
    cases a <;> cases b <;> simp [xorBits, ih]

private theorem xorBits_comm {d : Nat} (m p : Tape Bool d) : xorBits m p = xorBits p m := by
  induction m with
  | nil => cases p; rfl
  | cons a m ih =>
    cases p with | cons b p =>
    simp [xorBits, Bool.xor_comm a b, ih p]

/-- Transmission of the pair "ciphertext, tag of the ciphertext". -/
def sealPacket {d w : Nat} (k : Tape (BitVec w) d) (pads : Tape Bool d × BitVec w)
    (m : Tape Bool d) : Tape Bool d × BitVec w :=
  let c := xorBits m pads.1
  (c, tag (matrixHash k) pads.2 c)

/-- Bob outputs the plaintext only if the tag matches. -/
def openPacket {d w : Nat} (k : Tape (BitVec w) d) (pads : Tape Bool d × BitVec w)
    (y : Tape Bool d × BitVec w) : Option (Tape Bool d) :=
  if tag (matrixHash k) pads.2 y.1 = y.2 then some (xorBits pads.1 y.1) else none

theorem open_seal {d w : Nat} (k : Tape (BitVec w) d) (pads : Tape Bool d × BitVec w)
    (m : Tape Bool d) : openPacket k pads (sealPacket k pads m) = some m := by
  simp [openPacket, sealPacket, xorBits_comm m pads.1, undoBits]

/-- For any fixed matrix key, each message gives each public
packet for exactly one pair of masks. Hence the distribution of the whole honest packet
under independent uniform masks is the same for all messages. -/
theorem sealed_perfect_secrecy {d w : Nat} (k : Tape (BitVec w) d)
    (m : Tape Bool d) (y : Tape Bool d × BitVec w) :
    ∃ pads, sealPacket k pads m = y ∧ ∀ other, sealPacket k other m = y → other = pads := by
  obtain ⟨c,t⟩ := y
  refine ⟨(xorBits m c, matrixHash k c ^^^ t), ?_, ?_⟩
  · simp [sealPacket, tag, undoBits, undoLeft]
  · intro other hy
    have hc : xorBits m other.1 = c := congrArg Prod.fst hy
    have ht : tag (matrixHash k) other.2 (xorBits m other.1) = t := congrArg Prod.snd hy
    rw [hc] at ht
    exact Prod.ext ((undoBits m other.1).symm.trans (congrArg (xorBits m) hc))
      ((undoLeft (matrixHash k c) other.2).symm.trans (congrArg (matrixHash k c ^^^ ·) ht))

/-- For given plaintext `m` and visible packet `(c,t)`, one pair of
masks remains for each matrix key. Among these equiprobable variants, for any
`y` with a different ciphertext exactly `(2^w)^d` keys lead Bob to output a
modified plaintext. In total there are `(2^w)^(d+1)` compatible keys. -/
theorem sealed_substitution_count {d w : Nat} (m c : Tape Bool (d+1)) (t : BitVec w)
    (y : Tape Bool (d+1) × BitVec w) (changed : y.1 ≠ c) :
    mass (matrixKeys w (d+1)) (fun k =>
      let pads := (xorBits m c, matrixHash k c ^^^ t)
      match openPacket k pads y with
      | none => 0
      | some out => if out ≠ m then 1 else 0) = (2^w)^d := by
  have decrypt_ne : xorBits (xorBits m c) y.1 ≠ m := by
    intro e
    have eq := (undoBits (xorBits m c) y.1).symm.trans (congrArg (xorBits (xorBits m c)) e)
    rw [xorBits_comm (xorBits m c) m, undoBits] at eq
    exact changed eq
  calc
    _ = diffCount (matrixKeys w (d+1)) matrixHash c y.1 (y.2 ^^^ t) := by
      apply mass_congr
      intro k
      have eqv := verify_iff_diff (matrixHash k) c y.1 t y.2
      by_cases ok : tag (matrixHash k) (matrixHash k c ^^^ t) y.1 = y.2
      · simp [openPacket, ok, eqv.mp ok, decrypt_ne]
      · simp [openPacket, ok, mt eqv.mpr ok]
    _ = _ := matrix_diff_exact c y.1 changed _

/-- The number of variants of the secret for a series of `n` packets: one matrix, a pad
for the data of each packet and a separate fresh mask for each tag. -/
theorem encrypted_session_keyspace (d w n : Nat) :
    (matrixKeys w d).length * (tapes (tapes [false, true] d) n).length *
        (tapes (words w) n).length = 2 ^ (d*w + n*(d+w)) := by
  simp only [matrixKeys, tapes_length, words_length, List.length_cons, List.length_nil,
    ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  rw [Nat.mul_add]
  ac_rfl

end WC

/-! ## Independent check of the main statements

The commands are run in the file's directory with Lean 4.36.0 in PATH.

```sh
lean -DwarningAsError=true -o WegmanCarter.olean WegmanCarter.lean
LEAN_PATH=. leanexport WegmanCarter -- WC.adaptive_bound WC.wins_counts_runs \
  WC.matrix_security_and_cost WC.one_substitution_exact WC.impersonation_count \
  WC.open_seal WC.sealed_perfect_secrecy WC.sealed_substitution_count \
  WC.encrypted_session_keyspace > wc.ndjson
```

For `nanoda_bin wc.json`, save the following configuration as `wc.json`
in the same directory.

```json
{
  "export_file_path": "wc.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
```
-/
