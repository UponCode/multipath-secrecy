import WegmanCarter

set_option autoImplicit false

/-!
# Counting over finite lists: shared lemmas

Probabilities in the project are written as counts of outcomes. `WC.mass xs f` is the sum of `f`
over the list `xs`, counted with multiplicity; the list of all strings `WC.words w` and the
Cartesian power `WC.tapes` express uniform independent choices.

This module collects lemmas about such sums. In `WegmanCarter.lean` and `Multipath.lean` the same
facts are declared private and are not accessible from other modules, so they are proved once
here for new modules. The module contains no substantive statements about protocols.
-/

namespace Counting

open WC (Tape tapes words mass)

/-! ## Sums over lists -/

theorem mass_nil {X : Type} (f : X → Nat) : mass [] f = 0 := rfl

theorem mass_cons {X : Type} (x : X) (xs : List X) (f : X → Nat) :
    mass (x :: xs) f = f x + mass xs f := rfl

theorem mass_congr {X : Type} (xs : List X) {f g : X → Nat}
    (h : ∀ x, f x = g x) : mass xs f = mass xs g := by
  rw [show f = g from funext h]

theorem mass_mono {X : Type} (xs : List X) {f g : X → Nat}
    (h : ∀ x, f x ≤ g x) : mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem mass_const {X : Type} (xs : List X) (c : Nat) :
    mass xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simpa [mass, Nat.succ_mul, Nat.add_comm] using congrArg (c + ·) ih

theorem mass_add {X : Type} (xs : List X) (f g : X → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + mass xs _ = (f x + mass xs f) + (g x + mass xs g)
    rw [ih]
    omega

theorem mass_scale {X : Type} (xs : List X) (f : X → Nat) (c : Nat) :
    mass xs (fun x => f x * c) = mass xs f * c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    change f x * c + mass xs _ = (f x + mass xs f) * c
    rw [ih, Nat.add_mul]

theorem mass_scale_left {X : Type} (xs : List X) (f : X → Nat) (c : Nat) :
    mass xs (fun x => c * f x) = c * mass xs f := by
  rw [Nat.mul_comm c (mass xs f), ← mass_scale]
  exact mass_congr xs (fun x => Nat.mul_comm c (f x))

/-- An inequality `a · F ≤ b · G + c` at every point gives an inequality for sums over a list. -/
theorem mass_affine {X : Type} (xs : List X) (a b c : Nat) (F G : X → Nat)
    (h : ∀ x, a * F x ≤ b * G x + c) : a * mass xs F ≤ b * mass xs G + xs.length * c := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs c, ← mass_add]
  exact mass_mono xs h

/-- The order of two independent choices can be swapped. -/
theorem mass_swap {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = mass ys (fun _ => 0)
    rw [mass_const, Nat.mul_zero]
  | cons x xs ih =>
    change mass ys (f x) + mass xs _ = mass ys (fun y => f x y + mass xs (fun a => f a y))
    rw [ih, mass_add]

theorem mass_map {X Y : Type} (xs : List X) (g : X → Y) (f : Y → Nat) :
    mass (xs.map g) f = mass xs (fun x => f (g x)) := by simp [mass, Function.comp_def]

theorem mass_flatMap {X Y : Type} (xs : List X) (g : X → List Y) (f : Y → Nat) :
    mass (xs.flatMap g) f = mass xs (fun x => mass (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [mass] using congrArg (mass (g x) f + ·) ih

/-- The number of elements satisfying `p`, as a sum of indicators. -/
theorem countP_eq_mass {X : Type} (xs : List X) (p : X → Bool) :
    xs.countP p = mass xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, ih, mass_cons]
    cases p x <;> simp [Nat.add_comm]

/-- A sum of nonnegative terms is zero only when every term is zero. -/
theorem mass_eq_zero {X : Type} :
    ∀ (xs : List X) (f : X → Nat), mass xs f = 0 → ∀ x ∈ xs, f x = 0
  | [], _, _, _, hx => by cases hx
  | y :: ys, f, h, x, hx => by
    rw [mass_cons] at h
    have hy : f y = 0 := by omega
    have hrest : mass ys f = 0 := by omega
    cases hx with
    | head => exact hy
    | tail _ hmem => exact mass_eq_zero ys f hrest x hmem

/-- All pairs from two lists: an independent choice of one element from each. -/
def pairs {X Y : Type} (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

/-- A sum over pairs is a double sum. -/
theorem mass_pairs {X Y : Type} (xs : List X) (ys : List Y) (f : X × Y → Nat) :
    mass (pairs xs ys) f = mass xs (fun x => mass ys (fun y => f (x, y))) := by
  rw [pairs, mass_flatMap]
  exact mass_congr _ (fun x => mass_map ys _ f)

theorem pairs_length {X Y : Type} (xs : List X) (ys : List Y) :
    (pairs xs ys).length = xs.length * ys.length := by
  have h := mass_pairs xs ys (fun _ => 1)
  rw [mass_const, mass_congr _ (fun _ => mass_const ys 1), mass_const] at h
  simpa using h

/-! ## Tuples of fixed length -/

theorem mass_tapes_zero {T : Type} (alphabet : List T) (f : Tape T 0 → Nat) :
    mass (tapes alphabet 0) f = f .nil := by
  simp [tapes, mass]

/-- Sum over tuples of length `n + 1`: first the first element, then the rest. -/
theorem mass_tapes {T : Type} (alphabet : List T) (n : Nat) (f : Tape T (n+1) → Nat) :
    mass (tapes alphabet (n+1)) f =
      mass alphabet (fun x => mass (tapes alphabet n) (fun xs => f (.cons x xs))) := by
  rw [tapes, mass_flatMap]
  apply mass_congr
  intro x
  exact mass_map _ _ _

/-! ## All strings of a given length -/

theorem words_mem {w : Nat} (x : BitVec w) : x ∈ words w :=
  List.mem_map.mpr ⟨x.toFin, List.mem_finRange _, rfl⟩

theorem words_nodup (w : Nat) : (words w).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp
    (fun {_ _} ne eq => ne (congrArg BitVec.toFin eq)))

theorem xor_cancel_left {w : Nat} (a b : BitVec w) : a ^^^ (a ^^^ b) = b := by
  simp [← BitVec.xor_assoc]

theorem xor_cancel_right {w : Nat} (a b : BitVec w) : (a ^^^ b) ^^^ b = a := by
  simp [BitVec.xor_assoc]

/-- Moving a summand across an equality: `a ⊕ b = c` is equivalent to `a = c ⊕ b`. -/
theorem xor_eq_iff {w : Nat} (a b c : BitVec w) : a ^^^ b = c ↔ a = c ^^^ b :=
  ⟨fun e => (xor_cancel_right a b).symm.trans (congrArg (· ^^^ b) e),
   fun e => (congrArg (· ^^^ b) e).trans (xor_cancel_right c b)⟩

/-- Shifting by a known string does not change a uniform sum. -/
theorem xor_mass {w : Nat} (a : BitVec w) (f : BitVec w → Nat) :
    mass (words w) (fun p => f (a ^^^ p)) = mass (words w) f := by
  have nodup_map : ((words w).map (a ^^^ ·)).Nodup :=
    List.pairwise_map.mpr ((words_nodup w).imp (fun {x y} ne e => ne (by
      simpa only [xor_cancel_left] using congrArg (a ^^^ ·) e)))
  have perm : ((words w).map (a ^^^ ·)).Perm (words w) := by
    apply (List.perm_ext_iff_of_nodup nodup_map (words_nodup w)).mpr
    intro x
    exact ⟨fun _ => words_mem _,
      fun _ => List.mem_map.mpr ⟨a ^^^ x, words_mem _, xor_cancel_left a x⟩⟩
  rw [← mass_map]
  exact (perm.map f).sum_nat

theorem mass_hit {X : Type} [DecidableEq X] (xs : List X) (y : X) :
    mass xs (fun x => if x = y then 1 else 0) = xs.count y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if x = y then 1 else 0) + mass xs _ = _
    rw [ih, List.count_cons]
    by_cases e : x = y <;> simp [e, Nat.add_comm]

/-- Every string occurs in `words` exactly once. -/
theorem one_word {w : Nat} (y : BitVec w) :
    mass (words w) (fun x => if x = y then 1 else 0) = 1 := by
  rw [mass_hit]
  exact (List.nodup_iff_count_of_mem.mp (words_nodup w)) y (words_mem y)

/-- A sum over all strings in which exactly one term is nonzero. -/
theorem mass_pick {w : Nat} (y : BitVec w) (f : BitVec w → Nat) :
    mass (words w) (fun x => if x = y then f x else 0) = f y := by
  have e : (fun x => if x = y then f x else 0) = (fun x => (if x = y then 1 else 0) * f y) := by
    funext x
    by_cases h : x = y <;> simp [h]
  rw [e, mass_scale, one_word, Nat.one_mul]

/-- A sum over all strings splits into the term at `y` and the sum over the others. -/
theorem mass_except {w : Nat} (y : BitVec w) (f : BitVec w → Nat) :
    mass (words w) f = f y + mass (words w) (fun x => if x = y then 0 else f x) := by
  rw [← mass_pick y f, ← mass_add]
  apply mass_congr
  intro x
  by_cases h : x = y <;> simp [h]

end Counting
