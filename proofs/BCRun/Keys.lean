import BCRun.Raw.localBatch
import BCRun.Hex

set_option autoImplicit false

/-! The text of a key identifier names the identifier: label, block and offset can be read back. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Bytes KeyId Batch)

/-- The value of a digit. -/
def undigit (x : UInt8) : Nat := if x.toNat < 58 then x.toNat - 48 else x.toNat - 87
theorem undigit_hex : ∀ k < 16, undigit (hexDigit k) = k := by decide
theorem hex_plain : ∀ k < 16, hexDigit k ≠ 45 := by decide

/-- The number that a string of digits stands for. -/
def hexNat : Bytes → Nat
  | [] => 0
  | x :: b => undigit x * 16 ^ b.length + hexNat b

theorem hexGo_nat : ∀ (f n : Nat) (acc : Bytes), n ≤ f → hexNat (hexGo f n acc) = n * 16 ^ acc.length + hexNat acc
  | 0, n, acc, h => by obtain rfl : n = 0 := by omega
                       simp [hexGo]
  | f + 1, n, acc, h => by
    unfold hexGo
    split
    · next e => subst e; simp
    · next e =>
      rw [hexGo_nat f (n / 16) _ (by omega)]
      simp only [hexNat, undigit_hex _ (Nat.mod_lt n (by omega)), List.length_cons, Nat.pow_succ]
      rw [← Nat.add_assoc, Nat.mul_comm (16 ^ _) 16, ← Nat.mul_assoc, ← Nat.add_mul]
      congr 2; omega
theorem hexGo_plain : ∀ (f n : Nat) (acc : Bytes), 45 ∉ acc → 45 ∉ hexGo f n acc
  | 0, _, _, h => h
  | f + 1, n, acc, h => by
    unfold hexGo
    split
    · exact h
    · refine hexGo_plain f _ _ fun k => ?_
      rcases List.mem_cons.mp k with k | k
      · exact hex_plain _ (Nat.mod_lt n (by omega)) k.symm
      · exact h k

theorem zeros_nat (k : Nat) (b : Bytes) : hexNat (List.replicate k 48 ++ b) = hexNat b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, hexNat, ih]
    have : undigit 48 = 0 := by decide
    rw [this]; omega
theorem hexPad_nat (w n : Nat) : hexNat (hexPad w n) = n := by
  unfold hexPad
  rw [zeros_nat, hexGo_nat _ _ _ (Nat.le_refl _)]; simp [hexNat]
theorem hexPad_inj {w n m : Nat} (h : hexPad w n = hexPad w m) : n = m := by
  rw [← hexPad_nat w n, h, hexPad_nat]
theorem hexPad_plain (w n : Nat) : 45 ∉ hexPad w n := by
  unfold hexPad
  intro h
  rcases List.mem_append.mp h with h | h
  · have := (List.mem_replicate.mp h).2; revert this; decide
  · exact hexGo_plain _ _ _ (by simp) h
theorem hexText_plain (b : Bytes) : 45 ∉ hexText b := by
  intro h
  unfold hexText at h
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
  have := x.toNat_lt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact hex_plain _ (by omega) hx.symm
  · exact hex_plain _ (by omega) hx.symm

/-- The text before the first dash. -/
theorem dash_split : ∀ {a b x y : Bytes}, 45 ∉ a → 45 ∉ b → a ++ 45 :: x = b ++ 45 :: y → a = b ∧ x = y
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], z :: b, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by rw [h.1]; exact List.mem_cons_self) h2
  | z :: a, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by rw [← h.1]; exact List.mem_cons_self) h1
  | z :: a, t :: b, _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨k1, k2⟩ := dash_split (fun k => h1 (List.mem_cons_of_mem _ k)) (fun k => h2 (List.mem_cons_of_mem _ k)) h.2
    exact ⟨by rw [h.1, k1], k2⟩

theorem idText_inj {a b : Bytes} {n m i j : Nat} (h : idText a n i = idText b m j) : a = b ∧ n = m ∧ i = j := by
  unfold idText dash at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨h1, h⟩ := dash_split (hexText_plain a) (hexText_plain b) h
  obtain ⟨h2, h⟩ := dash_split (hexPad_plain 8 n) (hexPad_plain 8 m) h
  exact ⟨hexText_inj _ _ h1, hexPad_inj h2, hexPad_inj h⟩

theorem keyV_inj {x y : KeyId} (h : keyV x = keyV y) : x = y := by
  obtain ⟨a, n, i⟩ := x
  obtain ⟨b, m, j⟩ := y
  unfold keyV textV at h
  simp only [Val.lit.injEq, Const.str.injEq] at h
  obtain ⟨h1, h2, h3⟩ := idText_inj (encB_inj h)
  rw [show a = b from (labelBytes_eq a b).mp h1, h2, h3]

theorem eqV_key (x y : KeyId) : eqV (keyV x) (keyV y) = some (decide (x = y)) := by
  have : (keyV x = keyV y) = (x = y) := propext ⟨keyV_inj, fun h => by rw [h]⟩
  unfold keyV textV at *
  simp only [Val.lit.injEq, Const.str.injEq] at this
  simp only [eqV_lit, constEq, this]

theorem eqVs_map {A : Type} [DecidableEq A] (f : A → V) (h : ∀ x y, eqV (f x) (f y) = some (decide (x = y))) :
    ∀ xs ys : List A, eqVs (xs.map f) (ys.map f) = some (decide (xs = ys))
  | [], [] => by simp [eqVs]
  | [], y :: ys => by simp [eqVs]
  | x :: xs, [] => by simp [eqVs]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, eqVs, h, eqVs_map f h xs ys]
    by_cases k : x = y <;> simp [k]

/-- Two tuples of identifiers. -/
@[bc] theorem eqVs_keys (xs ys : List KeyId) : eqVs (xs.map keyV) (ys.map keyV) = some (decide (xs = ys)) := eqVs_map _ eqV_key xs ys
/-- Two tuples of numbers. -/
@[bc] theorem eqVs_nats (xs ys : List Nat) : eqVs (xs.map nat) (ys.map nat) = some (decide (xs = ys)) :=
  eqVs_map _ (fun x y => by simp only [nat, eqV_lit, constEq]) xs ys

attribute [bc] List.length_map
/-- `b"".join(keys)` -/
@[bc] theorem joinV_keys (ks : List Bytes) : joinV false 1 (ks.map bytesV) = some (bytesV ks.flatten) := by
  have e : ∀ ks : List Bytes, (ks.intersperse []).flatten = ks.flatten := by
    intro ks
    induction ks with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons, ih]; simp
  have m : ∀ ks : List Bytes, (ks.map bytesV).mapM (fun v => if false = true then textOf v else bytesOf v) = some ks := by
    intro ks
    induction ks with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      simp [bytesV, bytesOf_enc]
  unfold joinV
  rw [m]
  show some (bytesV ((ks.intersperse (decB 1)).flatten)) = _
  rw [show decB 1 = [] from rfl, e]

end BCRun
