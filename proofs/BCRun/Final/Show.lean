import BCRun.Final.Step
import BCRun.Keys
import BCRun.Loose3

set_option autoImplicit false

/-!
The value that a method of the controller returns shows the result of the translation: `shownOf` reads every such value back. For a
batch of keys this asks for a label of eight bytes and block names of at most eight digits (`batch_shown`); both hold for every batch that
the translation returns.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Bytes KeyId Batch number)
namespace Final

/-! ### Digits -/

/-- One step of `hexOf`. -/
def digits (n : Option Nat) (x : UInt8) : Option Nat := match n, digitOf x with | some n, some d => some (16 * n + d) | _, _ => none
theorem hexOf_eq (b : Bytes) : hexOf b = b.foldl digits (some 0) := rfl
theorem digit_hex : ∀ k < 16, digitOf (hexDigit k) = some k := by decide
theorem digits_hex (n k : Nat) (h : k < 16) : digits (some n) (hexDigit k) = some (16 * n + k) := by simp only [digits, digit_hex k h]
theorem hexText_length (b : Bytes) : (hexText b).length = 2 * b.length := by
  induction b with
  | nil => rfl
  | cons x b ih => rw [hexText, List.flatMap_cons, List.length_append, ← hexText, ih]; simp only [List.length_cons, List.length_nil]; omega
theorem hexText_fold (b : Bytes) : ∀ n, (hexText b).foldl digits (some n) = some (b.foldl (fun n x => 256 * n + x.toNat) n) := by
  induction b with
  | nil => intro n; rfl
  | cons x b ih =>
    intro n
    have := x.toNat_lt
    rw [hexText, List.flatMap_cons, List.foldl_append, ← hexText]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [digits_hex _ _ (by omega), digits_hex _ _ (by omega), ih]
    have e : 16 * (16 * n + x.toNat / 16) + x.toNat % 16 = 256 * n + x.toNat := by omega
    rw [e]
theorem hexOf_text (b : Bytes) : hexOf (hexText b) = some (number b) := hexText_fold b 0

theorem hexGo_fold : ∀ (f n m : Nat) (acc : Bytes), n ≤ f → ∃ k, (hexGo f n acc).foldl digits (some m) =
    acc.foldl digits (some (m * 16 ^ k + n)) ∧ (hexGo f n acc).length = acc.length + k ∧ (k = 0 → n = 0) ∧ (k ≠ 0 → 16 ^ (k - 1) ≤ n)
  | 0, n, m, acc, h => ⟨0, by simp [hexGo, Nat.le_zero.1 h], by simp [hexGo], fun _ => Nat.le_zero.1 h, fun x => absurd rfl x⟩
  | f + 1, n, m, acc, h => by
    unfold hexGo
    split
    · next e => subst e; exact ⟨0, by simp, by simp, fun _ => rfl, fun x => absurd rfl x⟩
    · next e =>
      obtain ⟨k, a, b, c, d⟩ := hexGo_fold f (n / 16) m (hexDigit (n % 16) :: acc) (by omega)
      refine ⟨k + 1, ?_, by rw [b, List.length_cons]; omega, by omega, fun _ => ?_⟩
      · rw [a, List.foldl_cons, digits_hex _ _ (Nat.mod_lt n (by omega))]
        congr 2
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        omega
      · cases k with
        | zero => simp; omega
        | succ k =>
          have := d (by omega)
          simp only [Nat.add_sub_cancel] at this ⊢
          rw [Nat.pow_succ]; omega
theorem zeros_fold (k : Nat) : (List.replicate k (48 : UInt8)).foldl digits (some 0) = some 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.foldl_cons, show digits (some 0) 48 = some 0 by decide, ih]
/-- `"%0{w}x" % n` has `w` digits when `n` is small enough, and they give `n`. -/
theorem hexPad_spec (w n : Nat) (h : n < 16 ^ w) : hexOf (hexPad w n) = some n ∧ (hexPad w n).length = w := by
  obtain ⟨k, a, b, c, d⟩ := hexGo_fold n n 0 [] (Nat.le_refl n)
  have le : k ≤ w := by
    rcases Nat.lt_or_ge w k with l | l
    · have := d (by omega)
      have := Nat.pow_le_pow_right (n := 16) (by omega) (show w ≤ k - 1 by omega)
      omega
    · exact l
  constructor
  · rw [hexOf_eq, hexPad, List.foldl_append, zeros_fold, a]
    simp
  · rw [hexPad, List.length_append, List.length_replicate, b, List.length_nil]
    omega

/-! ### Values -/

theorem cut_mid (a b c : Bytes) (i j : Nat) (hi : a.length = i) (hj : j = i + b.length) : cut (a ++ b ++ c) i j = b := by
  subst hi hj
  unfold cut
  rw [List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]
theorem keyId_shown (l n j : Nat) (hl : l < 18446744073709551616) (hn : n < 4294967296) (hj : j < 256) :
    keyIdOf (keyV (l, n, j)) = some (l, n, j) := by
  have a := hexText_length (labelBytes l)
  rw [(labelBytes_spec l).2.2 hl] at a
  have a' := hexOf_text (labelBytes l)
  rw [(labelBytes_spec l).1] at a'
  obtain ⟨b', b⟩ := hexPad_spec 8 n hn
  obtain ⟨c', c⟩ := hexPad_spec 2 j hj
  have t : textOf (keyV (l, n, j)) = some (idText (labelBytes l) n j) := by simp only [keyV, textV, textOf, decB_encB]
  unfold keyIdOf
  rw [t]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  have e : idText (labelBytes l) n j = [] ++ hexText (labelBytes l) ++ (dash ++ hexPad 8 n ++ dash ++ hexPad 2 j) := by
    simp only [idText, List.append_assoc, List.nil_append]
  have e1 : idText (labelBytes l) n j = hexText (labelBytes l) ++ dash ++ (hexPad 8 n ++ dash ++ hexPad 2 j) := by
    simp only [idText, List.append_assoc]
  have e2 : idText (labelBytes l) n j = (hexText (labelBytes l) ++ dash) ++ hexPad 8 n ++ (dash ++ hexPad 2 j) := by
    simp only [idText, List.append_assoc]
  have e3 : idText (labelBytes l) n j = (hexText (labelBytes l) ++ dash ++ hexPad 8 n) ++ dash ++ hexPad 2 j := rfl
  have e4 : idText (labelBytes l) n j = (hexText (labelBytes l) ++ dash ++ hexPad 8 n ++ dash) ++ hexPad 2 j ++ [] := by
    simp only [idText, List.append_nil]
  have d1 : dash.length = 1 := rfl
  have k1 : cut (idText (labelBytes l) n j) 16 17 = dash := by rw [e1]; exact cut_mid _ _ _ _ _ a rfl
  have k2 : cut (idText (labelBytes l) n j) 25 26 = dash := by
    rw [e3]; exact cut_mid _ _ _ _ _ (by simp only [List.length_append, a, b, d1]) rfl
  have k3 : cut (idText (labelBytes l) n j) 0 16 = hexText (labelBytes l) := by rw [e]; exact cut_mid _ _ _ _ _ rfl (by rw [a])
  have k4 : cut (idText (labelBytes l) n j) 17 25 = hexPad 8 n := by
    rw [e2]; exact cut_mid _ _ _ _ _ (by simp only [List.length_append, a, d1]) (by rw [b])
  have k5 : cut (idText (labelBytes l) n j) 26 28 = hexPad 2 j := by
    rw [e4]; exact cut_mid _ _ _ _ _ (by simp only [List.length_append, a, b, d1]) (by rw [c])
  have len : (idText (labelBytes l) n j).length = 28 := by simp only [idText, List.length_append, a, b, c, d1]
  rw [k1, k2, k3, k4, k5, a', b', c', ite_eq_left ⟨len, rfl, rfl⟩]
  rfl

theorem allOf_map {A B : Type} (f : V → Option B) (g : A → V) (h : A → B) (xs : List A) (k : ∀ x ∈ xs, f (g x) = some (h x)) :
    allOf f (.tup (xs.map g)) = some (xs.map h) := by
  unfold allOf
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := ih fun y m => k y (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.mapM_cons, k x List.mem_cons_self]
    dsimp only at this
    rw [this]; rfl
theorem frames_shown (xs : List Bytes) : allOf bytesOf (routesV xs) = some xs := by
  have := allOf_map bytesOf bytesV id xs fun x _ => by simp only [bytesV, bytesOf, decB_encB, id_eq]
  rwa [List.map_id] at this
/-- A batch whose identifiers name its label and its blocks. -/
theorem batch_shown (b : Batch) (hi : b.identifiers = Host.keyIds b.label b.names) (hl : b.label < 18446744073709551616)
    (hn : ∀ n ∈ b.names, n < 2147483648) : batchOf (localV b) = some b := by
  have h1 : allOf natOf (.tup (b.names.map nat)) = some b.names := by
    have := allOf_map natOf nat id b.names fun x _ => rfl
    rwa [List.map_id] at this
  have h2 : allOf keyIdOf (.tup (b.identifiers.map keyV)) = some b.identifiers := by
    have := allOf_map keyIdOf keyV id b.identifiers fun ⟨l, n, j⟩ m => by
      rw [hi] at m
      unfold Host.keyIds at m
      obtain ⟨n', hn', m⟩ := List.mem_flatMap.1 m
      obtain ⟨j', hj', e⟩ := List.mem_map.1 m
      cases e
      have := List.mem_range.1 hj'
      exact keyId_shown _ _ _ hl (Nat.lt_trans (hn _ hn') (by decide)) (by omega)
    rwa [List.map_id] at this
  have h3 : allOf bytesOf (.tup (b.keys.map bytesV)) = some b.keys := frames_shown b.keys
  unfold localV batchOf labelV nat
  simp only [bytesV, labelOf_bytes, hl, ite_true]
  unfold nat at h1
  rw [h1, h2, h3]
  rfl

end Final
end BCRun
