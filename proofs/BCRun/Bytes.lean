import BCRun.Prims

set_option autoImplicit false

/-! Byte strings, labels and texts as numbers of `PyBC.Const`. -/
namespace BCRun
open PyBC
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Bytes long number)

theorem encB_append (a b : Bytes) : encB (a ++ b) = b.foldl (fun n x => n * 256 + x.toNat) (encB a) := by
  unfold encB; rw [List.foldl_append]

theorem encB_snoc (a : Bytes) (x : UInt8) : encB (a ++ [x]) = encB a * 256 + x.toNat := by
  rw [encB_append]; rfl

theorem snoc_induction {P : Bytes → Prop} (nil : P []) (snoc : ∀ a x, P a → P (a ++ [x])) (b : Bytes) : P b := by
  have : ∀ c : Bytes, P c.reverse := fun c => by
    induction c with
    | nil => exact nil
    | cons x xs ih => rw [List.reverse_cons]; exact snoc _ _ ih
  rw [← List.reverse_reverse b]; exact this _

theorem encB_pos (b : Bytes) : b.length < encB b := by
  induction b using snoc_induction with
  | nil => decide
  | snoc a x ih => rw [encB_snoc, List.length_append, List.length_singleton]; omega

theorem ofNat_byte (n : Nat) (x : UInt8) : UInt8.ofNat (n * 256 + x.toNat) = x := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']
  have := x.toNat_lt
  omega

theorem decGo_encB (b acc : Bytes) (f : Nat) (h : b.length ≤ f) : decGo f (encB b) acc = b ++ acc := by
  induction b using snoc_induction generalizing f acc with
  | nil => cases f <;> simp [decGo, encB]
  | snoc a x ih =>
    rw [List.length_append, List.length_singleton] at h
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hp := encB_pos a
    have hx := x.toNat_lt
    rw [encB_snoc, decGo, ite_eq_right (by omega), ofNat_byte,
      show (encB a * 256 + x.toNat) / 256 = encB a by omega, ih _ _ (by omega), List.append_assoc]
    rfl

@[bc] theorem decB_encB (b : Bytes) : decB (encB b) = b := by
  unfold decB
  rw [decGo_encB b [] _ (Nat.le_of_lt (encB_pos b)), List.append_nil]

theorem encB_inj {a b : Bytes} (h : encB a = encB b) : a = b := by
  rw [← decB_encB a, h, decB_encB]

@[bc] theorem encB_eq (a b : Bytes) : (encB a = encB b) = (a = b) :=
  propext ⟨encB_inj, fun h => by rw [h]⟩

@[bc] theorem encB_ne_one (a : Bytes) : (encB a = 1) = (a = []) :=
  propext ⟨fun h => encB_inj (h.trans rfl), fun h => by rw [h]; rfl⟩

@[bc] theorem bytesOf_enc (b : Bytes) : bytesOf (.lit (.bytes (encB b))) = some b := by
  simp only [bytesOf, decB_encB]
@[bc] theorem textOf_enc (b : Bytes) : textOf (.lit (.str (encB b))) = some b := by
  simp only [textOf, decB_encB]

@[bc] theorem cut_slice (b : Bytes) (i j : Nat) :
    cut b i j = Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.slice b i j := rfl
theorem cut_all {A : Type} (b : List A) (i : Nat) : cut b i b.length = b.drop i := by
  unfold cut; rw [← List.length_drop, List.take_length]
@[bc] theorem slice_all (b : Bytes) (i : Nat) :
    Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.slice b i b.length = b.drop i := by
  rw [← cut_slice, cut_all]
theorem cut_length (b : Bytes) (i j : Nat) (h : j ≤ b.length) : (cut b i j).length = j - i := by
  unfold cut; rw [List.length_take, List.length_drop]; omega

theorem number_lt (b : Bytes) : number b < 256 ^ b.length := by
  induction b using snoc_induction with
  | nil => decide
  | snoc a x ih =>
    unfold number at *
    rw [List.foldl_append, List.length_append, List.length_singleton, Nat.pow_succ]
    have := x.toNat_lt
    simp only [List.foldl_cons, List.foldl_nil]
    omega

end BCRun
