import BCRun.Lib2

set_option autoImplicit false

/-! The hexadecimal text of a byte string names the string. -/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Bytes)

theorem hexDigit_inj : ∀ a < 16, ∀ b < 16, hexDigit a = hexDigit b → a = b := by decide

theorem hexText_inj : ∀ a b : Bytes, hexText a = hexText b → a = b
  | [], [], _ => rfl
  | [], y :: b, h => by simp [hexText] at h
  | x :: a, [], h => by simp [hexText] at h
  | x :: a, y :: b, h => by
    simp only [hexText, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have e1 := hexDigit_inj _ (by omega) _ (by omega) h1
    have e2 := hexDigit_inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h2
    have : x = y := UInt8.toNat_inj.mp (by omega)
    rw [this, hexText_inj a b h3]

@[bc] theorem hexText_eq (a b : Bytes) : (hexText a = hexText b) = (a = b) :=
  propext ⟨hexText_inj a b, fun h => by rw [h]⟩

end BCRun
