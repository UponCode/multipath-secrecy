import Online
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Byte identities used while evaluating the translated controller. -/

theorem xor_back (a b : Bytes) (h : a.length = b.length) : xorBytes a (xorBytes b a) = b := by
  rw [Transfer.comm b a]; exact Transfer.undo a b h.symm

theorem xor_back' (a b : Bytes) (h : a.length = b.length) : xorBytes a (xorBytes a b) = b :=
  Transfer.undo a b h.symm

theorem xor_fore (a b : Bytes) (h : a.length = b.length) : xorBytes (xorBytes b a) a = b := by
  rw [Transfer.comm (xorBytes b a) a]; exact xor_back a b h

theorem xor_fore' (a b : Bytes) (h : a.length = b.length) : xorBytes (xorBytes a b) a = b := by
  rw [Transfer.comm (xorBytes a b) a]; exact Transfer.undo a b h.symm

theorem slice_append_left (a b : Bytes) (i j : Nat) (h : j ≤ a.length) :
    slice (a ++ b) i j = slice a i j := by
  unfold slice
  by_cases hi : i ≤ a.length
  · rw [List.drop_append_of_le_length hi, List.take_append_of_le_length (by simp; omega)]
  · have e : j - i = 0 := by omega
    rw [e]; simp

theorem slice_append_right (a b : Bytes) (i j : Nat) (h : a.length ≤ i) :
    slice (a ++ b) i j = slice b (i - a.length) (j - a.length) := by
  unfold slice
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  congr 1; omega

theorem xor_zero_left (p : Bytes) (n : Nat) (h : p.length = n) :
    xorBytes (List.replicate n 0) p = p := by
  subst h
  induction p with
  | nil => rfl
  | cons a p ih =>
    show (0 ^^^ a) :: xorBytes (List.replicate p.length 0) p = a :: p
    rw [ih]; simp

theorem xor_zero16 (p : Bytes) (h : p.length = 16) :
    xorBytes [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] p = p :=
  xor_zero_left p 16 h

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
