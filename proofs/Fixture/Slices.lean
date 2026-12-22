import Fixture.Model
import HostTicket
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Adjacent slices of one byte string join into one slice. -/

theorem slice_merge (s : Bytes) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    slice s a b ++ slice s b c = slice s a c := by
  unfold slice
  have e : c - a = (b - a) + (c - b) := by omega
  have d : List.drop (b - a) (List.drop a s) = List.drop b s := by
    rw [List.drop_drop]; congr 1; omega
  rw [e, List.take_add, d]

theorem slice_merge' (s t : Bytes) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    slice s a b ++ (slice s b c ++ t) = slice s a c ++ t := by
  rw [← List.append_assoc, slice_merge s a b c h1 h2]

theorem range3 : List.range 3 = [0,1,2] := rfl

theorem slice_cons (a : UInt8) (l : Bytes) (i j : Nat) (h : 0 < i) :
    slice (a :: l) i j = slice l (i-1) (j-1) := by
  unfold slice
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  simp only [List.drop_succ_cons]
  congr 1; omega

/-- The text of a ticket, kept opaque while the bytes around it are taken apart. -/
def tickText (r : Role) (old new : Nat) (names : List Nat) : Bytes :=
  _root_.padded 1024 (_root_.mark ++ [2,5,6,_root_.code r] ++ _root_.bigEndian 8 old ++
    _root_.bigEndian 8 new ++ [UInt8.ofNat names.length] ++ names.flatMap word)

theorem ticket_six (r : Role) (k : Bytes) (old new : Nat) (names : List Nat) (carrier : Nat)
    (key : Bytes) :
    _root_.profile6.ticket r k old new names carrier key =
      word carrier ++ xorBytes (tickText r old new names) (key.take 1024) ++
        _root_.toeplitz 1024 k (key.drop 1024)
            (xorBytes (tickText r old new names) (key.take 1024)) := rfl

theorem padded_length (n : Nat) (b : Bytes) (h : b.length ≤ n) : (_root_.padded n b).length = n := by
  simp [_root_.padded]; omega

theorem tickText_length (r : Role) (old new : Nat) :
    (tickText r old new [8,9,10]).length = 1024 := by
  unfold tickText
  apply padded_length
  simp [_root_.mark,_root_.bigEndian,word]

/-- The names in the text of a ticket, one field each. -/
theorem tick_names (old new : Nat) :
    number (slice (tickText .alice old new [8,9,10]) 27 31) = 8 ∧
    number (slice (tickText .alice old new [8,9,10]) 31 35) = 9 ∧
    number (slice (tickText .alice old new [8,9,10]) 35 39) = 10 := by
  have e : tickText .alice old new [8,9,10] = ticketText old new := rfl
  have h := namesOf_text old new
  change [_,_,_] = [8,9,10] at h
  rw [e]
  simpa using h

theorem tick_name8 (old new : Nat) :
    number (slice (tickText .alice old new [8,9,10]) 27 31) = 8 := (tick_names old new).1
theorem tick_name9 (old new : Nat) :
    number (slice (tickText .alice old new [8,9,10]) 31 35) = 9 := (tick_names old new).2.1
theorem tick_name10 (old new : Nat) :
    number (slice (tickText .alice old new [8,9,10]) 35 39) = 10 := (tick_names old new).2.2

/-- `take_over` accepts the text of a ticket (`ticketTest_text`). -/
theorem ticketTest_tick (old new : Nat) :
    ticketTest .bob .alice old new 3 [8,9,10] (tickText .alice old new [8,9,10]) = pure false :=
  ticketTest_text old new

theorem slice_padded (n : Nat) (b : Bytes) (i j : Nat) (h : j ≤ b.length) :
    slice (_root_.padded n b) i j = slice b i j := by
  unfold _root_.padded
  exact slice_append_left _ _ _ _ h

theorem receipt_length (r : Role) (key masks : Bytes) (old new : Nat) (secret : Bytes) :
    (_root_.profile6.receipt r key masks old new secret).length = 64 := by
  have r4 : List.range 4 = [0,1,2,3] := rfl
  unfold _root_.profile6
  dsimp only
  rw [List.length_flatMap, r4]
  simp only [List.map_cons, List.map_nil, Transfer.tag_size]
  rfl

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
