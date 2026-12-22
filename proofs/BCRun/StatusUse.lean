import BCRun.Raw.status

set_option autoImplicit false

/-! What the callers of `status()` do with its result. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Spot Word)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

theorem eqV_word (st k : Word) : eqV (wordV st) (wordV k) = some (decide (st = k)) := by
  cases st <;> cases k <;> simp only [wordV, strV, eqV_lit, constEq] <;> rfl
theorem eqTop_word (s : St) (st k : Word) : eqTop s (wordV st) (wordV k) = some (decide (st = k)) := by
  rw [← eqV_word]; cases st <;> rfl
@[bc] theorem eqTop_open (s : St) (st : Word) : eqTop s (wordV st) (.lit (.str n!"open")) = some (decide (st = .open)) :=
  eqTop_word s st .open
@[bc] theorem eqTop_closed (s : St) (st : Word) :
    eqTop s (wordV st) (.lit (.str n!"closed")) = some (decide (st = .closed)) := eqTop_word s st .closed
@[bc] theorem eqV_frozen (st : Word) : eqV (wordV st) (.lit (.str n!"frozen")) = some (decide (st = .frozen)) :=
  eqV_word st .frozen
@[bc] theorem eqV_closed (st : Word) : eqV (wordV st) (.lit (.str n!"closed")) = some (decide (st = .closed)) :=
  eqV_word st .closed

/-! The fields of the report. The proofs are no `rfl` for `simp`, so that it also changes the instances of `Decidable`
in the conditions about them. -/
section
variable (h : Host.Handle) (d : Host.Device)
theorem plainly {α : Sort _} {a b : α} (h : a = b) : a = b := h
@[bc] theorem report_state : (statusOf h d).state = stateOf h d.phase (outOf h d) := plainly rfl
@[bc] theorem report_outstanding : (statusOf h d).outstanding = outOf h d := plainly rfl
@[bc] theorem report_startsLeft :
    (statusOf h d).startsLeft = if h.role = .alice then h.startCap - d.starts else 0 := plainly rfl
@[bc] theorem report_answersLeft : (statusOf h d).answersLeft = d.answerCap - d.answers := plainly rfl
@[bc] theorem report_prefixFailed : (statusOf h d).prefixFailed = lackOf h d := plainly rfl
end

theorem Marked.refl (r : Ref) (w : World) : Marked r w w := ⟨fun x h => ⟨x.mark, h⟩, ⟨_, rfl⟩⟩
theorem Marked.trans {r : Ref} {w w1 w2 : World} (h : Marked r w w1) (k : Marked r w1 w2) : Marked r w w2 := by
  constructor
  · intro x hx
    obtain ⟨m, hm⟩ := h.store x hx
    obtain ⟨m', hm'⟩ := k.store _ hm
    exact ⟨m', hm'⟩
  · obtain ⟨m, hm⟩ := h.handle
    obtain ⟨m', hm'⟩ := k.handle
    exact ⟨m', by rw [hm', hm]⟩

theorem Marked.dev {r : Ref} {w w1 : World} {z z1 : Host.Store} (h : Marked r w w1) (hz : w.store r = some z)
    (hz1 : w1.store r = some z1) : z1.dev = z.dev := by
  obtain ⟨m, hm⟩ := h.store z hz
  rw [hm] at hz1; cases hz1; rfl

/-- `position == status()["outstanding"]`. -/
theorem eqTop_spot (s : St) (p : Spot) (o : Option Spot) :
    eqTop s (spotV p) (optSpotV o) = some (decide (o = some p)) := by
  cases o with
  | none =>
    show eqV (.obj (.inst .StreamPosition _)) (.lit .none) = _
    unfold eqV; rfl
  | some k =>
    obtain ⟨a, b, c⟩ := p
    obtain ⟨a', b', c'⟩ := k
    show eqV (.obj (.inst .StreamPosition [labelV a, nat b, nat c])) (.obj (.inst .StreamPosition [labelV a', nat b', nat c'])) = _
    simp only [bc]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;>
      simp [h1, h2, h3] <;> omega
@[bc] theorem eqTop_spotOf (s : St) (a b c : Nat) (o : Option Spot) :
    eqTop s (.obj (.inst .StreamPosition [.lit (.bytes (encB (labelBytes a))), .lit (.int b), .lit (.int c)])) (optSpotV o) =
      some (decide (o = some ⟨a, b, c⟩)) := eqTop_spot s ⟨a, b, c⟩ o

end BCRun
