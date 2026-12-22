import BCRun.Lib3b

set_option autoImplicit false

/-! What a translated program leaves alone, whatever its surroundings do. A theorem about a captured function
gives the run of the translation; a property of the translated program then holds for the state after it. -/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store access raise memory each)

/-- The program keeps the property `I` of the world. -/
def Holds {α : Type} (I : World → Prop) (t : HM α) : Prop := ∀ e w, I w → I (t e w).2.2

namespace Holds
variable {α β : Type} {I : World → Prop} {t : HM α}

theorem run {q : Prop} {w w1 : World} {u u1 : Supply} {r : HRes α} (h : Holds I t) (x : Runs q t w u r w1 u1)
    (i : I w) : I w1 := by
  obtain ⟨p, c, x, _⟩ := x
  have := h ⟨p ++ [], u.1, u.2, c ++ []⟩ w i
  rw [x] at this; exact this

protected theorem pure (a : α) : Holds I (Pure.pure a : HM α) := fun _ _ i => i
protected theorem raise : Holds I (raise : HM α) := fun _ _ i => i
protected theorem bind {g : α → HM β} (h : Holds I t) (k : ∀ a, Holds I (g a)) : Holds I (t >>= g) := by
  intro e w i
  have := h e w i
  simp only [Bind.bind]
  rcases ht : t e w with ⟨a | _ | _, e1, w1⟩ <;> rw [ht] at this
  · exact k a e1 w1 this
  · exact this
  · exact this
protected theorem ite {c : Prop} [Decidable c] {a b : HM α} (h : Holds I a) (k : Holds I b) :
    Holds I (if c then a else b) := by split <;> assumption
protected theorem access {f : World → Option (α × World)} (h : ∀ w a w1, I w → f w = some (a, w1) → I w1) :
    Holds I (access f) := by
  intro e w i
  unfold access
  rcases e.fault with ⟨x, e1⟩
  cases x <;> dsimp only <;> try exact i
  rcases hf : f w with _ | ⟨a, w1⟩
  · exact i
  · exact h w a w1 i hf
protected theorem each {σ : Type} {f : σ → α → HM σ} (h : ∀ s x, Holds I (f s x)) :
    ∀ xs s, Holds I (each f s xs)
  | [], s => .pure s
  | x :: xs, s => .bind (h s x) fun t => Holds.each h xs t
end Holds

/-- The count of released keys in the store of `r` leaves room for `k` more. -/
def Room (r : Ref) (k : Nat) (w : World) : Prop :=
  ∀ x, w.store r = some x → x.dev.released + k < 9223372036854775808

theorem room_takeChunk (r r' : Ref) (k n : Nat) (p : Host.Purpose) : Holds (Room r k) (Host.Endpoint.takeChunk r' n p) := by
  unfold Host.Endpoint.takeChunk Host.Sql.chunk Host.Sql.dropChunk Host.Sql.setDev Host.Sql.dev Host.Sql.exec
    Host.Sql.ask Host.Sql.row Host.find
  refine .ite .raise (.bind (.bind (.access ?_) fun _ => .pure _) fun x => ?_)
  · intro w a w1 i h
    dsimp only at h
    rcases hs : w.store r' with _ | y <;> rw [hs] at h <;> simp at h
    rw [← h.2]; exact i
  · cases x with
    | none => exact .pure _
    | some x =>
      refine .bind (.access ?_) fun _ => .pure _
      intro w a w1 i h
      rcases hs : w.store r' with _ | y <;> rw [hs] at h <;> simp at h
      rw [← h]
      intro z hz
      dsimp only at hz
      by_cases e : r = r'
      · subst e
        simp only [Host.put_same, Option.some.injEq] at hz
        subst hz
        exact i y hs
      · rw [Host.put_other _ _ _ _ e] at hz
        exact i z hz

/-- The store of `r` has released `k` keys more than `n`. -/
def Tally (r : Ref) (n : Nat) (w : World) : Prop := ∃ x, w.store r = some x ∧ x.dev.released = n

theorem tally_takeChunk (r : Ref) (k n : Nat) (p : Host.Purpose) : Holds (Tally r k) (Host.Endpoint.takeChunk r n p) := by
  unfold Host.Endpoint.takeChunk Host.Sql.chunk Host.Sql.dropChunk Host.Sql.setDev Host.Sql.dev Host.Sql.exec
    Host.Sql.ask Host.Sql.row Host.find
  refine .ite .raise (.bind (.bind (.access ?_) fun _ => .pure _) fun x => ?_)
  · intro w a w1 i h
    dsimp only at h
    rcases hs : w.store r with _ | y <;> rw [hs] at h <;> simp at h
    rw [← h.2]; exact i
  · cases x with
    | none => exact .pure _
    | some x =>
      refine .bind (.access ?_) fun _ => .pure _
      intro w a w1 i h
      rcases hs : w.store r with _ | y <;> rw [hs] at h <;> simp at h
      rw [← h]
      obtain ⟨z, hz, hk⟩ := i
      rw [hs] at hz; cases hz
      exact ⟨_, Host.put_same _ _ _, hk⟩

/-- `_released(k)` of the translation counts. -/
theorem released_run {q : Prop} {r : Ref} {k n : Nat} {w w1 : World} {u u1 : Supply} {x : Unit}
    (h : Runs q (Host.Endpoint.released r k) w u (.ok x) w1 u1) (i : Tally r n w) : Tally r (n + k) w1 := by
  obtain ⟨p, c, h, _⟩ := h
  have h := h [] []
  obtain ⟨z, hz, hk⟩ := i
  unfold Host.Endpoint.released Host.Sql.setDev Host.Sql.dev Host.Sql.exec access at h
  simp only [Bind.bind, Pure.pure, Host.Env.fault, hz, Option.map_some] at h
  rcases hf : (p ++ []).headD Host.Fault.none <;> rw [hf] at h <;> simp at h
  rw [← h.2]
  exact ⟨_, Host.put_same _ _ _, by rw [← hk]⟩

end BCRun
