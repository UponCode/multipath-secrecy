import Python.Simp
set_option autoImplicit false

/-! Combinators of the translation commute with mapping the result of their body. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

theorem map_run {α β : Type} (f : α → β) (m : M α) (e : Env) (w : World) :
    (f <$> m) e w = match m e w with
      | (.ok a,e,w) => (.ok (f a),e,w)
      | (.raised,e,w) => (.raised,e,w)
      | (.died,e,w) => (.died,e,w) := rfl

theorem transaction_map {α β : Type} (p : Part) (f : α → β) (m : M α) :
    transaction p (f <$> m) = f <$> transaction p m := by
  apply M.ext; intro e w
  rw [map_run]
  unfold transaction
  generalize e.fault = fe
  obtain ⟨k,e1⟩ := fe
  cases k <;> try rfl
  dsimp only
  rw [map_run]
  generalize m e1 w = r
  obtain ⟨res,e2,w2⟩ := r
  cases res <;> try rfl
  dsimp only
  generalize e2.fault = fe2
  obtain ⟨k2,e3⟩ := fe2
  cases k2 <;> rfl

/-- Two transactions followed by continuations agree when one body is the other mapped by `g`
and the continuations agree through `g`. -/
theorem transaction_bind_congr {α β γ : Type} (p : Part) (x : M α) (y : M β) (g : β → α)
    (k : α → M γ) (k' : β → M γ) (h : x = g <$> y) (hk : ∀ b, k (g b) = k' b) :
    (transaction p x >>= k) = (transaction p y >>= k') := by
  rw [h,transaction_map,bind_map_left]
  exact congrArg _ (funext hk)

/-- The meaning of the catching `try` (`Py.catchRaised`, `Stmt.tryExcept`) agrees with the
translation's `attempt`: `attempt body` is `body` run in `try:` with the value `True`, and `False`
from the handler of `except Exception`. A normal outcome passes through, `raised` runs the
handler, and `died` passes through without it. -/
theorem attempt_eq_catchRaised (body : M Unit) :
    attempt body = Py.catchRaised ((fun _ => true) <$> body) (pure false) := by
  apply M.ext; intro e w
  unfold attempt Py.catchRaised
  rw [map_run]
  rcases body e w with ⟨_|_|_,_,_⟩ <;> rfl

theorem step_map {α β : Type} (r : Ref) (f : α → β) (m : M α) :
    Endpoint.step r (f <$> m) = f <$> Endpoint.step r m := by
  unfold Endpoint.step
  simp only [bind_map_left,map_bind,map_pure]
  refine transaction_bind_congr _ _ _ (fun q => (q.1,f q.2)) _ _ ?_ (fun _ => rfl)
  simp

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
