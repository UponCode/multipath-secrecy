import HostSource
set_option autoImplicit false

/-! `M` satisfies the monad laws, so programs can be compared by rewriting binds. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

theorem M.ext {α : Type} {m n : M α} (h : ∀ e w, m e w = n e w) : m = n := funext fun e => funext (h e)

instance : LawfulMonad M := LawfulMonad.mk'
  (id_map := fun x => M.ext fun e w => by
    show (match x e w with
      | (.ok a,e,w) => (Res.ok (id a),e,w)
      | (.raised,e,w) => (.raised,e,w)
      | (.died,e,w) => (.died,e,w)) = x e w
    rcases x e w with ⟨_|_|_,_,_⟩ <;> rfl)
  (pure_bind := fun x f => M.ext fun e w => rfl)
  (bind_assoc := fun x f g => M.ext fun e w => by
    show (match (match x e w with
        | (.ok a,e,w) => f a e w
        | (.raised,e,w) => (.raised,e,w)
        | (.died,e,w) => (.died,e,w)) with
      | (.ok a,e,w) => g a e w
      | (.raised,e,w) => (.raised,e,w)
      | (.died,e,w) => (.died,e,w)) =
      (match x e w with
        | (.ok a,e,w) => (match f a e w with
          | (.ok a,e,w) => g a e w
          | (.raised,e,w) => (.raised,e,w)
          | (.died,e,w) => (.died,e,w))
        | (.raised,e,w) => (.raised,e,w)
        | (.died,e,w) => (.died,e,w))
    rcases x e w with ⟨_|_|_,_,_⟩ <;> rfl)

theorem raise_bind {α β : Type} (f : α → M β) : (raise >>= f) = (raise : M β) := rfl

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
