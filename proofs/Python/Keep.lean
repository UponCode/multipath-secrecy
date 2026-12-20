import Python.Natural
set_option autoImplicit false

/-!
Dead locals. After a `with` block the Python semantics carries every local, while the
translation returns only the live ones. `transaction_keep` cuts the result of a transaction to
the listed locals when the continuation reads no other local.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- Only the listed locals. -/
def Locals.keep : List String → Locals → Locals
  | [], _ => fun _ => none
  | n :: ns, L => fun x => if x = n then L n else Locals.keep ns L x

def Out.keep (N : List String) : Out → Out
  | .next L g => .next (L.keep N) g
  | .ret v => .ret v

theorem transaction_keep {β : Type} (p : Part) (N : List String) (X : M Out) (K : Out → M β)
    (h : ∀ o, K (Out.keep N o) = K o) :
    (transaction p X >>= K) = (transaction p (Out.keep N <$> X) >>= K) := by
  rw [transaction_map,bind_map_left]
  exact congrArg _ (funext fun o => (h o).symm)

/-- A pure continuation after a transaction moves into it. -/
@[simp] theorem map_transaction {α β : Type} (p : Part) (f : α → β) (m : M α) :
    f <$> transaction p m = transaction p (f <$> m) := (transaction_map p f m).symm

theorem step_keep {β : Type} (r : Ref) (N : List String) (X : M Out) (K : Out → M β)
    (h : ∀ o, K (Out.keep N o) = K o) :
    (Endpoint.step r X >>= K) = (Endpoint.step r (Out.keep N <$> X) >>= K) := by
  rw [step_map,bind_map_left]
  exact congrArg _ (funext fun o => (h o).symm)

theorem step_bind_congr {α β γ : Type} (r : Ref) (x : M α) (y : M β) (g : β → α)
    (k : α → M γ) (k' : β → M γ) (h : x = g <$> y) (hk : ∀ b, k (g b) = k' b) :
    (Endpoint.step r x >>= k) = (Endpoint.step r y >>= k') := by
  rw [h,step_map,bind_map_left]
  exact congrArg _ (funext hk)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
