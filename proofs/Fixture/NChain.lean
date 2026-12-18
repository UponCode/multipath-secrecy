import Fixture.NClient
set_option autoImplicit false

/-!
One command of the dispatcher of the fixed client of `n` epochs (`chainStep`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

/-- One command of the fixed client of `n` epochs, at a cursor whose shown list has length `k`. -/
theorem chainStep {n k : Nat} {p : Process} {S : List (Option Shown)} {w : List Bytes}
    {ws : List (List Bytes)} {c : Command} {out : Option Shown}
    (hl : S.length = k) (hc : Dispatch.Fixture.commandN n S = some c)
    (ho : (Process.next C6 p c (envAt (k+1) w)).2 = out) :
    Dispatch.advance (Dispatch.Fixture.fixedN n) ⟨p,S,false⟩ (w :: ws) =
      Dispatch.advance (Dispatch.Fixture.fixedN n)
        ⟨(Process.next C6 p c (envAt (k+1) w)).1,S ++ [out],false⟩ ws := by
  subst hl
  rw [← ho]
  simp [Dispatch.advance,Dispatch.driver,Dispatch.Fixture.fixedN,hc,envAt]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
