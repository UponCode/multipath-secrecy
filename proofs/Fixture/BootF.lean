import Fixture.Steps
set_option autoImplicit false

/-!
Provisioning of the fixed pair.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 8000000 in
/-- The process after provisioning the fixed pair is described by the epoch-0 boundary. -/
theorem boot_ok (seed : Bytes) (len : seed.length = 2272) :
    let p := Execution.Boot.process (Dispatch.withSeed Dispatch.Fixture.boot seed)
    Desc 0 (boot seed) p ∧ FarC 0 p := by
  intro p
  simp only [Desc,FarC,EmptyAt,boot]
  host_fast [p,len,nd,Dispatch.Fixture.newDev,freshDevice]
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
