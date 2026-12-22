import BCRun.ReadOnly
import BCRun.Opened
import Python.FreshStep

set_option autoImplicit false

/-!
`status` has returned: then the handle was not behind its store. The first statement of every step of an endpoint compares
generation, mark and anchor, in Python and in the translation, and a handle that is behind after a failure is refused there. So
what is known about handles that are up to date (`CapFits`) may be used after the first `status`.
-/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Sat Fresh)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Py (CapFits)

theorem sat_any {α : Type} (t : HM α) (w : World) : Sat t w (fun _ _ => True) (fun _ => True) := by
  intro e; rcases t e w with ⟨_ | _ | _, _, _⟩ <;> trivial

/-- A step that has returned has found its handle up to date. -/
theorem step_accepted {α : Type} (r : Ref) (t : HM α) (w : World) :
    Sat (Host.Endpoint.step r t) w (fun _ _ => ∃ s, Fresh w r s) (fun _ => True) :=
  Host.sat_endpointG trivial fun s k => (sat_any t w).mono
    (fun _ _ _ => ⟨trivial, fun _ _ => ⟨fun _ => ⟨s, k⟩, trivial, trivial, trivial, s, k⟩⟩) fun _ _ => trivial
theorem status_accepted (r : Ref) (w : World) : Sat (Host.Core.status r) w (fun _ _ => ∃ s, Fresh w r s) (fun _ => True) := by
  unfold Host.Core.status
  exact Host.sat_bind ((step_accepted r _ w).mono (fun _ v k => (sat_any _ v).mono (fun _ _ _ => k) fun _ _ => trivial)
    fun _ _ => trivial)

/-- An opened handle that `status` has accepted has made no more starts than its limit. -/
theorem caps_accepted {q : Prop} {r : Ref} {w w' : World} {u u' : Supply} {x : Host.Status} (c : CapFits r w)
    (i : (w.handle r).identity ≠ 0) (h : Runs q (Host.Core.status r) w u (.ok x) w' u') {z : Store} (e : w.store r = some z) :
    z.dev.starts ≤ (w.handle r).startCap := by
  obtain ⟨s, k⟩ := h.sat (status_accepted r w)
  obtain rfl : s = z := Option.some.inj (k.here.symm.trans e)
  exact c s k i
end BCRun
