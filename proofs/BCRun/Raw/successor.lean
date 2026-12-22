import BCRun.Lib3b

set_option autoImplicit false

/-! `Endpoint._successor`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def successor_sc : Scope := ⟨[n!"self", n!"identifiers"], [], [], Endpoint_successor_around.imports⟩

/-- `self._successor(identifiers)`. -/
theorem raw_successor (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ids : V) :
    Ends q s.txns (Host.Endpoint.successor r) w (supply s.env)
      (fun x v s' w' => v = labelV x ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_successor none y [.obj (.ref a.obj), ids] [] s) := by
  refine of_tree Endpoint_successor_same C d .Endpoint_successor none rfl y _ _ s successor_sc
    [n!"self", n!"identifiers"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [Endpoint_successor_src, Src.eval, Endpoint_successor_body, h, eo, ec]
  simp only [Host.Endpoint.successor, Host.nextLabel, tr]
  splits
  · raises .raise, (.refl f e0)
  · returns (.pure _), ⟨by rw [wordBytes_label _ ‹_›], .refl f e0⟩
  · raises .raise, (.refl f e0)

end BCRun
