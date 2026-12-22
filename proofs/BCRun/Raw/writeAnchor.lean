import BCRun.Lib3b

set_option autoImplicit false

/-! `Endpoint._write_anchor`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def writeAnchor_sc : Scope := ⟨[n!"self"], [], [], Endpoint_writeAnchor_around.imports⟩

/-- `self._write_anchor()`. -/
theorem raw_writeAnchor (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) :
    Ends q s.txns (Host.Endpoint.writeAnchor r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_writeAnchor none y [.obj (.ref a.obj)] [] s) := by
  refine of_tree Endpoint_writeAnchor_same C d .Endpoint_writeAnchor none rfl y _ _ s writeAnchor_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [Endpoint_writeAnchor_src, Src.eval, Endpoint_writeAnchor_body, h, eo, ec]
  simp only [Host.Endpoint.writeAnchor, Host.publishMark, tr]
  opReplace e1 f.putAnchor
  go
  returns (.bind .replace (.pure _)), ⟨rfl, by post e0, f.putAnchor⟩

end BCRun
