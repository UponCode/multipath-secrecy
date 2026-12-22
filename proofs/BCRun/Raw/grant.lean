import BCRun.Lib3b
import BCRun.Raw.children

set_option autoImplicit false

/-! `Endpoint._grant`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def grant_sc : Scope := ⟨[n!"self", n!"name", n!"material", n!"left", n!"right"], [], [], Endpoint_grant_around.imports⟩

/-- `self._grant(name, material)`. -/
theorem raw_grant (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (name : Nat) (m : Host.Material) :
    Ends q s.txns (Host.Endpoint.grant r name m) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Post r a n s w s' w') (fun s' w' => Fell r a n s w s' w')
      (call C (d + 2) .Endpoint_grant none y [.obj (.ref a.obj), nat name, materialV m] [] s) := by
  refine of_tree Endpoint_grant_same C (d + 1) .Endpoint_grant none rfl y _ _ s grant_sc
    [n!"self", n!"name", n!"material"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [Endpoint_grant_src, Src.eval, Endpoint_grant_body, h, eo, ec]
  simp only [Host.Endpoint.grant, Host.Sql.addMasks, Host.Sql.addChunk, tr]
  try go
  callee raw_children q C d _ s w h hq name
  rintro v s1 x w1 h1 q1 ⟨⟨rfl, rfl, k1, k2⟩, hs, hw⟩
  same hs hw
  go
  op e1
  rcases hw : s.world.store r with _ | x
  · go
    raises (.bind_raised (.fails (by val [fs, hw]))), (by posts f)
  go
  rcases hr : insertKey x.dev.masks (2 * name + 1) m.second with _ | t1
  · go
    raises (.bind_raised (.fails (by val [fs, hw, hr, insertRow_eq]))), (by posts f)
  tr1 [fs, hw, hr, insertRow_eq]
  rcases hl : insertKey t1 (2 * name) m.first with _ | t2
  · go
    raises (.bind_raised (.fails (by val [hl, insertRow_eq]))), (Fell.of (by posts f) _)
  tr1 [hl, insertRow_eq]
  go
  op e2
  go
  rcases hc : insertKey x.dev.chunks name m.chunk with _ | t3
  · go
    raises (.bind_raised (.fails (by val [hc, insertRow_eq]))), (by posts f.putStore)
  go
  returns (.bind (.done (by val [hc, insertRow_eq])) (.pure _)), ⟨rfl, by posts f.putStore⟩

end BCRun
