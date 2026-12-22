import BCRun.Frame

set_option autoImplicit false

/-! `Endpoint._take_mask`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def takeMask_sc : Scope := ⟨[n!"self", n!"name", n!"row"], [], [], Endpoint_takeMask_around.imports⟩

/-- `self._take_mask(name)`: one query and one deletion. -/
theorem raw_takeMaskMore (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (name : Nat)
    (hn : name < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.takeMask r name) w (supply s.env)
      (fun x v s' w' => v = optB x ∧ Post r a n s w s' w' ∧ SameOpen r s.world s'.world ∧
        w'.handle = w.handle ∧ (x = none → s'.world = s.world ∧ s'.cell a.db = s.cell a.db)) (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_takeMask none y [.obj (.ref a.obj), nat name] [] s) := by
  refine of_tree Endpoint_takeMask_same C d .Endpoint_takeMask none rfl y _ _ s takeMask_sc
    [n!"self", n!"name"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [Endpoint_takeMask_src, Src.eval, Endpoint_takeMask_body, h, eo, ec]
  simp only [Host.Endpoint.takeMask, Host.Sql.mask, Host.Sql.dropMask, tr]
  op e1
  rcases hw : s.world.store r with _ | x
  · go
    raises (.bind_raised (.fails (by val [fs, hw]))), (by post e0, f)
  tr1 [fs, hw]
  rcases hx : Host.dictGet x.dev.masks name with _ | b
  · go
    returns (.pure _), ⟨rfl, by post e0, f, .put hw (by go), (by rfl), fun _ => ⟨by go, by go⟩⟩
  have hh := hits_pos hx
  go
  op e2
  go
  returns (.bind (.done (by val [fs, hw])) (.pure _)), ⟨rfl, by post e0, f.putStore, .put hw (by go), (by rfl), fun h => nomatch h⟩

theorem raw_takeMask (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (name : Nat)
    (hn : name < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.takeMask r name) w (supply s.env)
      (fun x v s' w' => v = optB x ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_takeMask none y [.obj (.ref a.obj), nat name] [] s) :=
  (raw_takeMaskMore q C d y s w r a n h hq f e name hn).imp (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) fun _ _ h => h

end BCRun
