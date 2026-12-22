import BCRun.Frame

set_option autoImplicit false

/-! `Endpoint._spend_start`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def spendStart_sc : Scope := ⟨[n!"self", n!"result"], [], [], Endpoint_spendStart_around.imports⟩

/-- `self._spend_start()`: one guarded change. -/
theorem raw_spendStartMore (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n)
    (hb : q → (w.handle r).startCap < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.spendStart r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Post r a n s w s' w' ∧ SameOpen r s.world s'.world)
      (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_spendStart none y [.obj (.ref a.obj)] [] s) := by
  refine of_tree Endpoint_spendStart_same C d .Endpoint_spendStart none rfl y _ _ s spendStart_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [Endpoint_spendStart_src, Src.eval, Endpoint_spendStart_body, h, eo, ec]
  simp only [Host.Endpoint.spendStart, tr]
  go
  op e1
  rcases hw : s.world.store r with _ | x
  · go
    raises (.bind_raised (.fails (by val [fs, hw]))), (by post e0, f)
  by_cases hs : (w.handle r).startCap < 9223372036854775808
  rotate_left
  · go
    raises (.bind_raised (.refused fun hq => hs (hb hq))), (by post e0, f)
  by_cases hc : x.dev.starts < (w.handle r).startCap
  · go
    returns (.bind (.done (by val [fs, hw, hc])) (.pure _)), ⟨rfl, by post e0, f.putStore, .put hw (by go)⟩
  · go
    raises (.bind (.done (by val [fs, hw, hc])) .raise), (by post e0, f.putSame hw)

theorem raw_spendStart (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n)
    (hb : q → (w.handle r).startCap < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.spendStart r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_spendStart none y [.obj (.ref a.obj)] [] s) :=
  (raw_spendStartMore q C d y s w r a n h hq f e hb).imp (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) fun _ _ h => h

end BCRun
