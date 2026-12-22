import BCRun.Lib3b

set_option autoImplicit false

/-! `Endpoint._released`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def released_sc : Scope := ⟨[n!"self", n!"count", n!"row"], [], [], Endpoint_released_around.imports⟩

/-- `self._released(count)`. The translation reads the store also for the count 0. -/
theorem raw_released (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (count : Nat)
    (hc : count = 0 → (w.store r).isSome) (hn : ∀ x, w.store r = some x → x.dev.released + count < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.released r count) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_released none y [.obj (.ref a.obj), nat count] [] s) := by
  refine of_tree Endpoint_released_same C d .Endpoint_released none rfl y _ _ s released_sc
    [n!"self", n!"count"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [Endpoint_released_src, Src.eval, Endpoint_released_body, h, eo, ec]
  simp only [Host.Endpoint.released, tr]
  splits
  · op e1
    rcases hw : s.world.store r with _ | x
    · go
      raises (.bind_raised (.fails (by val [fs, hw]))), (by post e0, f)
    go
    op e2
    go
    returns (.bind (.done (by val [fs, hw])) (.pure _)), ⟨rfl, by post e0, f.putStore⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hc ‹_›)
    have hw : s.world.store r = some x := by rw [← fs, hx]
    returns (.bind (.done (by subst count; simp only [hx]; exact congrArg (fun z => some ((), z)) (store_self hx))) (.pure _)), ⟨rfl, .refl f e0⟩

end BCRun
