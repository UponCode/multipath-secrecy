import BCRun.Lib3b

set_option autoImplicit false

/-! `Endpoint._anchored`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def anchored_sc : Scope := ⟨[n!"self"], [], [], Endpoint_anchored_around.imports⟩

/-- `self._anchored()`. The condition: the mark in the file fits in 63 bits, as every mark that the
program has written. -/
theorem raw_anchored (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n)
    (hm : ∀ i m, w.anchor r = some (i, m) → m < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.anchored r) w (supply s.env)
      (fun x v s' w' => v = nat x ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_anchored none y [.obj (.ref a.obj)] [] s) := by
  refine of_tree Endpoint_anchored_same C d .Endpoint_anchored none rfl y _ _ s anchored_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [Endpoint_anchored_src, Src.eval, Endpoint_anchored_body, h, eo, ec]
  simp only [Host.Endpoint.anchored, Host.readMark, tr]
  have fa := f.anchor
  op e1
  rcases ha : s.world.anchor r with _ | ⟨i, m⟩
  · go
    raises (.fails (by val [fa, ha])), (by post e0, f)
  have hm := hm i m (by rw [fa, ha])
  by_cases hi : i = (w.handle r).identity
  · go
    returns (.done (by val [fa, ha, hi])), ⟨rfl, by post e0, f⟩
  · go
    raises (.fails (by val [fa, ha, hi])), (by post e0, f)

end BCRun
