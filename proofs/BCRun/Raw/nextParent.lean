import BCRun.Step

set_option autoImplicit false

/-! `Endpoint.next_parent`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def nextParent_sc : Scope := ⟨[n!"self"], [], [], Endpoint_nextParent_around.imports⟩

/-- `ep.next_parent()`: one query in a block `with self._step():`. -/
theorem raw_nextParent (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (hm : q → (w.handle r).mark + 1 < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.nextParent r) w (supply s.env)
      (fun x v s' w' => v = optN x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 3) .Endpoint_nextParent none y [.obj (.ref a.obj)] [] s) := by
  refine of_tree Endpoint_nextParent_same C (d+2) .Endpoint_nextParent none rfl y _ _ s nextParent_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [Endpoint_nextParent_src, Src.eval, Endpoint_nextParent_body, h, e.obj]
  simp only [Host.Endpoint.nextParent]
  piece step_with (K := fun x fl _ _ _ => fl = .ret (optN x)) h hq f e ht hm (by ev [h, e.obj]) ?_
  · intro x s1 z st
    obtain ⟨h1, q1, f1, e1, hx⟩ := st.body f z
    clear st
    have e0 := e1
    obtain ⟨eo, ec, _, l1, l2, l3, n1, n2, n3⟩ := e1
    have fs := f1.store
    simp only [Host.Sql.firstMask, tr]
    ev [h1, eo, ec]
    op e2
    ev [h1, hx]
    exact Ends.ret ‹_› h1 ‹_› (.bind (.done (by val [fs, hx])) (.pure _))
      ⟨⟨by post e0, f1, fun _ _ => by ev [ec, l2, Nat.ne_of_lt l2]⟩, congrArg Flow.ret (optN_match _)⟩
  · intro x fl L s1 w1 h1 q1 ⟨p, _, _, hf, _, _⟩
    subst hf
    ev []
    exact Ends.returns h1 q1 (.pure _) ⟨rfl, p⟩

end BCRun
