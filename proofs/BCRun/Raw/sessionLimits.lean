import BCRun.Step

set_option autoImplicit false

/-! `Endpoint.session_limits`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def sessionLimits_sc : Scope := ⟨[n!"self"], [], [], Endpoint_sessionLimits_around.imports⟩

/-- `ep.session_limits()`: one query in a block `with self._step():`. -/
theorem raw_sessionLimits (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (hm : q → (w.handle r).mark + 1 < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.sessionLimits r) w (supply s.env)
      (fun x v s' w' => v = .tup [nat x.1, nat x.2] ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 3) .Endpoint_sessionLimits none y [.obj (.ref a.obj)] [] s) := by
  refine of_tree Endpoint_sessionLimits_same C (d+2) .Endpoint_sessionLimits none rfl y _ _ s sessionLimits_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [Endpoint_sessionLimits_src, Src.eval, Endpoint_sessionLimits_body, h, e.obj]
  simp only [Host.Endpoint.sessionLimits]
  piece step_with (K := fun x fl _ _ _ => fl = .ret (.tup [nat x.1, nat x.2])) h hq f e ht hm (by ev [h, e.obj]) ?_
  · intro x s1 z st
    obtain ⟨h1, q1, f1, e1, hx⟩ := st.body f z
    clear st
    have e0 := e1
    obtain ⟨eo, ec, _, l1, l2, l3, n1, n2, n3⟩ := e1
    have fs := f1.store
    simp only [Host.Sql.ask, tr]
    ev [h1, eo, ec]
    op e2
    ev [h1, hx]
    exact Ends.ret ‹_› h1 ‹_› (.bind (.done (by val [fs, hx])) (.pure _))
      ⟨⟨by post e0, f1, fun _ _ => by ev [ec, l2, Nat.ne_of_lt l2]⟩, rfl⟩
  · intro x fl L s1 w1 h1 q1 ⟨p, _, _, hf, _, _⟩
    subst hf
    ev []
    exact Ends.returns h1 q1 (.pure _) ⟨rfl, p⟩

end BCRun
