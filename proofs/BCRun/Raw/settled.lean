import BCRun.CoreObj
import BCRun.StatusUse

set_option autoImplicit false

/-! `Core._settled`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def settled_sc : Scope := ⟨[n!"self"], [], [], Core_settled_around.imports⟩

/-- `self._settled()`: no stream name is outstanding, or it raises. -/
theorem raw_settled (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a)
    (ht : s.txns.lookup a.db = none) (hm : q → (w.handle r).mark + 1 < 9223372036854775808) :
    Ends q s.txns (Host.Core.settled r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ (∃ z, w.store r = some z ∧ z.dev.outstanding = 0) ∧ Marked r w w' ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 4) .Core_settled none y [.obj (.ref c)] [] s) := by
  refine of_tree Core_settled_same C (d + 3) .Core_settled none rfl y _ _ s settled_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_settled_src, Src.eval, Core_settled_body, h, eo, ec, oc]
  simp only [Host.Core.settled, tr]
  callee raw_status q C d _ s w r a n c h hq f e0 o0 ht hm
  intro v s1 x w1 h1 q1 ⟨⟨z, i, kvs, hz, hx, hv, hc, hi1, hi2, sv⟩, mk, p1⟩
  subst v x
  have sv := sv.outstanding
  simp only [strV] at sv
  by_cases ho : z.dev.outstanding = 0 <;> simp only [report_outstanding, outOf, ho, optSpotV, spotV] at sv ⊢
  · go
    returns (.pure _), ⟨rfl, ⟨z, by first | assumption | rfl | (rw [← f.store]; assumption), ho⟩, mk, p1⟩
  · go
    raises .raise, p1

end BCRun
