import BCRun.CoreObj
import BCRun.Raw.side
import BCRun.Answers
import BCRun.ReadOnly

set_option autoImplicit false

/-! `Core.activate`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def activate_sc : Scope := ⟨[n!"self", n!"receipt", n!"previous_session"], [], [], Core_activate_around.imports⟩

/-- `self.activate(receipt, previous_session)` at Alice. `m0` bounds how often `open_with_receipt`
moves the change count. -/
theorem raw_activate (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (receipt : Bytes) (previous : Nat)
    (m0 : Nat) (ht : s.txns.lookup a.db = none) (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (hm : q → (w.handle r).mark + m0 < 9223372036854775808)
    (h_openWithReceipt : ∀ (y : Yield) (s1 : St) (w1 : World) (m : Nat), s1.mode = .live → (q → Quiet s1.env) → Files s1.world w1 →
      Ep s1 w1 r a m → s1.txns.lookup a.db = none → (∀ j, s1.next ≤ j → s1.txns.lookup j = none) →
      (q → (w1.handle r).mark + m0 < 9223372036854775808) → OnlyRead r w w1 →
      Ends q s1.txns (Host.Endpoint.openWithReceipt C r receipt previous) w1 (supply s1.env) (fun x v s' w' => Reports s1 s' (receiptWordV x) v (fun _ => True) ∧ PostM m0 r a m s1 w1 s' w')
        (fun s' w' => PostM m0 r a m s1 w1 s' w')
        (call C (d + 1) .Endpoint_openWithReceipt none y [.obj (.ref a.obj), bytesV receipt, labelV previous] [] s1)) :
    Ends q s.txns (Host.Core.activate C r receipt previous) w (supply s.env)
      (fun x v s' w' => Reports s s' (receiptWordV x) v (fun _ => True) ∧ PostM (m0) r a n s w s' w') (fun s' w' => PostM (m0) r a n s w s' w')
      (call C (d + 2) .Core_activate none y [.obj (.ref c), bytesV receipt, labelV previous] [] s) := by
  refine of_tree Core_activate_same C (d + 1) .Core_activate none rfl y _ _ s activate_sc
    [n!"self", n!"receipt", n!"previous_session"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_activate_src, Src.eval, Core_activate_body, h, eo, ec, oc]
  simp only [Host.Core.activate, tr]
  callee raw_side q C d _ s w r a n c h hq f e0 o0 .alice
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  callee h_openWithReceipt _ s w n h hq f e0 ht hj hm (.refl r w)
  intro v s2 x w2 h2 q2 ⟨hv, p2⟩
  go
  returns (.pure _), ⟨hv, p2⟩


end BCRun
