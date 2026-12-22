import BCRun.CoreObj
import BCRun.Raw.side
import BCRun.Raw.settled
import BCRun.Raw.rotationAllowed
import BCRun.Answers
import BCRun.Loose3
import BCRun.ReadOnly

set_option autoImplicit false

/-! `Core.offer_rotation`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def offerRotation_sc : Scope := ⟨[n!"self", n!"store", n!"anchor", n!"again", n!"ep"], [], [], Core_offerRotation_around.imports⟩

/-- `self.offer_rotation(store, anchor)` at Alice, without the test option `again`. `m0` bounds how often `hand_over`
moves the change count. -/
theorem raw_offerRotation (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (p : Ref)
    (m0 : Nat) (ht : s.txns.lookup a.db = none) (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (hm : q → (w.handle r).mark + (m0 + 1) < 9223372036854775808)
    (h_handOver : ∀ (y : Yield) (s1 : St) (w1 : World) (m : Nat), s1.mode = .live → (q → Quiet s1.env) → Files s1.world w1 →
      Ep s1 w1 r a m → s1.txns.lookup a.db = none → (∀ j, s1.next ≤ j → s1.txns.lookup j = none) →
      (q → (w1.handle r).mark + m0 < 9223372036854775808) → OnlyRead r w w1 →
      Ends q s1.txns (Host.Endpoint.handOver C r p) w1 (supply s1.env) (fun x v s' w' => OptAnswerV s1 s' x v ∧ PostM m0 r a m s1 w1 s' w')
        (fun s' w' => PostM m0 r a m s1 w1 s' w')
        (call C (d + 4) .Endpoint_handOver none y [.obj (.ref a.obj), storeV p, anchorV p, boolV false] [] s1)) :
    Ends q s.txns (Host.Core.offerRotation C r p) w (supply s.env)
      (fun x v s' w' => OptAnswerV s s' x v ∧ PostM (m0 + 1) r a n s w s' w') (fun s' w' => PostM (m0 + 1) r a n s w s' w')
      (call C (d + 5) .Core_offerRotation none y [.obj (.ref c), storeV p, anchorV p, boolV false] [] s) := by
  refine of_tree Core_offerRotation_same C (d + 4) .Core_offerRotation none rfl y _ _ s offerRotation_sc
    [n!"self", n!"store", n!"anchor", n!"again"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_offerRotation_src, Src.eval, Core_offerRotation_body, h, eo, ec, oc]
  simp only [Host.Core.offerRotation, tr]
  callee raw_side q C (d + 3) _ s w r a n c h hq f e0 o0 .alice
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  rw [pending_isEmpty hp]
  splits
  · raises .raise, .refl f e0
  callee raw_rotationAllowed q C (d + 2) _ s w r a n c h hq f e0 o0
  intro v s2 _ w2 h2 q2 ⟨hv, hs, hw⟩
  same hs hw
  subst v
  go
  callee (raw_settled q C d _ s w r a n c h hq f e0 o0 ht (fun x => by have := hm x; omega)).reads Side.settled (.settled r)
    fun _ _ _ _ k => k.2.2.1
  intro v s1 _ w1 h1 q1 ⟨⟨hv, _, _, p1⟩, mk⟩
  onward p1, e1 f1 fs1
  have o1 := o0.grow p1.grow
  have oc1 := o1.cell
  have t1 : s1.txns.lookup a.db = none := by rw [p1.grow.txns]; exact ht
  have m1 := p1.mark
  rw [← p1.grow.txns]
  subst v
  go
  callee h_handOver _ s1 w1 _ h1 q1 f1 e1 t1 (fun j k => by rw [p1.grow.txns]; exact hj j (Nat.le_trans p1.grow.next k)) (fun x => by have := hm x; omega) mk
  intro v s2 x w2 h2 q2 ⟨hv, p2⟩
  go
  returns (.pure _), ⟨hv.of p1.grow.next, p1.next e1 p2 (by omega)⟩


end BCRun
