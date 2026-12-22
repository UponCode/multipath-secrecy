import BCRun.CoreObj
import BCRun.Raw.side
import BCRun.Raw.rotationAllowed
import BCRun.Answers
import BCRun.ReadOnly

set_option autoImplicit false

/-! `Core.take_rotation`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def takeRotation_sc : Scope := ⟨[n!"self", n!"ticket", n!"store", n!"anchor", n!"ep"], [], [], Core_takeRotation_around.imports⟩

/-- `self.take_rotation(ticket, store, anchor)` at Bob. `m0` bounds how often `take_over` moves the change count. -/
theorem raw_takeRotation (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (ticket : Bytes) (p : Ref)
    (m0 : Nat) (ht : s.txns.lookup a.db = none) (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (hm : q → (w.handle r).mark + (m0 + 1) < 9223372036854775808)
    (h_takeOver : ∀ (y : Yield) (s1 : St) (w1 : World) (m : Nat), s1.mode = .live → (q → Quiet s1.env) → Files s1.world w1 →
      Ep s1 w1 r a m → s1.txns.lookup a.db = none → (∀ j, s1.next ≤ j → s1.txns.lookup j = none) →
      (q → (w1.handle r).mark + m0 < 9223372036854775808) → OnlyRead r w w1 →
      Ends q s1.txns (Host.Endpoint.takeOver C r ticket p) w1 (supply s1.env) (fun x v s' w' => AnswerV s1 s' x v ∧ PostM m0 r a m s1 w1 s' w')
        (fun s' w' => PostM m0 r a m s1 w1 s' w')
        (call C (d + 4) .Endpoint_takeOver none y [.obj (.ref a.obj), bytesV ticket, storeV p, anchorV p] [] s1)) :
    Ends q s.txns (Host.Core.takeRotation C r ticket p) w (supply s.env)
      (fun x v s' w' => AnswerV s s' x v ∧ PostM (m0 + 1) r a n s w s' w') (fun s' w' => PostM (m0 + 1) r a n s w s' w')
      (call C (d + 5) .Core_takeRotation none y [.obj (.ref c), bytesV ticket, storeV p, anchorV p] [] s) := by
  refine of_tree Core_takeRotation_same C (d + 4) .Core_takeRotation none rfl y _ _ s takeRotation_sc
    [n!"self", n!"ticket", n!"store", n!"anchor"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_takeRotation_src, Src.eval, Core_takeRotation_body, h, eo, ec, oc]
  simp only [Host.Core.takeRotation, tr]
  callee raw_rotationAllowed q C (d + 2) _ s w r a n c h hq f e0 o0
  intro v s2 _ w2 h2 q2 ⟨hv, hs, hw⟩
  same hs hw
  subst v
  go
  callee raw_side q C (d + 3) _ s w r a n c h hq f e0 o0 .bob
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  callee (raw_status q C (d + 1) _ s w r a n c h hq f e0 o0 ht (fun x => by have := hm x; omega)).reads Side.status (.status r)
    fun _ _ _ _ k => k.2.1
  intro v s1 x w1 h1 q1 ⟨⟨⟨z0, i, kv1, hz0, hx, hv, hci, hi1, hi2, sv⟩, _, p1⟩, mk⟩
  subst v x
  have sv := sv.state
  simp only [strV] at sv
  onward p1, e1 f1 fs1
  have o1 := o0.grow p1.grow
  have oc1 := o1.cell
  have t1 : s1.txns.lookup a.db = none := by rw [p1.grow.txns]; exact ht
  have m1 := p1.mark
  rw [← p1.grow.txns]
  go
  by_cases hs : stateOf (w.handle r) z0.dev.phase (outOf (w.handle r) z0.dev) = .frozen ∨
      stateOf (w.handle r) z0.dev.phase (outOf (w.handle r) z0.dev) = .closed
  rotate_left
  · rw [not_or] at hs
    go
    raises .raise, (PostM.mono (c := m0 + 1) p1 (by omega))
  · rw [ite_eq_right (fun k => hs.elim k.1 k.2)]
    rcases hs with hs | hs <;> go
    all_goals
      callee h_takeOver _ s1 w1 _ h1 q1 f1 e1 t1 (fun j k => by rw [p1.grow.txns]; exact hj j (Nat.le_trans p1.grow.next k)) (fun x => by have := hm x; omega) mk
      intro v s2 x w2 h2 q2 ⟨hv, p2⟩
      go
      returns (.pure _), ⟨Reports.of hv p1.grow.next, p1.next e1 p2 (by omega)⟩


end BCRun
