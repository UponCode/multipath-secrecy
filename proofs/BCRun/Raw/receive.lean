import BCRun.CoreObj
import BCRun.Raw.side
import BCRun.Raw.active
import BCRun.Loose3
import BCRun.Mark

set_option autoImplicit false

/-! `Core.receive`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Loose)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def receive_sc : Scope := ⟨[n!"self", n!"routes", n!"ep"], [], [], Core_receive_around.imports⟩

/-- `self.receive(routes)` at Bob. -/
theorem raw_receive (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (routes : Loose (List (Loose Bytes)))
    (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 2 < 9223372036854775808)
    (h_receiveRound : ∀ (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat), s.mode = .live →
      (q → Quiet s.env) → Files s.world w → Ep s w r a n → s.txns.lookup a.db = none → (q → a.loaded = 0) →
      (q → (w.handle r).mark + 1 < 9223372036854775808) → ∀ frames : List Bytes,
      Ends q s.txns (Host.Endpoint.receiveRound C r frames) w (supply s.env)
        (fun x v s' w' => v = optB x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
        (call C (d + 4) .Endpoint_receiveRound none y [.obj (.ref a.obj), .obj (.inst .RoundFrames [bytesV [], routesV frames])] [] s)) :
    Ends q s.txns (Host.Core.receive C r routes) w (supply s.env)
      (fun x v s' w' => v = optB x ∧ PostM 2 r a n s w s' w') (fun s' w' => PostM 2 r a n s w s' w')
      (call C (d + 5) .Core_receive none y [.obj (.ref c), framesV routes] [] s) := by
  refine of_tree Core_receive_same C (d + 4) .Core_receive none rfl y _ _ s receive_sc
    [n!"self", n!"routes"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_receive_src, Src.eval, Core_receive_body, Core_receive_0_gens, h, eo, ec, oc]
  simp only [Host.Core.receive, tr]
  callee raw_side q C (d + 3) _ s w r a n c h hq f e0 o0 .bob
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  cases routes with
  | other => ?_
  | val xs => ?_
  · simp only [Host.twoFrames, framesV, looseV, foreignV]
    go
    raises .raise, (PostM.refl f e0)
  simp only [framesV, looseV]
  go
  rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, xs⟩⟩⟩
  · simp only [Host.twoFrames]
    go
    raises .raise, (PostM.refl f e0)
  · simp only [Host.twoFrames]
    go
    raises .raise, (PostM.refl f e0)
  rotate_left
  · have three : ¬xs.length + 1 + 1 + 1 = 2 := by omega
    simp only [Host.twoFrames]
    go
    raises .raise, (PostM.refl f e0)
  go
  search frames_gen C s.next _ [x1, x2], notBytes
  rw [any_notBytes]
  here s1 hs1
  have h1 : s1.mode = .live := by rw [← hs1]; exact h
  have q1 : q → Quiet s1.env := by rw [← hs1]; exact hq
  have u1 : supply s.env = supply s1.env := by rw [← hs1]; rfl
  have p1 : Post r a n s w s1 w := by
    rw [← hs1]; exact ((PostM.refl f e0).alloc _).setCell _ _ (Nat.le_refl _) (by simp [Adr.own]; omega)
  clear hs1
  rw [u1]
  onward p1, e1 f1 fs1
  have o1 := o0.grow p1.grow
  have oc1 := o1.cell
  have t1 : s1.txns.lookup a.db = none := by rw [p1.grow.txns]; exact ht
  rw [← p1.grow.txns]
  rcases x1 with x1 | _
  rotate_left
  · simp only [Host.twoFrames, List.any_cons, Host.Loose.bad, Bool.true_or]
    go
    raises .raise, (PostM.mono (c := 2) p1 (by omega))
  rcases x2 with x2 | _
  rotate_left
  · simp only [Host.twoFrames, List.any_cons, Host.Loose.bad, Bool.true_or, Bool.or_true]
    go
    raises .raise, (PostM.mono (c := 2) p1 (by omega))
  simp only [Host.twoFrames, List.any_cons, List.any_nil, Host.Loose.bad, Bool.or_false, tr]
  go
  callee raw_active q C d _ s1 w r a _ c h1 q1 f1 e1 o1 t1 (fun x => by have := hm x; omega)
  intro v s2 _ w2 h2 q2 ⟨hv, _, _, p2⟩
  subst v
  have t2 : s2.txns.lookup a.db = none := by rw [p2.grow.txns]; exact t1
  have m2 := p2.mark
  rw [← p2.grow.txns]
  have p2 := PostM.next (c := 1) p1 e1 p2 (by omega)
  onward p2, e2 f2 fs2
  go
  callee h_receiveRound d _ s2 w2 r a _ h2 q2 f2 e2 t2 hl (fun x => by have := hm x; omega) [x1, x2]
  intro v s3 x w3 h3 q3 ⟨hv, p3⟩
  subst v
  have p3 := PostM.next (c := 2) p2 e2 p3 (by omega)
  go
  returns (.pure _), ⟨rfl, p3⟩


end BCRun
