import BCRun.CoreObj
import BCRun.Raw.side
import BCRun.Raw.live
import BCRun.StatusUse
import BCRun.Loose3
import BCRun.Config
import BCRun.Raw.nextParent
import BCRun.Accepted

set_option autoImplicit false

/-! `Core.start`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def coreStart_sc : Scope := ⟨[n!"self", n!"ep", n!"info", n!"name"], [], [], Core_start_around.imports⟩

/-- `self.start()` at Alice.

`cap`: a handle that is up to date for its store has made no more starts than its limit. Nothing is asked of a handle that is
behind its store after a failure: Python and the translation both refuse it in the first step (`caps_accepted`). -/
theorem raw_coreStart (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a)
    (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 3 < 9223372036854775808)
    (hc : q → (w.handle r).startCap < 9223372036854775808)
    (cap : Host.Py.CapFits r w) (id : (w.handle r).identity ≠ 0)
    (hb : ∀ z, w.store r = some z → z.dev.answers ≤ z.dev.answerCap)
    (h_start : ∀ (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat), s.mode = .live →
      (q → Quiet s.env) → Files s.world w → Ep s w r a n → s.txns.lookup a.db = none → (q → a.loaded = 0) →
      (q → (w.handle r).mark + 1 < 9223372036854775808) → (q → (w.handle r).startCap < 9223372036854775808) → ∀ name : Nat,
      Ends q s.txns (Host.Endpoint.start C r name) w (supply s.env)
        (fun x v s' w' => v = roundV x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
        (call C (d + 3) .Endpoint_start none y [.obj (.ref a.obj), nat name, .obj (.hlp .tokenBytes)] [] s)) :
    Ends q s.txns (Host.Core.start C r) w (supply s.env)
      (fun x v s' w' => v = routesV x ∧ PostM 3 r a n s w s' w') (fun s' w' => PostM 3 r a n s w s' w')
      (call C (d + 5) .Core_start none y [.obj (.ref c)] [] s) := by
  refine of_tree Core_start_same C (d + 4) .Core_start none rfl y _ _ s coreStart_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_start_src, Src.eval, Core_start_body, h, eo, ec, oc]
  simp only [Host.Core.start, tr]
  callee raw_side q C (d + 3) _ s w r a n c h hq f e0 o0 .alice
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  callee raw_liveSame q C (d + 2) _ s w r a n h hq f e0 hl
  intro v s1 _ w1 h1 q1 ⟨hv, hs, hw⟩
  same hs hw
  subst v
  go
  rw [pending_isEmpty hp]
  splits
  · raises .raise, .refl f e0
  rename_i hpend
  calleeRun raw_status q C (d + 1) _ s w r a n c h hq f e0 o0 ht (fun x => by have := hm x; omega)
  intro v s1 x w1 h1 q1 ⟨⟨z0, i, kv1, hz0, hx, hv, hci, hi1, hi2, sv⟩, mk, p1⟩ hst
  have hb1 := caps_accepted cap id hst hz0
  have hb2 := hb z0 hz0
  subst v x
  have sv1 := sv.outstanding
  have sv2 := sv.prefixFailed
  have sv3 := sv.startsLeft
  have sv4 := sv.answersLeft
  rw [ite_eq_left hrole] at sv3 sv4
  rw [intV_sub hb1] at sv3
  rw [intV_sub hb2] at sv4
  simp only [strV] at sv1 sv2 sv3 sv4
  onward p1, e1 f1 fs1
  have o1 := o0.grow p1.grow
  have oc1 := o1.cell
  have t1 : s1.txns.lookup a.db = none := by rw [p1.grow.txns]; exact ht
  have m1 := p1.mark
  rw [← p1.grow.txns]
  simp only [report_outstanding, report_prefixFailed, report_startsLeft, report_answersLeft, hrole, ite_true]
  go
  rcases outOf (w.handle r) z0.dev with _ | ⟨ps, pg, pn⟩
  rotate_left
  · simp only [optSpotV, spotV]
    go
    raises .raise, (PostM.mono (c := 3) p1 (by omega))
  simp only [optSpotV]
  go
  rcases lackOf (w.handle r) z0.dev with _ | _
  rotate_left
  · go
    raises .raise, (PostM.mono (c := 3) p1 (by omega))
  go
  splits
  · raises .raise, (PostM.mono (c := 3) p1 (by omega))
  splits
  · raises .raise, (PostM.mono (c := 3) p1 (by omega))
  calleeRun raw_nextParent q C (d + 1) _ s1 w1 r a _ h1 q1 f1 e1 t1 (fun x => by have := hm x; omega)
  intro v s2 x w2 h2 q2 ⟨hv, p2⟩ hrun
  subst v
  have hc2 : q → (w2.handle r).startCap < 9223372036854775808 := by
    obtain ⟨m, hmk⟩ := mk.handle
    rw [config_startCap ((SameConf.nextParent r).run hrun nofun), hmk]
    exact hc
  have t2 : s2.txns.lookup a.db = none := by rw [p2.grow.txns]; exact t1
  have m2 := p2.mark
  rw [← p2.grow.txns]
  have p2 := PostM.next (c := 2) p1 e1 p2 (by omega)
  onward p2, e2 f2 fs2
  rcases x with _ | name
  · simp only [optN]
    go
    raises .raise, (PostM.mono (c := 3) p2 (by omega))
  have eo2 := e2.obj
  simp only [optN]
  go
  callee h_start (d + 1) _ s2 w2 r a _ h2 q2 f2 e2 t2 hl (fun x => by have := hm x; omega) hc2 name
  intro v s3 x w3 h3 q3 ⟨hv, p3⟩
  subst v
  have p3 := PostM.next (c := 3) p2 e2 p3 (by omega)
  rcases x with _ | frames
  · simp only [roundV, Host.need]
    go
    raises .raise, p3
  simp only [roundV, Host.need]
  go
  returns (.pure _), ⟨rfl, p3⟩


end BCRun
