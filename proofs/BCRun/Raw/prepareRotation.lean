import BCRun.CoreObj
import BCRun.Raw.stream
import BCRun.Raw.rotationAllowed
import BCRun.Step

set_option autoImplicit false

/-! `Core.prepare_rotation`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def prepareRotation_sc : Scope := ⟨[n!"self", n!"ep", n!"cur"], [], [], Core_prepareRotation_around.imports⟩

/-- `self.prepare_rotation()`: Bob leaves the application phase. -/
theorem raw_prepareRotation (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a)
    (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 1 < 9223372036854775808)
    (hph : q → ∀ z, w.store r = some z → z.dev.phase ≠ 1) :
    Ends q s.txns (Host.Core.prepareRotation r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 5) .Core_prepareRotation none y [.obj (.ref c)] [] s) := by
  refine of_tree Core_prepareRotation_same C (d + 4) .Core_prepareRotation none rfl y _ _ s prepareRotation_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_prepareRotation_src, Src.eval, Core_prepareRotation_body, h, eo, ec, oc]
  simp only [Host.Core.prepareRotation]
  callee raw_stream q C (d + 1) _ s w r a n c h hq f e0 o0 .bob hl
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  callee raw_rotationAllowed q C (d + 2) _ s w r a n c h hq f e0 o0
  intro v s2 _ w2 h2 q2 ⟨hv, hs, hw⟩
  same hs hw
  subst v
  go
  piece step_with (K := fun _ fl _ _ _ => fl = .go) h hq f e0 ht hm (by ev [h, eo]) ?_
  · intro z s3 zz st
    obtain ⟨h3, q3, f3, e3, hx⟩ := st.body f zz
    have hz : w.store r = some z := zz.store
    clear st zz
    have eo3 := e3.obj; have ec3 := e3.conn; have fs3 := f3.store
    have b1 := e3.obj_lt; have b2 := e3.db_lt; have b3 := e3.pend_lt; have b4 := e3.obj_db; have b5 := e3.db_pend
    clear e0 o0 eo ec ep oc fs h hq f
    simp only [tr]
    go
    op e5
    go
    by_cases hc : z.dev.phase ≤ 1
    · go
      returns (.bind (.done (by val [fs3, hx, hc])) (.pure _)), ⟨⟨by posts f3.putStore, fun x k => ?_⟩, rfl⟩
      have := changed_field (·.dev.phase) (k.trans hx)
      have := hph x z hz
      simp_all
    · go
      raises (.bind (.done (by val [fs3, hx, hc])) .raise), (by posts f3.putStore)
  · intro _ fl L s4 w4 h4 q4 ⟨p, _, _, hf, _, _⟩
    subst hf
    go
    returns (.pure _), ⟨rfl, p⟩


end BCRun
