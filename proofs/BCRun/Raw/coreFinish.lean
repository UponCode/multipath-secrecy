import BCRun.CoreObj
import BCRun.Raw.side
import BCRun.Raw.confirm
import BCRun.Loose3

set_option autoImplicit false

/-! `Core.finish`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Loose)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def coreFinish_sc : Scope := ⟨[n!"self", n!"ack", n!"ep"], [], [], Core_finish_around.imports⟩

/-- `self.finish(ack)` at Alice. -/
theorem raw_coreFinish (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (ack : Loose Bytes)
    (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 1 < 9223372036854775808) :
    Ends q s.txns (Host.Core.finish r ack) w (supply s.env)
      (fun x v s' w' => v = boolV x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 5) .Core_finish none y [.obj (.ref c), looseV bytesV ack] [] s) := by
  refine of_tree Core_finish_same C (d + 4) .Core_finish none rfl y _ _ s coreFinish_sc
    [n!"self", n!"ack"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_finish_src, Src.eval, Core_finish_body, h, eo, ec, oc]
  simp only [Host.Core.finish, tr]
  callee raw_side q C (d + 3) _ s w r a n c h hq f e0 o0 .alice
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  cases ack with
  | other => ?_
  | val ack => ?_
  · simp only [Host.Loose.need, looseV, foreignV]
    go
    raises .raise, .refl f e0
  simp only [Host.Loose.need, looseV, tr]
  go
  callee raw_confirm q C d _ s w r a n h hq f e0 ht hl hm ack
  intro v s1 x w1 h1 q1 ⟨hv, p1⟩
  subst v
  go
  returns (.pure _), ⟨rfl, p1⟩


end BCRun
