import BCRun.Raw.revoke

set_option autoImplicit false

/-! `controller.Controller._fail`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref SiteRow)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def fail_sc : Scope := ⟨[n!"self", n!"reason", n!"exc"], [], [], Controller_fail_around.imports⟩

/-- `_fail` revokes the pair and always raises. The reason is a string literal of the caller. -/
theorem raw_fail (α : Type) (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (c : CAdr) (n : Nat) (hc : Pc s w c n) (ht : s.txns.lookup c.pol = none) (hs : q → Sound w) (reason : Nat) :
    Ends q s.txns (Host.Controller.fail : HM α) w (supply s.env)
      (fun _ _ _ _ => False) (fun s' w' => PostP c s w s' w')
      (call C (d + 4) .Controller_fail none y [.obj (.ref c.obj), .lit (.str reason)] [] s) := by
  refine of_tree Controller_fail_same C (d + 3) .Controller_fail none rfl y _ _ s fail_sc
    [n!"self", n!"reason"] false 0 rfl rfl rfl rfl rfl rfl ?_
  have h1 := hc.obj
  ev [Controller_fail_src, Src.eval, Controller_fail_body, h, h1]
  simp only [Host.Controller.fail]
  xcall raw_revoke q C d noYield s w h hq f hl c n hc ht hs
  · rintro _ s1 _ w1 m1 q1 ⟨rfl, p1⟩
    go
    exact Ends.exc rfl m1 q1 (isExc _ _) .raise p1
  · rintro _ s1 w1 m1 q1 ⟨k, args, rfl, hk⟩ p1
    go
    exact ⟨_, rfl, isExc _ _⟩
  · intro v s1 m1
    go
    exact ⟨_, rfl⟩

end BCRun
