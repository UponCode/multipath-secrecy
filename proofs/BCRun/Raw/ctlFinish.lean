import BCRun.Guard
import BCRun.Raw.coreFinish

set_option autoImplicit false

/-! `controller.Controller.finish`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Loose Request Bytes serialOf)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def ctlFinish_sc : Scope := ⟨[n!"self", n!"req", n!"ack"], [], [], Controller_finish_around.imports⟩

/-- The body of `finish`, without `@_guard`. -/
theorem body_ctlFinish (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 2 1) (req : Loose Request) (ack : Loose Bytes) :
    Ends q s.txns (Host.Controller.authorize req >>= fun _ => Host.self? Host.Control.a >>= fun r => Host.Core.finish r ack)
      w (supply s.env)
      (fun x v s' w' => v = boolV x ∧ Asked req (serialOf req) ∧ PostC 2 1 c s w s' w') (fun s' w' => PostC 2 1 c s w s' w')
      (call C (d + 6) .Controller_finish none y [.obj (.ref c.obj), requestV req, looseV bytesV ack] [] s) := by
  refine of_tree Controller_finish_same C (d + 5) .Controller_finish none rfl y _ _ s ctlFinish_sc
    [n!"self", n!"req", n!"ack"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_finish_src, Src.eval, Controller_finish_body, h, h1]
  mcall raw_authorize q C (d + 1) noYield s w h hq f R.below c na nb hc R.pol R.a R.b R.sound req
    (fun k => by have := R.marks k; omega) => fun e => e.mono (by omega) (by omega)
  rintro _ s1 _ w1 m1 q1 ⟨rfl, ha, _, p1⟩
  have R1 := (R.mono (ka := 1 + 1) (kb := 1 + 0) (by omega) (by omega)).after p1
  obtain ⟨na1, nb1, c1⟩ := p1.ct
  obtain ⟨n1, hp1⟩ := c1.pc
  have h2 := hp1.obj
  have h3 := c1.ca.cell
  have t1 := p1.grow.txns
  go
  mcall (raw_coreFinish q C d noYield s1 w1 w1.ctl.a c.a na1 c.ca m1 q1 p1.files c1.ea c1.ca ack R1.a R1.loadedA
    (fun k => (R1.marks k).1)).onlyAt (Host.Own.coreFinish _ _) =>
      fun e => p1.trans (e.1.ofA c1 e.2) (by omega) (by omega)
  rintro _ s2 x w2 m2 q2 ⟨⟨rfl, p2⟩, o2⟩
  go
  exact .ret rfl m2 q2 (.pure _) ⟨rfl, p1.trans (p2.ofA c1 o2) (by omega) (by omega)⟩

/-- `finish`, with `@_guard`. -/
theorem raw_ctlFinish (q : Prop) (C : Crypto) (d : Nat) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 2 1) (req : Loose Request) (ack : Loose Bytes) :
    Ends q s.txns (Host.Controller.finish req ack) w (supply s.env)
      (fun x v s' w' => v = boolV x ∧ PostC 2 1 c s w s' w') (fun s' w' => PostC 2 1 c s w s' w')
      (callFn (call C (d + 7)) .Controller_finish [.obj (.ref c.obj), requestV req, looseV bytesV ack] [] s) :=
  guard_call (d := d + 2) rfl rfl h f hc R fun t m ct Rt =>
    body_ctlFinish q C d noYield t w (m.mode.trans h) (fun x => m.env ▸ hq x) (m.world ▸ f) c na nb ct Rt req ack

end BCRun
