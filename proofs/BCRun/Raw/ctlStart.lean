import BCRun.Guard
import BCRun.Raw.coreStart
import Python.AuthPost

set_option autoImplicit false

/-! `controller.Controller.start`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Loose Request Bytes serialOf)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def ctlStart_sc : Scope := ⟨[n!"self", n!"req"], [], [], Controller_start_around.imports⟩

/-- The body of `start`, without `@_guard`. -/
theorem body_ctlStart (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 4 1) (req : Loose Request)
    (hcap : q → (w.handle w.ctl.a).startCap < 9223372036854775808)
    (cap : ∀ r, Host.Py.CapFits r w) (hb : ∀ z, w.store w.ctl.a = some z → z.dev.answers ≤ z.dev.answerCap)
    (h_start : ∀ (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat), s.mode = .live →
      (q → Quiet s.env) → Files s.world w → Ep s w r a n → s.txns.lookup a.db = none → (q → a.loaded = 0) →
      (q → (w.handle r).mark + 1 < 9223372036854775808) → (q → (w.handle r).startCap < 9223372036854775808) → ∀ name : Nat,
      Ends q s.txns (Host.Endpoint.start C r name) w (supply s.env)
        (fun x v s' w' => v = roundV x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
        (call C (d + 3) .Endpoint_start none y [.obj (.ref a.obj), nat name, .obj (.hlp .tokenBytes)] [] s)) :
    Ends q s.txns (Host.Controller.authorize req >>= fun _ => Host.self? Host.Control.a >>= fun r => Host.Core.start C r)
      w (supply s.env)
      (fun x v s' w' => v = routesV x ∧ Asked req (serialOf req) ∧ PostC 4 1 c s w s' w') (fun s' w' => PostC 4 1 c s w s' w')
      (call C (d + 6) .Controller_start none y [.obj (.ref c.obj), requestV req] [] s) := by
  refine of_tree Controller_start_same C (d + 5) .Controller_start none rfl y _ _ s ctlStart_sc
    [n!"self", n!"req"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_start_src, Src.eval, Controller_start_body, h, h1]
  mcall (raw_authorize q C (d + 1) noYield s w h hq f R.below c na nb hc R.pol R.a R.b R.sound req
    (fun k => by have := R.marks k; omega)).after (P := fun w1 => (w1.handle w1.ctl.a).identity ≠ 0 ∧ ∀ r, Host.Py.CapFits r w1)
      (fun _ _ _ ⟨_, _, e, _⟩ => Host.Py.authorize_capFits req _ _ _ _ _ cap (e [] [])) => fun e => e.mono (by omega) (by omega)
  rintro _ s1 _ w1 m1 q1 ⟨⟨rfl, ha, ⟨ka, _⟩, p1⟩, id1, cap1⟩
  have R1 := (R.mono (ka := 1 + 3) (kb := 1 + 0) (by omega) (by omega)).after p1
  obtain ⟨na1, nb1, c1⟩ := p1.ct
  obtain ⟨n1, hp1⟩ := c1.pc
  have h2 := hp1.obj
  have h3 := c1.ca.cell
  have t1 := p1.grow.txns
  have ea : w1.ctl.a = w.ctl.a := by rw [p1.same]
  have lim : q → (w1.handle w1.ctl.a).startCap < 9223372036854775808 := by
    obtain ⟨m, hm⟩ := ka.handle; rw [ea, hm]; exact hcap
  have use : ∀ z, w1.store w1.ctl.a = some z → z.dev.answers ≤ z.dev.answerCap := by
    rw [ea]
    exact ka.dev (P := fun v => v.answers ≤ v.answerCap) hb
  clear ea ka
  go
  mcall (raw_coreStart q C d noYield s1 w1 w1.ctl.a c.a na1 c.ca m1 q1 p1.files c1.ea c1.ca R1.a R1.loadedA
    (fun k => (R1.marks k).1) lim (cap1 _) id1 use h_start).onlyAt (Host.Own.coreStart _ _) =>
      fun e => p1.trans (e.1.ofA c1 e.2) (by omega) (by omega)
  rintro _ s2 x w2 m2 q2 ⟨⟨rfl, p2⟩, o2⟩
  go
  exact .ret rfl m2 q2 (.pure _) ⟨rfl, p1.trans (p2.ofA c1 o2) (by omega) (by omega)⟩

/-- `start`, with `@_guard`.

`cap`: every handle that is up to date for its store has made no more starts than its limit. Nothing is asked of a handle that is
behind its store after a failure: Python and the translation both refuse it in the first step. It holds in every process that
the translation reaches (`history_capFits` in Python/ReachBound.lean). -/
theorem raw_ctlStart (q : Prop) (C : Crypto) (d : Nat) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 4 1) (req : Loose Request)
    (hcap : q → (w.handle w.ctl.a).startCap < 9223372036854775808)
    (cap : ∀ r, Host.Py.CapFits r w) (hb : ∀ z, w.store w.ctl.a = some z → z.dev.answers ≤ z.dev.answerCap)
    (h_start : ∀ (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat), s.mode = .live →
      (q → Quiet s.env) → Files s.world w → Ep s w r a n → s.txns.lookup a.db = none → (q → a.loaded = 0) →
      (q → (w.handle r).mark + 1 < 9223372036854775808) → (q → (w.handle r).startCap < 9223372036854775808) → ∀ name : Nat,
      Ends q s.txns (Host.Endpoint.start C r name) w (supply s.env)
        (fun x v s' w' => v = roundV x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
        (call C (d + 3) .Endpoint_start none y [.obj (.ref a.obj), nat name, .obj (.hlp .tokenBytes)] [] s)) :
    Ends q s.txns (Host.Controller.start C req) w (supply s.env)
      (fun x v s' w' => v = routesV x ∧ PostC 4 1 c s w s' w') (fun s' w' => PostC 4 1 c s w s' w')
      (callFn (call C (d + 7)) .Controller_start [.obj (.ref c.obj), requestV req] [] s) :=
  guard_call (d := d + 2) rfl rfl h f hc R fun t m ct Rt =>
    body_ctlStart q C d noYield t w (m.mode.trans h) (fun x => m.env ▸ hq x) (m.world ▸ f) c na nb ct Rt req hcap cap hb h_start

end BCRun
