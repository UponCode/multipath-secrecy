import BCRun.Guard
import BCRun.Raw.receive

set_option autoImplicit false

/-! `controller.Controller.receive`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Loose Request Bytes serialOf)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def ctlReceive_sc : Scope := ⟨[n!"self", n!"req", n!"frames"], [], [], Controller_receive_around.imports⟩

/-- The body of `receive`, without `@_guard`. -/
theorem body_ctlReceive (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 2 3) (req : Loose Request) (frames : Loose (List (Loose Bytes)))
    (h_receiveRound : ∀ (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat), s.mode = .live →
      (q → Quiet s.env) → Files s.world w → Ep s w r a n → s.txns.lookup a.db = none → (q → a.loaded = 0) →
      (q → (w.handle r).mark + 1 < 9223372036854775808) → ∀ frames : List Bytes,
      Ends q s.txns (Host.Endpoint.receiveRound C r frames) w (supply s.env)
        (fun x v s' w' => v = optB x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
        (call C (d + 4) .Endpoint_receiveRound none y [.obj (.ref a.obj), .obj (.inst .RoundFrames [bytesV [], routesV frames])] [] s)) :
    Ends q s.txns (do
        let _ ← Host.Controller.authorize req
        let t4 ← Host.self? Host.Control.a
        let t5 ← (do let i ← Host.Core.status t4; pure i.state)
        if (decide (t5 = Host.Word.closed)) then do
          Host.raise
        else do
          let t6 ← Host.self? Host.Control.b
          Host.Core.receive C t6 frames) w (supply s.env)
      (fun x v s' w' => v = optB x ∧ Asked req (serialOf req) ∧ PostC 2 3 c s w s' w') (fun s' w' => PostC 2 3 c s w s' w')
      (call C (d + 6) .Controller_receive none y [.obj (.ref c.obj), requestV req, framesV frames] [] s) := by
  refine of_tree Controller_receive_same C (d + 5) .Controller_receive none rfl y _ _ s ctlReceive_sc
    [n!"self", n!"req", n!"frames"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_receive_src, Src.eval, Controller_receive_body, h, h1]
  simp only [tr]
  mcall raw_authorize q C (d + 1) noYield s w h hq f R.below c na nb hc R.pol R.a R.b R.sound req
    (fun k => by have := R.marks k; omega) => fun e => e.mono (by omega) (by omega)
  rintro _ s1 _ w1 m1 q1 ⟨rfl, ha, _, p1⟩
  have R1 := (R.mono (ka := 1 + 1) (kb := 1 + 2) (by omega) (by omega)).after p1
  obtain ⟨na1, nb1, c1⟩ := p1.ct
  obtain ⟨n1, hp1⟩ := c1.pc
  have h2 := hp1.obj
  have h3 := c1.ca.cell
  have t1 := p1.grow.txns
  go
  mcall (raw_status q C (d + 2) noYield s1 w1 w1.ctl.a c.a na1 c.ca m1 q1 p1.files c1.ea c1.ca R1.a
    (fun k => (R1.marks k).1)).onlyAt (Host.Own.status _) =>
      fun e => p1.trans (e.1.ofA c1 e.2) (by omega) (by omega)
  rintro _ s2 _ w2 m2 q2 ⟨⟨⟨z, i, kvs, hz, rfl, rfl, hcell, _, _, sv⟩, _, p2⟩, o2⟩
  have pC := p2.ofA c1 o2
  have R2 := (R1.mono (ka := 1 + 0) (kb := 0 + 2) (by omega) (by omega)).after pC
  have p3 := p1.trans pC (ma := 2) (mb := 1) (by omega) (by omega)
  clear pC p2 o2 h2 h3 p1 c1 hp1 t1 m1 q1 R1
  obtain ⟨na2, nb2, c2⟩ := p3.ct
  obtain ⟨n2, hp2⟩ := c2.pc
  have h2 := hp2.obj
  have h3 := c2.cb.cell
  have t2 := p3.grow.txns
  have sv := sv.state
  simp only [strV] at sv
  splits
  · exact .exc rfl m2 q2 (isExc _ _) .raise (p3.mono (by omega) (by omega))
  mcall (raw_receive q C d noYield s2 w2 w2.ctl.b c.b nb2 c.cb m2 q2 p3.files c2.eb c2.cb frames R2.b R2.loadedB
    (fun k => (R2.marks k).2) h_receiveRound).onlyAt (Host.Own.coreReceive _ _ _) =>
      fun e => p3.trans (e.1.ofB c2 e.2) (by omega) (by omega)
  rintro _ s3 x w3 m3 q3 ⟨⟨rfl, p4⟩, o4⟩
  go
  exact .ret rfl m3 q3 (.pure _) ⟨rfl, p3.trans (p4.ofB c2 o4) (by omega) (by omega)⟩

/-- `receive`, with `@_guard`. -/
theorem raw_ctlReceive (q : Prop) (C : Crypto) (d : Nat) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 2 3) (req : Loose Request) (frames : Loose (List (Loose Bytes)))
    (h_receiveRound : ∀ (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat), s.mode = .live →
      (q → Quiet s.env) → Files s.world w → Ep s w r a n → s.txns.lookup a.db = none → (q → a.loaded = 0) →
      (q → (w.handle r).mark + 1 < 9223372036854775808) → ∀ frames : List Bytes,
      Ends q s.txns (Host.Endpoint.receiveRound C r frames) w (supply s.env)
        (fun x v s' w' => v = optB x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
        (call C (d + 4) .Endpoint_receiveRound none y [.obj (.ref a.obj), .obj (.inst .RoundFrames [bytesV [], routesV frames])] [] s)) :
    Ends q s.txns (Host.Controller.receive C req frames) w (supply s.env)
      (fun x v s' w' => v = optB x ∧ PostC 2 3 c s w s' w') (fun s' w' => PostC 2 3 c s w s' w')
      (callFn (call C (d + 7)) .Controller_receive [.obj (.ref c.obj), requestV req, framesV frames] [] s) :=
  guard_call (d := d + 2) rfl rfl h f hc R fun t m ct Rt =>
    body_ctlReceive q C d noYield t w (m.mode.trans h) (fun x => m.env ▸ hq x) (m.world ▸ f) c na nb ct Rt req frames h_receiveRound

end BCRun
