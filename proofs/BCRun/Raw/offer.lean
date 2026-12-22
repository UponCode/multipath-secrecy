import BCRun.Guard
import BCRun.Came

set_option autoImplicit false

/-! `controller.Controller.offer`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Role Loose Request Bytes Word serialOf)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def offer_sc : Scope := ⟨[n!"self", n!"req", n!"record"], [], [], Controller_offer_around.imports⟩

@[bc] theorem eqTop_handedOut (s : St) (st : Word) :
    eqTop s (wordV st) (.lit (.str n!"handed_out")) = some (decide (st = .handedOut)) := eqTop_word s st .handedOut

theorem dict_full {k v : V} {kvs : List (V × V)} (h : dictFind k kvs = some (some v)) : kvs.isEmpty = false := by
  cases kvs with
  | nil => simp [dictFind] at h
  | cons => rfl

/-- The body of `offer`, without `@_guard`. -/
theorem body_offer (q : Prop) (C : Crypto) (d m0 : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w (m0 + 2) 1) (req : Loose Request)
    (h_handOver : ∀ w1, Gave q (Host.Controller.authorize req) () w w1 →
      HandsOver q C d m0 w.ctl.a c.a ⟨.alice, w.ctl.depth + 1⟩ w1) :
    Ends q s.txns (do
        let _ ← Host.Controller.authorize req
        let record ← (do let a ← Host.self? Host.Control.a; let d ← Host.self? Host.Control.depth; Host.Core.offerRotation C a ⟨.alice,d+1⟩)
        match record with
        | none => do
          Host.raise
        | some record => do
          if (decide (record.state ≠ Word.handedOut)) then do
            Host.raise
          else do
            pure record.document) w (supply s.env)
      (fun x v s' w' => v = bytesV x ∧ Asked req (serialOf req) ∧ PostC (m0 + 2) 1 c s w s' w')
      (fun s' w' => PostC (m0 + 2) 1 c s w s' w')
      (call C (d + 6) .Controller_offer none y [.obj (.ref c.obj), requestV req] [] s) := by
  refine of_tree Controller_offer_same C (d + 5) .Controller_offer none rfl y _ _ s offer_sc
    [n!"self", n!"req"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_offer_src, Src.eval, Controller_offer_body, h, h1]
  mcall (raw_authorize q C (d + 1) noYield s w h hq f R.below c na nb hc R.pol R.a R.b R.sound req
    (fun k => by have := R.marks k; omega)).gave => fun e => e.mono (by omega) (by omega)
  rintro _ s1 _ w1 m1 q1 ⟨⟨rfl, ha, _, p1⟩, did⟩
  have h_handOver := h_handOver w1 did
  have R1 := (R.mono (ka := 1 + (m0 + 1)) (kb := 1 + 0) (by omega) (by omega)).after p1
  have ea : w1.ctl.a = w.ctl.a := by rw [p1.same]
  have ed : w1.ctl.depth = w.ctl.depth := by rw [p1.same]
  obtain ⟨na1, nb1, c1⟩ := p1.ct
  obtain ⟨n1, hp1⟩ := c1.pc
  have h2 := hp1.obj
  have h3 := c1.ca.cell
  have t1 := p1.grow.txns
  go
  simp only [tr]
  rw [← ed]
  mcall (raw_offerRotation q C d noYield s1 w1 w1.ctl.a c.a na1 c.ca m1 q1 p1.files c1.ea c1.ca ⟨.alice, w1.ctl.depth + 1⟩ m0
    R1.a (lookup_new R1.below) (fun k => (R1.marks k).1) (by rw [ea, ed]; exact h_handOver)).alike (Host.In.offerRotation _ _ _) =>
      fun e => p1.trans (e.1.inA c1 e.2) (by omega) (by omega)
  rintro _ s2 x w2 m2 q2 ⟨⟨hv, p2⟩, o2⟩
  have p3 := p1.trans (p2.inA c1 o2) (ma := m0 + 2) (mb := 1) (by omega) (by omega)
  clear p2 o2 h2 h3 p1 c1 hp1 t1 q1 R1 ea ed h_handOver
  go
  cases x with
  | none =>
    obtain rfl := hv
    go
    raises .raise, p3
  | some x =>
  obtain ⟨i, kvs, rfl, hcell, _, _, hs, hd⟩ := hv
  have full := dict_full hs
  simp only [strV] at hs hd
  go
  by_cases hw : x.state = .handedOut
  · rcases hd with hd | hd
    · rw [hw] at hd; cases hd
    go
    exact .ret rfl m2 q2 (.pure _) ⟨rfl, p3⟩
  · go
    raises .raise, p3

/-- `offer`, with `@_guard`. -/
theorem raw_offer (q : Prop) (C : Crypto) (d m0 : Nat) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w (m0 + 2) 1) (req : Loose Request)
    (h_handOver : ∀ w1, Gave q (Host.Controller.authorize req) () w w1 →
      HandsOver q C d m0 w.ctl.a c.a ⟨.alice, w.ctl.depth + 1⟩ w1) :
    Ends q s.txns (Host.Controller.offer C req) w (supply s.env)
      (fun x v s' w' => v = bytesV x ∧ PostC (m0 + 2) 1 c s w s' w') (fun s' w' => PostC (m0 + 2) 1 c s w s' w')
      (callFn (call C (d + 7)) .Controller_offer [.obj (.ref c.obj), requestV req] [] s) :=
  guard_call (d := d + 2) rfl rfl h f hc R fun t m ct Rt =>
    body_offer q C d m0 noYield t w (m.mode.trans h) (fun x => m.env ▸ hq x) (m.world ▸ f) c na nb ct Rt req h_handOver

end BCRun
