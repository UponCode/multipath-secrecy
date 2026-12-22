import BCRun.Raw.authorize
import BCRun.Raw.select
import BCRun.Raw.matches
import BCRun.Raw.issueLocal
import BCRun.Raw.publish
import BCRun.Raw.fail

set_option autoImplicit false

/-! `controller.Controller.release`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Loose Request serialOf Batch)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def release_sc : Scope :=
  ⟨[n!"self", n!"req", n!"names", n!"issued", n!"fetched"], [], [], Controller_release_around.imports⟩

/-- The translation. -/
def releaseOp (req : Loose Request) (names : Loose (List (Loose Int))) : HM Batch := do
  let _ ← Host.Controller.authorize req
  let names ← Host.Controller.select names
  let t5 ← Host.self? Host.Control.a
  let issued ← Host.Core.issueLocal t5 names.length
  let t7 ← Host.Controller.matches (some issued) names
  let () ← (if (!t7) then do
      let _ ← (Host.Controller.fail : HM Unit)
      pure ()
    else do
      pure ())
  let t9 ← Host.self? Host.Control.b
  let fetched ← Host.Core.fetchLocal t9 issued
  let t11 ← Host.Controller.matches fetched names
  let () ← (if (!t11) then do
      let _ ← (Host.Controller.fail : HM Unit)
      pure ()
    else do
      pure ())
  let t13 ← (do let f ← Host.need fetched; let k ← Host.Controller.agree issued f; pure (decide (k = 0)))
  let () ← (if t13 then do
      let _ ← (Host.Controller.fail : HM Unit)
      pure ()
    else do
      pure ())
  let _ ← Host.Controller.publish (serialOf req) names
  pure issued
theorem releaseOp_eq (req : Loose Request) (names : Loose (List (Loose Int))) :
    Host.Controller.release req names = releaseOp req names := rfl

theorem Kept.room {r : Host.Ref} {w w' : World} {k m : Nat} (h : Kept r w w') (o : Room r k w) (l : m ≤ k) : Room r m w' :=
  fun z hz => by
    obtain ⟨z0, h0⟩ := h.there
    rw [h.marked.dev h0 hz]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left l _) (o z0 h0)

@[bc high] theorem attr_request (b : Batch) (s : St) : attrV n!"request" (localV b) s = (.ok (localRequestV b), s) := rfl

/-- `release` has no `@_guard`. -/
theorem raw_release_body (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 4 4) (req : Loose Request) (names : Loose (List (Loose Int)))
    (roomA : Room w.ctl.a 8000 w) (roomB : Room w.ctl.b 8000 w) :
    Ends q s.txns (releaseOp req names) w (supply s.env)
      (fun x v s' w' => v = localV x ∧ PostC 4 4 c s w s' w') (fun s' w' => PostC 4 4 c s w s' w')
      (call C (d + 7) .Controller_release none y [.obj (.ref c.obj), requestV req, namesV names] [] s) := by
  refine of_tree Controller_release_same C (d + 6) .Controller_release none rfl y _ _ s release_sc
    [n!"self", n!"req", n!"names"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_release_src, Src.eval, Controller_release_body, h, h1]
  unfold releaseOp
  simp only [tr]
  mcall raw_authorize q C (d + 2) noYield s w h hq f R.below c na nb hc R.pol R.a R.b R.sound req
    (fun k => by have := R.marks k; omega) => fun e => e.mono (by omega) (by omega)
  rintro _ s1 _ w1 m1 q1 ⟨rfl, ha, ⟨ka, kb⟩, p1⟩
  have R1 := (R.mono (ka := 1 + 3) (kb := 1 + 3) (by omega) (by omega)).after p1
  have hv := ha.serial
  have small := ha.small
  obtain ⟨na1, nb1, c1⟩ := p1.ct
  obtain ⟨n1, hp1⟩ := c1.pc
  have h2 := hp1.obj
  have t1 := p1.grow.txns
  go
  mcall raw_select q C d noYield s1 w1 m1 q1 p1.files c na1 nb1 c1 (R1.mono (by omega) (by omega)) names =>
    fun e => p1.trans e (by omega) (by omega)
  rintro _ s2 ns w2 m2 q2 ⟨rfl, hn, n250, nsmall, ⟨ka2, kb2⟩, p2⟩
  have ea : w1.ctl.a = w.ctl.a := by rw [p1.same]
  have eb : w1.ctl.b = w.ctl.b := by rw [p1.same]
  have ea2 : w2.ctl.a = w.ctl.a := by rw [p2.same]; exact ea
  have eb2 : w2.ctl.b = w.ctl.b := by rw [p2.same]; exact eb
  have roomA : Room w2.ctl.a (32 * ns.length) w2 := by
    rw [ea2]; rw [ea] at ka2
    exact ka2.room (ka.room roomA (Nat.le_refl _)) (by omega)
  have roomB : Room w2.ctl.b (32 * ns.length) w2 := by
    rw [eb2]; rw [eb] at kb2
    exact kb2.room (kb.room roomB (Nat.le_refl _)) (by omega)
  have R2 := (R1.mono (ka := 1 + 2) (kb := 1 + 2) (by omega) (by omega)).after p2
  have p3 := p1.trans p2 (ma := 2) (mb := 2) (by omega) (by omega)
  clear p2 h2 p1 c1 hp1 t1 m1 q1 R1 ka kb ka2 kb2 ea eb ea2 eb2
  obtain ⟨na2, nb2, c2⟩ := p3.ct
  obtain ⟨n2, hp2⟩ := c2.pc
  have h2 := hp2.obj
  have h3 := c2.ca.cell
  have t2 := p3.grow.txns
  rw [hn]
  go
  mcall (raw_issueLocal q C (d + 1) noYield s2 w2 w2.ctl.a c.a na2 c.ca m2 q2 p3.files c2.ea c2.ca ns.length R2.a R2.loadedA
    (fun k => (R2.marks k).1) roomA).onlyAt (Host.Own.issueLocal _ _) =>
      fun e => p3.trans (e.1.ofA c2 e.2) (by omega) (by omega)
  rintro _ s3 issued w3 m3 q3 ⟨⟨rfl, p4⟩, o4⟩
  have roomB : Room w2.ctl.b (32 * ns.length) w3 := by
    unfold Room; rw [o4.store _ c2.refs.symm]; exact roomB
  have eb : w3.ctl.b = w2.ctl.b := by rw [o4.ctl]
  rw [← eb] at roomB
  have pC := p4.ofA c2 o4
  have R3 := (R2.mono (ka := 2 + 0) (kb := 0 + 2) (by omega) (by omega)).after pC
  have p5 := p3.trans pC (ma := 4) (mb := 2) (by omega) (by omega)
  clear p4 o4 pC eb h2 h3 p3 c2 hp2 t2 m2 q2 R2 roomA
  obtain ⟨na3, nb3, c3⟩ := p5.ct
  obtain ⟨n3, hp3⟩ := c3.pc
  have h2 := hp3.obj
  have h3 := c3.cb.cell
  have t3 := p5.grow.txns
  go
  mcall raw_matches q C (d + 4) noYield s3 w3 m3 q3 c n3 hp3 (some issued) ns =>
    fun e => p5.trans (e.postC c3 p5.files) (by omega) (by omega)
  rintro _ s4 fine w4 m4 q4 ⟨rfl, same, mem⟩
  obtain rfl := mem.world
  have R4 := (R3.mono (ka := 0 + 0) (kb := 0 + 2) (by omega) (by omega)).after (mem.postC c3 p5.files)
  have p6 := p5.trans (mem.postC c3 p5.files) (ma := 4) (mb := 2) (by omega) (by omega)
  clear mem h2 h3 p5 c3 hp3 t3 m3 q3 R3
  obtain ⟨na4, nb4, c4⟩ := p6.ct
  obtain ⟨n4, hp4⟩ := c4.pc
  have h2 := hp4.obj
  have h3 := c4.cb.cell
  have t4 := p6.grow.txns
  cases fine with
  | false =>
    go
    mcall raw_fail Unit q C (d + 2) noYield s4 w4 m4 q4 p6.files R4.below c n4 hp4 R4.pol R4.sound _ =>
      fun e => p6.trans (e.postC c4) (by omega) (by omega)
    exact fun _ _ _ _ _ _ k => k.elim
  | true =>
  obtain ⟨_, e, same⟩ := same rfl
  obtain rfl := Option.some.inj e
  clear e
  go
  mcall (raw_fetchLocal q C (d + 1) noYield s4 w4 w4.ctl.b c.b nb4 c.cb m4 q4 p6.files c4.eb c4.cb issued R4.b R4.loadedB
    (fun k => (R4.marks k).2) (by rw [same]; exact roomB)).onlyAt (Host.Own.fetchLocal _ _) =>
      fun e => p6.trans (e.1.ofB c4 e.2) (by omega) (by omega)
  rintro _ s5 fetched w5 m5 q5 ⟨⟨rfl, p7⟩, o7⟩
  have pC := p7.ofB c4 o7
  have R5 := (R4.mono (ka := 0 + 0) (kb := 2 + 0) (by omega) (by omega)).after pC
  have p8 := p6.trans pC (ma := 4) (mb := 4) (by omega) (by omega)
  clear p7 o7 pC h2 h3 p6 c4 hp4 t4 m4 q4 R4 roomB
  obtain ⟨na5, nb5, c5⟩ := p8.ct
  obtain ⟨n5, hp5⟩ := c5.pc
  have h2 := hp5.obj
  have t5 := p8.grow.txns
  go
  mcall raw_matches q C (d + 4) noYield s5 w5 m5 q5 c n5 hp5 fetched ns =>
    fun e => p8.trans (e.postC c5 p8.files) (by omega) (by omega)
  rintro _ s6 fine w6 m6 q6 ⟨rfl, same2, mem⟩
  obtain rfl := mem.world
  have R6 := (R5.mono (ka := 0 + 0) (kb := 0 + 0) (by omega) (by omega)).after (mem.postC c5 p8.files)
  have p9 := p8.trans (mem.postC c5 p8.files) (ma := 4) (mb := 4) (by omega) (by omega)
  clear mem h2 p8 c5 hp5 t5 m5 q5 R5
  obtain ⟨na6, nb6, c6⟩ := p9.ct
  obtain ⟨n6, hp6⟩ := c6.pc
  have h2 := hp6.obj
  have t6 := p9.grow.txns
  cases fine with
  | false =>
    go
    mcall raw_fail Unit q C (d + 2) noYield s6 w6 m6 q6 p9.files R6.below c n6 hp6 R6.pol R6.sound _ =>
      fun e => p9.trans (e.postC c6) (by omega) (by omega)
    exact fun _ _ _ _ _ _ k => k.elim
  | true =>
  obtain ⟨b, rfl, -⟩ := same2 rfl
  go
  simp only [Host.need, tr, optLocalV]
  mcall raw_agree q C (d + 4) noYield s6 w6 m6 q6 issued b =>
    fun e => p9.trans (e.postC c6 p9.files) (by omega) (by omega)
  rintro _ s7 k w7 m7 q7 ⟨rfl, mem⟩
  obtain rfl := mem.world
  have R7 := (R6.mono (ka := 0 + 0) (kb := 0 + 0) (by omega) (by omega)).after (mem.postC c6 p9.files)
  have p10 := p9.trans (mem.postC c6 p9.files) (ma := 4) (mb := 4) (by omega) (by omega)
  clear mem h2 p9 c6 hp6 t6 m6 q6 R6
  obtain ⟨na7, nb7, c7⟩ := p10.ct
  obtain ⟨n7, hp7⟩ := c7.pc
  have h2 := hp7.obj
  have t7 := p10.grow.txns
  by_cases k0 : k = 0
  · go
    mcall raw_fail Unit q C (d + 2) noYield s7 w7 m7 q7 p10.files R7.below c n7 hp7 R7.pol R7.sound _ =>
      fun e => p10.trans (e.postC c7) (by omega) (by omega)
    exact fun _ _ _ _ _ _ k => k.elim
  go
  have pub := raw_publish q C (d + 2) noYield s7 w7 m7 q7 p10.files R7.below c na7 nb7 c7 R7.pol (serialOf req) ns
    R7.sound (fun k => ⟨⟨R7.depth k, small, (R7.marks k).1, (R7.marks k).2⟩, fun n h => by have := nsmall n h; omega⟩)
  simp only [nat] at pub
  mcall pub => fun e => p10.trans (e.postC c7) (by omega) (by omega)
  rintro _ s8 _ w8 m8 q8 ⟨rfl, p11⟩
  go
  exact .ret rfl m8 q8 (.pure _) ⟨rfl, p10.trans (p11.postC c7) (by omega) (by omega)⟩

/-- `release` as the dispatcher calls it. -/
theorem raw_release (q : Prop) (C : Crypto) (d : Nat) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 4 4) (req : Loose Request) (names : Loose (List (Loose Int)))
    (roomA : Room w.ctl.a 8000 w) (roomB : Room w.ctl.b 8000 w) :
    Ends q s.txns (Host.Controller.release req names) w (supply s.env)
      (fun x v s' w' => v = localV x ∧ PostC 4 4 c s w s' w') (fun s' w' => PostC 4 4 c s w s' w')
      (callFn (call C (d + 7)) .Controller_release [.obj (.ref c.obj), requestV req, namesV names] [] s) := by
  rw [releaseOp_eq]
  exact raw_release_body q C d noYield s w h hq f c na nb hc R req names roomA roomB

end BCRun
