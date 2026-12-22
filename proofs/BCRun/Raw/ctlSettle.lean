import BCRun.Guard
import BCRun.Raw.revoke
import BCRun.Raw.settle
import BCRun.Raw.fence

set_option autoImplicit false

/-! `controller.Controller.settle`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Loose Request Position Bytes serialOf)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def ctlSettle_sc : Scope :=
  ⟨[n!"self", n!"req", n!"position", n!"retire_pair", n!"current"], [], [], Controller_settle_around.imports⟩

/-- `None` after a settlement, `"retired"` after a retirement. -/
def settledV (x : Bool) : V := if x then .lit (.str n!"retired") else noneV

/-- `Controller.settle` with `ch` in the place of the free decision about the change count of Bob's `fence` (`fenceAs`). -/
def settleAs (ch : HM Bool) (req : Loose Request) (position : Loose Position) (retire_pair : Loose Bool) : HM Bool := do
  let _ ← Host.Controller.authorize req
  let t2 ← Host.self? Host.Control.a
  let current ← (do let i ← Host.Core.status t2; pure i.outstanding)
  let current ← Host.samePosition position current
  if (decide (current.name < 12)) then do
    if (!retire_pair.is true) then do
      Host.raise
    else do
      let _ ← Host.Controller.revoke
      pure true
  else do
    if (!retire_pair.is false) then do
      Host.raise
    else do
      let t5 ← Host.self? Host.Control.a
      let t6 ← Host.self? Host.Control.b
      let t7 ← fenceAs ch t6 current
      let _ ← Host.Core.settle t5 t7
      let _ ← Host.Controller.publish (serialOf req) []
      pure false

theorem settle_as (req : Loose Request) (position : Loose Position) (retire : Loose Bool) :
    Host.Controller.settle req position retire = settleAs Host.choice req position retire := by
  unfold Host.Controller.settle settleAs
  simp only [fence_as]

/-- `settle`: the outstanding name is given up on both sides, or the pair is retired. `hch`: where Bob has accepted or fenced the block already, `ch` says
that the change count has moved. -/
theorem body_ctlSettle (ch : HM Bool) (own : ∀ r, Host.Aside r ch) (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 4 3) (req : Loose Request) (position : Loose Position) (retire : Loose Bool)
    (hfloor : ∀ z, w.store w.ctl.b = some z → z.dev.floor < 9223372036854775808)
    (hout : ∀ z, w.store w.ctl.a = some z → z.dev.outstanding < 9223372036854775808)
    (hord : ∀ za zb, w.store w.ctl.a = some za → w.store w.ctl.b = some zb → 12 ≤ za.dev.outstanding →
      za.dev.outstanding ≤ zb.dev.floor → ∀ w u, Runs q ch w u (.ok true) w u) :
    Ends q s.txns (settleAs ch req position retire) w (supply s.env)
      (fun x v s' w' => v = settledV x ∧ PostC 4 3 c s w s' w') (fun s' w' => PostC 4 3 c s w s' w')
      (call C (d + 6) .Controller_settle none y [.obj (.ref c.obj), requestV req, positionV position, looseV boolV retire]
        [] s) := by
  refine of_tree Controller_settle_same C (d + 5) .Controller_settle none rfl y _ _ s ctlSettle_sc
    [n!"self", n!"req", n!"position", n!"retire_pair"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_settle_src, Src.eval, Controller_settle_body, h, h1]
  simp only [settleAs, tr]
  mcall raw_authorize q C (d + 1) noYield s w h hq f R.below c na nb hc R.pol R.a R.b R.sound req
    (fun k => by have := R.marks k; omega) => fun e => e.mono (by omega) (by omega)
  rintro _ s1 _ w1 m1 q1 ⟨rfl, ha, ⟨ka, kb⟩, p1⟩
  have R1 := (R.mono (ka := 1 + 3) (kb := 1 + 2) (by omega) (by omega)).after p1
  have ea : w1.ctl.a = w.ctl.a := by rw [p1.same]
  have eb : w1.ctl.b = w.ctl.b := by rw [p1.same]
  have hfloor := kb.dev (P := fun v => v.floor < 9223372036854775808) hfloor
  have hout := ka.dev (P := fun v => v.outstanding < 9223372036854775808) hout
  have hord : ∀ za zb, w1.store w1.ctl.a = some za → w1.store w1.ctl.b = some zb → 12 ≤ za.dev.outstanding →
      za.dev.outstanding ≤ zb.dev.floor → ∀ w u, Runs q ch w u (.ok true) w u := by
    intro za zb h1 h2
    rw [ea] at h1; rw [eb] at h2
    obtain ⟨za0, h3⟩ := ka.there
    obtain ⟨zb0, h4⟩ := kb.there
    rw [ka.marked.dev h3 h1, kb.marked.dev h4 h2]
    exact hord za0 zb0 h3 h4
  rw [← ea] at hout
  rw [← eb] at hfloor
  clear ka kb ea eb
  obtain ⟨na1, nb1, c1⟩ := p1.ct
  obtain ⟨n1, hp1⟩ := c1.pc
  have h2 := hp1.obj
  have h3 := c1.ca.cell
  have t1 := p1.grow.txns
  go
  mcall (raw_status q C (d + 2) noYield s1 w1 w1.ctl.a c.a na1 c.ca m1 q1 p1.files c1.ea c1.ca R1.a
    (fun k => by have := (R1.marks k).1; omega)).onlyAt (Host.Own.status _) =>
      fun e => p1.trans (e.1.ofA c1 e.2) (by omega) (by omega)
  rintro _ s2 _ w2 m2 q2 ⟨⟨⟨z, i, kvs, hz, rfl, rfl, hcell, _, _, sv⟩, mk, p2⟩, o2⟩
  have pC := p2.ofA c1 o2
  have R2 := (R1.mono (ka := 1 + 2) (kb := 0 + 2) (by omega) (by omega)).after pC
  have p3 := p1.trans pC (ma := 2) (mb := 1) (by omega) (by omega)
  have ea : w2.ctl.a = w1.ctl.a := by rw [pC.same]
  have eb : w2.ctl.b = w1.ctl.b := by rw [pC.same]
  have hz2 : ∀ z2, w2.store w2.ctl.a = some z2 → z2.dev = z.dev := fun z2 k => mk.dev hz (by rw [← ea]; exact k)
  have hout := hout z hz
  have hfloor : ∀ z, w2.store w2.ctl.b = some z → z.dev.floor < 9223372036854775808 := by
    rw [eb, o2.store _ c1.refs.symm]; exact hfloor
  have hord : ∀ zb, w2.store w2.ctl.b = some zb → 12 ≤ z.dev.outstanding → z.dev.outstanding ≤ zb.dev.floor →
      ∀ w u, Runs q ch w u (.ok true) w u := by
    rw [eb, o2.store _ c1.refs.symm]; exact fun zb h => hord z zb hz h
  clear pC p2 o2 h2 h3 p1 c1 hp1 t1 m1 q1 R1 mk ea eb
  obtain ⟨na2, nb2, c2⟩ := p3.ct
  obtain ⟨n2, hp2⟩ := c2.pc
  have h2 := hp2.obj
  have h3 := c2.cb.cell
  have h4 := c2.ca.cell
  have t2 := p3.grow.txns
  have sv := sv.outstanding
  simp only [strV] at sv
  simp only [report_outstanding]
  generalize ho : outOf (w1.handle w1.ctl.a) z.dev = o at sv ⊢
  by_cases good : ∃ sp, o = some sp ∧ position = .val ⟨.val sp.session, .val (sp.generation : Int), .val (sp.name : Int)⟩
  rotate_left
  · -- the caller's position is another one
    have other : ∀ w u, Runs q (Host.samePosition position o) w u .raised w u := by
      intro w u
      unfold Host.samePosition
      rcases position with p | _
      · rcases o with _ | sp
        · exact .raise
        · dsimp only
          rw [ite_eq_right (fun e => good ⟨sp, rfl, by rw [e]⟩)]
          exact .raise
      · exact .raise
    rcases position with ⟨ps, pg, pn⟩ | _
    rotate_left
    · rw [positionV_other]
      go
      exact .exc rfl m2 q2 (isExc _ _) (.bind_raised (other _ _)) (p3.mono (by omega) (by omega))
    rw [positionV_val]
    rcases pn with pn | _
    rotate_left
    · go
      exact .exc rfl m2 q2 (isExc _ _) (.bind_raised (other _ _)) (p3.mono (by omega) (by omega))
    have tn := fun t : St => clsOf_int t pn
    rcases ps with ps | _
    rotate_left
    · go
      exact .exc rfl m2 q2 (isExc _ _) (.bind_raised (other _ _)) (p3.mono (by omega) (by omega))
    rcases pg with pg | _
    rotate_left
    · go
      exact .exc rfl m2 q2 (isExc _ _) (.bind_raised (other _ _)) (p3.mono (by omega) (by omega))
    have tg := fun t : St => clsOf_int t pg
    rcases o with _ | ⟨os, og, on⟩
    · simp only [optSpotV] at sv
      go
      exact .exc rfl m2 q2 (isExc _ _) (.bind_raised (other _ _)) (p3.mono (by omega) (by omega))
    simp only [optSpotV, spotV] at sv
    by_cases j1 : ps = os
    rotate_left
    · go
      exact .exc rfl m2 q2 (isExc _ _) (.bind_raised (other _ _)) (p3.mono (by omega) (by omega))
    subst j1
    by_cases j2 : pg = (og : Int)
    rotate_left
    · go
      exact .exc rfl m2 q2 (isExc _ _) (.bind_raised (other _ _)) (p3.mono (by omega) (by omega))
    subst j2
    by_cases j3 : pn = (on : Int)
    rotate_left
    · go
      exact .exc rfl m2 q2 (isExc _ _) (.bind_raised (other _ _)) (p3.mono (by omega) (by omega))
    exact absurd ⟨⟨ps, og, on⟩, rfl, by rw [j3]⟩ good
  obtain ⟨sp, rfl, rfl⟩ := good
  have same : ∀ w u, Runs q (Host.samePosition (.val ⟨.val sp.session, .val (sp.generation : Int), .val (sp.name : Int)⟩)
      (some sp)) w u (.ok sp) w u := by
    intro w u; unfold Host.samePosition; dsimp only; rw [ite_eq_left rfl]; exact .pure _
  simp only [optSpotV, spotV] at sv
  rw [positionV_val]
  refine Done.step (same _ _) ?_
  have hn : z.dev.outstanding = sp.name := by
    unfold outOf at ho
    split at ho
    · cases ho
    · injection ho with ho; rw [← ho]
  have hz2 : ∀ z2, w2.store w2.ctl.a = some z2 → z2.dev.outstanding < 9223372036854775808 := fun z2 k => by
    rw [hz2 z2 k]; exact hout
  rw [hn] at hord
  clear same ho hn
  by_cases small : sp.name < 12
  · -- a control name: only the retirement of the pair is left
    rcases retire with (_ | _) | _
    · go
      exact .exc rfl m2 q2 (isExc _ _) .raise (p3.mono (by omega) (by omega))
    rotate_left
    · go
      exact .exc rfl m2 q2 (isExc _ _) .raise (p3.mono (by omega) (by omega))
    go
    mcall raw_revoke q C (d + 2) noYield s2 w2 m2 q2 p3.files R2.below c n2 hp2 R2.pol R2.sound =>
      fun e => p3.trans (e.postC c2) (by omega) (by omega)
    rintro _ s3 _ w3 m3 q3 ⟨rfl, p4⟩
    go
    exact .ret rfl m3 q3 (.pure _) ⟨rfl, p3.trans (p4.postC c2) (by omega) (by omega)⟩
  rcases retire with (_ | _) | _
  rotate_left
  · go
    exact .exc rfl m2 q2 (isExc _ _) .raise (p3.mono (by omega) (by omega))
  · go
    exact .exc rfl m2 q2 (isExc _ _) .raise (p3.mono (by omega) (by omega))
  go
  have fen := (raw_fenceAs ch q C d noYield s2 w2 w2.ctl.b c.b nb2 c.cb m2 q2 p3.files c2.eb c2.cb sp R2.b R2.loadedB
    (fun k => (R2.marks k).2) hfloor (fun zb hzb => hord zb hzb (by omega))).onlyAt (own_fenceAs (own _) _)
  simp only [spotV, nat, labelV_eq] at fen
  mcall fen => fun e => p3.trans (e.1.ofB c2 e.2) (by omega) (by omega)
  rintro _ s3 _ w3 m3 q3 ⟨⟨rfl, e1, p4⟩, o4⟩
  rw [e1]
  have pC := p4.ofB c2 o4
  have R3 := (R2.mono (ka := 0 + 2) (kb := 2 + 0) (by omega) (by omega)).after pC
  have p5 := p3.trans pC (ma := 2) (mb := 3) (by omega) (by omega)
  have ea : w3.ctl.a = w2.ctl.a := by rw [pC.same]
  have hout : ∀ z, w3.store w3.ctl.a = some z → z.dev.outstanding < 9223372036854775808 := by
    rw [ea, o4.store _ c2.refs]
    exact hz2
  rw [← ea]
  clear e1 fen pC p4 o4 h2 h3 h4 p3 c2 hp2 t2 m2 q2 R2 ea hz2
  obtain ⟨na3, nb3, c3⟩ := p5.ct
  obtain ⟨n3, hp3⟩ := c3.pc
  have h2 := hp3.obj
  have h4 := c3.ca.cell
  have t3 := p5.grow.txns
  have hv := ha.serial
  have small := ha.small
  have set := (raw_settle q C d noYield s3 w3 w3.ctl.a c.a na3 c.ca m3 q3 p5.files c3.ea c3.ca sp R3.a R3.loadedA
    (fun k => (R3.marks k).1) hout).onlyAt (Host.Own.coreSettle _ _)
  simp only [spotV, nat, labelV_eq] at set
  go
  mcall set => fun e => p5.trans (e.1.ofA c3 e.2) (by omega) (by omega)
  rintro _ s4 _ w4 m4 q4 ⟨⟨rfl, p6⟩, o6⟩
  have pC := p6.ofA c3 o6
  have R4 := (R3.mono (ka := 2 + 0) (kb := 0 + 0) (by omega) (by omega)).after pC
  have p7 := p5.trans pC (ma := 4) (mb := 3) (by omega) (by omega)
  clear set pC p6 o6 h2 h4 p5 c3 hp3 t3 m3 q3 R3 hout ha
  obtain ⟨na4, nb4, c4⟩ := p7.ct
  obtain ⟨n4, hp4⟩ := c4.pc
  have h2 := hp4.obj
  have t4 := p7.grow.txns
  go
  have pub := raw_publish q C (d + 1) noYield s4 w4 m4 q4 p7.files R4.below c na4 nb4 c4 R4.pol (serialOf req) []
    R4.sound (fun k => ⟨⟨R4.depth k, small, (R4.marks k).1, (R4.marks k).2⟩, fun _ x => by cases x⟩)
  simp only [nat, List.map_nil] at pub
  mcall pub => fun e => p7.trans (e.postC c4) (by omega) (by omega)
  rintro _ s5 _ w5 m5 q5 ⟨rfl, p8⟩
  go
  exact .ret rfl m5 q5 (.pure _) ⟨rfl, p7.trans (p8.postC c4) (by omega) (by omega)⟩

/-- `settle` as the dispatcher calls it, with any answer `ch` about the change count. -/
theorem raw_ctlSettleAs (ch : HM Bool) (own : ∀ r, Host.Aside r ch) (q : Prop) (C : Crypto) (d : Nat) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 4 3) (req : Loose Request) (position : Loose Position) (retire : Loose Bool)
    (hfloor : ∀ z, w.store w.ctl.b = some z → z.dev.floor < 9223372036854775808)
    (hout : ∀ z, w.store w.ctl.a = some z → z.dev.outstanding < 9223372036854775808)
    (hord : ∀ za zb, w.store w.ctl.a = some za → w.store w.ctl.b = some zb → 12 ≤ za.dev.outstanding →
      za.dev.outstanding ≤ zb.dev.floor → ∀ w u, Runs q ch w u (.ok true) w u) :
    Ends q s.txns (settleAs ch req position retire) w (supply s.env)
      (fun x v s' w' => v = settledV x ∧ PostC 4 3 c s w s' w') (fun s' w' => PostC 4 3 c s w s' w')
      (callFn (call C (d + 6)) .Controller_settle [.obj (.ref c.obj), requestV req, positionV position]
        [(n!"retire_pair", looseV boolV retire)] s) :=
  body_ctlSettle ch own q C d noYield s w h hq f c na nb hc R req position retire hfloor hout hord

/-- `settle` as the dispatcher calls it, against the translation. -/
theorem raw_ctlSettle (q : Prop) (C : Crypto) (d : Nat) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 4 3) (req : Loose Request) (position : Loose Position) (retire : Loose Bool)
    (hfloor : ∀ z, w.store w.ctl.b = some z → z.dev.floor < 9223372036854775808)
    (hout : ∀ z, w.store w.ctl.a = some z → z.dev.outstanding < 9223372036854775808)
    (hord : q → ∀ za zb, w.store w.ctl.a = some za → w.store w.ctl.b = some zb → 12 ≤ za.dev.outstanding →
      zb.dev.floor < za.dev.outstanding) :
    Ends q s.txns (Host.Controller.settle req position retire) w (supply s.env)
      (fun x v s' w' => v = settledV x ∧ PostC 4 3 c s w s' w') (fun s' w' => PostC 4 3 c s w s' w')
      (callFn (call C (d + 6)) .Controller_settle [.obj (.ref c.obj), requestV req, positionV position]
        [(n!"retire_pair", looseV boolV retire)] s) := by
  rw [settle_as]
  exact raw_ctlSettleAs _ (fun _ => Host.Aside.choice) q C d s w h hq f c na nb hc R req position retire hfloor hout
    fun za zb h1 h2 l k _ _ => .choice _ fun x => absurd (hord x za zb h1 h2 l) (Nat.not_lt.mpr k)

end BCRun
