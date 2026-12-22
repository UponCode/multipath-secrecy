import BCRun.Guard
import BCRun.Raw.rotateIn
import BCRun.Raw.rotateWith
import BCRun.Raw.offer
import BCRun.Raw.prepareRotation
import BCRun.Raw.resume
import BCRun.Raw.identities
import BCRun.Raw.marksOf
import BCRun.Raw.samePlace
import BCRun.Raw.fail
import BCRun.Raw.commit
import BCRun.Raw.stage

set_option autoImplicit false

/-! `controller.Controller.rotate`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Role Loose Request Bytes Word serialOf Handover)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The value of `a._ep._record()`: `None` or a new dictionary. -/
def RecordV (s s' : St) : Option Handover → V → Prop
  | none, v => v = noneV
  | some h, v => ∃ i, v = .obj (.ref i) ∧ s'.cell i = some (recordCell h) ∧ s.next ≤ i ∧ i < s'.next

/-- `Ends.gave` for a block. -/
theorem Done.gaveL {α : Type} {q : Prop} {txns : List (Nat × Host.Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}
    {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)} (h : Done (EndsL q txns t w u K E) o) :
    Done (EndsL q txns t w u (fun x fl L s w' => K x fl L s w' ∧ Gave q t x w w') E) o := by
  obtain ⟨o, e, h⟩ := h
  exact ⟨o, e, Ends.gave h⟩

/-- `if b.status()["state"] == "open": b.prepare_rotation()`. -/
def takerReady (b : Ref) : HM Unit := do
  let t13 ← Host.Core.status b
  if (decide (t13.state = Word.open)) then do
    let _ ← Host.Core.prepareRotation b
    pure ()
  else do
    pure ()

/-- What `rotate` does after `take_rotation`. -/
def rotateTail (C : Crypto) (req : Loose Request) (a : Ref) (taken : Host.Answer) (depth : Nat) : HM Nat := do
  let () ← (if (decide (taken.state ≠ Word.taken)) then do
      let _ ← (Host.Controller.fail : HM Unit)
      pure ()
    else do
      pure ())
  let label ← Host.nextLabel a
  let _ ← Host.withCore ⟨.alice, depth⟩ fun x => Host.withCore ⟨.bob, depth⟩ fun y =>
    rotateIn C req a taken.document label depth x y
  pure depth

/-- `rotate` in parts. -/
def rotateOp (C : Crypto) (req : Loose Request) (ticket : Loose Bytes) : HM Nat := do
  let _ ← Host.Controller.authorize req
  let t9 ← Host.self? Host.Control.a
  let t10 ← Host.self? Host.Control.b
  let (a, b) := (t9, t10)
  let record ← Host.Endpoint.step a (do
      let record ← Host.Sql.ask a Host.Device.record
      pure record
    )
  match record with
  | none => do
    Host.raise
  | some record => do
    if (!record.issuer || (!(ticket.is record.document))) then do
      Host.raise
    else do
      let t11 ← Host.self? Host.Control.depth
      let depth := (t11 + 1)
      let left := (Ref.mk .alice depth)
      let right := (Ref.mk .bob depth)
      let t12 ← (do let r ← Host.Core.offerRotation C a left; let r ← Host.need r; pure r.state)
      if (decide (t12 ≠ Word.handedOut)) then do
        Host.raise
      else do
        let () ← takerReady b
        let taken ← (do let t ← ticket.need; Host.Core.takeRotation C b t right)
        rotateTail C req a taken (t11 + 1)
theorem rotateOp_eq (C : Crypto) (req : Loose Request) (ticket : Loose Bytes) :
    Host.Controller.rotate C req ticket = rotateOp C req ticket := by
  unfold Host.Controller.rotate rotateOp rotateTail rotateIn takerReady resumed rotatePaper
  simp only [hm_bind_assoc]
  rfl

/-- The two endpoints of a controller are those of its epoch. Every method keeps it (`PostC.same`). -/
def Wired (w : World) : Prop := w.ctl.a = ⟨.alice, w.ctl.depth⟩ ∧ w.ctl.b = ⟨.bob, w.ctl.depth⟩

/-- The names of `rotate` after `take_rotation`. -/
structure Names (c : CAdr) (req : Loose Request) (depth j : Nat) (L : PyBC.Env Obj) : Prop where
  self : L n!"self" = some (.obj (.ref c.obj))
  req : L n!"req" = some (requestV req)
  a : L n!"a" = some (.obj (.ref c.ca))
  at_ : L n!"depth" = some (.lit (.int depth))
  left : L n!"left" = some (.tup [.obj (.path (.store ⟨.alice, depth⟩ false)), .obj (.path (.anchor ⟨.alice, depth⟩ false))])
  right : L n!"right" = some (.tup [.obj (.path (.store ⟨.bob, depth⟩ false)), .obj (.path (.anchor ⟨.bob, depth⟩ false))])
  taken : L n!"taken" = some (.obj (.ref j))

/-- `rotate` after `take_rotation`. -/
theorem rotate_tail (q : Prop) (C : Crypto) (d k kr : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 0 0) (wired : Wired w) (hdepth : q → w.ctl.depth + 1 < 9223372036854775808) (req : Loose Request) (ha : Asked req (serialOf req)) (x : Host.Answer) (j : Nat) (kvs : List (V × V))
    (hj : s.cell j = some (.dict kvs)) (jl : j < s.next) (hs : dictFind (strV n!"state") kvs = some (some (wordV x.state)))
    (hd : x.state = .refused ∨ dictFind (strV n!"document") kvs = some (some (bytesV x.document)))
    (N : x.state = .taken → Next q C d k kr ⟨.alice, w.ctl.depth + 1⟩ ⟨.bob, w.ctl.depth + 1⟩ w)
    (L : PyBC.Env Obj) (l : Names c req (w.ctl.depth + 1) j L) :
    Done (Ends q s.txns (rotateTail C req w.ctl.a x (w.ctl.depth + 1)) w (supply s.env)
      (fun x v s' w' => v = nat x ∧ PostN [⟨.alice, w.ctl.depth + 1⟩, ⟨.bob, w.ctl.depth + 1⟩] 0 0 c s w s' w')
      (fun s' w' => PostN [⟨.alice, w.ctl.depth + 1⟩, ⟨.bob, w.ctl.depth + 1⟩] 0 0 c s w s' w'))
      (wrap false (prims C (call C (d + 5)) .Controller_rotate y).opc
        (evalSs (prims C (call C (d + 5)) .Controller_rotate y) 0 rotate_sc (dropS 11 Controller_rotate_body) none L s)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := l
  obtain ⟨n, hp⟩ := hc.pc
  have h2 := hp.obj
  have h3 := hc.ca.cell
  have h4 := hc.ea.obj
  have p0 : PostC 0 0 c s w s w := .refl hc f
  simp only [strV] at hs hd
  unfold rotateTail
  simp only [Controller_rotate_body, dropS, tr]
  ev []
  hold T hT
  by_cases ht : x.state = .taken
  rotate_left
  · go
    mcall raw_fail Unit q C (d + 1) noYield s w h hq f R.below c n hp R.pol R.sound _ =>
      fun e => (e.postC hc).wide
    exact fun _ _ _ _ _ _ k => k.elim
  have hd : dictFind (.lit (.str n!"document")) kvs = some (some (bytesV x.document)) := by
    rcases hd with hd | hd
    · rw [ht] at hd; cases hd
    · exact hd
  go
  rw [← hT]
  clear hT
  simp only [Host.nextLabel, tr]
  ev []
  hold T hT
  ev [Option.bind_some, h, h2, h3, h4, l3]
  splits
  · rw [← hT]
    clear hT
    obtain ⟨L1, hL⟩ : ∃ L1, L1 = L.set n!"label" (some (.lit (.bytes (encB (wordBytes 8 ((w.handle w.ctl.a).label + 1)))))) := ⟨_, rfl⟩
    have small : (w.handle w.ctl.a).label + 1 < 18446744073709551616 := by assumption
    have lb : labelBytes ((w.handle w.ctl.a).label + 1) = wordBytes 8 ((w.handle w.ctl.a).label + 1) := by
      rw [labelBytes, ite_eq_left small]; rfl
    have new : ∀ r ∈ [(⟨.alice, w.ctl.depth + 1⟩ : Ref), ⟨.bob, w.ctl.depth + 1⟩], r ≠ w.ctl.a ∧ r ≠ w.ctl.b := by
      rw [wired.1, wired.2]; simp
    have key := rotate_with q C d k kr na nb y h hq f hc R new (by simp) req ha ((w.handle w.ctl.a).label + 1) small
      hdepth j kvs x.document hj jl hd (N ht) L1
      (by rw [hL]; simp only [bc, l1]) (by rw [hL]; simp only [bc, l2]) (by rw [hL]; simp only [bc, l3]) (by rw [hL]; simp only [bc, l4])
      (by rw [hL, lb]; simp only [bc]) (by rw [hL]; simp only [bc, l5]; rfl) (by rw [hL]; simp only [bc, l6]; rfl)
      (by rw [hL]; simp only [bc, l7])
    simp only [Controller_rotate_body, dropS, withBody, withItems] at key
    rw [← hL]
    clear hL
    ev []
    stmt key
    rintro _ _ L2 s1 w1 m1 q1 ⟨rfl, k1, p1⟩
    ev [m1, k1]
    exact .ret rfl m1 q1 (.pure _) ⟨rfl, p1⟩
  · raises .raise, p0.wide

theorem raw_rotate (q : Prop) (C : Crypto) (d kh kt kr k : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w (kh + 3) (kt + 4))
    (hdepth : q → w.ctl.depth + 1 < 9223372036854775808) (req : Loose Request) (ticket : Loose Bytes)
    (h_handOver : ∀ t w1, Turn q C req w.ctl.a w.ctl.b ⟨.alice, w.ctl.depth + 1⟩ ⟨.bob, w.ctl.depth + 1⟩ w (.read t) w1 →
      HandsOver q C d kh w.ctl.a c.a ⟨.alice, w.ctl.depth + 1⟩ w1)
    (h_takeOver : ∀ t w1, Turn q C req w.ctl.a w.ctl.b ⟨.alice, w.ctl.depth + 1⟩ ⟨.bob, w.ctl.depth + 1⟩ w (.ready t) w1 →
      TakesOver q C d kt w.ctl.b c.b t ⟨.bob, w.ctl.depth + 1⟩ w1)
    (N : ∀ w1, Turn q C req w.ctl.a w.ctl.b ⟨.alice, w.ctl.depth + 1⟩ ⟨.bob, w.ctl.depth + 1⟩ w .taken w1 →
      Next q C d k kr ⟨.alice, w.ctl.depth + 1⟩ ⟨.bob, w.ctl.depth + 1⟩ w1) :
    Ends q s.txns (Host.Controller.rotate C req ticket) w (supply s.env)
      (fun x v s' w' => v = nat x ∧ PostN [⟨.alice, w.ctl.depth + 1⟩, ⟨.bob, w.ctl.depth + 1⟩] (kh + 3) (kt + 4) c s w s' w')
      (fun s' w' => PostN [⟨.alice, w.ctl.depth + 1⟩, ⟨.bob, w.ctl.depth + 1⟩] (kh + 3) (kt + 4) c s w s' w')
      (call C (d + 6) .Controller_rotate none y [.obj (.ref c.obj), requestV req, looseV bytesV ticket] [] s) := by
  refine of_tree Controller_rotate_same C (d + 5) .Controller_rotate none rfl y _ _ s rotate_sc
    [n!"self", n!"req", n!"ticket"] false 0 rfl rfl rfl rfl rfl rfl ?_
  have wired : Wired w := ⟨hc.wa, hc.wb⟩
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_rotate_src, Src.eval, Controller_rotate_body, h, h1]
  rw [rotateOp_eq]
  unfold rotateOp
  simp only [tr]
  mcall (raw_authorize q C (d + 1) noYield s w h hq f R.below c na nb hc R.pol R.a R.b R.sound req
    (fun k => by have := R.marks k; omega)).gave => fun e => (e.mono (by omega) (by omega)).wide
  rintro _ s1 _ w1 m1 q1 ⟨⟨rfl, ha, ⟨ka, kb⟩, p1⟩, g1⟩
  have go1 := Turn.asked (C := C) (a := w.ctl.a) (b := w.ctl.b)
    (l := ⟨.alice, w.ctl.depth + 1⟩) (r := ⟨.bob, w.ctl.depth + 1⟩) g1
  have R1 := (R.mono (ka := 1 + (kh + 2)) (kb := 1 + (kt + 3)) (by omega) (by omega)).after p1
  obtain ⟨na1, nb1, c1⟩ := p1.ct
  obtain ⟨n1, hp1⟩ := c1.pc
  have h2 := hp1.obj
  have h3 := c1.ca.cell
  have h4 := c1.ea.obj
  have t1 := p1.grow.txns
  clear g1
  go
  rw [← t1]
  piece Done.weaken (Done.gaveL (Done.onlyAtL (step_with (d := d + 3)
    (K := fun (x : Option Handover) fl L' s2 _ => fl = .go ∧ (∃ v, L' n!"record" = some v ∧ RecordV s1 s2 x v) ∧
      L' n!"self" = some (.obj (.ref c.obj)) ∧ L' n!"req" = some (requestV req) ∧ L' n!"ticket" = some (looseV bytesV ticket) ∧
      L' n!"a" = some (.obj (.ref c.ca)) ∧ L' n!"b" = some (.obj (.ref c.cb)))
    m1 q1 p1.files c1.ea R1.a (fun k => by have := (R1.marks k).1; omega) ?_ ?_) (Host.Own.stepAt _ (by atside))))
    (fun _ _ _ _ _ k => k) (fun _ _ _ k => (p1.trans (k.1.ofA c1 k.2) (ma := kh + 3) (mb := kt + 4) (by omega) (by omega)).wide)
  rotate_left
  · ev [m1, h2, h3, h4]
  · intro x s3 pass st
    obtain ⟨m3, q3, f3, e3, hx⟩ := st.body p1.files pass
    have k3 := (st.cells _ c1.ca.lt).trans h3
    have k4 := (st.cells _ c1.ea.obj_lt).trans h4
    have old := st.next
    have e0 := e3
    obtain ⟨eo, ec, _, e1, e2, e3, d1, d2, d3⟩ := e3
    have fs := f3.store
    ev [m3, k3, k4, ec]
    clear p1 hc R R1 c1 hp1 hq h f st h1 h2 h3 h4 t1 m1 q1 pass go1 ka kb hp
    op e5
    rcases hr : x.dev.record with _ | z
    · go
      tr1 [fs, hx]
      returns (.pure _), ⟨⟨by posts f3, fun _ _ => ?_⟩, by rfl, ⟨_, by rfl, by rw [hr]; exact rfl⟩, by rfl, by rfl, by rfl, by rfl, by rfl⟩
      go
    · go
      tr1 [fs, hx]
      returns (.pure _), ⟨⟨by posts f3, fun _ _ => ?_⟩, by rfl, ⟨_, by rfl, by rw [hr]; exact ⟨_, by rfl, by simp only [bc], by simpa using old, by show s3.next < s3.next + 1; omega⟩⟩, by rfl, by rfl, by rfl, by rfl, by rfl⟩
      go
  · rintro x fl L s2 w2 m2 q2 ⟨⟨⟨p2, s2', _, ⟨rfl, ⟨v, l1, hv⟩, l2, l3, l4, l5, l6⟩, la, _⟩, o2⟩, g2⟩
    have hv : RecordV s1 s2 x v := by
      cases x with
      | none => exact hv
      | some z =>
        obtain ⟨i, rfl, hi, i1, i2⟩ := hv
        refine ⟨i, rfl, (la.cells i i2 ?_ ?_).trans hi, i1, Nat.lt_of_lt_of_le i2 la.next⟩
        · have := c1.ea.obj_lt; omega
        · have := c1.ea.db_lt; omega
    have pC := p2.ofA c1 o2
    have R2 := (R1.mono (ka := 1 + (kh + 1)) (kb := 0 + (kt + 3)) (by omega) (by omega)).after pC
    have p3 := p1.trans pC (ma := 2) (mb := 1) (by omega) (by omega)
    replace g2 : Gave q (Host.Endpoint.step w.ctl.a (Host.Sql.ask w.ctl.a Host.Device.record)) x w1 w2 := by
      have ea : w1.ctl.a = w.ctl.a := by rw [p1.same]
      rw [← ea]; exact g2
    have ea1 : w1.ctl.a = w.ctl.a := by rw [p1.same]
    have eb1 : w1.ctl.b = w.ctl.b := by rw [p1.same]
    simp only [ea1, eb1]
    clear pC la h2 h3 h4 p1 c1 hp1 m1 q1 R1 ka kb o2 ea1 eb1
    obtain ⟨na2, nb2, c2⟩ := p3.ct
    obtain ⟨n2, hp2⟩ := c2.pc
    have h2 := hp2.obj
    have h3 := c2.ca.cell
    have t2 := p3.grow.txns
    have ed2 : w2.ctl.depth = w.ctl.depth := by rw [p3.same]
    have ea2 : w2.ctl.a = w.ctl.a := by rw [p3.same]
    cases x with
    | none =>
      obtain rfl := hv
      go
      raises .raise, (p3.mono (by omega) (by omega)).wide
    | some z =>
    obtain ⟨i, rfl, hi, _, _⟩ := hv
    simp only [recordCell, dictV, List.map_cons, List.map_nil] at hi
    by_cases issuer : z.issuer = true
    rotate_left
    · have issuer : z.issuer = false := by simpa using issuer
      go
      raises .raise, (p3.mono (by omega) (by omega)).wide
    have is : ticket.is z.document = decide (ticket = .val z.document) := rfl
    rcases ticket with t | _
    rotate_left
    · clear is
      have is : (Loose.other : Loose Bytes).is z.document = false := rfl
      go
      raises .raise, (p3.mono (by omega) (by omega)).wide
    by_cases td : t = z.document
    rotate_left
    · replace is : (Loose.val t).is z.document = false := by rw [is]; simp [td]
      go
      raises .raise, (p3.mono (by omega) (by omega)).wide
    subst td
    replace is : (Loose.val z.document).is z.document = true := by rw [is]; simp
    go
    have go2 := go1.read g2 issuer
    clear is issuer hi l1 go1 g2
    simp only [ed2]
    obtain ⟨L1, hL⟩ : ∃ L1, L1 = ((L.set n!"depth" (some (.lit (.int (w.ctl.depth + 1))))).set n!"left"
        (some (.tup [.obj (.path (.store ⟨.alice, w.ctl.depth + 1⟩ false)),
        .obj (.path (.anchor ⟨.alice, w.ctl.depth + 1⟩ false))]))).set n!"right"
        (some (.tup [.obj (.path (.store ⟨.bob, w.ctl.depth + 1⟩ false)),
        .obj (.path (.anchor ⟨.bob, w.ctl.depth + 1⟩ false))])) := ⟨_, rfl⟩
    rw [← hL]
    replace l2 : L1 n!"self" = some (.obj (.ref c.obj)) := by rw [hL]; simp only [bc, l2]
    replace l3 : L1 n!"req" = some (requestV req) := by rw [hL]; simp only [bc, l3]
    replace l4 : L1 n!"ticket" = some (bytesV z.document) := by rw [hL]; simp only [bc, l4]
    replace l5 : L1 n!"a" = some (.obj (.ref c.ca)) := by rw [hL]; simp only [bc, l5]
    replace l6 : L1 n!"b" = some (.obj (.ref c.cb)) := by rw [hL]; simp only [bc, l6]
    have l7 : L1 n!"depth" = some (.lit (.int (w.ctl.depth + 1))) := by rw [hL]; simp only [bc]
    have l8 : L1 n!"left" = some (.tup [.obj (.path (.store ⟨.alice, w.ctl.depth + 1⟩ false)),
        .obj (.path (.anchor ⟨.alice, w.ctl.depth + 1⟩ false))]) := by
      rw [hL]; simp only [bc]
    have l9 : L1 n!"right" = some (.tup [.obj (.path (.store ⟨.bob, w.ctl.depth + 1⟩ false)),
        .obj (.path (.anchor ⟨.bob, w.ctl.depth + 1⟩ false))]) := by
      rw [hL]; simp only [bc]
    clear hL
    mcall ((raw_offerRotation q C d noYield s2 w2 w.ctl.a c.a na2 c.ca m2 q2 p3.files (ea2 ▸ c2.ea) c2.ca ⟨.alice, w.ctl.depth + 1⟩ kh
      R2.a (lookup_new R2.below) (fun k => by have := (R2.marks k).1; rw [ea2] at this; omega) (h_handOver _ w2 go2)).alike (Host.In.offerRotation _ _ _)).gave =>
        fun e => (p3.trans (e.1.forA c2 ea2 e.2) (by omega) (by omega)).wide
    rintro _ s3 x w3 m3 q3 ⟨⟨⟨hv, p4⟩, o4⟩, g3⟩
    have pC := p4.forA c2 ea2 o4
    have R3 := (R2.mono (ka := kh + 1 + 0) (kb := 0 + (kt + 3)) (by omega) (by omega)).after pC
    have p5 := p3.trans pC (ma := kh + 3) (mb := 1) (by omega) (by omega)
    clear pC p4 o4 p3 c2 hp2 m2 q2 R2 h2 h3 ed2 ea2 h_handOver
    obtain ⟨na3, nb3, c3⟩ := p5.ct
    obtain ⟨n3, hp3⟩ := c3.pc
    have h2 := hp3.obj
    have h3 := c3.cb.cell
    have t3 := p5.grow.txns
    have eb3 : w3.ctl.b = w.ctl.b := by rw [p5.same]
    cases x with
    | none =>
      obtain rfl := hv
      go
      simp only [Host.need, tr]
      raises .raise, (p5.mono (by omega) (by omega)).wide
    | some x =>
    obtain ⟨i, kvs, rfl, hcell, _, _, hs, hd⟩ := hv
    simp only [strV] at hs hd
    simp only [Host.need, tr]
    by_cases hw : x.state = .handedOut
    rotate_left
    · go
      raises .raise, (p5.mono (by omega) (by omega)).wide
    go
    have go3 := go2.offered g3 hw
    clear hw hcell hs hd go2 g3
    stmt (?_ : Done (EndsL q s.txns _ w3 (supply s3.env) (fun _ fl L' s' w' => fl = .go ∧ L' = L1 ∧ PostC 0 2 c s3 w3 s' w' ∧
      Turn q C req w.ctl.a w.ctl.b ⟨.alice, w.ctl.depth + 1⟩ ⟨.bob, w.ctl.depth + 1⟩ w (.ready z.document) w')
      (fun _ s' w' => PostN [⟨.alice, w.ctl.depth + 1⟩, ⟨.bob, w.ctl.depth + 1⟩] (kh + 3) (kt + 4) c s w s' w')) _)
    · unfold takerReady
      simp only [tr]
      lcall ((raw_status q C (d + 2) noYield s3 w3 w.ctl.b c.b nb3 _ m3 q3 p5.files (eb3 ▸ c3.eb) c3.cb R3.b
        (fun k => by have := (R3.marks k).2; rw [eb3] at this; omega)).onlyAt (Host.Own.status _)).gave =>
          fun e => (p5.trans (e.1.forB c3 eb3 e.2.alike) (by omega) (by omega)).wide
      rintro _ s4 _ w4 m4 q4 ⟨⟨⟨⟨z1, j, kvs, hz, rfl, rfl, hcell, _, _, sv⟩, mk, p4⟩, o4⟩, g4⟩
      have pC := p4.forB c3 eb3 o4.alike
      have R4 := (R3.mono (ka := 0 + 0) (kb := 1 + (kt + 2)) (by omega) (by omega)).after pC
      have p6 := p5.trans pC (ma := kh + 3) (mb := 2) (by omega) (by omega)
      obtain ⟨na4, nb4, c4⟩ := pC.ct
      have h5 := c4.cb.cell
      have eb4 : w4.ctl.b = w.ctl.b := by rw [p6.same]
      have t4 := p6.grow.txns
      have sv := sv.state
      simp only [strV] at sv
      simp only [report_state]
      clear p4 o4 h2 h3
      by_cases op : stateOf (w3.handle w.ctl.b) z1.dev.phase (outOf (w3.handle w.ctl.b) z1.dev) = .open
      rotate_left
      · go
        exact .ret rfl m4 q4 (.pure _) ⟨rfl, rfl, pC.mono (by omega) (by omega), go3.waits g4 op⟩
      have hph : ∀ z, w4.store w.ctl.b = some z → z.dev.phase ≠ 1 := by
        intro z hz4
        rw [mk.dev hz hz4]
        intro e
        rw [e] at op
        revert op
        unfold stateOf
        repeat' split
        all_goals first | exact absurd rfl ‹¬ (1 : Nat) = 1› | simp
      go
      lcall ((raw_prepareRotation q C d noYield s4 w4 w.ctl.b c.b nb4 _ m4 q4 p6.files (eb4 ▸ c4.eb) c4.cb R4.b R4.loadedB
        (fun k => by have := (R4.marks k).2; rw [eb4] at this; omega) fun _ => hph).onlyAt (Host.Own.prepare _)).gave =>
          fun e => (p6.trans (e.1.forB c4 eb4 e.2.alike) (by omega) (by omega)).wide
      rintro _ s5 _ w5 m5 q5 ⟨⟨⟨rfl, p5'⟩, o5⟩, g5⟩
      go
      exact .ret rfl m5 q5 (.pure _) ⟨rfl, rfl, pC.trans (p5'.forB c4 eb4 o5.alike) (by omega) (by omega), go3.freezes g4 op g5⟩
    · rintro _ _ L s4 w4 m4 q4 ⟨rfl, rfl, pC, go4⟩
      have R4 := (R3.mono (ka := 0 + 0) (kb := 2 + (kt + 1)) (by omega) (by omega)).after pC
      have p6 := p5.trans pC (ma := kh + 3) (mb := 3) (by omega) (by omega)
      clear pC p5 c3 hp3 m3 q3 R3 h2 h3 eb3 go3
      obtain ⟨na4, nb4, c4⟩ := p6.ct
      obtain ⟨n4', hp4⟩ := c4.pc
      have h2 := hp4.obj
      have h3 := c4.cb.cell
      have t4 := p6.grow.txns
      have eb4 : w4.ctl.b = w.ctl.b := by rw [p6.same]
      simp only [Host.Loose.need, tr]
      go
      at_call S hS W hW
      have mm : Mem s4 w4 S W := by subst hS hW; same_files
      obtain rfl := hW
      have mS : S.mode = .live := by subst hS; exact m4
      have qS : q → Quiet S.env := by subst hS; exact q4
      have uS : supply s4.env = supply S.env := by subst hS; rfl
      have pS := p6.trans (mm.postC c4 p6.files) (ma := kh + 3) (mb := 3) (by omega) (by omega)
      have RS := (R4.mono (ka := 0 + 0) (kb := 0 + (kt + 1)) (by omega) (by omega)).after (mm.postC c4 p6.files)
      rw [uS]
      clear hS mm uS p6 c4 hp4 h2 h3 t4 m4 q4 R4
      obtain ⟨na5, nb5, c5⟩ := pS.ct
      have t5 := pS.grow.txns
      mcall ((raw_takeRotation q C d noYield S w4 w.ctl.b c.b nb5 _ mS qS pS.files (eb4 ▸ c5.eb) c5.cb z.document
        ⟨.bob, w.ctl.depth + 1⟩ kt RS.b (lookup_new RS.below) (fun k => by have := (RS.marks k).2; rw [eb4] at this; omega)
        (h_takeOver _ w4 go4)).alike (Host.In.takeRotation _ _ _ _)).gave =>
          fun e => (pS.trans (e.1.forB c5 eb4 e.2) (by omega) (by omega)).wide
      rintro _ s5 x5 w5 m5 q5 ⟨⟨⟨hv, p5'⟩, o5⟩, g5⟩
      have pC := p5'.forB c5 eb4 o5
      have go5 := go4.taken g5
      have R5 := (RS.mono (ka := 0 + 0) (kb := kt + 1 + 0) (by omega) (by omega)).after pC
      have p7 := pS.trans pC (ma := kh + 3) (mb := kt + 4) (by omega) (by omega)
      clear pC p5' o5 pS c5 mS qS RS eb4 t5 h_takeOver
      obtain ⟨na5, nb5, c5⟩ := p7.ct
      obtain ⟨n5, hp5⟩ := c5.pc
      have h2 := hp5.obj
      have h3 := c5.ca.cell
      have h4 := c5.ea.obj
      have t5 := p7.grow.txns
      have ea5 : w5.ctl.a = w.ctl.a := by rw [p7.same]
      obtain ⟨j, kvs, rfl, hcell, _, hj, hs, hd⟩ := hv
      simp only [strV] at hs hd
      hold T hT
      go
      rw [← hT]
      clear hT
      have ed5 : w5.ctl.depth = w.ctl.depth := by rw [p7.same]
      have eb5 : w5.ctl.b = w.ctl.b := by rw [p7.same]
      have key := rotate_tail q C d k kr y s5 w5 m5 q5 p7.files c na5 nb5 c5 R5 ⟨by rw [ea5, ed5]; exact wired.1, by rw [eb5, ed5]; exact wired.2⟩
        (by rw [ed5]; exact hdepth) req ha x5 j kvs hcell hj hs hd (fun e => by rw [ed5]; exact N _ (go5 e))
        (L.set n!"taken" (some (.obj (.ref j)))) (by
          rw [ed5]
          exact ⟨by simp only [bc, l2], by simp only [bc, l3], by simp only [bc, l5], by simp only [bc, l7], by simp only [bc, l8],
            by simp only [bc, l9], by simp only [bc]⟩)
      rw [ea5, ed5, t5] at key
      obtain ⟨o, e, key⟩ := key
      exact ⟨o, e, key.imp (fun _ _ _ _ x => ⟨x.1, p7.wide.trans x.2 (Nat.le_refl _) (Nat.le_refl _)⟩)
        fun _ _ x => p7.wide.trans x (Nat.le_refl _) (Nat.le_refl _)⟩

end BCRun
