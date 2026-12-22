import BCRun.Guard

set_option autoImplicit false

/-! `controller.Controller.recover_prefix`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Loose Request Bytes serialOf Recovered)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def ctlRecover_sc : Scope :=
  ⟨[n!"self", n!"req", n!"pos", n!"row", n!"frames"], [], [], Controller_recoverPrefix_around.imports⟩

theorem memV_keys (k : V) : ∀ kvs : List (V × V), memV k (kvs.map (·.1)) = (dictFind k kvs).map Option.isSome
  | [] => rfl
  | (x, v) :: kvs => by
    rw [List.map_cons, memV_cons, memV_keys k kvs, dictFind]
    rcases eqV k x with _ | _ | _
    · rfl
    · cases dictFind k kvs <;> rfl
    · cases dictFind k kvs <;> rfl
/-- `k in d` for a dictionary in the cell `i`. -/
theorem containsV_dict {s : St} {i : Nat} {k : V} {kvs : List (V × V)} {r : Option V} (h : s.cell i = some (.dict kvs))
    (f : dictFind k kvs = some r) : containsV k (.obj (.ref i)) s = (.ok r.isSome, s) := by
  have e : elems s (.obj (.ref i)) = some (kvs.map (·.1)) := by simp only [elems, h]
  unfold containsV
  rw [e]
  simp only [memV_keys, f, Option.map_some]

/-- A saved acknowledgement, or the two frames. -/
def recoveredV : Recovered → V
  | .ack b => bytesV b
  | .frames a b => .tup [bytesV a, bytesV b]

/-- The translation without `@_guard`. -/
def recoverOp (req : Loose Request) : HM Recovered := do
    let _ ← Host.Controller.authorize req
    let t3 ← Host.self? Host.Control.a
    let pos ← (do let i ← Host.Core.status t3; pure i.outstanding)
    match pos with
    | none => do
      Host.raise
    | some pos => do
      let t6 ← (if (decide (pos.name ≥ 12)) then pure true else
        do
            let t5 ← (do let a ← Host.self? Host.Control.a; let p ← Host.attr a fun h => Host.dictGet h.pending pos.name; pure p.isNone)
            pure t5)
      if t6 then do
        Host.raise
      else do
        let t7 ← Host.self? Host.Control.b
        let t8 ← Host.Endpoint.step t7 (do
            let t9 ← Host.self? Host.Control.b
            let row ← Host.Sql.recovery t9 pos.name
            match row with
            | some row => do
              pure (Sum.inl (Recovered.ack row.1))
            | none => do
              let t11 ← (do let b ← Host.self? Host.Control.b; let m ← Host.Sql.mask b pos.name; pure m.isNone)
              if t11 then do
                Host.raise
              else do
                pure (Sum.inr ())
          )
        match t8 with
        | .inl v => pure v
        | .inr _ => do
          let t12 ← Host.self? Host.Control.a
          Host.Endpoint.step t12 (do
            let t13 ← Host.self? Host.Control.a
            let frames ← Host.Sql.recovery t13 pos.name
            let frames ← Host.need frames
            pure (Recovered.frames frames.1 frames.2)
          )
theorem recoverOp_eq (req : Loose Request) : Host.Controller.recoverPrefix req = Host.Controller.guard req (recoverOp req) := rfl

/-- The body of `recover_prefix`, without `@_guard`. -/
theorem body_ctlRecover (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 3 2) (req : Loose Request) :
    Ends q s.txns (recoverOp req) w (supply s.env)
      (fun x v s' w' => v = recoveredV x ∧ Asked req (serialOf req) ∧ PostC 3 2 c s w s' w') (fun s' w' => PostC 3 2 c s w s' w')
      (call C (d + 6) .Controller_recoverPrefix none y [.obj (.ref c.obj), requestV req] [] s) := by
  refine of_tree Controller_recoverPrefix_same C (d + 5) .Controller_recoverPrefix none rfl y _ _ s ctlRecover_sc
    [n!"self", n!"req"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_recoverPrefix_src, Src.eval, Controller_recoverPrefix_body, h, h1]
  unfold recoverOp
  simp only [tr]
  mcall raw_authorize q C (d + 1) noYield s w h hq f R.below c na nb hc R.pol R.a R.b R.sound req
    (fun k => by have := R.marks k; omega) => fun e => e.mono (by omega) (by omega)
  rintro _ s1 _ w1 m1 q1 ⟨rfl, ha, _, p1⟩
  have R1 := (R.mono (ka := 1 + 2) (kb := 1 + 1) (by omega) (by omega)).after p1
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
  have R2 := (R1.mono (ka := 1 + 1) (kb := 0 + 1) (by omega) (by omega)).after pC
  have p3 := p1.trans pC (ma := 2) (mb := 1) (by omega) (by omega)
  clear pC p2 o2 h2 h3 p1 c1 hp1 t1 m1 q1 R1 mk
  obtain ⟨na2, nb2, c2⟩ := p3.ct
  obtain ⟨n2, hp2⟩ := c2.pc
  have h2 := hp2.obj
  have h3 := c2.cb.cell
  have h4 := c2.ca.cell
  have h5 := c2.ea.obj
  have h6 := c2.eb.obj
  obtain ⟨kvs2, h7, hpend⟩ := c2.ea.pend
  have t2 := p3.grow.txns
  have sv := sv.outstanding
  simp only [strV] at sv
  simp only [report_outstanding]
  generalize ho : outOf (w1.handle w1.ctl.a) z.dev = o at sv ⊢
  clear ho
  rcases o with _ | ⟨os, og, on⟩
  · simp only [optSpotV] at sv
    go
    exact .exc rfl m2 q2 (isExc _ _) .raise (p3.mono (by omega) (by omega))
  simp only [optSpotV, spotV] at sv
  have find := hpend.find on
  simp only [nat] at find
  by_cases big : 12 ≤ on
  · have big' : on ≥ 12 := big
    go
    exact .exc rfl m2 q2 (isExc _ _) .raise (p3.mono (by omega) (by omega))
  have big' : ¬ on ≥ 12 := big
  have fit : on < 9223372036854775808 := by omega
  rcases hg : Host.dictGet (w2.handle w2.ctl.a).pending on with _ | mat
  · rw [hg] at find
    have is_in := containsV_dict h7 find
    simp only [Option.map_none, Option.isSome_none] at is_in
    clear find
    go
    exact .exc rfl m2 q2 (isExc _ _) .raise (p3.mono (by omega) (by omega))
  rw [hg] at find
  have is_in := containsV_dict h7 find
  simp only [Option.map_some, Option.isSome_some] at is_in
  clear find hpend h7
  go
  have b1 := hp2.obj_lt
  have b2 := c2.cb.lt
  rw [← t2]
  piece Done.weaken (Done.onlyAtL (step_with (d := d + 3)
    (K := fun (x : Recovered ⊕ Unit) fl L' _ _ => (match x with | .inl v => fl = .ret (recoveredV v) | .inr _ => fl = .go) ∧
      L' n!"self" = some (.obj (.ref c.obj)) ∧ L' n!"pos" = some (.obj (.inst .StreamPosition [labelV os, nat og, nat on])))
    m2 q2 p3.files c2.eb R2.b (fun k => by have := (R2.marks k).2; omega) ?_ ?_) (Host.Own.stepAt _ (by atside)))
    (fun _ _ _ _ _ k => k) (fun _ _ _ k => p3.trans (k.1.ofB c2 k.2) (ma := 3) (mb := 2) (by omega) (by omega))
  · ev [m2, h2, h3, h6]
  · intro x s3 pass st
    obtain ⟨m3, q3, f3, e3, hx⟩ := st.body p3.files pass
    have k2 := (st.cells _ hp2.obj_lt).trans h2
    have k3 := (st.cells _ c2.cb.lt).trans h3
    skip
    have e0 := e3
    obtain ⟨eo, ec, _, l1, l2, l3, d1, d2, d3⟩ := e3
    have fs := f3.store
    simp only [Host.Sql.recovery, Host.Sql.mask, tr]
    ev [m3, k2, k3, eo, ec]
    have n1 : c.obj ≠ s3.next := by have := st.next; omega
    have n2 : c.cb ≠ s3.next := by have := st.next; omega
    clear p3 hc R R2 c2 hp2 hq h f st h1 h2 h3 h4 h5 h6 is_in t2 hg m2 q2 pass b1 b2
    op e4
    rcases hr : Host.dictGet x.dev.recovery on with _ | ⟨r1, r2⟩
    · go
      tr1 [fs, hx, hr]
      go
      op e5
      tr1 [fs, hx]
      rcases hm : Host.dictGet x.dev.masks on with _ | m0
      · go
        raises .raise, (by posts f3)
      · go
        returns (.pure _), ⟨⟨by posts f3, fun _ _ => ?_⟩, by rfl, by rfl, by rfl⟩
        go
    · go
      tr1 [fs, hx]
      simp only [hr]
      returns (.pure _), ⟨⟨by posts f3, fun _ _ => ?_⟩, by rfl, by rfl, by rfl⟩
      go
  · intro x fl L s3 w3 m3 q3 ⟨⟨p4, _, _, ⟨hf, l1, l2⟩, _, _⟩, o4⟩
    have pC := p4.ofB c2 o4
    have R3 := (R2.mono (ka := 0 + 1) (kb := 1 + 0) (by omega) (by omega)).after pC
    have p5 := p3.trans pC (ma := 2) (mb := 2) (by omega) (by omega)
    clear pC p4 o4 h2 h3 h4 h5 h6 p3 c2 hp2 m2 q2 R2 is_in b1 b2
    rcases x with x | _
    · simp only at hf
      subst hf
      ev []
      exact .ret rfl m3 q3 (.pure _) ⟨rfl, p5.mono (by omega) (by omega)⟩
    simp only at hf
    subst hf
    obtain ⟨na3, nb3, c3⟩ := p5.ct
    obtain ⟨n3, hp3⟩ := c3.pc
    have h2 := hp3.obj
    have h3 := c3.ca.cell
    have h5 := c3.ea.obj
    have t3 := p5.grow.txns
    go
    have n5 := Nat.ne_of_lt hp3.obj_lt
    rw [← t3]
    piece Done.weaken (Done.onlyAtL (step_with (d := d + 3) (K := fun (x : Recovered) fl _ _ _ => fl = .ret (recoveredV x))
      m3 q3 p5.files c3.ea R3.a (fun k => by have := (R3.marks k).1; omega) ?_ ?_) (Host.Own.stepAt _ (by atside)))
      (fun _ _ _ _ _ k => k) (fun _ _ _ k => p5.trans (k.1.ofA c3 k.2) (ma := 3) (mb := 2) (by omega) (by omega))
    · ev [m3, h2, h3, h5, l1]
    · intro x s4 pass st
      obtain ⟨m4, q4, f4, e4, hx⟩ := st.body p5.files pass
      have k2 := (st.cells _ hp3.obj_lt).trans h2
      have k3 := (st.cells _ c3.ca.lt).trans h3
      have e0 := e4
      obtain ⟨eo, ec, _, e1, e2, e3, d1, d2, d3⟩ := e4
      have fs := f4.store
      simp only [Host.Sql.recovery, tr]
      ev [m4, k2, k3, eo, ec, l1, l2]
      have n1 : c.obj ≠ s4.next := by have := st.next; have := hp3.obj_lt; omega
      clear p5 hc R R3 c3 hp3 hq h f st h1 h2 h3 h5 t3 m3 q3 pass n5
      op e5
      rcases hr : Host.dictGet x.dev.recovery on with _ | ⟨r1, r2⟩
      · go
        tr1 [fs, hx]
        simp only [hr, Host.need, tr]
        raises .raise, (by posts f4)
      · go
        tr1 [fs, hx]
        simp only [hr, Host.need, tr]
        returns (.pure _), ⟨⟨by posts f4, fun _ _ => ?_⟩, by rfl⟩
        go
    · intro x fl L s4 w4 m4 q4 ⟨⟨p6, _, _, hf, _, _⟩, o6⟩
      subst hf
      ev []
      exact .ret rfl m4 q4 (.pure _) ⟨rfl, p5.trans (p6.ofA c3 o6) (by omega) (by omega)⟩

theorem raw_ctlRecover (q : Prop) (C : Crypto) (d : Nat) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 3 2) (req : Loose Request) :
    Ends q s.txns (Host.Controller.recoverPrefix req) w (supply s.env)
      (fun x v s' w' => v = recoveredV x ∧ PostC 3 2 c s w s' w') (fun s' w' => PostC 3 2 c s w s' w')
      (callFn (call C (d + 7)) .Controller_recoverPrefix [.obj (.ref c.obj), requestV req] [] s) := by
  rw [recoverOp_eq]
  exact guard_call (d := d + 2) rfl rfl h f hc R fun t m ct Rt =>
    body_ctlRecover q C d noYield t w (m.mode.trans h) (fun x => m.env ▸ hq x) (m.world ▸ f) c na nb ct Rt req

end BCRun
