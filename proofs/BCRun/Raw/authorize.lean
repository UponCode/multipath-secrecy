import BCRun.Raw.witness
import BCRun.Raw.floor
import BCRun.Raw.identities
import BCRun.StatusUse
import BCRun.Args

set_option autoImplicit false

/-! `controller.Controller._authorize`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref SiteRow Loose Request serialOf)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def authorize_sc : Scope :=
  ⟨[n!"self", n!"req", n!"pair", n!"client", n!"purpose", n!"epoch", n!"serial", n!"revoked", n!"label", n!"left", n!"right"],
    [], [], Controller_authorize_around.imports⟩

/-- `type(x) is not str for x in (req.client, req.purpose, req.pair)` -/
def authorize_gen (C : Crypto) (k : Nat) (a b c : Loose Nat) (s : St) :
    GenOf C .Controller_authorize 0 [] k s [looseV namedV a, looseV namedV b, looseV siteV c] (fun v => boolV (notStr v)) where
  tgt := .name n!"x"
  itr := .tuple (.cons (.attr (.name n!"req") n!"client") (.cons (.attr (.name n!"req") n!"purpose")
    (.cons (.attr (.name n!"req") n!"pair") .nil)))
  elt := Controller_authorize_0_elt
  cx := Controller_authorize_0_around
  c := Controller_authorize_0_code
  same := Controller_authorize_0_same
  code := rfl
  sc := ⟨[dot0, n!"x"], [], [n!"self", n!"req", n!"pair", n!"client", n!"purpose", n!"epoch", n!"serial", n!"revoked",
    n!"label", n!"left", n!"right"], Controller_authorize_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run _ v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"x" (some v), ha.set _, by simp only [bc], ?_⟩
    have k : decide (clsOf t v = .str) = !notStr v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact clsOf_text _ _ _
    simp only [bc, Controller_authorize_0_elt, ht, k, Bool.not_not]

/-- `_authorize`: the serial of the request is reserved after the registry and both endpoints have agreed. -/
theorem raw_authorize (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb) (ht : s.txns.lookup c.pol = none)
    (ta : s.txns.lookup c.a.db = none) (tb : s.txns.lookup c.b.db = none) (hs : q → Sound w) (req : Loose Request)
    (hm : q → (w.handle w.ctl.a).mark + 1 < 9223372036854775808 ∧ (w.handle w.ctl.b).mark + 1 < 9223372036854775808) :
    Ends q s.txns (Host.Controller.authorize req) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Asked req (serialOf req) ∧ (Kept w.ctl.a w w' ∧ Kept w.ctl.b w w') ∧ PostC 1 1 c s w s' w') (fun s' w' => PostC 1 1 c s w s' w')
      (call C (d + 4) .Controller_authorize none y [.obj (.ref c.obj), requestV req] [] s) := by
  refine of_tree Controller_authorize_same C (d + 3) .Controller_authorize none rfl y _ _ s authorize_sc
    [n!"self", n!"req"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_authorize_src, Src.eval, Controller_authorize_body, Controller_authorize_0_gens, h, h1]
  simp only [Host.Controller.authorize, tr]
  splits
  · exact .exc (by left) h hq (isExc _ _) .raise (PostC.refl hc f)
  piece policy_with (c := c) (Q := fun s s2 w2 => PostC 1 1 c s w s2 w2)
    (R := fun _ fl _ w2 => fl = .go ∧ Asked req (serialOf req) ∧ Kept w.ctl.a w w2 ∧ Kept w.ctl.b w w2)
    (PostC.keeps 1 1 c w) h hq f hp ht (fun e l _ f => .refl (hc.same (s' := (s.setEnv e).setTxns l) rfl fun _ => rfl) f) (by ev [h, h1]) ?_
  · intro s1 m1 q1 u1 wo hp1 tx nx cells
    have hc1 : Ct s1 w c na nb := hc.same nx cells
    have h2 := hp1.obj
    have h3 := hp1.conn
    have l1 := hp1.obj_lt
    have l2 := hp1.pol_lt
    have l3 := hp1.ne
    have l4 := hp1.ne.symm
    have f1 : Files s1.world w := by rw [wo]; exact f
    have fp := f1.policy
    clear u1 wo cells hp
    ev [m1, h2, h3]
    dop e1 with exact (by paper f1 : PostP c s1 w _ w).postC hc1 |>.mono (by omega) (by omega)
    rcases hz : s1.world.policy with _ | z
    · go
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) (.bind_raised (.fails (by simp [fp, hz])))
        ((by paper f1 : PostP c s1 w _ w).postC hc1 |>.mono (by omega) (by omega))
    have wz : w.policy = some z := fp.trans hz
    refine Done.stepL (.done (by simp only [wz, Option.map_some]; rfl)) ?_
    have stay : ∀ {s2 : St}, PostP c s1 w s2 w → PostC 1 1 c s1 w s2 w := fun p => (p.postC hc1).mono (by omega) (by omega)
    have bt : bit true = .lit (.int 1) := rfl
    have bf : bit false = .lit (.int 0) := rfl
    cases hrv : z.revoked
    rotate_left
    · go
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
    by_cases k1 : w.ctl.pair = z.pair
    rotate_left
    · go
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
    by_cases k2 : w.ctl.depth = z.epoch
    rotate_left
    · go
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
    rcases req with ⟨rp, rc, ru, re, rs⟩ | _
    rotate_left
    · rw [requestV_other]
      go
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
    rw [requestV_val]
    by_cases good : (⟨rp, rc, ru, re, rs⟩ : Request) = ⟨.val z.pair, .val z.client, .val z.purpose, .val (z.epoch : Int),
        .val ((z.serial + 1 : Nat) : Int)⟩ ∧ z.serial + 1 < 9223372036854775808
    rotate_left
    · -- another request, or its serial does not fit into the column
      have hbad : (Loose.val (⟨rp, rc, ru, re, rs⟩ : Request)).bad = false := rfl
      have cnd : ¬ serialOf (.val ⟨rp, rc, ru, re, rs⟩) < 9223372036854775808 ∨
          (Loose.val (⟨rp, rc, ru, re, rs⟩ : Request)).is
            ⟨.val z.pair, .val z.client, .val z.purpose, .val (z.epoch : Int), .val ((z.serial + 1 : Nat) : Int)⟩ = false := by
        by_cases e : (⟨rp, rc, ru, re, rs⟩ : Request) = ⟨.val z.pair, .val z.client, .val z.purpose, .val (z.epoch : Int),
            .val ((z.serial + 1 : Nat) : Int)⟩
        · refine .inl fun k => good ⟨e, ?_⟩
          rw [e] at k; exact k
        · exact .inr (by unfold Loose.is; simpa using e)
      have se : Host.Loose.bad (.val (⟨rp, rc, ru, re, rs⟩ : Request)) = false := rfl
      rcases re with e | _
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      have te := fun t : St => clsOf_int t e
      rcases rs with i | _
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      rcases i with i | i
      rotate_left
      · have i0 : ¬ ((0 : Nat) : Int) < Int.negSucc i := by omega
        go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      have ti := fun t : St => clsOf_int t (.ofNat i)
      by_cases i0 : 0 < i
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      by_cases i1 : i < 9223372036854775808
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      go
      search authorize_gen C _ rc ru rp _, notStr
      rcases rc with rc | _
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      rcases ru with ru | _
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      rcases rp with rp | _
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      go
      by_cases j1 : rp = z.pair
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      by_cases j2 : rc = z.client
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      by_cases j3 : ru = z.purpose
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      by_cases j4 : e = (z.epoch : Int)
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      by_cases j5 : i = z.serial + 1
      rotate_left
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (stay (by paper f1))
      exact absurd ⟨by rw [j1, j2, j3, j4, j5]; rfl, by omega⟩ good
    obtain ⟨good, small⟩ := good
    cases good
    have se : Host.Loose.bad (.val (⟨.val z.pair, .val z.client, .val z.purpose, .val (z.epoch : Int),
      .val ((z.serial + 1 : Nat) : Int)⟩ : Request)) = false := rfl
    have si : Host.Loose.is (.val (⟨.val z.pair, .val z.client, .val z.purpose, .val (z.epoch : Int),
      .val ((z.serial + 1 : Nat) : Int)⟩ : Request)) ⟨.val z.pair, .val z.client, .val z.purpose, .val (z.epoch : Int),
      .val ((z.serial + 1 : Nat) : Int)⟩ = true := by unfold Loose.is; simp
    have so : serialOf (.val (⟨.val z.pair, .val z.client, .val z.purpose, .val (z.epoch : Int),
      .val ((z.serial + 1 : Nat) : Int)⟩ : Request)) = z.serial + 1 := rfl
    have asked : Asked (.val (⟨.val z.pair, .val z.client, .val z.purpose, .val (z.epoch : Int),
      .val ((z.serial + 1 : Nat) : Int)⟩ : Request)) (z.serial + 1) := ⟨⟨_, _, _, _, rfl⟩, small⟩
    have pos : 0 < z.serial + 1 := Nat.succ_pos _
    go
    search authorize_gen C _ (.val z.client) (.val z.purpose) (.val z.pair) _, notStr
    go
    have hl1 : ∀ t ∈ s1.txns, t.1 < s1.next := by
      rw [tx, nx]; intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hc.below _ (by simp [CAdr.own])
      · exact hl t ht
    have ab := (CAdr.apart hc.apart)
    have ta1 : s1.txns.lookup c.a.db = none := by
      rw [tx]; exact no_txn_cons (ab.1 c.a.db (by simp [Adr.own])).2.1 ta
    have tb1 : s1.txns.lookup c.b.db = none := by
      rw [tx]; exact no_txn_cons (ab.2 c.b.db (by simp [Adr.own])).2.1 tb
    rw [← tx]
    clear tx
    clear hrv
    -- `_identities`
    at_call s2 e2 w2 e3
    subst e3
    have p2 : PostC 0 0 c s1 w s2 w := by
      rw [← e2]; clear e2
      exact (by paper f1 : PostP c s1 w _ w).postC hc1
    have m2 : s2.mode = .live := by rw [← e2]; exact m1
    have q2 : q → Quiet s2.env := by rw [← e2]; calm
    have u2 : supply s1.env = supply s2.env := by rw [← e2]; clear e2; left
    have t2 := p2.grow.txns
    clear nx
    clear e2
    obtain ⟨na2, nb2, c2⟩ := p2.ct
    lcall raw_identities q C (d + 2) noYield s2 w m2 q2 w.ctl.a w.ctl.b c.a c.b c.ca c.cb na2 nb2 c2.ca c2.cb c2.ea c2.eb
      z.label z.epoch => fun e => (p2.trans (e.postC c2 p2.files) (Nat.le_refl _) (Nat.le_refl _)).mono (by omega) (by omega)
    rintro _ s3 ⟨x1, x2⟩ w3 m3 q3 ⟨rfl, hm3⟩
    have p3 := p2.trans (hm3.postC c2 p2.files) (Nat.le_refl _) (Nat.le_refl _)
    rw [hm3.world] at p3 ⊢
    clear hm3 p2 c2 m2 q2 u2 t2
    obtain ⟨na3, nb3, c3⟩ := p3.ct
    obtain ⟨n3, hp3⟩ := c3.pc
    have t3 := p3.grow.txns
    have h5 := hp3.obj
    by_cases j1 : x1 = z.left
    rotate_left
    · have j2 : ¬ (x1, x2) = (z.left, z.right) := fun e => j1 (Prod.mk.inj e).1
      go
      exact Ends.exc (by left) m3 (by calm) (isExc _ _) .raise (p3.mono (by omega) (by omega))
    subst j1
    by_cases j2 : x2 = z.right
    rotate_left
    · have j3 : ¬ (z.left, x2) = (z.left, z.right) := fun e => j2 (Prod.mk.inj e).2
      go
      exact Ends.exc (by left) m3 (by calm) (isExc _ _) .raise (p3.mono (by omega) (by omega))
    subst j2
    go
    clear h2 h3 l1 l2 l3 l4 c3
    -- `_floor`
    lcall raw_floor q C (d + 1) noYield s3 w m3 q3 p3.files c.obj c.pol _ _ hp3.desk
      (fun x y k => ((hs x).1 y k).1) => fun e => (p3.trans (e.postC p3.ct.choose_spec.choose_spec p3.files)
        (Nat.le_refl _) (Nat.le_refl _)).mono (by omega) (by omega)
    rintro _ s4 _ w4 m4 q4 ⟨rfl, ⟨z', hz', rfl⟩, hm4⟩
    obtain rfl : z' = z := Option.some.inj (hz'.symm.trans wz)
    have p4 := p3.trans (hm4.postC p3.ct.choose_spec.choose_spec p3.files) (Nat.le_refl _) (Nat.le_refl _)
    rw [hm4.world] at p4 ⊢
    clear hm4 hz' p3 hp3 h5 m3 q3 t3
    obtain ⟨na4, nb4, c4⟩ := p4.ct
    obtain ⟨n4, hp4⟩ := c4.pc
    have t4 := p4.grow.txns
    have h5 := hp4.obj
    go
    -- `site_ledger.witness`
    have wit := raw_witness q C (d + 1) noYield s4 w m4 q4 p4.files
      (by rw [t4]; exact fun t k => Nat.lt_of_lt_of_le (hl1 t k) p4.grow.next)
      z'.pair z'.epoch z'.serial z'.sender z'.receiver w.ctl.owner 0 false false
      false [w.ctl.stamp] [namedV w.ctl.stamp] (fun x => memV_names false x [w.ctl.stamp]) [] none
      (fun _ x => by cases x) (fun k => (hs k).2)
    simp only [ownerV_ne hp4.owner, ownerV_zero, List.map_nil, optLabel, nat, siteV, namedV, boolV, noneV] at wit
    lcall wit => fun e => (p4.trans (e.postC c4) (Nat.le_refl _) (Nat.le_refl _)).mono (by omega) (by omega)
    rintro _ s5 _ w5 m5 q5 ⟨_, pS⟩
    have p5 := p4.trans (pS.postC c4) (Nat.le_refl _) (Nat.le_refl _)
    have hz5 : w5.policy = some z' := by rw [pS.only]; exact wz
    have ka5 : Marked w.ctl.a w w5 := .same (by rw [pS.only]) (by rw [pS.only])
    have st5 : w5.store = w.store := by rw [pS.only]
    have kb5 : Marked w.ctl.b w w5 := .same (by rw [pS.only]) (by rw [pS.only])
    clear wit pS p4 c4 hp4 h5 m4 q4 t4
    obtain ⟨na5, nb5, c5⟩ := p5.ct
    obtain ⟨n5, hp5⟩ := c5.pc
    have t5 := p5.grow.txns
    have h5 := hp5.obj
    have hma : (w5.handle w5.ctl.a).mark ≤ (w.handle w.ctl.a).mark := by
      rw [show w5.ctl.a = w.ctl.a by rw [p5.same]]; exact p5.marks.1
    have hmb : (w5.handle w5.ctl.b).mark ≤ (w.handle w.ctl.b).mark := by
      rw [show w5.ctl.b = w.ctl.b by rw [p5.same]]; exact p5.marks.2
    have h7 := c5.ca.cell
    go
    -- `self._a.status()`
    lcall (raw_status q C d noYield s5 w5 w5.ctl.a c.a na5 c.ca m5 q5 p5.files c5.ea c5.ca (by rw [t5]; exact ta1)
      (fun k => by have := (hm k).1; omega)).onlyAt (Host.Own.status _) =>
        fun e => (p5.trans (e.1.ofA c5 e.2) (Nat.le_refl _) (Nat.le_refl _)).mono (by omega) (by omega)
    rintro _ s6 _ w6 m6 q6 ⟨⟨⟨zA, _, _, hzA, -⟩, mkA, pA⟩, oA⟩
    have p6 := p5.trans (pA.ofA c5 oA) (Nat.le_refl _) (Nat.le_refl _)
    have hz6 : w6.policy = some z' := oA.policy.trans hz5
    have hb6 : (w6.handle w6.ctl.b).mark ≤ (w.handle w.ctl.b).mark := by
      rw [pA.ctl, pA.others _ c5.refs.symm]; exact hmb
    have ea : w5.ctl.a = w.ctl.a := by rw [p5.same]
    have eb : w5.ctl.b = w.ctl.b := by rw [p5.same]
    have ka6 : Kept w.ctl.a w w6 := ⟨ka5.trans (ea ▸ mkA), zA, by rw [← st5, ← ea]; exact hzA⟩
    have sb6 : w6.store w.ctl.b = w.store w.ctl.b := by
      rw [← eb, oA.store _ c5.refs.symm, st5]
    have kb6 : Marked w.ctl.b w w6 := kb5.trans (.same (by rw [← eb]; exact oA.store _ c5.refs.symm)
      (by rw [← eb]; exact pA.others _ c5.refs.symm))
    clear ea eb mkA oA pA p5 c5 hp5 h5 h7 m5 q5 t5 hz5 hma hmb ka5 kb5 st5 hzA
    obtain ⟨na6, nb6, c6⟩ := p6.ct
    obtain ⟨n6, hp6⟩ := c6.pc
    have t6 := p6.grow.txns
    have h5 := hp6.obj
    have h7 := c6.cb.cell
    go
    -- `self._b.status()`
    lcall (raw_status q C d noYield s6 w6 w6.ctl.b c.b nb6 c.cb m6 q6 p6.files c6.eb c6.cb (by rw [t6]; exact tb1)
      (fun k => by have := (hm k).2; omega)).onlyAt (Host.Own.status _) =>
        fun e => (p6.trans (e.1.ofB c6 e.2) (Nat.le_refl _) (Nat.le_refl _)).mono (by omega) (by omega)
    rintro _ s7 _ w7 m7 q7 ⟨⟨⟨zB, _, _, hzB, -⟩, mkB, pB⟩, oB⟩
    have p7 := (p6.trans (pB.ofB c6 oB) (Nat.le_refl _) (Nat.le_refl _)).mono (ma := 1) (mb := 1) (by omega) (by omega)
    have hz7 : w7.policy = some z' := oB.policy.trans hz6
    have ea : w6.ctl.a = w.ctl.a := by rw [p6.same]
    have eb : w6.ctl.b = w.ctl.b := by rw [p6.same]
    have kb7 : Kept w.ctl.b w w7 := ⟨kb6.trans (eb ▸ mkB), zB, by rw [← sb6, ← eb]; exact hzB⟩
    have ka7 : Kept w.ctl.a w w7 := ⟨ka6.marked.trans (.same (by rw [← ea]; exact oB.store _ c6.refs)
      (by rw [← ea]; exact pB.others _ c6.refs)), ka6.there⟩
    clear ea eb mkB oB pB p6 c6 hp6 h5 h7 m6 q6 t6 hz6 hb6 ka6 kb6 sb6 hzB
    obtain ⟨na7, nb7, c7⟩ := p7.ct
    obtain ⟨n7, hp7⟩ := c7.pc
    have t7 := p7.grow.txns
    have h5 := hp7.obj
    have h6 := hp7.conn
    have l1 := hp7.obj_lt
    have l2 := hp7.pol_lt
    have l3 := hp7.ne
    have l4 := hp7.ne.symm
    have f7 := p7.files
    have hz8 : s7.world.policy = some z' := f7.policy.symm.trans hz7
    go
    dop e8 with exact p7.trans ((by paper f7 : PostP c s7 w7 _ w7).postC c7) (Nat.le_refl _) (Nat.le_refl _)
    have p8 : ∀ {s8 : St} {w8 : World}, PostP c s7 w7 s8 w8 → PostC 1 1 c s1 w s8 w8 := fun p =>
      p7.trans (p.postC c7) (Nat.le_refl _) (Nat.le_refl _)
    exact Ends.ret (by left) m7 (by calm) (.bind (.done (by simp only [hz7, Option.map_some]; rfl)) (.pure _))
      ⟨p8 (by paper f7.setPolicy _ with fun x => ⟨fun y e => by cases e; exact x.1 z' hz7, x.2⟩), rfl, by exact ⟨ka7.marked.trans (.same rfl rfl), ka7.there⟩,
        by exact ⟨kb7.marked.trans (.same rfl rfl), kb7.there⟩⟩
  · rintro _ fl L1 s1 w1 m1 q1 ⟨p1, rfl, ha, hk⟩
    go
    exact .ret rfl m1 q1 (.pure _) ⟨rfl, hk, p1⟩

end BCRun
