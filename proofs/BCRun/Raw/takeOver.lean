import BCRun.Rolled
import BCRun.Stay
import BCRun.Raw.live
import BCRun.Raw.parseFrame
import BCRun.Raw.sweep
import BCRun.Raw.handOver
import BCRun.Raw.takeOverBlock
import HostSizes

set_option autoImplicit false

/-! `Endpoint.take_over`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Slot)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

theorem takeOver_self : takeOver_sc.kind n!"self" ≠ .fast := fun h => nomatch (show Kind.cell = .fast from h)
theorem takeOver_cells : takeOver_sc.cell = [n!"self", n!"block"] := rfl

/-- The payload of a frame has the length that `parse_frame` asks for. -/
theorem frame_length {q : Prop} {b x : Bytes} {k n : Nat} {w w1 : World} {u u1 : Supply}
    (h : Runs q (Host.parseFrame b k) w u (.ok (n, x)) w1 u1) : x.length = k := by
  obtain ⟨p, c, h, -⟩ := h
  have h := h [] []
  by_cases long : b.length = 4 + k
  rotate_left
  · have e : Host.parseFrame b k = Host.raise := by
      unfold Host.parseFrame; exact ite_eq_left (by simpa using long)
    rw [e] at h
    exact nomatch congrArg (·.1) h
  by_cases low : Host.number (Host.slice b 0 4) < 8
  · have e : Host.parseFrame b k = Host.raise := by
      unfold Host.parseFrame; exact (ite_eq_right (by simpa using long)).trans (ite_eq_left (by simpa using low))
    rw [e] at h
    exact nomatch congrArg (·.1) h
  have e : Host.parseFrame b k = pure (Host.number (Host.slice b 0 4), b.drop 4) := by
    unfold Host.parseFrame; exact (ite_eq_right (by simpa using long)).trans (ite_eq_right (by simpa using low))
  rw [e] at h
  have h1 := congrArg (·.1) h
  injection h1 with h1
  injection h1 with _ h2
  rw [← h2, List.length_drop, long]
  omega

set_option maxHeartbeats 4000000 in
/-- `self.take_over(ticket, new_store, new_anchor)`: the taker checks the ticket, closes its session and writes the store of the next one. -/
theorem raw_takeOver (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ticket : Bytes) (p : Ref) (ht : s.txns.lookup a.db = none) (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (hl : q → a.loaded = 0) (hm : q → (w.handle r).mark + 6 < 9223372036854775808) (shapes : q → Host.Shapes C)
    (apart : ∀ x o, w.store r = some x → x.dev.record = some o → o.place ≠ r)
    (again : q → ∀ x o, w.store r = some x → x.dev.record = some o → OneFile w o.place)
    (first : q → ∀ x, w.store r = some x → x.dev.record = none → (w.handle r).depth + 1 < (w.handle r).sessionCap →
      RollFits r p w x) :
    Ends q s.txns (Host.Endpoint.takeOver C r ticket p) w (supply s.env)
      (fun x v s' w' => AnswerV s s' x v ∧ PostM 6 r a n s w s' w') (fun s' w' => PostM 6 r a n s w s' w')
      (call C (d + 5) .Endpoint_takeOver none y [.obj (.ref a.obj), bytesV ticket, storeV p, anchorV p] [] s) := by
  refine of_tree_shared Endpoint_takeOver_same C (d+4) .Endpoint_takeOver none rfl y _ _ s takeOver_sc
    [n!"self", n!"ticket", n!"new_store", n!"new_anchor"] false 6 rfl rfl (by rfl) rfl rfl ?_
  parts e
  ev [Endpoint_takeOver_src, Src.eval, Endpoint_takeOver_body, h, e.obj, takeOver_cells]
  here s0 hs0
  have k0 : Rest q (supply s.env) 0 r a n s w s0 w := by subst hs0; exact ⟨h, hq, rfl, by posts f⟩
  have hv0 : s0.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by subst hs0; go
  have ho : s.next ∉ a.own := by simp [Adr.own]; omega
  have hn0 : s.next < s0.next := by subst hs0; go; omega
  have hb0 : s.next + 1 < s0.next := by subst hs0; go; omega
  clear hs0
  proceed k0
  rw [← u2]
  unfold Host.Endpoint.takeOver
  simp only [tr]
  piece step_with (K := fun x fl L s2 w2 => fl = .go ∧ w = w2 ∧ L n!"self" = some (.obj (.ref s.next)) ∧ L n!"new_store" = some (storeV p) ∧
      L n!"new_anchor" = some (anchorV p) ∧ L n!"ticket" = some (bytesV ticket) ∧
      L n!"block" = some (.obj (.ref (s.next + 1))) ∧
      RecOf r w x ∧ ∃ v, L n!"record" = some v ∧ RecAt s.next x v s2)
    m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht) (fun g => by have := hm g; omega) (by go) ?_
  · intro x s1 z st
    obtain ⟨h1, q1, f1, e1, hx⟩ := st.body f2 z
    have hv1 : s1.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by rw [st.cells _ hn0]; exact hv0
    have hn1 := st.next
    clear st
    have fs1 := f1.store
    parts e1
    go
    op e2
    tr1 [fs1, hx]
    go
    have hz : w.store r = some x := (congrFun fs1 r).trans hx
    rcases hr : x.dev.record with _ | o
    · go
      returns (.pure _), ⟨⟨by dsimp only; posts f1, fun _ _ => by go⟩, rfl, rfl, by go, by go, by go, by go, by go, ⟨x, hz, hr⟩, noneV, by go, rfl⟩
    · go
      returns (.pure _), ⟨⟨by dsimp only; posts f1, fun _ _ => by go⟩, rfl, rfl, by go, by go, by go, by go, by go,
        ⟨x, hz, hr⟩, .obj (.ref s1.next), by go, s1.next, rfl, by omega, by go; omega, by go⟩
  clear m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2' fs2 f2
  rintro x fl L s1 w1 h1 q1 ⟨p1, s2, w2, ⟨rfl, hw, a0, a1, a2, a3, a5, hr, v, a4, ha⟩, lt, b1⟩
  subst hw
  have k1 : Rest q (supply s1.env) 1 r a n s w s1 w1 := ⟨h1, q1, rfl, PostM.next p2 e2 p1 (by omega)⟩
  have hv1 : s1.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p1.grow.cells _ hn0 ho).trans hv0
  have hn1 : s.next < s1.next := Nat.lt_of_lt_of_le hn0 p1.grow.next
  have hb1 : s.next + 1 < s1.next := Nat.lt_of_lt_of_le hb0 p1.grow.next
  have own : ∀ i, s.next ≤ i → i ≠ a.obj ∧ i ≠ a.db ∧ i ≠ a.pend := by intro i hi; omega
  have ha1 : RecAt s.next x v s1 := ha.keep lt.next fun i hi hi2 => lt.cells i hi2 (own i hi).1 (own i hi).2.1
  have r1 : OnlyRead r w w1 := (OnlyRead.refl r w).bump b1
  rw [p2.grow.txns]
  clear b1 lt ha p1 h1 q1 e2 p2 ln2 k0 hn0 hv0 hb0
  generalize supply s1.env = u1 at k1 ⊢
  proceed k1
  have ht1 : s1.txns.lookup a.db = none := by rw [p2.grow.txns]; exact ht
  have hj1 : ∀ j, s.next ≤ j → s1.txns.lookup j = none := by rw [p2.grow.txns]; exact hj
  have c1 := config_depth r1.conf
  have c2 := config_sessionCap r1.conf
  ev []
  go
  by_cases h5 : (w.handle r).sessionCap ≤ (w.handle r).depth + 1
  · go
    raises .raise, (by posts f2)
  go
  rw [← u2]
  piece step_with (K := fun x fl L2 s2 w2 => fl = .go ∧ w1 = w2 ∧ L2 = L)
    m2 q2 f2 e2 ht1 (fun g => by have := hm g; have := p2.mark; omega) (by go) ?_
  · intro x s3 z st
    obtain ⟨h3, q3, f3, e3, hx⟩ := st.body f2 z
    have hv3 : s3.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by rw [st.cells _ hn1]; exact hv1
    have hn3 := st.next
    clear st
    have fs3 := f3.store
    parts e3
    go
    op e4
    tr1 [fs3, hx]
    by_cases ho : x.dev.phase = 1
    · go
      returns (.pure _), ⟨⟨by dsimp only; posts f3, fun _ _ => by go⟩, rfl, rfl, rfl⟩
    · go
      raises .raise, (by posts f3)
  rintro _ fl L2 s3 w3 h3 q3 ⟨p3, s2, w2, ⟨rfl, hw, rfl⟩, lt, b3⟩
  have ho1 : s.next ∉ a.own := ho
  have k3 : Rest q (supply s3.env) 2 r a n s w s3 w3 := ⟨h3, q3, rfl, PostM.next p2 e2 p3 (by omega)⟩
  have hv3 : s3.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p3.grow.cells _ hn1 ho).trans hv1
  have hn3 : s.next < s3.next := Nat.lt_of_lt_of_le hn1 p3.grow.next
  have hb3 : s.next + 1 < s3.next := Nat.lt_of_lt_of_le hb1 p3.grow.next
  have ha3 : RecAt s.next x v s3 := ha1.keep p3.grow.next fun i hi hi2 =>
    p3.grow.cells i hi2 (by have := own i hi; simp [Adr.own]; omega)
  subst hw
  have r3 : OnlyRead r w w3 := r1.bump b3
  rw [p2.grow.txns]
  clear lt b3 p3 h3 q3 e2 p2 f2 fs2 ln2 k1 hn1 hb1 hv1 ha1 ht1 hj1 r1 c1 c2 m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
  generalize supply s3.env = u3 at k3 ⊢
  proceed k3
  rcases x with _ | o
  rotate_left
  · obtain ⟨i, rfl, hi, hi2, hc⟩ := ha3
    ev []
    obtain ⟨z, hz, hz2⟩ := hr
    have ap := apart z o hz hz2
    have one := fun g => r3.oneFile f2 ap (again g z o hz hz2)
    obtain ⟨b, nx, doc, pl⟩ := o
    have hc' := hc
    ev [recordCell] at hc
    cases b
    rotate_left
    · go
      raises .raise, (by posts f2)
    go
    callee samePlace_post C (d + 3) _ p2 m2 q2 i _ hc' hi2 p
    rintro _ s4 _ w4 h4 q4 ⟨rfl, hw, p4, g⟩
    subst hw
    have k4 : Rest q (supply s4.env) 2 r a n s w s4 w4 := ⟨h4, q4, rfl, p4⟩
    have hc4 : s4.cell i = some (recordCell ⟨false, nx, doc, pl⟩) := (g.cells i hi2 (by simp)).trans hc'
    have hi4 : i < s4.next := Nat.lt_of_lt_of_le hi2 g.next
    have hv4 : s4.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (g.cells _ hn3 (by simp)).trans hv3
    clear g p4 h4 q4 hc hc' hv3 hn3 hi2 one
    depart
    generalize supply s4.env = u4 at k4 ⊢
    proceed k4
    have one := fun g => r3.oneFile f2 ap (again g z _ hz hz2)
    ev []
    go
    callee raw_epFinish q C (d + 3) _ s4 w4 r a n2 m2 q2 f2 e2 ⟨false, nx, doc, pl⟩ i hi4 hc4 ap one
    rintro _ s5 x w5 h5 q5 ⟨rfl, p5⟩
    have k5 : Rest q (supply s5.env) 2 r a n s w s5 w5 := ⟨h5, q5, rfl, PostM.next p2 e2 p5 (by omega)⟩
    have hc5 : s5.cell i = some (recordCell ⟨false, nx, doc, pl⟩) :=
      (p5.grow.cells i hi4 (by have := own i hi; simp [Adr.own]; omega)).trans hc4
    have hi5 : i < s5.next := Nat.lt_of_lt_of_le hi4 p5.grow.next
    have hv5 : s5.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p5.grow.cells _ (by omega) ho).trans hv4
    clear p5 h5 q5 hc4 hv4 hi4 one
    depart
    generalize supply s5.env = u5 at k5 ⊢
    proceed k5
    ev [recordCell] at hc5
    ev []
    go
    returns (.pure _), ⟨⟨s5.next, _, rfl, by go; rfl, by omega, by go; omega, by go, .inr (by go)⟩, PostM.mono (p2.alloc _) (by omega)⟩
  subst ha3
  simp only [storeV, anchorV] at a1 a2
  ev []
  go
  callee raw_liveSame q C (d + 2) _ s3 w3 r a n2 m2 q2 f2 e2 hl
  rintro _ _ _ _ h1 q1 ⟨rfl, hs, hw⟩
  same hs hw
  clear h1 q1
  go
  have c1 := config_role r3.conf
  rcases hro : (w.handle r).role
  · ev [seedKeysV]
    go
    simp only [show (True = False) = False from by simp, ite_false]
    go
    raises .raise, (by posts f2)
  ev [seedKeysV]
  go
  here s4 hs4
  vars L4 hL
  have ob : s.next + 1 ∉ a.own := by simp [Adr.own]; omega
  have k4 : Rest q u3 2 r a n s w s4 w3 := by
    subst hs4; exact ⟨by go, by calm, by left, p2.setCell _ _ (by omega) ob⟩
  have hv4 : s4.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by subst hs4; go
  have hc4 : s4.cell (s.next + 1) = some (.var (some (nat 1024))) := by subst hs4; go
  have hb4 : s.next + 1 < s4.next := by subst hs4; go
  have a0 : L4 n!"self" = some (.obj (.ref s.next)) := by subst hL; simp only [bc, a0]
  have a1 : L4 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, a1]
  have a2 : L4 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, a2]
  have a3 : L4 n!"ticket" = some (bytesV ticket) := by subst hL; simp only [bc, a3]
  have a4 : L4 n!"count" = some (nat 3) := by subst hL; simp only [bc]
  have a5 : L4 n!"block" = some (.obj (.ref (s.next + 1))) := by subst hL; simp only [bc, a5]
  clear hs4 hL hv3 hn3 hb3 k3
  depart
  proceed k4
  calleeRun raw_parseFrame q C (d + 3) _ s4 w3 m2 q2 ticket 1040
  rintro _ s5 ⟨carrier, payload⟩ w5 h5 q5 ⟨rfl, hs, hw⟩ frame
  same hs hw
  have long := frame_length frame
  clear h5 q5 frame
  go
  refine Done.step (.done rfl) ?_
  obtain ⟨z, hz, hz2⟩ := hr
  have fits := fun g => (first g z hz hz2 (Nat.lt_of_not_le h5)).keep hz r3
  calleeRun raw_paths q C (d + 1) _ s4 w3 r a n2 m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht)
    (fun g => by have := hm g; have := p2.mark; omega) p
    (fun g => by obtain ⟨x, hx, k⟩ := fits g; exact k.free.files f2) (fun g => by obtain ⟨x, hx, k⟩ := fits g; exact k.other)
    (fun g y hy => by
      obtain ⟨x, hx, k⟩ := fits g
      rw [← fs2, hx] at hy; injection hy with hy; subst hy; exact k.fresh)
  rintro _ s5 pp w5 h5 q5 ⟨rfl, hpp, hp, p5⟩ run
  subst hpp
  have k5 : Rest q (supply s5.env) 3 r a n s w s5 w5 := ⟨h5, q5, rfl, PostM.next p2 e2 p5 (by omega)⟩
  have hv5 : s5.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p5.grow.cells _ (by omega) ho).trans hv4
  have hc5 : s5.cell (s.next + 1) = some (.var (some (nat 1024))) := (p5.grow.cells _ hb4 ob).trans hc4
  have hb5 : s.next + 1 < s5.next := Nat.lt_of_lt_of_le hb4 p5.grow.next
  have d5 : Side r w3 w5 := (Side.paths pp).run run (.refl r w3)
  have g5 : config (w5.handle r) = config (w3.handle r) := (SameConf.paths r pp).run run (fun h => nomatch h)
  have fits5 : q → StepFits r pp w5 := fun g => by obtain ⟨x, hx, k⟩ := fits g; exact k.step hx d5 g5
  have c7 := (config_role g5).trans c1
  rw [p2.grow.txns]
  clear p5 h5 q5 run hc4 hv4 hb4 e2 p2 f2 fs2 ln2 k4 m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
  clear fits d5 g5 r3 first again hz hz2 z
  generalize supply s5.env = u5 at k5 ⊢
  proceed k5
  go
  rw [takeOver_def C d y _ s5 s.next m2 (by go)]
  go
  vars L5 hL
  have b0 : L5 n!"self" = some (.obj (.ref s.next)) := by subst hL; simp only [bc, a0]
  have b1 : L5 n!"new_store" = some (.obj (.path (.store pp false))) := by subst hL; simp only [bc]
  have b2 : L5 n!"new_anchor" = some (.obj (.path (.anchor pp false))) := by subst hL; simp only [bc]
  have b3 : L5 n!"block" = some (.obj (.ref (s.next + 1))) := by subst hL; simp only [bc, a5]
  have b4 : L5 n!"carrier" = some (nat carrier) := by subst hL; simp only [bc]
  have b5 : L5 n!"payload" = some (bytesV payload) := by subst hL; simp only [bc]
  have b6 : L5 n!"refused" = some (.obj (.inner .Endpoint_takeOver 0 [.obj (.ref s.next)] [boolV false])) := by subst hL; simp only [bc]
  have b7 : L5 n!"other" = some (strV n!"alice") := by subst hL; simp only [bc]
  have b8 : L5 n!"ticket" = some (bytesV ticket) := by subst hL; simp only [bc, a3]
  have b9 : L5 n!"count" = some (nat 3) := by subst hL; simp only [bc, a4]
  clear hL a0 a1 a2 a3 a4 a5
  rw [← u2]
  piece Done.weaken (try_cleanup
    (K := fun x fl L6 s6 w6 => (x = .inl ⟨.refused, []⟩ ∧ (∃ v, fl = .ret v ∧ AnswerV s5 s6 ⟨.refused, []⟩ v) ∧ PostM 1 r a n2 s5 w5 s6 w6) ∨
      (x = .inr () ∧ fl = .go ∧ L6 n!"self" = some (.obj (.ref s.next)) ∧ PostM 1 r a n2 s5 w5 s6 w6 ∧
        (∃ l t, RecOf r w6 (some ⟨false, l, t, pp⟩)) ∧ (q → w6.store pp = none ∧ w6.anchor pp = none)))
    (E := fun L6 s6 w6 => L6 n!"self" = some (.obj (.ref s.next)) ∧ PostM 1 r a n2 s5 w5 s6 w6)
    (E' := fun _ s6 w6 => PostM 3 r a n2 s5 w5 s6 w6)
    (Done.thenNil (Done.weaken (EndsL.keeps (x := n!"self")
      (evalWith_keeps _ _ takeOver_self _ _ (evalSs_keeps _ _ takeOver_self _ _) _)
      (step_with (K := fun x fl _ s6 w6 => (x = .inl ⟨.refused, []⟩ ∧ ∃ v, fl = .ret v ∧ AnswerV s5 s6 ⟨.refused, []⟩ v) ∨
        (x = .inr () ∧ fl = .go ∧ (∃ l t, RecOf r w6 (some ⟨false, l, t, pp⟩)) ∧ (q → w6.store pp = none ∧ w6.anchor pp = none)))
        m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht) (fun g => by have := hm g; have := p2.mark; omega) (by go) ?_)) ?_ ?_)
      fun _ _ => rfl) ?_ (fun _ _ _ _ _ k => k) (fun _ _ => rfl) ?_)
    (fun _ _ _ _ _ k => k) (fun _ _ _ k => k)
  · -- the block that checks the ticket and writes the new store
    intro x s6 z st
    simp only [← takeOver_tail.eq_1]
    simp only [← takeOver_block.eq_1]
    obtain ⟨h6, q6, f6, e6, hx⟩ := st.body f2 z
    have hv6 : s6.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by rw [st.cells _ (by omega)]; exact hv5
    have hc6 : s6.cell (s.next + 1) = some (.var (some (nat 1024))) := by rw [st.cells _ hb5]; exact hc5
    have hn6 := st.next
    have hj6 : ∀ j, s6.next ≤ j → s6.txns.lookup j = none := by
      intro j hj2
      have h1 : j ≠ a.db := by omega
      rw [st.txns, p2.grow.txns, List.lookup_cons, beq_false_of_ne h1]
      exact hj j (by omega)
    have tail := takeOver_block_run q C d y s6 w5 r a n2 h6 q6 f6 e6 x hx pp hp (c7.trans hro) fits5 shapes hj6
      (fun j hj2 h => by
        have := own j (by omega)
        simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at h
        omega)
      s.next (s.next + 1) (by omega) (by omega) ho ob hv6 hc6 L5 ticket carrier payload long b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
    simp only [tr] at tail
    refine Done.weaken tail ?_ ?_
    · rintro o fl L7 s7 w7 ⟨i7, ⟨rfl, v, rfl, av⟩ | ok⟩
      · exact ⟨i7, .inl ⟨rfl, v, rfl, av.of (by omega)⟩⟩
      · exact ⟨i7, .inr ok⟩
    · exact fun _ _ _ k => k
  · rintro x fl L6 s6 w6 ⟨⟨p6, s7, w7, hK, lt, b⟩, hL⟩
    rcases hK with ⟨rfl, v, rfl, av⟩ | ⟨rfl, rfl, ⟨l, t, hr⟩, hs⟩
    · exact .inl ⟨rfl, ⟨v, rfl, av.later lt fun i hi => ⟨(own i (by omega)).1, (own i (by omega)).2.1⟩⟩, p6⟩
    · refine .inr ⟨rfl, rfl, hL.trans (by go), p6, ⟨l, t, hr.bump b⟩, fun g => ?_⟩
      have := (Side.refl r w7).bump b
      rw [this.store _ hp, this.anchor _ hp]; exact hs g
  · rintro L6 s6 w6 ⟨p6, hL⟩
    exact ⟨hL.trans (by go), p6⟩
  · -- the handler
    rintro v L6 s6 w6 h6 q6 ⟨x, xs, hv, hu⟩ ⟨hL, p6⟩
    subst hv
    have hv6 : s6.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p6.grow.cells _ (by omega) ho).trans hv5
    have ht6 : s6.txns.lookup a.db = none := by rw [p6.grow.txns, p2.grow.txns]; exact ht
    onward p6, e6 f6 fs6
    simp only [tr]
    ev [h6, hu, hL, hv6, e6.obj, e6.conn]
    calleeL raw_sweep q C (d + 1) _ s6 w6 r a _ h6 q6 f6 e6 ht6 (fun g => by have := hm g; have := p2.mark; have := p6.mark; omega)
    rintro _ s7 _ w7 h7 q7 ⟨rfl, p7⟩ _
    ev [h7, hu]
    exact Ends.exc rfl h7 q7 ⟨x, xs, rfl, hu⟩ .raise (PostM.next p6 e6 p7 (by omega))
  · intro v L6 s6 h6
    ev [h6]
    exact ⟨_, _, rfl⟩
  intro x fl L6 s6 w6 h6 q6 hx
  rcases hx with ⟨rfl, ⟨v, rfl, av⟩, p6⟩ | ⟨rfl, rfl, a0, p6, ⟨l, t, hr⟩, hs⟩
  · go
    returns (.pure _), ⟨Reports.of av (by omega), PostM.next p2 e2 p6 (by omega)⟩
  have k6 : Rest q (supply s6.env) 4 r a n s w s6 w6 := ⟨h6, q6, rfl, PostM.next p2 e2 p6 (by omega)⟩
  have hv6 : s6.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p6.grow.cells _ (by omega) ho).trans hv5
  have hn6 : s.next < s6.next := Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hb5) p6.grow.next
  rw [p2.grow.txns]
  clear p6 h6 q6 hv5 hc5 hb5 e2 p2 f2 fs2 ln2 k5 m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
  clear fits5 c7 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  generalize supply s6.env = u6 at k6 ⊢
  proceed k6
  go
  here s7 hs7
  there w7 hw7
  have k7 : Rest q u6 4 r a n s w s7 w7 := by
    subst hs7 hw7
    refine ⟨m2, q2, u2, PostM.next (c2 := 0) p2 e2 ?_ (by omega)⟩
    obtain ⟨kvs, ep, hp⟩ := e2.pend
    marks e2, n2, ⟨rfl, f2.anchor, f2.staged, f2.stagedAnchor, f2.policy, f2.site⟩, hp
  have hv7 : s7.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by subst hs7; have := own s.next (Nat.le_refl _); go
  have hn7 : s.next < s7.next := by subst hs7; go
  have hr7 : RecOf r w7 (some ⟨false, l, t, pp⟩) := by subst hw7; rw [← fs2]; exact hr
  have ha7 : q → w7.store pp = none ∧ w7.anchor pp = none := by subst hw7; rw [← fs2]; exact hs
  clear hs7 hw7 hv6 hn6 hr hs
  depart
  clear k6
  proceed k7
  rw [← u2]
  piece step_with (K := fun x fl L' s2 w2 => fl = .go ∧ w7 = w2 ∧ L' n!"self" = some (.obj (.ref s.next)) ∧
      x = some ⟨false, l, t, pp⟩ ∧ ∃ v, L' n!"record" = some v ∧ RecAt s.next x v s2)
    m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht) (fun g => by have := hm g; have := p2.mark; omega) (by go) ?_
  · intro x s1 z st
    obtain ⟨h1, q1, f1, e1, hx⟩ := st.body f2 z
    have hv1 : s1.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by rw [st.cells _ hn7]; exact hv7
    have hn1 := st.next
    clear st
    have fs1 := f1.store
    parts e1
    go
    op e2
    tr1 [fs1, hx]
    go
    obtain ⟨z7, hz7, hr7⟩ := hr7
    rw [fs1, hx] at hz7
    injection hz7 with hz7
    subst hz7
    ev [hr7]
    returns (.pure _), ⟨⟨by dsimp only; posts f1, fun _ _ => by go⟩, rfl, rfl, by go, by go, .obj (.ref s1.next), by go,
      s1.next, rfl, by omega, by go; omega, by go⟩
  rintro x fl L8 s8 w8 h8 q8 ⟨p8, s9, w9, ⟨rfl, hw, a0, rfl, v, a1, ha⟩, lt, b8⟩
  subst hw
  have k8 : Rest q (supply s8.env) 5 r a n s w s8 w8 := ⟨h8, q8, rfl, PostM.next p2 e2 p8 (by omega)⟩
  have hv8 : s8.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p8.grow.cells _ hn7 ho).trans hv7
  obtain ⟨i, rfl, hi, hi2, hc⟩ := ha
  have hc8 := (lt.cells i hi2 (own i hi).1 (own i hi).2.1).trans hc
  have hi8 : i < s8.next := Nat.lt_of_lt_of_le hi2 lt.next
  have ha8 : q → w8.store pp = none ∧ w8.anchor pp = none := fun g => by
    have k := (Side.refl r w7).bump b8
    rw [k.store _ hp, k.anchor _ hp]; exact ha7 g
  rw [p2.grow.txns]
  clear p8 h8 q8 hv7 hn7 hr7 ha7 lt b8 hc hi2 e2 p2 f2 fs2 ln2 k7 m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
  generalize supply s8.env = u8 at k8 ⊢
  proceed k8
  simp only [Host.need, tr]
  ev []
  go
  callee raw_epFinish q C (d + 3) _ s8 w8 r a n2 m2 q2 f2 e2 ⟨false, l, t, pp⟩ i hi8 hc8 hp fun g =>
    ⟨.inr (.inl (by rw [← f2.anchor]; exact (ha8 g).2)), .inr (.inl (by rw [← f2.store]; exact (ha8 g).1))⟩
  rintro _ s10 x w10 h10 q10 ⟨rfl, p10⟩
  have k10 : Rest q (supply s10.env) 5 r a n s w s10 w10 := ⟨h10, q10, rfl, PostM.next p2 e2 p10 (by omega)⟩
  have hc10 : s10.cell i = some (recordCell ⟨false, l, t, pp⟩) :=
    (p10.grow.cells i hi8 (by have := own i hi; simp [Adr.own]; omega)).trans hc8
  have hi10 : i < s10.next := Nat.lt_of_lt_of_le hi8 p10.grow.next
  have hv10 : s10.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p10.grow.cells _ (by omega) ho).trans hv8
  clear p10 h10 q10 hc8 hv8 hi8 ha8
  depart
  generalize supply s10.env = u10 at k10 ⊢
  proceed k10
  ev [recordCell] at hc10
  ev []
  go
  returns (.pure _), ⟨⟨s10.next, _, rfl, by go; rfl, by omega, by go; omega, by go, .inr (by go)⟩, PostM.mono (p2.alloc _) (by omega)⟩
end BCRun
