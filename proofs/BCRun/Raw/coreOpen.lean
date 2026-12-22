import BCRun.Opened
import BCRun.Answers
import BCRun.Loop
import BCRun.Mark
import BCRun.Raw.sessionLimits

set_option autoImplicit false

/-! `Core.__init__`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def coreOpen_sc : Scope :=
  ⟨[n!"self", n!"store", n!"anchor", n!"minimum", n!"ep", n!"limits"], [], [], Core_open_around.imports⟩

/-- The object of the endpoint is newer than `s`. -/
def Since (s : St) (a : Adr) : Prop := s.next ≤ a.obj

/-- `Core(store, anchor, minimum=..)`: the constructor, called with the new object in the cell `c`. `k` bounds how often
`Endpoint.__init__` moves the change count. The conditions under `q` are the tests that Python makes and the translation
leaves to the surroundings: a label from 1 to 2^64 - 1 and
both limits from 1 to 2^63 - 1. After a value `loaded` is 0 in any surroundings, because the constructor refuses every other
count. -/
theorem raw_coreOpenFull (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (c minimum k : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (o : s.cell c = some (.inst .Core [])) (hc : c < s.next)
    (ht : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (hm : q → ∀ z, w.store r = some z → z.mark + k + 1 < 9223372036854775808)
    (hz : q → ∀ z, w.store r = some z → (z.dev.label ≠ 0 ∧ z.dev.label < 18446744073709551616) ∧ (1 ≤ z.dev.checkCap ∧ z.dev.checkCap ≤ 9223372036854775807) ∧
      1 ≤ z.dev.answerCap ∧ z.dev.answerCap ≤ 9223372036854775807)
    (h_open : ∀ (y : Yield) (s1 : St) (i : Nat), s1.mode = .live → (q → Quiet s1.env) → Files s1.world w →
      s1.cell i = some (.inst .Store []) → i < s1.next → (∀ j, s1.next ≤ j → s1.txns.lookup j = none) →
      Ends q s1.txns (Host.Endpoint.open r minimum) w (supply s1.env)
        (fun _ v s' w' => v = noneV ∧ Opening r i s1 w s' w' ∧ ∃ a n, a.obj = i ∧ IsOpen q r k s1 w s' w' a n)
        (fun s' w' => Opening r i s1 w s' w')
        (call C (d + 4) .Endpoint_open none y [.obj (.ref i), storeV r, anchorV r, nat minimum] [] s1)) :
    Ends q s.txns (Host.Core.open r minimum) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Opening r c s w s' w' ∧ ∃ a n, Co s' c a ∧ IsOpen q r (k + 1) s w s' w' a n ∧
        Since s a ∧ a.loaded = 0)
      (fun s' w' => Opening r c s w s' w')
      (call C (d + 5) .Core_open none y [.obj (.ref c), storeV r, anchorV r, nat minimum] [] s) := by
  refine of_tree Core_open_same C (d + 4) .Core_open none rfl y _ _ s coreOpen_sc
    [n!"self", n!"store", n!"anchor", n!"minimum"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [Core_open_src, Src.eval, Core_open_body, Core_open_0_gens, h, o, storeV, anchorV]
  simp only [Host.Core.open, tr]
  have cn : c ≠ s.next := Nat.ne_of_lt hc
  callee (h_open noYield (s.alloc (.inst .Store [])) s.next h hq f (cell_new _ _) (Nat.lt_succ_self _)
    (fun j hj => ht j (Nat.le_of_succ_le hj))).imp (E' := Opening r c s w) (fun _ _ _ _ k => k) fun _ _ g => g.inner
  intro v s1 _ w1 h1 q1 ⟨hv, og, a, n, ha, op⟩
  subst v
  have oc : s1.cell c = some (.inst .Core []) := by
    rw [og.grow.cells c (Nat.lt_succ_of_lt hc) (by simp; exact cn)]
    simp only [bc, cn, o]
  rw [← ha]
  go
  have own : c ∉ a.own := by
    have d1 : s.next + 1 ≤ a.db := op.db
    have d2 : s.next + 1 ≤ a.pend := op.pend
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega
  have la : s1.txns.lookup a.db = none := by
    rw [og.grow.txns]; exact ht _ (Nat.le_of_succ_le op.db)
  here s2 hs2
  have h2 : s2.mode = .live := by rw [← hs2]; exact h1
  have q2 : q → Quiet s2.env := by rw [← hs2]; exact q1
  have u2 : supply s1.env = supply s2.env := by rw [← hs2]; rfl
  have t2 : s2.txns = s.txns := by rw [← hs2]; exact og.grow.txns
  have la : s2.txns.lookup a.db = none := by rw [← hs2]; exact la
  have x2 : s2.next = s1.next := by rw [← hs2]; rfl
  have o2 : Opening r c s w s2 w1 := by rw [← hs2]; exact og.inner.set _
  have e2 : Ep s2 w1 r a n := by rw [← hs2]; exact op.ep.setCell own _
  have f2 := o2.files
  have oc2 : s2.cell c = some (.inst .Core (coreFields a)) := by rw [← hs2, coreFields, ha]; exact cell_same _ _ _
  clear hs2 oc
  rw [u2, ← t2]
  obtain ⟨z, z', hz1, hz2, hd, hr, hcf, hmk⟩ := op.store
  have lo := op.loaded
  have d1 : s.next + 1 ≤ a.db := op.db
  have d2 : s.next + 1 ≤ a.pend := op.pend
  have above : ∀ i ∈ a.own, s.next ≤ i := fun i hi => by
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  have x1 : s.next + 1 ≤ s1.next := og.grow.next
  have hlab := configOf_label hcf
  have ha := ha.symm
  piece Done.weaken (try_cleanup (K := fun _ fl _ s3 w3 => fl = .go ∧ PostM 1 r a n s2 w1 s3 w3 ∧ Marked r w1 w3 ∧ a.loaded = 0)
    (E := fun L s3 w3 => L n!"ep" = some (.obj (.ref a.obj)) ∧ PostM 1 r a n s2 w1 s3 w3)
    (K' := fun _ fl _ s3 w3 => fl = .go ∧ PostM 1 r a n s2 w1 s3 w3 ∧ Marked r w1 w3 ∧ a.loaded = 0) (E' := fun _ s3 w3 => Opening r c s w s3 w3) ?_ ?_
    (fun _ _ _ _ _ k => k) (fun _ _ => rfl) ?_) (fun _ _ _ _ _ k => k) (fun _ _ _ k => k)
  · -- the tests
    have eo2 := e2.obj
    have eo1 := op.ep.obj
    rw [ha]
    ev [h2, eo1, eo2]
    have none : PostM 1 r a n s2 w1 s2 w1 := .refl f2 e2
    have hL : ((bindAll [n!"self", n!"store", n!"anchor", n!"minimum"] [.obj (.ref c), .obj (.path (.store r false)),
        .obj (.path (.anchor r false)), .lit (.int minimum)]).set n!"ep" (some (.obj (.ref a.obj)) : Option V)) n!"ep" =
          some (.obj (.ref a.obj)) := rfl
    by_cases h5 : a.loaded = 0
    rotate_left
    · ev [h2, h5]
      raises (.bind_raised (.refused fun x => h5 (lo x))), ⟨hL, none⟩
    ev [h2, eo2, h5]
    by_cases h6 : (w1.handle r).label < 18446744073709551616
    rotate_left
    · ev [h2, h6]
      raises (.bind_raised (.refused fun x => h6 (by rw [hlab]; exact (hz x z hz1).1.2))), ⟨hL, none⟩
    ev [h2, eo2, h6]
    by_cases h7 : labelBytes (w1.handle r).label = List.replicate 8 0
    · ev [h2, h7]
      raises (.bind_raised (.refused fun x => (hz x z hz1).1.1 (by rw [← hlab]; exact (label_isZero _).mp h7))), ⟨hL, none⟩
    ev [h2, eo2, h7]
    refine Done.stepL (Runs.done rfl) ?_
    calleeL (raw_sessionLimits q C (d + 1) noYield s2 w1 r a _ h2 q2 f2 e2 la (fun x => by have := hm x z hz1; omega)).imp
      (E' := fun s3 w3 => ((bindAll [n!"self", n!"store", n!"anchor", n!"minimum"] [.obj (.ref c), .obj (.path (.store r false)),
        .obj (.path (.anchor r false)), .lit (.int minimum)]).set n!"ep" (some (.obj (.ref a.obj)) : Option V)) n!"ep" =
          some (.obj (.ref a.obj)) ∧ PostM 1 r a n s2 w1 s3 w3) (fun _ _ _ _ k => k) (fun _ _ k => ⟨hL, k⟩)
    intro v s3 x w3 h3 q3 ⟨hv, p3⟩ hrun
    subst v
    obtain ⟨hx, mk⟩ := limits_run hrun hz2
    subst x
    have hz := fun x => (hz x z hz1).2
    rw [← hd] at hz
    ev [h3]
    generalize z'.dev.checkCap = c1 at *
    generalize z'.dev.answerCap = c2 at *
    search limits_gen C s3.next _ c1 c2, badLimit
    have p4 : ∀ x : Cell, PostM 1 r a n s2 w1 ((s3.alloc (.iter [nat c1, nat c2])).setCell s3.next x) w3 := fun x =>
      (p3.alloc _).setCell _ _ p3.grow.next (by
        have := p3.grow.next; have := e2.obj_lt; have := e2.db_lt; have := e2.pend_lt
        simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
    by_cases h8 : [nat c1, nat c2].any badLimit = true
    · rw [h8]
      ev [h3]
      raises (.bind_raised (.refused fun x => ?_)), ⟨rfl, p4 _⟩
      have := hz x
      simp only [List.any_cons, List.any_nil, badLimit, nat, this, decide_true, Bool.and_self, Bool.not_true, Bool.or_self] at h8
      exact nomatch h8
    · rw [Bool.eq_false_iff.mpr h8]
      ev [h3]
      returns (.bind (.done rfl) (.pure _)), ⟨rfl, p4 _, mk⟩
  · -- the handler
    intro v L s3 w3 h3 q3 ⟨x, xs, hv, hu⟩ ⟨hL, p3⟩
    subst hv
    have o3 := o2.next p3 above
    onward p3, e3 f3 fs3
    have eo3 := e3.obj
    have ec3 := e3.conn
    obtain ⟨kvs, ep3, _⟩ := e3.pend
    have t3 : s3.txns.lookup a.db = none := by rw [p3.grow.txns]; exact la
    have ne := e3.db_pend
    unfold Host.closeHandle
    simp only [tr]
    ev [h3, hu, hL, eo3, ec3, ep3, t3, ne]
    exact Ends.exc rfl h3 q3 ⟨x, xs, rfl, hu⟩ (.bind .memory .raise) (o3.shut (by omega) (by omega) _ _ _)
  · intro v L s3 h3
    ev [h3]
    exact ⟨_, _, rfl⟩
  · intro _ fl L s3 w3 h3 q3 ⟨hf, p3, mk, l0⟩
    subst fl
    go
    obtain ⟨n3, e3, _, _⟩ := p3.ep
    have m3 := p3.mark
    obtain ⟨m', hmh⟩ := mk.handle
    obtain ⟨m'', hms⟩ := mk.store z' hz2
    returns (.pure _), ⟨rfl, o2.next p3 above, a, n3,
      ⟨(p3.grow.cells c (by omega) own).trans oc2, by have := p3.grow.next; omega, own⟩,
      ⟨e3, by omega, by omega, lo, z, _, hz1, hms, hd, hr, by rw [hmh]; exact hcf, by omega⟩, Nat.le_of_eq (by first | exact ha | exact ha.symm), l0⟩

/-- `raw_coreOpenFull` without the last clause. -/
theorem raw_coreOpen (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (c minimum k : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (o : s.cell c = some (.inst .Core [])) (hc : c < s.next)
    (ht : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (hm : q → ∀ z, w.store r = some z → z.mark + k + 1 < 9223372036854775808)
    (hz : q → ∀ z, w.store r = some z → (z.dev.label ≠ 0 ∧ z.dev.label < 18446744073709551616) ∧ (1 ≤ z.dev.checkCap ∧ z.dev.checkCap ≤ 9223372036854775807) ∧
      1 ≤ z.dev.answerCap ∧ z.dev.answerCap ≤ 9223372036854775807)
    (h_open : ∀ (y : Yield) (s1 : St) (i : Nat), s1.mode = .live → (q → Quiet s1.env) → Files s1.world w →
      s1.cell i = some (.inst .Store []) → i < s1.next → (∀ j, s1.next ≤ j → s1.txns.lookup j = none) →
      Ends q s1.txns (Host.Endpoint.open r minimum) w (supply s1.env)
        (fun _ v s' w' => v = noneV ∧ Opening r i s1 w s' w' ∧ ∃ a n, a.obj = i ∧ IsOpen q r k s1 w s' w' a n)
        (fun s' w' => Opening r i s1 w s' w')
        (call C (d + 4) .Endpoint_open none y [.obj (.ref i), storeV r, anchorV r, nat minimum] [] s1)) :
    Ends q s.txns (Host.Core.open r minimum) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Opening r c s w s' w' ∧ ∃ a n, Co s' c a ∧ IsOpen q r (k + 1) s w s' w' a n ∧
        Since s a)
      (fun s' w' => Opening r c s w s' w')
      (call C (d + 5) .Core_open none y [.obj (.ref c), storeV r, anchorV r, nat minimum] [] s) :=
  (raw_coreOpenFull q C d y s w r c minimum k h hq f o hc ht hm hz h_open).imp
    (fun _ _ _ _ ⟨a1, a2, a, n, a3, a4, a5, _⟩ => ⟨a1, a2, a, n, a3, a4, a5⟩) fun _ _ h => h

end BCRun
