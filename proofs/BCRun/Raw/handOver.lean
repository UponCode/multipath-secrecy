import BCRun.Rolled
import BCRun.Stay
import BCRun.Mark
import BCRun.Comp
import BCRun.Lists
import BCRun.Raw.live
import BCRun.Raw.handOverTail
import BCRun.Raw.sweep

set_option autoImplicit false

/-! `Endpoint.hand_over`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Slot)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The element of `b"".join(value[:self.profile.block] for _, value in rows[:count])`. -/
def padOf (v : V) : V :=
  match v with
  | .tup [_, .lit (.bytes b)] => bytesV ((decB b).take 1024)
  | _ => noneV
theorem padOf_row (x : Nat × Bytes) : padOf (rowV x) = bytesV (x.2.take 1024) := by
  simp only [padOf, rowV, bytesV, decB_encB]

theorem joinPads (x y z : Nat × Bytes) : joinV false 1 [padOf (rowV x), padOf (rowV y), padOf (rowV z)] =
    some (bytesV [x.2.take 1024, y.2.take 1024, z.2.take 1024].flatten) := by
  simp only [padOf_row]
  unfold joinV
  have e : decB 1 = [] := rfl
  simp only [bytesV, bytesOf_enc, e, List.mapM_cons, List.mapM_nil, Option.map, Bool.false_eq_true, ite_false, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  rfl

theorem successor_runs (q : Prop) (r : Ref) (w : World) (u : Supply) :
    ∃ x, Runs q (Host.Endpoint.successor r) w u x w u ∧ (x = .raised ∨ ∃ l, x = .ok l) := by
  by_cases h : (w.handle r).sessionCap ≤ (w.handle r).depth + 1
  · exact ⟨.raised, ⟨[], [], fun _ _ => by rw [successor_eq, ite_eq_left h]; rfl, fun _ => ⟨nofun, nofun⟩⟩, .inl rfl⟩
  by_cases l : (w.handle r).label + 1 < 18446744073709551616
  · exact ⟨.ok ((w.handle r).label + 1), ⟨[], [], fun _ _ => by rw [successor_eq, ite_eq_right h, ite_eq_left l]; rfl,
      fun _ => ⟨nofun, nofun⟩⟩, .inr ⟨_, rfl⟩⟩
  · exact ⟨.raised, ⟨[], [], fun _ _ => by rw [successor_eq, ite_eq_right h, ite_eq_right l]; rfl, fun _ => ⟨nofun, nofun⟩⟩, .inl rfl⟩

/-- The run ends at `newStore` at the latest. -/
theorem tail_refused {q : Prop} (nq : ¬q) (r p : Ref) (w : World) (u : Supply) (seed : Bytes) (o : Nat → Host.Opening) {A : Type}
    (g : Nat → Host.Role → Bytes → Nat → Unit → Host.M A) :
    Runs q (do
      let label ← Host.Endpoint.successor r
      let x ← Host.attr r Host.Handle.role
      let k ← Host.attr r Host.Handle.dataKey
      let l ← Host.attr r Host.Handle.label
      let m ← Host.attr r Host.Handle.label
      let z ← Host.Endpoint.newStore r p seed label (some (o m))
      g label x k l z) w u .raised w u := by
  obtain ⟨x, h, rfl | ⟨l, rfl⟩⟩ := successor_runs q r w u
  · exact .bind_raised h
  · exact .bind h (.bind .attr (.bind .attr (.bind .attr (.bind .attr (.bind_raised (.bind_raised (.bind_raised (.refused nq))))))))

theorem need_some {A : Type} (a : A) : Host.need (some a) = (pure a : Host.M A) := rfl

/-- `[a, b, c]` with three literals: an empty list is extended by their tuple. -/
theorem list_three (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St) (a b c : Nat) :
    listOther O n sc L cur s (.cons (.const (.int a)) (.cons (.const (.int b)) (.cons (.const (.int c)) .nil))) =
      thenE (some (O.opc .list [] cur s)) fun l s =>
        thenE (some (O.opc .listExtend [l, .tup [nat a, nat b, nat c]] cur s)) fun _ s => some (.ok l, s) := by
  unfold listOther evalE
  change (O.call .list [] cur >>= fun l => O.call .listExtend [l, .tup [nat a, nat b, nat c]] cur >>= fun _ => (Pure.pure l : EM Obj St V)) s = _
  simp only [Bind.bind, Ops.call, prim]
  rcases O.opc .list [] cur s with ⟨_ | l, s1⟩
  · rfl
  simp only [thenE]
  rcases O.opc .listExtend [l, .tup [nat a, nat b, nat c]] cur s1 with ⟨_ | l, s1⟩ <;> rfl

def handOver_gen (C : Crypto) (k c : Nat) (s : St) {r : Ref} {h : Host.Handle} {a : Adr} (hc : c ≠ k) (hk : a.obj ≠ k)
    (h1 : s.cell c = some (.var (some (.obj (.ref a.obj))))) (h2 : s.cell a.obj = some (.inst .Store (epFields r h a)))
    (rows : List (Nat × Bytes)) :
    GenOf C .Endpoint_handOver 0 [.obj (.ref c)] k s (rows.map rowV) padOf where
  tgt := (.tuple (.cons (.name n!"_") (.cons (.name n!"value") .nil)))
  itr := (.subscript (.name n!"rows") (.slice .absent (.name n!"count")))
  elt := Endpoint_handOver_0_elt
  cx := Endpoint_handOver_0_around
  c := Endpoint_handOver_0_code
  same := Endpoint_handOver_0_same
  code := rfl
  sc := (Endpoint_handOver_0_src.scope Endpoint_handOver_0_around)
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0, n!"self"]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    have hL : L n!"self" = some (.obj (.ref c)) := ha _ (by decide)
    have hx : t.cell c = some (.var (some (.obj (.ref a.obj)))) := by rw [hj c hc, h1]
    have hy : t.cell a.obj = some (.inst .Store (epFields r h a)) := by rw [hj _ hk, h2]
    refine ⟨PyBC.Env.set (PyBC.Env.set L n!"_" (some (nat p.1))) n!"value" (some (bytesV p.2)),
      ?_, by simp only [bc, rowV], ?_⟩
    · intro x hx
      rw [env_set, ite_eq_right (fun e => hx (by rw [e]; decide)), env_set, ite_eq_right (fun e => hx (by rw [e]; decide))]
      exact ha x hx
    simp only [bc, Endpoint_handOver_0_elt, ht, hL, hx, hy, padOf_row, Host.slice, List.drop_zero, Nat.sub_zero]

theorem handOver_self : handOver_sc.kind n!"self" ≠ .fast := fun h => nomatch (show Kind.cell = .fast from h)
theorem handOver_cells : handOver_sc.cell = [n!"self"] := rfl

set_option maxHeartbeats 4000000 in
/-- `self.hand_over(new_store, new_anchor)`: the issuer closes its session and writes the store of the next one. -/
theorem raw_handOver (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (p : Ref) (ht : s.txns.lookup a.db = none) (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (hl : q → a.loaded = 0) (hm : q → (w.handle r).mark + 7 < 9223372036854775808)
    (apart : ∀ x o, w.store r = some x → x.dev.record = some o → o.place ≠ r)
    (again : q → ∀ x o, w.store r = some x → x.dev.record = some o → OneFile w o.place)
    (first : q → ∀ x, w.store r = some x → x.dev.record = none → (w.handle r).depth + 1 < (w.handle r).sessionCap →
      RollFits r p w x) :
    Ends q s.txns (Host.Endpoint.handOver C r p) w (supply s.env)
      (fun x v s' w' => OptAnswerV s s' x v ∧ PostM 7 r a n s w s' w')
      (fun s' w' => PostM 7 r a n s w s' w')
      (call C (d + 5) .Endpoint_handOver none y [.obj (.ref a.obj), storeV p, anchorV p, boolV false] [] s) := by
  refine of_tree_shared Endpoint_handOver_same C (d+4) .Endpoint_handOver none rfl y _ _ s handOver_sc
    [n!"self", n!"new_store", n!"new_anchor", n!"again"] false 6 rfl rfl (by rfl) rfl rfl ?_
  parts e
  ev [Endpoint_handOver_src, Src.eval, Endpoint_handOver_body, h, e.obj, handOver_cells]
  here s0 hs0
  have k0 : Rest q (supply s.env) 0 r a n s w s0 w := by subst hs0; exact ⟨h, hq, rfl, by posts f⟩
  have hv0 : s0.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by subst hs0; go
  have ho : s.next ∉ a.own := by simp [Adr.own]; omega
  have hn0 : s.next < s0.next := by subst hs0; go; omega
  clear hs0
  proceed k0
  rw [← u2]
  unfold Host.Endpoint.handOver
  simp only [tr]
  piece step_with (K := fun x fl L s2 w2 => fl = .go ∧ w = w2 ∧ L n!"self" = some (.obj (.ref s.next)) ∧ L n!"new_store" = some (storeV p) ∧
      L n!"new_anchor" = some (anchorV p) ∧ L n!"again" = some (boolV false) ∧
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
      returns (.pure _), ⟨⟨by dsimp only; posts f1, fun _ _ => by go⟩, rfl, rfl, by go, by go, by go, by go, ⟨x, hz, hr⟩, noneV, by go, rfl⟩
    · go
      returns (.pure _), ⟨⟨by dsimp only; posts f1, fun _ _ => by go⟩, rfl, rfl, by go, by go, by go, by go,
        ⟨x, hz, hr⟩, .obj (.ref s1.next), by go, s1.next, rfl, by omega, by go; omega, by go⟩
  clear m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2' fs2 f2
  rintro x fl L s1 w1 h1 q1 ⟨p1, s2, w2, ⟨rfl, hw, a0, a1, a2, a3, hr, v, a4, ha⟩, lt, b1⟩
  subst hw
  have k1 : Rest q (supply s1.env) 1 r a n s w s1 w1 := ⟨h1, q1, rfl, PostM.next p2 e2 p1 (by omega)⟩
  have hv1 : s1.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p1.grow.cells _ hn0 ho).trans hv0
  have hn1 : s.next < s1.next := Nat.lt_of_lt_of_le hn0 p1.grow.next
  have own : ∀ i, s.next ≤ i → i ≠ a.obj ∧ i ≠ a.db ∧ i ≠ a.pend := by intro i hi; omega
  have ha1 : RecAt s.next x v s1 := ha.keep lt.next fun i hi hi2 => lt.cells i hi2 (own i hi).1 (own i hi).2.1
  have r1 : OnlyRead r w w1 := (OnlyRead.refl r w).bump b1
  rw [p2.grow.txns]
  clear b1 lt ha p1 h1 q1 e2 p2 ln2 k0 hn0 hv0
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
    by_cases ho : x.dev.outstanding = 0
    · go
      returns (.pure _), ⟨⟨by dsimp only; posts f3, fun _ _ => by go⟩, rfl, rfl, rfl⟩
    · go
      raises .raise, (by posts f3)
  rintro _ fl L2 s3 w3 h3 q3 ⟨p3, s2, w2, ⟨rfl, hw, rfl⟩, lt, b3⟩
  have ho1 : s.next ∉ a.own := ho
  have k3 : Rest q (supply s3.env) 2 r a n s w s3 w3 := ⟨h3, q3, rfl, PostM.next p2 e2 p3 (by omega)⟩
  have hv3 : s3.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p3.grow.cells _ hn1 ho).trans hv1
  have hn3 : s.next < s3.next := Nat.lt_of_lt_of_le hn1 p3.grow.next
  have ha3 : RecAt s.next x v s3 := ha1.keep p3.grow.next fun i hi hi2 =>
    p3.grow.cells i hi2 (by have := own i hi; simp [Adr.own]; omega)
  subst hw
  have r3 : OnlyRead r w w3 := r1.bump b3
  rw [p2.grow.txns]
  clear lt b3 p3 h3 q3 e2 p2 f2 fs2 ln2 k1 hn1 hv1 ha1 ht1 hj1 r1 c1 c2 m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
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
    · go
      raises .raise, (by posts f2)
    go
    callee samePlace_post C (d + 3) _ p2 m2 q2 i _ hc' hi2 p
    rintro _ s4 _ w4 h4 q4 ⟨rfl, hw, p4, g⟩
    subst hw
    have k4 : Rest q (supply s4.env) 2 r a n s w s4 w4 := ⟨h4, q4, rfl, p4⟩
    have hc4 : s4.cell i = some (recordCell ⟨true, nx, doc, pl⟩) := (g.cells i hi2 (by simp)).trans hc'
    have hi4 : i < s4.next := Nat.lt_of_lt_of_le hi2 g.next
    have hv4 : s4.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (g.cells _ hn3 (by simp)).trans hv3
    clear g p4 h4 q4 hc hc' hv3 hn3 hi2 one
    depart
    generalize supply s4.env = u4 at k4 ⊢
    proceed k4
    have one := fun g => r3.oneFile f2 ap (again g z _ hz hz2)
    ev []
    go
    callee raw_epFinish q C (d + 3) _ s4 w4 r a n2 m2 q2 f2 e2 ⟨true, nx, doc, pl⟩ i hi4 hc4 ap one
    rintro _ s5 x w5 h5 q5 ⟨rfl, p5⟩
    have k5 : Rest q (supply s5.env) 2 r a n s w s5 w5 := ⟨h5, q5, rfl, PostM.next p2 e2 p5 (by omega)⟩
    have hc5 : s5.cell i = some (recordCell ⟨true, nx, doc, pl⟩) :=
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
  refine Done.step (.done rfl) ?_
  callee raw_liveSame q C (d + 2) _ s3 w3 r a n2 m2 q2 f2 e2 hl
  rintro _ _ _ _ h1 q1 ⟨rfl, hs, hw⟩
  same hs hw
  clear h1 q1
  go
  have c1 := config_role r3.conf
  rcases hro : (w.handle r).role
  rotate_left
  · ev [seedKeysV, reduceCtorEq, eq_iff_iff, iff_true]
    go
    raises .raise, (by posts f2)
  ev [seedKeysV]
  go
  obtain ⟨z, hz, hz2⟩ := hr
  rw [← u2]
  piece step_with (K := fun x fl L3 s2 w2 => fl = .go ∧ w3 = w2 ∧ L3 n!"self" = some (.obj (.ref s.next)) ∧
      L3 n!"new_store" = L2 n!"new_store" ∧ L3 n!"new_anchor" = L2 n!"new_anchor" ∧ L3 n!"count" = some (nat 3) ∧
      ∃ i, L3 n!"rows" = some (.obj (.ref i)) ∧ s.next ≤ i ∧ i < s2.next ∧ s2.cell i = some (.list (x.map rowV)))
    m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht) (fun g => by have := hm g; have := p2.mark; omega) (by go) ?_
  · intro x s4 z st
    obtain ⟨h4, q4, f4, e4, hx⟩ := st.body f2 z
    have hv4 : s4.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by rw [st.cells _ hn3]; exact hv3
    have hn4 := st.next
    clear st
    have fs4 := f4.store
    parts e4
    go
    op e5
    tr1 [fs4, hx]
    ev [wholeRows_eq]
    go
    returns (.pure _), ⟨⟨by dsimp only; posts f4, fun _ _ => by go⟩, rfl, rfl, by go, by go, by go, by go, s4.next, by go, by omega, by go; omega, by go⟩
  rintro rows fl L3 s4 w4 h4 q4 ⟨p4, s2, w2, ⟨rfl, hw, b0, b1, b2, b3, i, b4, hi, hi2, hc⟩, lt, b5⟩
  rw [a1] at b1
  rw [a2] at b2
  subst hw
  have k4 : Rest q (supply s4.env) 3 r a n s w s4 w4 := ⟨h4, q4, rfl, PostM.next p2 e2 p4 (by omega)⟩
  have hv4 : s4.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p4.grow.cells _ hn3 ho).trans hv3
  have hn4 : s.next < s4.next := Nat.lt_of_lt_of_le hn3 p4.grow.next
  have hc4 : s4.cell i = some (.list (rows.map rowV)) := (lt.cells i hi2 (own i hi).1 (own i hi).2.1).trans hc
  have r4 : OnlyRead r w w4 := r3.bump b5
  rw [p2.grow.txns]
  clear lt b5 p4 h4 q4 hc e2 p2 f2 fs2 ln2 k3 hn3 hv3 r3 c1 m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2' a0 a1 a2 a3 a4 hi hi2
  generalize supply s4.env = u4 at k4 ⊢
  proceed k4
  ev []
  go
  by_cases h6 : rows.length < 4
  · go
    returns (.pure _), ⟨rfl, by posts f2⟩
  go
  have fits := fun g => (first g z hz hz2 (Nat.lt_of_not_le h5)).keep hz r4
  calleeRun raw_paths q C (d + 1) _ s4 w4 r a n2 m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht)
    (fun g => by have := hm g; have := p2.mark; omega) p
    (fun g => by obtain ⟨x, hx, k⟩ := fits g; exact k.free.files f2) (fun g => by obtain ⟨x, hx, k⟩ := fits g; exact k.other)
    (fun g y hy => by
      obtain ⟨x, hx, k⟩ := fits g
      rw [← fs2, hx] at hy; injection hy with hy; subst hy; exact k.fresh)
  rintro _ s5 pp w5 h5 q5 ⟨rfl, hpp, hp, p5⟩ run
  subst hpp
  have k5 : Rest q (supply s5.env) 4 r a n s w s5 w5 := ⟨h5, q5, rfl, PostM.next p2 e2 p5 (by omega)⟩
  have hv5 : s5.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p5.grow.cells _ hn4 ho).trans hv4
  have hn5 : s.next < s5.next := Nat.lt_of_lt_of_le hn4 p5.grow.next
  have d5 : Side r w4 w5 := (Side.paths pp).run run (.refl r w4)
  have g5 : config (w5.handle r) = config (w4.handle r) := (SameConf.paths r pp).run run (fun h => nomatch h)
  have fits5 : q → StepFits r pp w5 := fun g => by obtain ⟨x, hx, k⟩ := fits g; exact k.step hx d5 g5
  have c5 := (config_sessionCap g5).trans (config_sessionCap r4.conf)
  have c6 := (config_depth g5).trans (config_depth r4.conf)
  have c7 := (config_role g5).trans (config_role r4.conf)
  rw [p2.grow.txns]
  clear p5 h5 q5 run hc4 hv4 hn4 e2 p2 f2 fs2 ln2 k4 m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
  clear fits d5 g5 r4 h6 first again hz hz2 z
  generalize supply s5.env = u5 at k5 ⊢
  proceed k5
  go
  rw [← u2]
  piece Done.weaken (try_cleanup
    (K := fun x fl L6 s6 w6 => (x = .inl none ∧ fl = .ret noneV ∧ PostM 1 r a n2 s5 w5 s6 w6) ∨
      (x = .inr () ∧ fl = .go ∧ L6 n!"self" = some (.obj (.ref s.next)) ∧ PostM 1 r a n2 s5 w5 s6 w6 ∧
        (∃ l t, RecOf r w6 (some ⟨true, l, t, pp⟩)) ∧ (q → w6.store pp = none ∧ w6.anchor pp = none)))
    (E := fun L6 s6 w6 => L6 n!"self" = some (.obj (.ref s.next)) ∧ PostM 1 r a n2 s5 w5 s6 w6)
    (E' := fun _ s6 w6 => PostM 3 r a n2 s5 w5 s6 w6)
    (Done.thenNil (Done.weaken (EndsL.keeps (x := n!"self")
      (evalWith_keeps _ _ handOver_self _ _ (evalSs_keeps _ _ handOver_self _ _) _)
      (step_with (K := fun x fl _ s6 w6 => (x = .inl none ∧ fl = .ret noneV) ∨
        (x = .inr () ∧ fl = .go ∧ (∃ l t, RecOf r w6 (some ⟨true, l, t, pp⟩)) ∧ (q → w6.store pp = none ∧ w6.anchor pp = none)))
        m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht) (fun g => by have := hm g; have := p2.mark; omega) (by go) ?_)) ?_ ?_)
      fun _ _ => rfl) ?_ (fun _ _ _ _ _ k => k) (fun _ _ => rfl) ?_)
    (fun _ _ _ _ _ k => k) (fun _ _ _ k => k)
  · -- the block that writes the new store
    intro x s6 z st
    simp only [← handOver_tail.eq_1]
    obtain ⟨h6, q6, f6, e6, hx⟩ := st.body f2 z
    have hv6 : s6.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by rw [st.cells _ hn5]; exact hv5
    have hn6 := st.next
    have hj6 : ∀ j, s6.next ≤ j → s6.txns.lookup j = none := by
      intro j hj2
      have h1 : j ≠ a.db := by omega
      rw [st.txns, p2.grow.txns, List.lookup_cons, beq_false_of_ne h1]
      exact hj j (by omega)
    clear st
    have fs6 := f6.store
    have hx6 : w5.store r = some x := (congrFun fs6 r).trans hx
    clear e2 p2 k5 fs2 ln2 m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
    clear f2
    parts e6
    go
    op e7
    tr1 [fs6, hx]
    ev [wholeRows_eq]
    go
    rcases hw : Host.Sql.whole x.dev with _ | ⟨⟨n0, v0⟩, _ | ⟨⟨n1, v1⟩, _ | ⟨⟨n2', v2⟩, _ | ⟨⟨n3, v3⟩, rest⟩⟩⟩⟩
    rotate_right
    · have h8 : ¬rest.length + 1 + 1 + 1 + 1 < 4 := by omega
      go
      simp only [cut_first, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
      ev [rowV]
      go
      ev [list_three]
      go
      by_cases a7 : n0 = 8
      rotate_left
      · ev [List.cons.injEq, a7]
        go
        raises .raise, (by posts f6)
      by_cases b7 : n1 = 9
      rotate_left
      · ev [List.cons.injEq, b7]
        go
        raises .raise, (by posts f6)
      by_cases c7 : n2' = 10
      rotate_left
      · ev [List.cons.injEq, c7]
        go
        raises .raise, (by posts f6)
      subst a7 b7 c7
      go
      here s7 hs7
      vars L7 hL
      have k7 : Stop q (supply s6.env) 0 r a n2 s6 w5 s7 w5 n2 x := by
        subst hs7; exact ⟨by go, by calm, by left, by posts f6, by go, by go⟩
      have hv7 : s7.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by subst hs7; go
      have hr7 : s7.cell s6.next = some (.list ([(8, v0), (9, v1), (10, v2), (n3, v3)].map rowV ++ rest.map rowV)) := by
        subst hs7; go; rfl
      have hm7 : s7.cell (s6.next + 1 + 1 + 1) = some (.list [nat 8, nat 9, nat 10]) := by subst hs7; go
      have hn7 : s6.next + 1 + 1 + 1 < s7.next := by subst hs7; go; omega
      have b0 : L7 n!"self" = some (.obj (.ref s.next)) := by subst hL; simp only [bc, b0]
      have b1 : L7 n!"new_store" = some (.obj (.path (.store pp false))) := by subst hL; simp only [bc]
      have b2 : L7 n!"new_anchor" = some (.obj (.path (.anchor pp false))) := by subst hL; simp only [bc]
      have b3 : L7 n!"count" = some (nat 3) := by subst hL; simp only [bc, b3]
      have b4 : L7 n!"rows" = some (.obj (.ref s6.next)) := by subst hL; simp only [bc]
      have b5 : L7 n!"names" = some (.obj (.ref (s6.next + 1 + 1 + 1))) := by subst hL; simp only [bc]
      have hx0 := hx
      clear hs7 hL hv6 hx h8
      clear e6 f6 fs6 h6 q6
      resume k7
      ev [Endpoint_handOver_0_gens]
      go
      simp only [cut_first, List.cons_append, List.take_succ_cons, List.take_zero]
      obtain ⟨m8, g8⟩ := collect_list (C := C) (s := (s7.alloc (.list ([(8, v0), (9, v1), (10, v2)].map rowV))).alloc (.iterList s7.next 0))
        (handOver_gen C (s7.next + 1) s.next _ (a := a) (r := r) (h := w5.handle r) (by omega) (by omega) (by go) (by go)
        [(8, v0), (9, v1), (10, v2)]) (j := s7.next) (d + 3) (by go) (by omega) (by go) (by go)
      simp only [List.map_cons, List.map_nil] at g8 ⊢
      rw [g8]
      clear g8
      go
      rw [joinPads]
      go
      have wide := fun g => (fits5 g).store x (by rw [fs2, hw2])
      have in0 : (8, v0) ∈ x.dev.chunks := whole_mem (by rw [hw]; simp)
      have in1 : (9, v1) ∈ x.dev.chunks := whole_mem (by rw [hw]; simp)
      have in2 : (10, v2) ∈ x.dev.chunks := whole_mem (by rw [hw]; simp)
      have in3 : (n3, v3) ∈ x.dev.chunks := whole_mem (by rw [hw]; simp)
      by_cases np : [v0.take 1024, v1.take 1024, v2.take 1024].flatten.length = 3072
      rotate_left
      · go
        simp only [need_some, tr]
        by_cases h9 : n3 = 11
        rotate_left
        · go
          raises .raise, (by posts f2)
        go
        have nq : ¬q := fun g => np (by
          have i0 := (wide g).2.2 _ in0
          have i1 := (wide g).2.2 _ in1
          have i2 := (wide g).2.2 _ in2
          simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_take, List.length_nil]
          simp only at i0 i1 i2
          omega)
        raises (tail_refused nq _ _ _ _ _ _ _), (by posts f2)
      go
      simp only [need_some, tr]
      ev [rowV]
      go
      have c8 : (w5.handle r).depth + 1 < (w5.handle r).sessionCap := by omega
      by_cases h9 : n3 = 11
      rotate_left
      · go
        raises .raise, (by posts f2)
      subst h9
      go
      here s8 hs8
      vars L8 hL
      have k8 : Stop q (supply s6.env) 0 r a n2 s6 w5 s8 w5 n2 x := by
        subst hs8; exact ⟨by go, by calm, by left, by posts f2, by go, by go⟩
      have hc8 : s8.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by subst hs8; go
      have hi8 : s8.cell s6.next = some (.list (rowV (8, v0) :: rowV (9, v1) :: rowV (10, v2) :: rowV (11, v3) :: rest.map rowV)) := by
        subst hs8; go
      have hn8 : s8.cell (s6.next + 1 + 1 + 1) = some (.list [nat 8, nat 9, nat 10]) := by subst hs8; go
      have hk8 : s8.cell (s7.next + 1 + 1 + 1) = some (.list [textV (hexText (labelBytes (w5.handle r).label) ++ dash ++ hexPad 8 8),
          textV (hexText (labelBytes (w5.handle r).label) ++ dash ++ hexPad 8 9),
          textV (hexText (labelBytes (w5.handle r).label) ++ dash ++ hexPad 8 10)]) := by subst hs8; go
      have ln8 : s7.next + 1 + 1 + 1 < s8.next := by subst hs8; go; omega
      have oa : ∀ j, s.next ≤ j → j ∉ a.own := fun j hj h => by
        have := own j hj
        simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at h
        omega
      have d0 : L8 n!"self" = some (.obj (.ref s.next)) := by subst hL; simp only [bc, b0]
      have d1 : L8 n!"new_store" = some (.obj (.path (.store pp false))) := by subst hL; simp only [bc, b1]
      have d2 : L8 n!"new_anchor" = some (.obj (.path (.anchor pp false))) := by subst hL; simp only [bc, b2]
      have d3 : L8 n!"count" = some (nat 3) := by subst hL; simp only [bc, b3]
      have d4 : L8 n!"rows" = some (.obj (.ref s6.next)) := by subst hL; simp only [bc, b4]
      have d5 : L8 n!"names" = some (.obj (.ref (s6.next + 1 + 1 + 1))) := by subst hL; simp only [bc, b5]
      have d6 : L8 n!"seed" = some (bytesV (C.secret [v0.take 1024, v1.take 1024, v2.take 1024].flatten)) := by subst hL; simp only [bc]
      have d7 : L8 n!"key" = some (bytesV (C.receiptKey [v0.take 1024, v1.take 1024, v2.take 1024].flatten)) := by subst hL; simp only [bc]
      have d8 : L8 n!"masks" = some (bytesV (C.receiptMasks [v0.take 1024, v1.take 1024, v2.take 1024].flatten)) := by subst hL; simp only [bc]
      have d9 : L8 n!"carrier" = some (nat 11) := by subst hL; simp only [bc]
      have d10 : L8 n!"carrier_key" = some (bytesV v3) := by subst hL; simp only [bc]
      have d11 : L8 n!"identifiers" = some (.obj (.ref (s7.next + 1 + 1 + 1))) := by subst hL; simp only [bc]
      clear hs8 hL
      have hx6 : s6.world.store r = s8.world.store r := hx0.trans k8.store.symm
      rw [Grow.txns p2.grow]
      clear m2 q2 u2 hw2 ec2 fs2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
      clear e2 f2 p2
      obtain ⟨m2, q2, u2, p2, ec2, hw2⟩ := k8
      have e2 := PostM.at p2 ec2
      rw [← u2, ← Grow.txns p2.grow]
      refine Done.weaken (handOver_tail_run q C d y s8 w5 r a n2 m2 q2 p2.files e2 x hw2 pp hp (c7.trans hro) fits5
        (fun j hj => by rw [p2.grow.txns]; exact hj6 j (Nat.le_trans p2.grow.next hj))
        s.next s6.next (s6.next + 1 + 1 + 1) (s7.next + 1 + 1 + 1) (by omega) (by omega) (by omega) ln8
        ho (oa _ (by omega)) (oa _ (by omega)) (oa _ (by omega)) hc8 v0 v1 v2 v3 _ hi8 hn8 _ _ _ hk8 (fun g => (wide g).2.2 _ in3)
        L8 _ _ _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) ?_ ?_
      · rintro o fl L9 s9 w9 ⟨i9, h1, h2, h3, h4⟩
        exact ⟨⟨Post.next p2 e2 i9.post, fun g k => i9.real g (k.trans hx6)⟩, .inr ⟨h1, h2, h3, h4⟩⟩
      · intro L9 s9 w9 i9
        exact Fell.next p2 e2 i9
    all_goals
      go
      op e8
      tr1 [fs6, hx]
      rcases hi : x.intent with _ | z
      · have hs : ({x with intent := none} : Host.Store) = x := by rw [← hi]
        go
        returns (.pure _), ⟨⟨by dsimp only; posts (f6.putSame hx), fun _ g => by go⟩, .inl ⟨rfl, rfl⟩⟩
      · go
        returns (.pure _), ⟨⟨by dsimp only; posts f6.putStore, fun _ g => absurd g (by
          go; exact some_ne (·.intent) (by rw [hi]; exact fun h => nomatch h))⟩, .inl ⟨rfl, rfl⟩⟩
  · rintro x fl L6 s6 w6 ⟨⟨p6, s7, w7, hK, lt, b⟩, hL⟩
    rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ⟨l, t, hr⟩, hs⟩
    · exact .inl ⟨rfl, rfl, p6⟩
    · refine .inr ⟨rfl, rfl, hL.trans (by go), p6, ⟨l, t, hr.bump b⟩, fun g => ?_⟩
      have := (Side.refl r w7).bump b
      rw [this.store _ hp, this.anchor _ hp]; exact hs g
  · rintro L6 s6 w6 ⟨p6, hL⟩
    exact ⟨hL.trans (by go), p6⟩
  · -- the handler
    rintro v L6 s6 w6 h6 q6 ⟨x, xs, hv, hu⟩ ⟨hL, p6⟩
    subst hv
    have hv6 : s6.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p6.grow.cells _ hn5 ho).trans hv5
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
  rcases hx with ⟨rfl, rfl, p6⟩ | ⟨rfl, rfl, a0, p6, ⟨l, t, hr⟩, hs⟩
  · go
    returns (.pure _), ⟨rfl, PostM.next p2 e2 p6 (by omega)⟩
  have k6 : Rest q (supply s6.env) 5 r a n s w s6 w6 := ⟨h6, q6, rfl, PostM.next p2 e2 p6 (by omega)⟩
  have hv6 : s6.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (p6.grow.cells _ hn5 ho).trans hv5
  have hn6 : s.next < s6.next := Nat.lt_of_lt_of_le hn5 p6.grow.next
  rw [p2.grow.txns]
  clear p6 h6 q6 hv5 hn5 e2 p2 f2 fs2 ln2 k5 m2 q2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
  clear fits5 c5 c6 c7 b0 b1 b2 b3 b4
  generalize supply s6.env = u6 at k6 ⊢
  proceed k6
  go
  here s7 hs7
  there w7 hw7
  have k7 : Rest q u6 5 r a n s w s7 w7 := by
    subst hs7 hw7
    refine ⟨m2, q2, u2, PostM.next (c2 := 0) p2 e2 ?_ (by omega)⟩
    obtain ⟨kvs, ep, hp⟩ := e2.pend
    marks e2, n2, ⟨rfl, f2.anchor, f2.staged, f2.stagedAnchor, f2.policy, f2.site⟩, hp
  have hv7 : s7.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by subst hs7; have := own s.next (Nat.le_refl _); go
  have hn7 : s.next < s7.next := by subst hs7; go
  have hr7 : RecOf r w7 (some ⟨true, l, t, pp⟩) := by subst hw7; rw [← fs2]; exact hr
  have ha7 : q → w7.store pp = none ∧ w7.anchor pp = none := by subst hw7; rw [← fs2]; exact hs
  clear hs7 hw7 hv6 hn6 hr hs
  depart
  clear k6
  proceed k7
  rw [← u2]
  piece step_with (K := fun x fl L' s2 w2 => fl = .go ∧ w7 = w2 ∧ L' n!"self" = some (.obj (.ref s.next)) ∧
      x = some ⟨true, l, t, pp⟩ ∧ ∃ v, L' n!"record" = some v ∧ RecAt s.next x v s2)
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
  have k8 : Rest q (supply s8.env) 6 r a n s w s8 w8 := ⟨h8, q8, rfl, PostM.next p2 e2 p8 (by omega)⟩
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
  callee raw_epFinish q C (d + 3) _ s8 w8 r a n2 m2 q2 f2 e2 ⟨true, l, t, pp⟩ i hi8 hc8 hp fun g =>
    ⟨.inr (.inl (by rw [← f2.anchor]; exact (ha8 g).2)), .inr (.inl (by rw [← f2.store]; exact (ha8 g).1))⟩
  rintro _ s10 x w10 h10 q10 ⟨rfl, p10⟩
  have k10 : Rest q (supply s10.env) 6 r a n s w s10 w10 := ⟨h10, q10, rfl, PostM.next p2 e2 p10 (by omega)⟩
  have hc10 : s10.cell i = some (recordCell ⟨true, l, t, pp⟩) :=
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
