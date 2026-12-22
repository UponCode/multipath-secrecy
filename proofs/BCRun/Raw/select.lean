import BCRun.Guard
import BCRun.Args
import BCRun.Keys
import BCRun.BatchUse

set_option autoImplicit false

/-! `controller.Controller._select`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Loose)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- `type(n) is not int or not 12 <= n < PARENT_LIMIT` -/
def badName (v : V) : Bool := match v with | .lit (.int n) => !(decide (12 ≤ n) && decide (n < 2147483648)) | _ => true

def select_gen0 (C : Crypto) (k : Nat) (xs : List (Loose Int)) (s : St) :
    GenOf C .Controller_select 0 [] k s (xs.map (looseV intV)) (fun v => boolV (badName v)) where
  tgt := .name n!"n"
  itr := .name n!"names"
  elt := Controller_select_0_elt
  cx := Controller_select_0_around
  c := Controller_select_0_code
  same := Controller_select_0_same
  code := rfl
  sc := ⟨[dot0, n!"n"], [], [n!"self", n!"names", n!"ep", n!"eligible"], Controller_select_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"n" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    rcases b with (b | b) | _
    · by_cases h1 : 12 ≤ b <;> by_cases h2 : b < 2147483648 <;>
        simp only [bc, Controller_select_0_elt, ht, badName, h1, h2]
    · have h1 : ¬ ((12 : Nat) : Int) ≤ Int.negSucc b := by omega
      simp only [bc, Controller_select_0_elt, ht, badName, h1]
    · simp only [bc, Controller_select_0_elt, ht, badName]

def select_gen1 (C : Crypto) (k : Nat) (s : St) (ns : List Nat) :
    GenOf C .Controller_select 1 [] k s (ns.map fun i => .tup [nat i]) firstOf where
  tgt := .name n!"r"
  itr := (.call (.attr (.attr (.name n!"ep") n!"db") n!"execute") (.cons (.const (.str n!"SELECT name FROM chunks WHERE name>=12 ORDER BY name LIMIT ?")) (.cons (.tuple (.cons (.call (.name n!"len") (.cons (.name n!"names") .nil) [] .nil) .nil)) .nil)) [] .nil)
  elt := Controller_select_1_elt
  cx := Controller_select_1_around
  c := Controller_select_1_code
  same := Controller_select_1_same
  code := rfl
  sc := ⟨[dot0, n!"r"], [], [n!"self", n!"names", n!"ep", n!"eligible"], Controller_select_1_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"r" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    simp only [bc, Controller_select_1_elt, ht, firstOf]

/-- The test finds no bad element: the numbers are natural and below the limit. -/
theorem good_names : ∀ xs : List (Loose Int), (xs.map (looseV intV)).any badName = !xs.all Host.goodName ∧
    (xs.all Host.goodName = true → xs.map (looseV intV) = (xs.map Host.nameOf).map nat ∧
      ∀ n ∈ xs.map Host.nameOf, n < 2147483648)
  | [] => ⟨rfl, fun _ => ⟨rfl, by simp⟩⟩
  | x :: xs => by
    obtain ⟨h1, h2⟩ := good_names xs
    have k : badName (looseV intV x) = !Host.goodName x := by
      rcases x with (b | b) | _
      · simp only [looseV, intV, badName, Host.goodName, Int.ofNat_eq_natCast, Int.ofNat_lt]
        rw [Bool.decide_and]
        congr 2
        exact decide_eq_decide.mpr (by omega)
      · simp [looseV, intV, badName, Host.goodName]; omega
      · rfl
    refine ⟨by rw [List.map_cons, List.any_cons, List.all_cons, h1, k, Bool.not_and], fun h => ?_⟩
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨g1, g2⟩ := h2 h.2
    rcases x with (b | b) | _
    · have := h.1
      simp only [Host.goodName, decide_eq_true_eq] at this
      refine ⟨by rw [List.map_cons, g1]; rfl, fun n hn => ?_⟩
      rcases List.mem_cons.mp hn with hn | hn
      · subst hn; have := this.2; simp [Host.nameOf] at *; omega
      · exact g2 n hn
    · have := h.1; simp [Host.goodName] at this; omega
    · exact absurd h.1 (by simp [Host.goodName])

def select_sc : Scope := ⟨[n!"self", n!"names", n!"ep", n!"eligible"], [], [], Controller_select_around.imports⟩

/-- The next credited blocks, and the receiver is open. -/
theorem raw_select (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb)
    (R : Ready q c s w 1 1) (names : Loose (List (Loose Int))) :
    Ends q s.txns (Host.Controller.select names) w (supply s.env)
      (fun x v s' w' => v = noneV ∧ namesV names = .tup (x.map nat) ∧ x.length ≤ 250 ∧ (∀ n ∈ x, n < 2147483648) ∧
        (Kept w.ctl.a w w' ∧ Kept w.ctl.b w w') ∧ PostC 1 1 c s w s' w') (fun s' w' => PostC 1 1 c s w s' w')
      (call C (d + 6) .Controller_select none y [.obj (.ref c.obj), namesV names] [] s) := by
  refine of_tree Controller_select_same C (d + 5) .Controller_select none rfl y _ _ s select_sc
    [n!"self", n!"names"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  have h2 := hc.cb.cell
  unfold Host.Controller.select
  rcases names with xs | _
  rotate_left
  · ev [Controller_select_src, Src.eval, Controller_select_body, h, namesV]
    simp only [Host.blockNames, tr]
    exact .exc rfl h hq (isExc _ _) .raise (.refl hc f)
  ev [Controller_select_src, Src.eval, Controller_select_body, h, namesV, Controller_select_0_gens]
  have no : ∀ {β : Type} {g : List Nat → HM β}, ¬ (1 ≤ xs.length ∧ xs.length ≤ 250 ∧ xs.all Host.goodName = true) →
      Runs q (Host.blockNames (.val xs) >>= g) w (supply s.env) .raised w (supply s.env) := fun k => by
    simp only [Host.blockNames, k, ite_false]; exact .bind_raised .raise
  by_cases l1 : 1 ≤ xs.length
  rotate_left
  · go
    exact .exc rfl h hq (isExc _ _) (no fun k => l1 k.1) (.refl hc f)
  by_cases l2 : xs.length ≤ 250
  rotate_left
  · go
    exact .exc rfl h hq (isExc _ _) (no fun k => l2 k.2.1) (.refl hc f)
  simp only [bc, l1, l2, h]
  search select_gen0 C _ xs _, badName
  obtain ⟨g1, g2⟩ := good_names xs
  rw [g1]
  by_cases l3 : xs.all Host.goodName = true
  rotate_left
  · simp only [Bool.not_eq_true] at l3
    simp only [l3]
    go
    exact .exc rfl h hq (isExc _ _) (no fun k => by rw [l3] at k; exact absurd k.2.2 (by simp)) ((Mem.postC (by same_files) hc f).mono (by omega) (by omega))
  obtain ⟨g2, g3⟩ := g2 l3
  simp only [Host.blockNames, l1, l2, l3, and_self, ite_true, tr]
  rw [g2]
  clear g1 no
  have l4 : (xs.map Host.nameOf).length ≤ 250 := by rw [List.length_map]; exact l2
  generalize xs.map Host.nameOf = ns at g3 l4 ⊢
  clear g2 l1 l2 l3
  generalize hs1 : (s.alloc (.iter (ns.map nat))).setCell s.next (.iter (leftOver true badName (ns.map nat))) = s1
  have m1 : Mem s w s1 w := by subst hs1; same_files
  have p1 : PostC 0 0 c s w s1 w := m1.postC hc f
  have m1 : s1.mode = .live := by subst hs1; exact h
  have q1 : q → Quiet s1.env := by subst hs1; exact hq
  have u1 : supply s1.env = supply s.env := by subst hs1; rfl
  rw [← u1]
  clear hs1 h1 h2 hq h u1
  have R1 := (R.mono (ka := 0 + 1) (kb := 0 + 1) (by omega) (by omega)).after p1
  obtain ⟨na1, nb1, c1⟩ := p1.ct
  obtain ⟨n1, hp1⟩ := c1.pc
  have h2 := hp1.obj
  have h3 := c1.cb.cell
  have t1 := p1.grow.txns
  go
  mcall (raw_status q C (d + 2) noYield s1 w w.ctl.b c.b nb1 c.cb m1 q1 p1.files c1.eb c1.cb R1.b
    (fun k => by have := (R1.marks k).2; omega)).onlyAt (Host.Own.status _) =>
      fun e => p1.trans (e.1.ofB c1 e.2) (by omega) (by omega)
  rintro _ s2 _ w2 m2 q2 ⟨⟨⟨z, i, kvs, hz, rfl, rfl, hcell, _, _, sv⟩, mk, p2⟩, o2⟩
  have pC := p2.ofB c1 o2
  have R2 := (R1.mono (ka := 0 + 1) (kb := 1 + 0) (by omega) (by omega)).after pC
  have kb2 : Kept w.ctl.b w w2 := ⟨mk, z, hz⟩
  have ka2 : Marked w.ctl.a w w2 := .same (o2.store _ c1.refs) (p2.others _ c1.refs)
  have p3 := p1.trans pC (ma := 0) (mb := 1) (by omega) (by omega)
  have o2' := o2
  have refs := c1.refs
  clear pC p2 o2 h2 h3 p1 c1 hp1 t1 m1 q1 R1 mk
  obtain ⟨na2, nb2, c2⟩ := p3.ct
  obtain ⟨n2, hp2⟩ := c2.pc
  have h2 := hp2.obj
  have h3 := c2.ca.cell
  have h4 := c2.ea.obj
  have t2 := p3.grow.txns
  have sv := sv.state
  simp only [strV] at sv
  simp only [report_state]
  by_cases op : stateOf (w.handle w.ctl.b) z.dev.phase (outOf (w.handle w.ctl.b) z.dev) = .open
  rotate_left
  · go
    exact .exc rfl m2 q2 (isExc _ _) .raise (p3.mono (by omega) (by omega))
  go
  have ea2 : w2.ctl.a = w.ctl.a := by rw [p3.same]
  have eb2 : w2.ctl.b = w.ctl.b := by rw [p3.same]
  rw [← t2]
  piece Done.weaken (Done.onlyAtL (step_with (d := d + 3)
    (K := fun (x : List Nat) fl L' _ v2 => fl = .go ∧ (∃ x, w2.store w2.ctl.a = some x ∧ v2 = w2) ∧ L' n!"names" = some (.tup (ns.map nat)) ∧
      L' n!"eligible" = some (.tup (x.map nat)))
    m2 q2 p3.files c2.ea R2.a (fun k => by have := (R2.marks k).1; omega) ?_ ?_) (Host.Own.stepAt _ (by atside)))
    (fun _ _ _ _ _ k => k) (fun _ _ _ k => p3.trans (k.1.ofA c2 k.2) (ma := 1) (mb := 1) (by omega) (by omega))
  · ev [m2, h2, h3, h4]
  · intro x s3 pass st
    obtain ⟨m3, q3, f3, e3, hx⟩ := st.body p3.files pass
    have e0 := e3
    obtain ⟨eo, ec, _, l1, l2, l3, d1, d2, d3⟩ := e3
    have fs := f3.store
    have there := pass.store
    clear p3 hc R R2 c2 hp2 f st h2 h3 h4 t2 m2 q2 pass sv op hz hcell ka2 kb2 ea2 eb2
    ev [m3, eo, ec, Controller_select_1_gens]
    op e4
    have rows : List.map Val.tup (List.map (fun i => [(.lit (.int i) : V)]) (List.take ns.length
        ((List.filter (fun x => decide (12 ≤ x)) (keys x.dev.chunks)).mergeSort fun a b => decide (a ≤ b)))) =
      (Host.Sql.application x.dev ns.length).map fun i => .tup [nat i] := name_rows _
    simp only [bc, m3, hx]
    rw [rows, collect_rows (s := (s3.setEnv e4).alloc (.cursor ((Host.Sql.application x.dev ns.length).map fun i => .tup [nat i])
      (.obj (.neg 0)))) (select_gen1 C s3.next _ _) _ m3 (cell_new _ _), firstOf_rows]
    clear rows
    tr1 [fs, hx]
    simp only [bc]
    returns (.pure _), ⟨⟨?_, fun _ _ => ?_⟩, by rfl, ⟨_, there, by rfl⟩, by simp only [bc], by simp only [bc]⟩
    · exact ((PostM.refl f3 e0).setEnv _ |>.alloc _).setCell _ _ (Nat.le_refl _) (by simp [Adr.own]; omega)
    · simp only [bc, ec, Nat.ne_of_lt l2]
  · intro x fl L s3 w3 m3 q3 ⟨⟨p4, _, _, ⟨hf, ⟨z4, hz4, rfl⟩, l1, l2⟩, _, bu⟩, o4⟩
    have p5 := p3.trans (p4.ofA c2 o4) (ma := 1) (mb := 1) (by omega) (by omega)
    have ka3 : Kept w.ctl.a w w3 := by
      have k := ka2.trans (ea2 ▸ bu.marked)
      obtain ⟨z0, h0⟩ : ∃ z0, w.store w.ctl.a = some z0 := ⟨z4, by rw [← o2'.store _ refs, ← ea2]; exact hz4⟩
      exact ⟨k, z0, h0⟩
    have kb3 : Kept w.ctl.b w w3 := ⟨kb2.marked.trans (.same (by rw [← eb2]; exact o4.store _ c2.refs.symm)
      (by rw [← eb2]; exact p4.others _ c2.refs.symm)), kb2.there⟩
    subst hf
    clear p4 o4 bu hz4 h2 h3 h4 p3 c2 hp2 R R2 sv op hz hcell f
    by_cases e1 : ns = x
    · subst e1
      ev [m3, l1, l2]
      exact .ret rfl m3 q3 (.pure _) ⟨rfl, rfl, l4, g3, ⟨ka3, kb3⟩, p5⟩
    · ev [m3, l1, l2, e1]
      exact .exc rfl m3 q3 (isExc _ _) .raise p5

end BCRun
