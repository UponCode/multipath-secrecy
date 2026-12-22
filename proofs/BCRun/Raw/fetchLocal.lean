import BCRun.FetchSearch
import BCRun.Mark
import BCRun.Raw.stream
import BCRun.Raw.active

set_option autoImplicit false

/-! `Core.fetch_local`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Batch)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- `LocalRequest(session, generation, names)` -/
def localRequestV (b : Batch) : V := .obj (.inst .LocalRequest [labelV b.label, nat b.generation, .tup (b.names.map nat)])

/-- `None` or a batch. -/
def optLocalV : Option Batch → V
  | none => noneV
  | some b => localV b

def fetchLocal_sc : Scope := ⟨[n!"self", n!"request"], [n!"ep"], [], Core_fetchLocal_around.imports⟩

theorem raw_fetchLocal (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (request : Batch)
    (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 2 < 9223372036854775808) (hr : Room r (32 * request.names.length) w) :
    Ends q s.txns (Host.Core.fetchLocal r request) w (supply s.env)
      (fun x v s' w' => v = optLocalV x ∧ PostM 2 r a n s w s' w') (fun s' w' => PostM 2 r a n s w s' w')
      (call C (d + 5) .Core_fetchLocal none y [.obj (.ref c), localRequestV request] [] s) := by
  refine of_tree_shared Core_fetchLocal_same C (d + 4) .Core_fetchLocal none rfl y _ _ s fetchLocal_sc
    [n!"self", n!"request"] false 0 rfl rfl (by rfl) rfl rfl ?_
  have oc := o.cell
  have eo := e.obj
  have ol := o.lt
  have l1 := e.obj_lt; have l2 := e.db_lt; have l3 := e.pend_lt
  obtain ⟨label, generation, names, ids, keys⟩ := request
  ev [Core_fetchLocal_src, Src.eval, Core_fetchLocal_body, Core_fetchLocal_0_gens, Core_fetchLocal_1_gens, h, eo, oc, fetchLocal_sc,
    localRequestV]
  simp only [Host.Core.fetchLocal, tr]
  dsimp only at hr
  have own : s.next ∉ a.own := by simp [Adr.own]; omega
  -- the variable `ep` lives in a cell
  here s0 hs0
  have h0 : s0.mode = .live := by rw [← hs0]; exact h
  have q0 : q → Quiet s0.env := by rw [← hs0]; exact hq
  have u0 : supply s.env = supply s0.env := by rw [← hs0]; rfl
  have x0 : s0.next = s.next + 1 := by rw [← hs0]; rfl
  have p0 : Post r a n s w s0 w := by rw [← hs0]; exact (PostM.refl f e).alloc _
  clear hs0
  rw [u0]
  onward p0, e0 f0 fs0
  have o0 := o.grow p0.grow
  have oc0 := o0.cell
  callee raw_stream q C (d + 1) _ s0 w r a _ c h0 q0 f0 e0 o0 .bob hl
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  here s1 hs1
  have h1 : s1.mode = .live := by rw [← hs1]; exact h0
  have q1 : q → Quiet s1.env := by rw [← hs1]; exact q0
  have u1 : supply s0.env = supply s1.env := by rw [← hs1]; rfl
  have x1 : s1.next = s0.next := by rw [← hs1]; rfl
  have v1 : s1.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by rw [← hs1]; exact cell_same _ _ _
  have p1 : Post r a n s w s1 w := by rw [← hs1]; exact p0.setCell _ _ (Nat.le_refl _) own
  clear hs1 h0 q0 p0 e0 f0 fs0 o0 oc0
  rw [u1]
  onward p1, e1 f1 fs1
  have o1 := o.grow p1.grow
  have oc1 := o1.cell
  have t1 : s1.txns.lookup a.db = none := by rw [p1.grow.txns]; exact ht
  callee raw_active q C d _ s1 w r a _ c h1 q1 f1 e1 o1 t1 (fun x => by have := hm x; omega)
  intro v s2 _ w2 h2 q2 ⟨hv, ha, mk, p2⟩
  subst v
  have v2 : s2.cell s.next = some (.var (some (.obj (.ref a.obj)))) :=
    (p2.grow.cells _ (by omega) own).trans v1
  have x2 := p2.grow.next
  obtain ⟨z0, hz0, _⟩ := ha hrole
  have p2 := PostM.next (c := 1) p1 e1 p2 (by omega)
  onward p2, e2 f2 fs2
  have eo2 := e2.obj
  clear h1 q1 e1 f1 fs1 o1 oc1
  splits
  all_goals try (raises .raise, (PostM.mono (c := 2) p2 (by omega)))
  rename_i hlabel hdepth hlen1 hlen2
  search names_gen C s2.next _ names, outside
  rw [any_outside]
  have own2 : s2.next ∉ a.own := by simp [Adr.own]; omega
  by_cases hrange : (names.any fun n => !(decide (12 ≤ n) && decide (n < 2147483648))) = true
  · rw [hrange]
    go
    raises .raise, (((p2.mono (by omega) : PostM 2 r a n s w s2 w2).alloc _).setCell _ _ (by omega) own2)
  have hrange := Bool.eq_false_iff.mpr hrange
  rw [hrange]
  go
  -- the four cells of the tests
  have p3 : ∀ {m} (_ : Ep s2 w2 r a m) (s3 : St), s3 = ((((s2.alloc (.iter (names.map nat))).setCell s2.next
      (.iter (leftOver true outside (names.map nat)))).alloc (.set ((dedupN [] names).map nat))).alloc
        (.list (((dedupN [] names).mergeSort).map nat))) →
      Post r a m s2 w2 s3 w2 := by
    rintro m e2 _ rfl
    exact ((((PostM.refl f2 e2).alloc _).setCell _ _ (Nat.le_refl _) own2).alloc _).alloc _
  by_cases hsorted : names.Pairwise (· < ·)
  rotate_left
  · have hne : ¬(dedupN [] names).mergeSort = names := fun e => hsorted ((sorted_names names).mp e)
    simp only [bc, h2, hne]
    splits
    raises .raise, (p2.next e2 (p3 e2 _ rfl) (by omega))
  have heq : (dedupN [] names).mergeSort = names := (sorted_names names).mpr hsorted
  simp only [bc, heq]
  splits
  here s3 hs3
  have h3 : s3.mode = .live := by rw [← hs3]; exact h2
  have q3 : q → Quiet s3.env := by rw [← hs3]; exact q2
  have u3 : supply s2.env = supply s3.env := by rw [← hs3]; rfl
  have v3 : s3.cell s.next = some (.var (some (.obj (.ref a.obj)))) := by
    rw [← hs3]; simp only [bc, v2]
  have x3 : s2.next ≤ s3.next := by rw [← hs3]; simp only [bc]; omega
  have p3 := p2.next (c := 1) e2 (p3 e2 s3 (by rw [← hs3, heq])) (by omega)
  clear hs3 p2 e2 f2 fs2 eo2
  rw [u3]
  onward p3, e3 f3 fs3
  have t3 : s3.txns.lookup a.db = none := by rw [p3.grow.txns]; exact ht
  have m3 := p3.mark
  rw [← p3.grow.txns]
  piece Done.weaken (step_with (K := fun x fl _ _ _ => fl = .ret (optLocalV x)) h3 q3 f3 e3 t3 (fun x => by have := hm x; omega)
    (by ev [h3, e3.obj, v3]) ?_) (fun _ _ _ _ _ k => k) (fun _ _ _ hE => p3.next e3 hE (Nat.le_refl 2))
  rotate_left
  · intro x fl L s4 w4 h4 q4 ⟨p4, _, _, hf, _, _⟩
    subst fl
    have p := p3.next e3 p4 (Nat.le_refl 2)
    ev []
    returns (.pure _), ⟨rfl, p⟩
  · intro z s4 zz st
    obtain ⟨h4, q4, f4, e4, hx⟩ := st.body f3 zz
    have hz : w2.store r = some z := zz.store
    have v4 : s4.cell s.next = some (.var (some (.obj (.ref a.obj)))) := (st.cells _ (by omega)).trans v3
    have x4 := st.next
    clear st zz h3 q3 u3 v3 p3 f3 fs3 e3
    ev [h4, v4]
    have hall : ∀ i ∈ names, i < 2147483648 := fun i hi => by
      have := List.any_eq_false.mp hrange i hi
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or] at this
      omega
    calleeL search_step q C (d + 3) s4 w2 r a _ s.next z h4 q4 f4 e4 hx v4 names hall (by omega)
    intro v s5 x w5 h5 q5 ⟨hv, hw, v5, p5⟩ _
    subst v
    subst w5
    have c5 := (v5 a.db e4.db_lt).trans e4.conn
    have v5 := (v5 s.next (by omega)).trans v4
    onward p5, e5 f5 fs5
    splits
    · returns (.pure _), ⟨⟨p5, fun _ _ => c5⟩, rfl⟩
    calleeL raw_localBatch q C (d + 2) _ s5 w2 r a _ h5 q5 f5 e5 names (mk.room hz0 hr) (by intro e; subst e; simp at hlen1)
    intro v s6 x w6 h6 q6 ⟨hv, ht6, p6⟩ _
    subst v
    go
    returns (.pure _), ⟨⟨p5.next e5 p6, fun _ k => ?_⟩, rfl⟩
    exact (tally_changed hz ht6 (by omega) (by rw [p6.files.store, f4.store]; exact k)).elim

end BCRun
