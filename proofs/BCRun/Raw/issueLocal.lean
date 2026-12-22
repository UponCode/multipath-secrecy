import BCRun.CoreObj
import BCRun.Raw.stream
import BCRun.Raw.settled
import BCRun.Raw.localBatch
import BCRun.BatchUse
import BCRun.Loop
import BCRun.Mark

set_option autoImplicit false

/-! `Core.issue_local`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def issueLocal_sc : Scope := ⟨[n!"self", n!"blocks", n!"ep", n!"names"], [], [], Core_issueLocal_around.imports⟩

/-- `self.issue_local(blocks)` at Alice. -/
theorem raw_issueLocal (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (blocks : Nat)
    (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 2 < 9223372036854775808)
    (hr : Room r (32 * blocks) w) :
    Ends q s.txns (Host.Core.issueLocal r blocks) w (supply s.env)
      (fun x v s' w' => v = localV x ∧ PostM 2 r a n s w s' w') (fun s' w' => PostM 2 r a n s w s' w')
      (call C (d + 5) .Core_issueLocal none y [.obj (.ref c), nat blocks] [] s) := by
  refine of_tree Core_issueLocal_same C (d + 4) .Core_issueLocal none rfl y _ _ s issueLocal_sc
    [n!"self", n!"blocks"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_issueLocal_src, Src.eval, Core_issueLocal_body, Core_issueLocal_0_gens, h, eo, ec, oc]
  simp only [Host.Core.issueLocal, tr]
  splits
  all_goals try (raises .raise, .refl f e0)
  rename_i hbl
  callee raw_stream q C (d + 1) _ s w r a n c h hq f e0 o0 .alice hl
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  callee raw_settled q C d _ s w r a n c h hq f e0 o0 ht (fun x => by have := hm x; omega)
  intro v s1 _ w1 h1 q1 ⟨hv, ⟨z0, hz0, _⟩, mk, p1⟩
  onward p1, e1 f1 fs1
  have o1 := o0.grow p1.grow
  have oc1 := o1.cell
  have t1 : s1.txns.lookup a.db = none := by rw [p1.grow.txns]; exact ht
  have m1 := p1.mark
  rw [← p1.grow.txns]
  subst v
  go
  piece Done.weaken (step_with (K := fun x fl _ _ _ => fl = .ret (localV x)) h1 q1 f1 e1 t1 (fun x => by have := hm x; omega)
    (by ev [h1, e1.obj]) ?_) (fun _ _ _ _ _ k => k) (fun _ _ _ hE => p1.next e1 hE (Nat.le_refl 2))
  rotate_left
  · intro x fl L s4 w4 h4 q4 ⟨p4, _, _, hf, _, _⟩
    subst fl
    have p := p1.next e1 p4 (Nat.le_refl 2)
    ev []
    returns (.pure _), ⟨rfl, p⟩
  · intro z s3 zz st
    obtain ⟨h3, q3, f3, e3, hx⟩ := st.body f1 zz
    have hz : w1.store r = some z := zz.store
    clear st zz
    have eo3 := e3.obj; have ec3 := e3.conn; have fs3 := f3.store
    have b1 := e3.obj_lt; have b2 := e3.db_lt; have b3 := e3.pend_lt; have b4 := e3.obj_db; have b5 := e3.db_pend
    clear e0 o0 ep oc fs h hq f
    try simp only [tr]
    go
    op e5
    go
    have rows : List.map Val.tup (List.map (fun i => [(.lit (.int i) : V)]) (List.take blocks
        ((List.filter (fun x => decide (12 ≤ x)) (keys z.dev.chunks)).mergeSort fun a b => decide (a ≤ b)))) =
      (Host.Sql.application z.dev blocks).map fun i => .tup [nat i] := name_rows _
    rw [rows, collect_rows (s := (s3.setEnv e5).alloc (.cursor ((Host.Sql.application z.dev blocks).map fun i => .tup [nat i])
      (.obj (.neg 0)))) (issueLocal_gen C s3.next _ _) _ h3 (cell_new _ _), firstOf_rows]
    tr1 [fs3, hx]
    generalize Host.Sql.application z.dev blocks = ns
    splits
    · raises .raise, (by posts f3)
    rename_i hns
    here s5 hs5
    have p5 : ∀ {m}, Ep s3 w1 r a m → Post r a m s3 w1 s5 w1 := by
      subst hs5; intro m e3
      exact ((PostM.refl f3 e3).setEnv _ |>.alloc _).setCell _ _ (Nat.le_refl _) (by simp [Adr.own]; omega)
    have p5 := p5 e3
    have h5 : s5.mode = .live := by rw [← hs5]; exact h3
    have q5 : q → Quiet s5.env := by rw [← hs5]; exact ‹q → Quiet e5›
    have u5 : supply s5.env = supply s3.env := by rw [← hs5]; exact ‹supply e5 = _›
    clear hs5
    onward p5, e6 f6 fs6
    calleeL raw_localBatch q C (d + 2) _ s5 w1 r a _ h5 q5 f6 e6 ns
      (by rw [hns]; exact mk.room hz0 hr) (by intro e; subst e; simp at hns; omega)
    intro v s6 x w6 h6 q6 ⟨hv, ht6, p6⟩ _
    subst v
    go
    returns (.pure _), ⟨⟨p5.next e6 p6, fun _ k => ?_⟩, rfl⟩
    exact (tally_changed hz ht6 (by omega) (by rw [p6.files.store, fs3]; exact k)).elim


end BCRun
