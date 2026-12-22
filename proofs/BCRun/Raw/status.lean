import BCRun.StatusBlock

set_option autoImplicit false

/-! `Core.status`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Store Device Handle Spot Status Word)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- What a block that has written nothing leaves of the store and of the handle, whether the mark has moved or not. -/
structure Marked (r : Ref) (w w' : World) : Prop where
  store : ∀ x, w.store r = some x → ∃ m, w'.store r = some {x with mark := m}
  handle : ∃ m, w'.handle r = {w.handle r with mark := m}

theorem Bump.marked {r : Ref} {w w' : World} (b : Bump r w w') : Marked r w w' := by
  rcases b with rfl | rfl
  · exact ⟨fun x h => ⟨x.mark, h⟩, ⟨_, rfl⟩⟩
  · refine ⟨fun x h => ⟨(w.handle r).mark + 1, ?_⟩, ⟨(w.handle r).mark + 1, ?_⟩⟩
    · simp [markAnchor, markHandle, markStore, h]
    · simp [markAnchor, markHandle, markStore]

/-- `status()`: the dictionary holds what the translation returns. -/
theorem raw_status (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (ht : s.txns.lookup a.db = none)
    (hm : q → (w.handle r).mark + 1 < 9223372036854775808) :
    Ends q s.txns (Host.Core.status r) w (supply s.env)
      (fun x v s' w' => (∃ z i kvs, w.store r = some z ∧ x = statusOf (w.handle r) z.dev ∧ v = .obj (.ref i) ∧
        s'.cell i = some (.dict kvs) ∧ s.next ≤ i ∧ i < s'.next ∧ StatusV (w.handle r) z.dev kvs) ∧ Marked r w w' ∧
        PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 3) .Core_status none y [.obj (.ref c)] [] s) := by
  refine of_tree Core_status_same C (d + 2) .Core_status none rfl y _ _ s status_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  rw [status_eq]
  unfold Core_status_src Src.eval
  dsimp only
  rw [status_tree]
  ev [h, o.cell, e.obj]
  obtain ⟨L1, hL1⟩ : ∃ L1, L1 = PyBC.Env.set (bindAll [n!"self"] [(.obj (.ref c) : V)]) n!"ep" (some (.obj (.ref a.obj))) := ⟨_, rfl⟩
  have m0 : L1 n!"self" = some (.obj (.ref c)) := by rw [hL1]; simp only [bc]
  have m1 : L1 n!"ep" = some (.obj (.ref a.obj)) := by rw [hL1]; simp only [bc]
  rw [← hL1]
  piece step_with (K := fun x fl L' s2 w2 => fl = .go ∧ w2 = w ∧ s.next ≤ s2.next ∧ ∃ z, w.store r = some z ∧ StatusL (w.handle r) z.dev a c L' ∧
    x = statusX (w.handle r) z) h hq f e ht hm (by ev [h, e.obj, m1]) ?_
  · intro x s1 z st
    obtain ⟨h1, q1, f1, e1, _⟩ := st.body f z
    have o1 : Co s1 c a := ⟨(st.cells _ o.lt).trans o.cell, by have := st.next; have := o.lt; omega, o.own⟩
    have p1 : Post r a n s1 w s1 w := .refl f1 e1
    refine Done.weaken (status_inner q C (d + 1) y s1 w r a n c h1 q1 f1 e1 o1 L1 m0 m1 _
      (statusBlock_reads q r w (supply s1.env))) ?_ ?_
    · intro x fl L' s2 w2 ⟨hf, hw, hwd, g, k⟩
      subst w2
      exact ⟨⟨p1.grow0 g hwd, fun _ _ => (g.cells _ e1.db_lt List.not_mem_nil).trans e1.conn⟩, hf, rfl,
        Nat.le_trans st.next g.next, k⟩
    · intro L' s2 w2 ⟨hw, hwd, g⟩
      subst w2
      exact Post.fell (p1.grow0 g hwd)
  · intro x fl L s3 w3 h3 q3 ⟨p, s2, w2, ⟨hf, hw, _, z, hz, hl, hx⟩, _, bu⟩
    subst fl w2 x
    have mk := bu.marked
    obtain ⟨m, hm'⟩ := mk.handle
    onward p, e3 f3 fs3
    have o3 : Co s3 c a := o.grow p.grow
    have hl3 : StatusL (w3.handle r) z.dev a c L := by
      rw [hm']; exact ⟨hl.self, hl.ep, hl.blocks, hl.pending, hl.phase, hl.application, hl.startsLeft, hl.missing, hl.masks,
        hl.checks, hl.answers, hl.released⟩
    have here : Here r a c (w3.handle r) s3 :=
      ⟨h3, e3.obj, by obtain ⟨k, ek, pk⟩ := e3.pend; exact ⟨k, ek, pk.empty⟩, o3.cell⟩
    obtain ⟨L', t, i, kvs, he, mo, hc, hi1, hi2, sv⟩ := status_tail_eval C (d + 1) y L s3 here e3.obj_lt e3.pend_lt o3.lt hl3
    ev [he]
    refine Ends.ret (by rw [mo.env]) (mo.mode.trans h3) (by rw [mo.env]; exact q3) (.pure _)
      ⟨⟨z, i, kvs, hz, ?_, rfl, hc, Nat.le_trans p.grow.next hi1, hi2, ?_⟩, mk, p.grow0 mo.grow mo.world⟩
    · rw [hm']; rfl
    · rw [hm'] at sv; exact ⟨sv.state, sv.outstanding, sv.startsLeft, sv.prefixFailed, sv.answersLeft⟩

end BCRun
