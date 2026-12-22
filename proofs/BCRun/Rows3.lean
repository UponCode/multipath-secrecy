import BCRun.Gens2

set_option autoImplicit false

/-! `x for .. in db.execute(..)`: a generator expression over a cursor. As `collect_gen` for an iterator. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Part)

theorem collect_rows_loop {C : Crypto} {run : Runner} {f : Fn} {n0 : Nat} {sc : Scope} {tgt elt : Expr} {k : Nat}
    {L0 : PyBC.Env Obj} {s : St} {e : V → V} {m : V} : ∀ (vs : List V) (n : Nat) (L : PyBC.Env Obj) (t : St),
      vs.length < n → t.mode = .live → t.cell k = some (.cursor vs m) → (∀ j, j ≠ k → t.cell j = s.cell j) →
      Agree tgt.targets L0 L → EltIs (prims C run f collectYield) n0 sc tgt elt k L0 s vs e →
      ∃ L', (prims C run f collectYield).loop none (.obj (.ref k))
        (genRound (prims C run f collectYield) n0 sc tgt elt) n L t =
        some (.ok .go, L', (t.setCell k (.cursor [] m)).setOut ((vs.map e).reverse ++ t.out))
  | _, 0, _, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | [], n + 1, L, t, _, ht, hk, _, _, _ => ⟨L, by
      simp only [bc, ht, hk, List.map_nil, List.reverse_nil]
      rw [setCell_same hk]; rfl⟩
  | v :: vs, n + 1, L, t, hn, ht, hk, hj, ha, he => by
    have live' : (t.setCell k (.cursor vs m)).mode = .live := ht
    have cells' : ∀ j, j ≠ k → (t.setCell k (.cursor vs m)).cell j = s.cell j := fun j x => by
      rw [cell_setCell, ite_eq_right x]; exact hj j x
    obtain ⟨L', ha', h1, h2⟩ := he v (List.mem_cons_self) L _ ha live' cells'
    have h3 := genRound_app _ n0 sc tgt elt v L L' _ _ h1 h2
    obtain ⟨L'', g⟩ := collect_rows_loop vs n L' ((t.setCell k (.cursor vs m)).setOut (e v :: t.out)) (by simpa using hn)
      live' (cell_same _ _ _) cells' ha' (fun v x => he v (List.mem_cons_of_mem _ x))
    refine ⟨L'', ?_⟩
    rw [loop_succ]
    simp only [bc, ht, hk, h3, collectYield]
    rw [g]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 3
    show ((t.setCell k _).setCell k _).setOut _ = _
    rw [setCell_setCell]; rfl

/-- **All values of a generator expression over the rows of a query**, in order. -/
theorem collect_rows {C : Crypto} {f : Fn} {i : Nat} {cells : List V} {k : Nat} {s : St} {vs : List V} {e : V → V} {m : V}
    (g : GenOf C f i cells k s vs e) (d : Nat) (h : s.mode = .live) (hk : s.cell k = some (.cursor vs m)) :
    collectGen (call C (d + 1)) f i cells (.obj (.ref k)) s = (.ok (vs.map e), s.setCell k (.cursor [] m)) := by
  have run : call C (d + 1) f (some i) collectYield [.obj (.ref k)] cells (s.setOut []) =
      (.ok noneV, (s.setCell k (.cursor [] m)).setOut (vs.map e).reverse) := by
    refine of_tree g.same C d f (some i) g.code collectYield _ _ (s.setOut []) g.sc g.xs true (vs.length + 1) rfl
      g.count g.scope g.plain rfl g.names (P := fun r => r = _) ?_
    have first : (bindAll g.xs (.obj (.ref k) :: cells)) dot0 = some (.obj (.ref k)) := by
      rw [← g.names]; rfl
    obtain ⟨L', l⟩ := collect_rows_loop (C := C) (run := call C d) (f := f) (s := s) vs (vs.length + 1)
      (bindAll g.xs (.obj (.ref k) :: cells)) (s.setOut []) (Nat.lt_succ_self _) h hk (fun _ _ => rfl)
      (fun _ _ => rfl) (g.value _ _)
    refine ⟨_, ?_, rfl⟩
    rw [List.cons_append, List.nil_append, gen_eval _ _ _ _ _ _ _ _ (.obj (.ref k))]
    · rw [l]
      simp only [bc, List.append_nil]
      rfl
    · unfold Ops.loadName; rw [g.first, first]; rfl
    · have h' : (s.setOut []).mode = .live := h
      have hk' : (s.setOut []).cell k = some (.cursor vs m) := hk
      simp only [bc, h', hk']
  unfold collectGen collect
  show (match call C (d + 1) f (some i) collectYield [.obj (.ref k)] cells (s.setOut []) with
    | (.ok _, t) => (.ok t.out.reverse, t.setOut s.out)
    | (.error e, t) => (.error e, t.setOut s.out) : Except V (List V) × St) = _
  rw [run]
  simp only [bc, List.reverse_reverse]
  rfl

end BCRun
