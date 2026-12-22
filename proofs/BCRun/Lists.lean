import BCRun.Gens2

set_option autoImplicit false

/-! `any(.. for .. in xs)` where `xs` is a list on the heap. As `search_gen` for an iterator that holds its values. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Part)

theorem search_list_loop {C : Crypto} {run : Runner} {f : Fn} {stop : Bool} {n0 : Nat} {sc : Scope} {tgt elt : Expr}
    {k j : Nat} {L0 : PyBC.Env Obj} {s : St} {us : List V} {e : V → V} {p : V → Bool} (jk : j ≠ k)
    (hl : s.cell j = some (.list us)) (he : EltIs (prims C run f (searchYield stop)) n0 sc tgt elt k L0 s us e)
    (hp : ∀ v ∈ us, ∀ t : St, (∀ i, i ≠ k → t.cell i = s.cell i) → truthV t (e v) = some (p v)) :
    ∀ (vs : List V) (m n : Nat) (L : PyBC.Env Obj) (t : St), us.drop m = vs → vs.length < n →
      t.mode = .live → t.cell k = some (.iterList j m) → (∀ i, i ≠ k → t.cell i = s.cell i) →
      Agree tgt.targets L0 L →
      ∃ L' m', (prims C run f (searchYield stop)).loop none (.obj (.ref k))
        (genRound (prims C run f (searchYield stop)) n0 sc tgt elt) n L t =
        some (if vs.any (fun v => decide (p v = stop)) then .error haltV else .ok .go, L',
          (t.setCell k (.iterList j m')).setMode
            (if vs.any (fun v => decide (p v = stop)) then .idle else .live))
  | _, _, 0, _, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | [], m, n + 1, L, t, hd, _, ht, hk, hi, _ => ⟨L, m, by
      have c : t.cell j = some (.list us) := (hi j jk).trans hl
      have g : us[m]? = none := List.getElem?_eq_none (List.drop_eq_nil_iff.mp hd)
      simp only [bc, ht, hk, c, g, List.any_nil]
      rw [setCell_same hk, setMode_live ht]⟩
  | v :: vs, m, n + 1, L, t, hd, hn, ht, hk, hi, ha => by
    have c : t.cell j = some (.list us) := (hi j jk).trans hl
    have g : us[m]? = some v := by
      have := congrArg (fun l => l[0]?) hd
      simpa using this
    have hd' : us.drop (m + 1) = vs := by
      rw [← List.tail_drop, hd]; rfl
    have hv : v ∈ us := List.mem_of_getElem? g
    have live' : (t.setCell k (.iterList j (m + 1))).mode = .live := ht
    have cells' : ∀ i, i ≠ k → (t.setCell k (.iterList j (m + 1))).cell i = s.cell i := fun i x => by
      rw [cell_setCell, ite_eq_right x]; exact hi i x
    obtain ⟨L', ha', h1, h2⟩ := he v hv L _ ha live' cells'
    have h3 := genRound_app _ n0 sc tgt elt v L L' _ _ h1 h2
    have tr := hp v hv _ cells'
    rw [loop_succ]
    simp only [bc, ht, hk, c, g, h3]
    by_cases b : p v = stop
    · refine ⟨L', m + 1, ?_⟩
      simp only [bc, searchYield, tr, b, List.any_cons]
    · obtain ⟨L'', m', g⟩ := search_list_loop jk hl he hp vs (m + 1) n L' _ hd' (by simpa using hn) live'
        (cell_same _ _ _) cells' ha'
      refine ⟨L'', m', ?_⟩
      simp only [bc, searchYield, tr, b, List.any_cons]
      rw [g, setCell_setCell]

/-- **`any` over a generator expression whose iterator walks the list in the cell `j`.** -/
theorem any_list {C : Crypto} {f : Fn} {i : Nat} {cells : List V} {k j : Nat} {s : St} {us : List V} {e : V → V}
    (g : GenOf C f i cells k s us e) (d : Nat) (p : V → Bool) (h : s.mode = .live) (jk : j ≠ k)
    (hl : s.cell j = some (.list us)) (hk : s.cell k = some (.iterList j 0))
    (hp : ∀ v ∈ us, ∀ t : St, (∀ i, i ≠ k → t.cell i = s.cell i) → truthV t (e v) = some (p v)) :
    ∃ m, searchGen (call C (d + 1)) true f i cells (.obj (.ref k)) s =
      (.ok (boolV (us.any p)), s.setCell k (.iterList j m)) := by
  have first : (bindAll g.xs (.obj (.ref k) :: cells)) dot0 = some (.obj (.ref k)) := by
    rw [← g.names]; rfl
  obtain ⟨L', m, l⟩ := search_list_loop (C := C) (run := call C d) (f := f) (stop := true) jk hl (g.value _ _) hp us 0
    (us.length + 1) (bindAll g.xs (.obj (.ref k) :: cells)) s rfl (Nat.lt_succ_self _) h hk (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨m, ?_⟩
  simp only [Bool.decide_eq_true] at l
  have run : call C (d + 1) f (some i) (searchYield true) [.obj (.ref k)] cells s =
      (if us.any p then .error haltV else .ok noneV,
        (s.setCell k (.iterList j m)).setMode (if us.any p then .idle else .live)) := by
    refine of_tree g.same C d f (some i) g.code (searchYield true) _ _ s g.sc g.xs true (us.length + 1) rfl
      g.count g.scope g.plain rfl g.names (P := fun r => r = _) ?_
    refine ⟨_, ?_, rfl⟩
    rw [List.cons_append, List.nil_append, gen_eval _ _ _ _ _ _ _ _ (.obj (.ref k))]
    · rw [l]
      by_cases a : us.any p = true
      · simp only [a, ite_true]
        unfold wrap
        simp only [bc]
        rfl
      · simp only [a, bc]
    · unfold Ops.loadName; rw [g.first, first]; rfl
    · simp only [bc, h, hk]
  have live' : (s.setCell k (.iterList j m)).mode = .live := h
  show (match call C (d + 1) f (some i) (searchYield true) [.obj (.ref k)] cells s with
    | (r, s) => match s.mode with
      | .idle => (.ok (boolV true), s.setMode .live)
      | _ => match r with
        | .ok _ => (.ok (boolV !true), s)
        | .error e => (.error e, s) : Res St) = _
  rw [run]
  by_cases a : us.any p = true
  · simp only [a, ite_true]
    show ((.ok (boolV true), ((s.setCell k _).setMode .idle).setMode .live) : Res St) = _
    rw [live_again live']
  · simp only [Bool.not_eq_true] at a
    simp only [a, Bool.false_eq_true, ite_false, setMode_live live', live']
    rfl

theorem collect_list_loop {C : Crypto} {run : Runner} {f : Fn} {n0 : Nat} {sc : Scope} {tgt elt : Expr}
    {k j : Nat} {L0 : PyBC.Env Obj} {s : St} {us : List V} {e : V → V} (jk : j ≠ k)
    (hl : s.cell j = some (.list us)) (he : EltIs (prims C run f collectYield) n0 sc tgt elt k L0 s us e) :
    ∀ (vs : List V) (m n : Nat) (L : PyBC.Env Obj) (t : St), us.drop m = vs → vs.length < n →
      t.mode = .live → t.cell k = some (.iterList j m) → (∀ i, i ≠ k → t.cell i = s.cell i) → Agree tgt.targets L0 L →
      ∃ L' m', (prims C run f collectYield).loop none (.obj (.ref k))
        (genRound (prims C run f collectYield) n0 sc tgt elt) n L t =
        some (.ok .go, L', (t.setCell k (.iterList j m')).setOut ((vs.map e).reverse ++ t.out))
  | _, _, 0, _, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | [], m, n + 1, L, t, hd, _, ht, hk, hi, _ => ⟨L, m, by
      have c : t.cell j = some (.list us) := (hi j jk).trans hl
      have g : us[m]? = none := List.getElem?_eq_none (List.drop_eq_nil_iff.mp hd)
      simp only [bc, ht, hk, c, g, List.map_nil, List.reverse_nil]
      rw [setCell_same hk]; rfl⟩
  | v :: vs, m, n + 1, L, t, hd, hn, ht, hk, hi, ha => by
    have c : t.cell j = some (.list us) := (hi j jk).trans hl
    have g : us[m]? = some v := by
      have := congrArg (fun l => l[0]?) hd
      simpa using this
    have hd' : us.drop (m + 1) = vs := by
      rw [← List.tail_drop, hd]; rfl
    have hv : v ∈ us := List.mem_of_getElem? g
    have live' : (t.setCell k (.iterList j (m + 1))).mode = .live := ht
    have cells' : ∀ i, i ≠ k → (t.setCell k (.iterList j (m + 1))).cell i = s.cell i := fun i x => by
      rw [cell_setCell, ite_eq_right x]; exact hi i x
    obtain ⟨L', ha', h1, h2⟩ := he v hv L _ ha live' cells'
    have h3 := genRound_app _ n0 sc tgt elt v L L' _ _ h1 h2
    obtain ⟨L'', m', g'⟩ := collect_list_loop jk hl he vs (m + 1) n L' ((t.setCell k (.iterList j (m + 1))).setOut (e v :: t.out))
      hd' (by simpa using hn) live' (cell_same _ _ _) cells' ha'
    refine ⟨L'', m', ?_⟩
    rw [loop_succ]
    simp only [bc, ht, hk, c, g, h3, collectYield]
    rw [g']
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 3
    show ((t.setCell k _).setCell k _).setOut _ = _
    rw [setCell_setCell]; rfl

/-- **All values of a generator expression whose iterator walks the list in the cell `j`**, in order. -/
theorem collect_list {C : Crypto} {f : Fn} {i : Nat} {cells : List V} {k j : Nat} {s : St} {us : List V} {e : V → V}
    (g : GenOf C f i cells k s us e) (d : Nat) (h : s.mode = .live) (jk : j ≠ k)
    (hl : s.cell j = some (.list us)) (hk : s.cell k = some (.iterList j 0)) :
    ∃ m, collectGen (call C (d + 1)) f i cells (.obj (.ref k)) s = (.ok (us.map e), s.setCell k (.iterList j m)) := by
  have first : (bindAll g.xs (.obj (.ref k) :: cells)) dot0 = some (.obj (.ref k)) := by
    rw [← g.names]; rfl
  obtain ⟨L', m, l⟩ := collect_list_loop (C := C) (run := call C d) (f := f) jk hl (g.value _ _) us 0
    (us.length + 1) (bindAll g.xs (.obj (.ref k) :: cells)) (s.setOut []) rfl (Nat.lt_succ_self _) h hk (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨m, ?_⟩
  have run : call C (d + 1) f (some i) collectYield [.obj (.ref k)] cells (s.setOut []) =
      (.ok noneV, (s.setCell k (.iterList j m)).setOut (us.map e).reverse) := by
    refine of_tree g.same C d f (some i) g.code collectYield _ _ (s.setOut []) g.sc g.xs true (us.length + 1) rfl
      g.count g.scope g.plain rfl g.names (P := fun r => r = _) ?_
    refine ⟨_, ?_, rfl⟩
    rw [List.cons_append, List.nil_append, gen_eval _ _ _ _ _ _ _ _ (.obj (.ref k))]
    · rw [l]
      simp only [bc, List.append_nil]
      rfl
    · unfold Ops.loadName; rw [g.first, first]; rfl
    · have h' : (s.setOut []).mode = .live := h
      have hk' : (s.setOut []).cell k = some (.iterList j 0) := hk
      simp only [bc, h', hk']
  unfold collectGen collect
  show (match call C (d + 1) f (some i) collectYield [.obj (.ref k)] cells (s.setOut []) with
    | (.ok _, t) => (.ok t.out.reverse, t.setOut s.out)
    | (.error e, t) => (.error e, t.setOut s.out) : Except V (List V) × St) = _
  rw [run]
  simp only [bc, List.reverse_reverse]
  rfl

end BCRun
