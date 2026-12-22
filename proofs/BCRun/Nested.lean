import BCRun.Gens2

set_option autoImplicit false

/-! Generator expressions with two loops: `e(v, u) for v in vs for u in us(v)`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Part)

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

@[bc] theorem val_joined (e e' : Expr) (es : Exprs) : (evalE O n sc (.joined (.cons e (.cons e' es)))).val L cur s =
    thenE (evalEs O n sc (.cons e (.cons e' es)) L cur s) fun vs s => some (O.opc .joinStr vs cur s) := by
  simp only [evalE, EvE.of, em_bind]; eta
@[bc] theorem val_joined1 (e : Expr) : (evalE O n sc (.joined (.cons e .nil))).val L cur s = (evalE O n sc e).val L cur s := by
  simp only [evalE, EvE.of]
@[bc] theorem val_formatted (e : Expr) : (evalE O n sc (.formatted e .absent)).val L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => some (O.opc .format [v] cur s) := by
  simp only [evalE, EvE.of, em_bind]; eta
@[bc] theorem val_formattedSpec (e : Expr) (es : Exprs) : (evalE O n sc (.formatted e (.joined es))).val L cur s =
    thenE ((evalE O n sc e).val L cur s) fun v s => thenE ((evalE O n sc (.joined es)).val L cur s) fun f s =>
      some (O.opc .formatSpec [v, f] cur s) := by
  have k : evalE O n sc (.formatted e (.joined es)) = .of O (fun L cur => do
      let v ← (evalE O n sc e).val L cur
      let f ← (evalE O n sc (.joined es)).val L cur
      O.call .formatSpec [v, f] cur) := by
    conv => lhs; rw [evalE.eq_def]
  rw [k]
  simp only [EvE.of, em_bind]
  congr 1; funext v s; simp only [em_bind]; eta
end

/-- What the run of such a generator leaves: new cells, and an iterator in the cell `k` that is used up. -/
structure Past (k : Nat) (s t : St) : Prop where
  mode : t.mode = s.mode
  env : t.env = s.env
  world : t.world = s.world
  txns : t.txns = s.txns
  saves : t.saves = s.saves
  next : s.next ≤ t.next
  cells : ∀ j, j < s.next → j ≠ k → t.cell j = s.cell j

/-- One round of the outer loop. -/
def genRound2 (O : Ops Obj St) (n : Nat) (sc : Scope) (tgt tgt2 itr2 elt : Expr) (v : V) : SM Obj St (Flow Obj) := do
  store O n sc tgt v none
  if ← lift fun L => evalIfs O n sc .nil L none then
    evalGens O n sc (.cons tgt2 itr2 .nil .nil) none (yieldOne O n sc elt) none
  else pure .go

theorem genRound2_app (O : Ops Obj St) (n : Nat) (sc : Scope) (tgt tgt2 itr2 elt : Expr) (v : V) (L L' : PyBC.Env Obj)
    (s s1 : St) (x it : V) (h1 : store O n sc tgt v none L s = some (.ok (), L', s))
    (h2 : (evalE O n sc itr2).val L' none s = some (.ok x, s)) (h3 : O.opc .iter [x] none s = (.ok it, s1))
    (h4 : O.opc .iter [it] none s1 = (.ok it, s1)) :
    genRound2 O n sc tgt tgt2 itr2 elt v L s = O.loop none it (genRound O n sc tgt2 elt) n L' s1 := by
  unfold genRound2
  simp only [bc, h1, evalIfs, evalGens, h2, h3, h4]
  rfl

theorem gen_eval2 (O : Ops Obj St) (n : Nat) (sc : Scope) (tgt itr tgt2 itr2 elt : Expr) (L : PyBC.Env Obj) (s : St) (it : V)
    (h : O.loadName sc dot0 L none s = some (.ok it, s)) (hi : O.opc .iter [it] none s = (.ok it, s)) :
    (Src.genexp elt (.cons tgt itr .nil (.cons tgt2 itr2 .nil .nil))).eval O n sc L s =
      O.loop none it (genRound2 O n sc tgt tgt2 itr2 elt) n L s := by
  dsimp only [Src.eval]
  rw [ite_eq_right (by simp [Gens.count])]
  simp only [bc, h, evalGens, hi]
  rfl

/-- The hypotheses about a captured generator expression with two loops. -/
structure GenOf2 (C : Crypto) (f : Fn) (i : Nat) (cells : List V) (k n : Nat) (s : St) (vs : List V) (us : V → List V)
    (e : V → V → V) where
  tgt : Expr
  itr : Expr
  tgt2 : Expr
  itr2 : Expr
  elt : Expr
  cx : Around
  c : Code
  same : SameRuns (.genexp elt (.cons tgt itr .nil (.cons tgt2 itr2 .nil .nil))) cx c
  code : codeOf f (some i) = some c
  sc : Scope
  scope : (Src.genexp elt (.cons tgt itr .nil (.cons tgt2 itr2 .nil .nil))).scope cx = sc
  plain : sc.cell = []
  first : sc.kind dot0 = .fast
  xs : List Name
  names : dot0 :: (Src.genexp elt (.cons tgt itr .nil (.cons tgt2 itr2 .nil .nil))).closure cx.outer = xs
  count : cells.length = ((Src.genexp elt (.cons tgt itr .nil (.cons tgt2 itr2 .nil .nil))).closure cx.outer).length
  value : ∀ (run : Runner) (y : Yield), ∀ v ∈ vs, ∀ L t, Agree (tgt.targets ++ tgt2.targets) (bindAll xs (.obj (.ref k) :: cells)) L →
    t.mode = .live → s.next ≤ t.next → (∀ j, j < s.next → j ≠ k → t.cell j = s.cell j) →
    ∃ L', Agree (tgt.targets ++ tgt2.targets) (bindAll xs (.obj (.ref k) :: cells)) L' ∧
      store (prims C run f y) n sc tgt v none L t = some (.ok (), L', t) ∧
      (evalE (prims C run f y) n sc itr2).val L' none t = some (.ok (.tup (us v)), t) ∧
      EltIs (prims C run f y) n sc tgt2 elt t.next L' (t.alloc (.iter (us v))) (us v) (e v)

theorem collect2_loop {C : Crypto} {run : Runner} {f : Fn} {n0 : Nat} {sc : Scope} {tgt tgt2 itr2 elt : Expr} {k : Nat}
    {L0 : PyBC.Env Obj} {s : St} {us : V → List V} {e : V → V → V} (hs : k < s.next) : ∀ (vs : List V) (n : Nat) (L : PyBC.Env Obj) (t : St),
      vs.length < n → (∀ v ∈ vs, (us v).length < n0) → t.mode = .live → t.cell k = some (.iter vs) → s.next ≤ t.next →
      (∀ j, j < s.next → j ≠ k → t.cell j = s.cell j) → Agree (tgt.targets ++ tgt2.targets) L0 L →
      (∀ v ∈ vs, ∀ L t, Agree (tgt.targets ++ tgt2.targets) L0 L → t.mode = .live → s.next ≤ t.next →
        (∀ j, j < s.next → j ≠ k → t.cell j = s.cell j) →
        ∃ L', Agree (tgt.targets ++ tgt2.targets) L0 L' ∧
          store (prims C run f collectYield) n0 sc tgt v none L t = some (.ok (), L', t) ∧
          (evalE (prims C run f collectYield) n0 sc itr2).val L' none t = some (.ok (.tup (us v)), t) ∧
          EltIs (prims C run f collectYield) n0 sc tgt2 elt t.next L' (t.alloc (.iter (us v))) (us v) (e v)) →
      ∃ L' t', (prims C run f collectYield).loop none (.obj (.ref k))
        (genRound2 (prims C run f collectYield) n0 sc tgt tgt2 itr2 elt) n L t = some (.ok .go, L', t') ∧
        Past k t t' ∧ t'.out = (vs.flatMap fun v => (us v).map (e v)).reverse ++ t.out
  | _, 0, _, _, hn, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | [], n + 1, L, t, _, _, ht, hk, _, _, _, _ => ⟨L, t, by
      simp only [bc, ht, hk], ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ _ => rfl⟩, by simp⟩
  | v :: vs, n + 1, L, t, hn, hm, ht, hk, hx, hj, ha, he => by
    have live' : (t.setCell k (.iter vs)).mode = .live := ht
    have cells' : ∀ j, j < s.next → j ≠ k → (t.setCell k (.iter vs)).cell j = s.cell j := fun j l x => by
      rw [cell_setCell, ite_eq_right x]; exact hj j l x
    obtain ⟨L1, a1, h1, h2, h3⟩ := he v List.mem_cons_self L _ ha live' hx cells'
    have kt : k ≠ t.next := by omega
    obtain ⟨L2, g⟩ := collect_loop (C := C) (run := run) (f := f) (us v) n0 L1 ((t.setCell k (.iter vs)).alloc (.iter (us v)))
      (hm v List.mem_cons_self) ht (cell_new _ _) (fun _ _ => rfl) (fun _ _ => rfl) h3
    have r := genRound2_app (prims C run f collectYield) n0 sc tgt tgt2 itr2 elt v L L1 (t.setCell k (.iter vs))
      ((t.setCell k (.iter vs)).alloc (.iter (us v))) _ (.obj (.ref t.next)) h1 h2 (by simp only [bc, ht]) (by simp only [bc, ht])
    have a2 : Agree (tgt.targets ++ tgt2.targets) L0 L2 := fun j m => by
      rw [g.1 j fun m' => m (List.mem_append_right _ m')]; exact a1 j m
    generalize ht2 : (((t.setCell k (.iter vs)).alloc (.iter (us v))).setCell t.next (.iter [])).setOut
      (((us v).map (e v)).reverse ++ t.out) = t2 at g
    have nx : t2.next = t.next + 1 := by subst ht2; rfl
    have cs : ∀ j, j < t.next → t2.cell j = (t.setCell k (.iter vs)).cell j := fun j l => by
      subst ht2
      have : j ≠ t.next := Nat.ne_of_lt l
      show (((t.setCell k (.iter vs)).alloc _).setCell _ _).cell j = _
      rw [cell_setCell, ite_eq_right this, cell_alloc]
      exact ite_eq_right this
    obtain ⟨L3, t3, g3, p3, o3⟩ := collect2_loop hs vs n L2 t2 (by simpa using hn) (fun v x => hm v (List.mem_cons_of_mem _ x))
      (by subst ht2; exact ht) ((cs k (by omega)).trans (cell_same _ _ _)) (by omega)
      (fun j l x => (cs j (by omega)).trans (cells' j l x)) a2 (fun v x => he v (List.mem_cons_of_mem _ x))
    refine ⟨L3, t3, ?_, ?_, ?_⟩
    · rw [loop_succ]
      simp only [bc, ht, hk, r]
      rw [show (prims C run f collectYield).loop none (.obj (.ref t.next)) _ n0 L1 _ = _ from g.2]
      rw [← ht2] at g3
      simp only [bc]
      exact g3
    · exact ⟨p3.mode.trans (by subst ht2; rfl), p3.env.trans (by subst ht2; rfl), p3.world.trans (by subst ht2; rfl),
        p3.txns.trans (by subst ht2; rfl), p3.saves.trans (by subst ht2; rfl), by have := p3.next; omega,
        fun j l x => (p3.cells j (by omega) x).trans ((cs j l).trans (by rw [cell_setCell, ite_eq_right x]))⟩
    · rw [o3, ← ht2, List.flatMap_cons, List.reverse_append, List.append_assoc]; rfl

/-- **All values of a generator expression with two loops**, in order. -/
theorem collect2_gen {C : Crypto} {f : Fn} {i : Nat} {cells : List V} {k n : Nat} {s : St} {vs : List V} {us : V → List V}
    {e : V → V → V} (g : GenOf2 C f i cells k n s vs us e) (d : Nat) (h : s.mode = .live) (hk : s.cell k = some (.iter vs))
    (hs : k < s.next) (hn : vs.length < n) (hm : ∀ v ∈ vs, (us v).length < n) :
    ∃ t, collectGen (call C (d + 1)) f i cells (.obj (.ref k)) s = (.ok (vs.flatMap fun v => (us v).map (e v)), t) ∧
      Past k s t ∧ t.out = s.out := by
  have run : ∃ t, call C (d + 1) f (some i) collectYield [.obj (.ref k)] cells (s.setOut []) = (.ok noneV, t) ∧
      Past k s t ∧ t.out = (vs.flatMap fun v => (us v).map (e v)).reverse := by
    refine of_tree g.same C d f (some i) g.code collectYield _ _ (s.setOut []) g.sc g.xs true n rfl
      g.count g.scope g.plain rfl g.names (P := fun r => ∃ t, r = (.ok noneV, t) ∧
        Past k s t ∧ t.out = (vs.flatMap fun v => (us v).map (e v)).reverse) ?_
    have first : (bindAll g.xs (.obj (.ref k) :: cells)) dot0 = some (.obj (.ref k)) := by
      rw [← g.names]; rfl
    obtain ⟨L', t, l, p, o⟩ := collect2_loop (C := C) (run := call C d) (f := f) (s := s) hs vs n
      (bindAll g.xs (.obj (.ref k) :: cells)) (s.setOut []) hn hm h hk (Nat.le_refl _) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (g.value _ _)
    refine ⟨(.ok noneV, t), ?_, t, rfl, ⟨p.mode, p.env, p.world, p.txns, p.saves, p.next, p.cells⟩, ?_⟩
    · rw [List.cons_append, List.nil_append, gen_eval2 _ _ _ _ _ _ _ _ _ _ (.obj (.ref k))]
      · rw [l]; rfl
      · unfold Ops.loadName; rw [g.first, first]; rfl
      · have h' : (s.setOut []).mode = .live := h
        have hk' : (s.setOut []).cell k = some (.iter vs) := hk
        simp only [bc, h', hk']
    · rw [o]; exact List.append_nil _
  obtain ⟨t, run, p, o⟩ := run
  refine ⟨t.setOut s.out, ?_, ⟨p.mode, p.env, p.world, p.txns, p.saves, p.next, p.cells⟩, rfl⟩
  unfold collectGen collect
  show (match call C (d + 1) f (some i) collectYield [.obj (.ref k)] cells (s.setOut []) with
    | (.ok _, t) => (.ok t.out.reverse, t.setOut s.out)
    | (.error e, t) => (.error e, t.setOut s.out) : Except V (List V) × St) = _
  rw [run]
  simp only [o, List.reverse_reverse]

end BCRun
