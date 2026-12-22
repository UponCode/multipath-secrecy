import BCRun.Lib2
import BCRun.Cells

set_option autoImplicit false

/-!
Generator expressions under `any`, `all` and under functions that take all values.

`search_gen` and `collect_gen` replace the run of the code object of a generator expression with one loop
over a known list by a result written with the list. The element must be a function of the iterated value:
its evaluation changes nothing. `search_gen` keeps Python's order: the iteration ends at the first value
that decides.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Part)

/-! ### Cells -/

open Tree in
theorem Tree.set_set {α : Type} (t : Tree α) (i : Nat) (x y : α) : (t.set i x).set i y = t.set i y := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    have u : ∀ (t : Tree α) z, t.set i z =
        if i = 0 then node (some z) t.parts.2.1 t.parts.2.2
        else if i % 2 = 1 then node t.parts.1 (t.parts.2.1.set (i / 2) z) t.parts.2.2
        else node t.parts.1 t.parts.2.1 (t.parts.2.2.set (i / 2 - 1) z) := fun t z => by rw [Tree.set]
    have pn : ∀ (v : Option α) l r, (node v l r).parts = (v, l, r) := fun _ _ _ => rfl
    rw [u (t.set i x) y, u t y, u t x]
    by_cases h : i = 0
    · simp only [h, ite_true, pn]
    · by_cases h1 : i % 2 = 1
      · simp only [h, h1, ite_false, ite_true, pn, ih (i / 2) (by omega)]
      · simp only [h, h1, ite_false, pn, ih (i / 2 - 1) (by omega)]

open Tree in
theorem Tree.set_get {α : Type} (t : Tree α) (i : Nat) (x : α) (h : t.get i = some x) : t.set i x = t := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    cases t with
    | nil => simp [Tree.get] at h
    | node v l r =>
      rw [Tree.set]
      simp only [Tree.get] at h
      by_cases h0 : i = 0
      · simp only [h0, ite_true] at h ⊢; subst h; rfl
      · by_cases h1 : i % 2 = 1
        · simp only [h0, h1, ite_false, ite_true, Tree.parts] at h ⊢
          rw [ih (i / 2) (by omega) l h]
        · simp only [h0, h1, ite_false, Tree.parts] at h ⊢
          rw [ih (i / 2 - 1) (by omega) r h]

theorem setCell_same {s : St} {i : Nat} {c : Cell} (h : s.cell i = some c) : s.setCell i c = s := by
  simp only [St.setCell, Tree.set_get _ _ _ h]

@[bc] theorem setCell_setCell (s : St) (i : Nat) (c c' : Cell) : (s.setCell i c).setCell i c' = s.setCell i c' := by
  simp only [St.setCell, Tree.set_set]

/-! ### Making a generator -/

section
open Lean Meta Simp

/-- Evaluate a closed list of names. -/
def evalNames (e : Lean.Expr) : SimpM Step := do
  let mut l := e
  let mut out : Array Lean.Expr := #[]
  for _ in [0:64] do
    l ← withDefault (whnf l)
    match l.getAppFnArgs with
    | (``List.nil, #[α]) =>
      let r ← mkListLit α out.toList
      return .visit {expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r))}
    | (``List.cons, #[_, x, xs]) => out := out.push (← withDefault (whnf x)); l := xs
    | _ => return .continue
  return .continue

simproc [bc] reduceClosure (Src.closure _ _) := evalNames
simproc [bc] reduceTargets (Gens.targets _) := evalNames
end

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

@[bc] theorem val_genexp (id : Nat) (elt : Expr) (gens : Gens) : (evalE O n sc (.genexp id elt gens)).val L cur s =
    thenE (O.makeFun id ((Src.genexp elt gens).closure sc.all) L cur s) fun f s =>
      thenE (evalFirst O n sc gens L cur s) fun i s => some (O.opc .call [f, i] cur s) := by
  simp only [evalE, EvE.of, em_bind]
  congr 1; funext v s; simp only [em_bind]; eta

@[bc] theorem first_cons (t it : Expr) (ifs : Exprs) (rest : Gens) :
    evalFirst O n sc (.cons t it ifs rest) L cur s =
      thenE ((evalE O n sc it).val L cur s) fun v s => some (O.opc .iter [v] cur s) := by
  simp only [evalFirst, em_bind]; eta

@[bc] theorem makeFun_app (id : Nat) (xs : List Name) : O.makeFun id xs L cur s =
    if xs.isEmpty then some (O.opc .mkFun [.lit (.code id)] cur s) else
      thenE (O.cells xs L cur s) fun cs s => thenE (some (O.opc .mkFun [.lit (.code id)] cur s)) fun f s =>
        some (O.opc (.setFunAttr 8) [.tup cs, f] cur s) := by
  unfold Ops.makeFun
  split
  · rfl
  · simp only [em_bind]
    congr 1; funext v s; simp only [em_bind]; rfl

@[bc] theorem cells_nil : O.cells [] L cur s = some (.ok [], s) := rfl
/-- The cell of a captured variable. -/
def cellOf (O : Ops Obj St) (x : Name) (cur : Option V) (v : Option V) (s : St) : RE V :=
  match v with
  | some c => some (.ok c, s)
  | none => some (raised (O.opc (.unbound x) [] cur s))
@[bc] theorem cellOf_some (x : Name) (c : V) : cellOf O x cur (some c) s = some (.ok c, s) := rfl
@[bc] theorem cells_cons (x : Name) (xs : List Name) : O.cells (x :: xs) L cur s =
    thenE (cellOf O x cur (L x) s) fun c s => thenE (O.cells xs L cur s) fun cs s => some (.ok (c :: cs), s) := by
  rw [Ops.cells.eq_2]; unfold cellOf
  simp only [em_bind]
  have : ∀ (r r' : RE V) (k k' : V → St → RE (List V)), r = r' → (∀ c s, k c s = k' c s) → thenE r k = thenE r' k' :=
    fun r r' k k' h h' => by rw [h, funext fun c => funext fun s => h' c s]
  apply this
  · cases L x
    · simp only [raise_app]
    · rfl
  · intro c s; simp only [em_bind]; rfl
end

/-- Is nested function `i` of `f` a generator expression? -/
def isGen (f : Fn) (i : Nat) : Bool := ((f.info.nested[i]?).map fun c => c.slots[0]? == some dot0).getD false

section
open Lean Meta Simp
simproc [bc] reduceIsGen (isGen _ _) := evalHead
end

section
variable (C : Crypto) (run : Runner) (f g : Fn) (y : Yield) (i : Nat) (s : St) (v : V)

@[bc] theorem opM_gen (cells : List V) (h : isGen g i = true) :
    opM C run f y .call [.obj (.inner g i cells []), v] s = (.ok (.obj (.gen g i cells v)), s) := by
  unfold opM; exact ite_eq_left h

/-- `any` or `all` of a generator. -/
def searchGen (run : Runner) (stop : Bool) (f : Fn) (i : Nat) (cells : List V) (it : V) (s : St) : Res St :=
  search run stop (.obj (.gen f i cells it)) s
/-- All values of a generator. -/
def collectGen (run : Runner) (f : Fn) (i : Nat) (cells : List V) (it : V) (s : St) : Except V (List V) × St :=
  collect run (.obj (.gen f i cells it)) s
@[bc] theorem search_eq (stop : Bool) (cells : List V) (it : V) :
    search run stop (.obj (.gen f i cells it)) s = searchGen run stop f i cells it s := rfl
@[bc] theorem collect_eq (cells : List V) (it : V) :
    collect run (.obj (.gen f i cells it)) s = collectGen run f i cells it s := rfl
end

/-! ### The run of a generator with one loop -/

/-- What is left in the iterator when a search ends. -/
def leftOver (stop : Bool) (p : V → Bool) : List V → List V
  | [] => []
  | v :: vs => if p v = stop then vs else leftOver stop p vs

/-- The local variables agree except on the targets of the loop. -/
def Agree (xs : List Name) (L0 L : PyBC.Env Obj) : Prop := ∀ x, x ∉ xs → L x = L0 x

/-- The evaluation of the element of a generator expression: for every value `v` of `vs`, storing it and
evaluating the element gives `e v`, in every live state that differs from `s` in the cell `k` only. -/
def EltIs (O : Ops Obj St) (n : Nat) (sc : Scope) (tgt elt : Expr) (k : Nat) (L0 : PyBC.Env Obj) (s : St)
    (vs : List V) (e : V → V) : Prop :=
  ∀ v ∈ vs, ∀ L t, Agree tgt.targets L0 L → t.mode = .live → (∀ j, j ≠ k → t.cell j = s.cell j) →
    ∃ L', Agree tgt.targets L0 L' ∧ store O n sc tgt v none L t = some (.ok (), L', t) ∧
      (evalE O n sc elt).val L' none t = some (.ok (e v), t)

theorem Agree.set {x : Name} {L0 L : PyBC.Env Obj} (h : Agree [x] L0 L) (v : Option V) :
    Agree [x] L0 (PyBC.Env.set L x v) := fun y k => by
  rw [env_set, ite_eq_right (fun e => k (by rw [e]; exact List.mem_singleton_self _))]; exact h y k

theorem Agree.put {xs : List Name} {L0 L : PyBC.Env Obj} (h : Agree xs L0 L) {x : Name} (hx : x ∈ xs) (v : Option V) :
    Agree xs L0 (PyBC.Env.set L x v) := fun y k => by
  rw [env_set, ite_eq_right (fun e => k (by rw [e]; exact hx))]; exact h y k

/-- The body of the loop of a generator expression. -/
def yieldOne (O : Ops Obj St) (n : Nat) (sc : Scope) (elt : Expr) : SM Obj St (Flow Obj) := do
  let v ← lift fun L => (evalE O n sc elt).val L none
  let _ ← lift fun _ => O.call .yield [v] none
  pure .go

/-- One round. -/
def genRound (O : Ops Obj St) (n : Nat) (sc : Scope) (tgt elt : Expr) (v : V) : SM Obj St (Flow Obj) := do
  store O n sc tgt v none
  if ← lift fun L => evalIfs O n sc .nil L none then evalGens O n sc .nil none (yieldOne O n sc elt) none
  else pure .go

theorem genRound_app (O : Ops Obj St) (n : Nat) (sc : Scope) (tgt elt : Expr) (v : V) (L L' : PyBC.Env Obj)
    (s : St) (x : V) (h1 : store O n sc tgt v none L s = some (.ok (), L', s))
    (h2 : (evalE O n sc elt).val L' none s = some (.ok x, s)) :
    genRound O n sc tgt elt v L s =
      thenS (withL L' (some (O.opc .yield [x] none s))) fun _ L s => some (.ok .go, L, s) := by
  unfold genRound yieldOne
  simp only [bc, h1, evalIfs, evalGens, h2]
  rfl

theorem gen_eval (O : Ops Obj St) (n : Nat) (sc : Scope) (tgt itr elt : Expr) (L : PyBC.Env Obj) (s : St) (it : V)
    (h : O.loadName sc dot0 L none s = some (.ok it, s)) (hi : O.opc .iter [it] none s = (.ok it, s)) :
    (Src.genexp elt (.cons tgt itr .nil .nil)).eval O n sc L s =
      O.loop none it (genRound O n sc tgt elt) n L s := by
  dsimp only [Src.eval]
  rw [ite_eq_right (by simp [Gens.count])]
  simp only [bc, h, evalGens, hi]
  rfl

/-! ### `any` and `all` -/

/-- The `yield` of a generator under `any` (`stop = true`) or `all` (`stop = false`). -/
def searchYield (stop : Bool) : Yield := fun v s =>
  match truthV s v with
  | some b => if b = stop then (.error haltV, s.setMode .idle) else (.ok noneV, s)
  | none => odd "truth" s

theorem setMode_live {s : St} (h : s.mode = .live) : s.setMode .live = s := by
  rcases s with ⟨⟨_, _, _, _, _, _, _⟩, _⟩
  cases h; rfl
theorem live_again {s : St} (h : s.mode = .live) : (s.setMode .idle).setMode .live = s := by
  rcases s with ⟨⟨_, _, _, _, _, _, _⟩, _⟩
  cases h; rfl

section
variable {C : Crypto} {run : Runner} {f : Fn}

/-- The loop of a search. -/
theorem search_loop {stop : Bool} {n0 : Nat} {sc : Scope} {tgt elt : Expr} {k : Nat} {L0 : PyBC.Env Obj} {s : St}
    {e : V → V} {p : V → Bool} : ∀ (vs : List V) (n : Nat) (L : PyBC.Env Obj) (t : St), vs.length < n →
      t.mode = .live → t.cell k = some (.iter vs) → (∀ j, j ≠ k → t.cell j = s.cell j) →
      Agree tgt.targets L0 L → EltIs (prims C run f (searchYield stop)) n0 sc tgt elt k L0 s vs e →
      (∀ v ∈ vs, ∀ t : St, (∀ j, j ≠ k → t.cell j = s.cell j) → truthV t (e v) = some (p v)) →
      ∃ L', (prims C run f (searchYield stop)).loop none (.obj (.ref k))
        (genRound (prims C run f (searchYield stop)) n0 sc tgt elt) n L t =
        some (if vs.any (fun v => decide (p v = stop)) then .error haltV else .ok .go, L',
          (t.setCell k (.iter (leftOver stop p vs))).setMode
            (if vs.any (fun v => decide (p v = stop)) then .idle else .live))
  | _, 0, _, _, hn, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | [], n + 1, L, t, _, ht, hk, _, _, _, _ => ⟨L, by
      simp only [bc, ht, hk, List.any_nil, leftOver]
      rw [setCell_same hk, setMode_live ht]⟩
  | v :: vs, n + 1, L, t, hn, ht, hk, hj, ha, he, hp => by
    have live' : (t.setCell k (.iter vs)).mode = .live := ht
    have cells' : ∀ j, j ≠ k → (t.setCell k (.iter vs)).cell j = s.cell j := fun j x => by
      rw [cell_setCell, ite_eq_right x]; exact hj j x
    obtain ⟨L', ha', h1, h2⟩ := he v (List.mem_cons_self) L _ ha live' cells'
    have h3 := genRound_app _ n0 sc tgt elt v L L' _ _ h1 h2
    have tr := hp v List.mem_cons_self _ cells'
    rw [loop_succ]
    simp only [bc, ht, hk, h3]
    by_cases c : p v = stop
    · refine ⟨L', ?_⟩
      simp only [bc, searchYield, tr, c, List.any_cons, leftOver]
    · obtain ⟨L'', g⟩ := search_loop vs n L' (t.setCell k (.iter vs)) (by simpa using hn) live' (cell_same _ _ _) cells' ha'
        (fun v x => he v (List.mem_cons_of_mem _ x)) (fun v x => hp v (List.mem_cons_of_mem _ x))
      refine ⟨L'', ?_⟩
      simp only [bc, searchYield, tr, c, List.any_cons, leftOver]
      rw [g, setCell_setCell]
end

/-- The hypotheses about a captured generator expression with one loop: its code object, and the value of
its element for each value of the iterator in the cell `k`. -/
structure GenOf (C : Crypto) (f : Fn) (i : Nat) (cells : List V) (k : Nat) (s : St) (vs : List V) (e : V → V) where
  tgt : Expr
  itr : Expr
  elt : Expr
  cx : Around
  c : Code
  same : SameRuns (.genexp elt (.cons tgt itr .nil .nil)) cx c
  code : codeOf f (some i) = some c
  sc : Scope
  scope : (Src.genexp elt (.cons tgt itr .nil .nil)).scope cx = sc
  plain : sc.cell = []
  first : sc.kind dot0 = .fast
  xs : List Name
  names : dot0 :: (Src.genexp elt (.cons tgt itr .nil .nil)).closure cx.outer = xs
  count : cells.length = ((Src.genexp elt (.cons tgt itr .nil .nil)).closure cx.outer).length
  value : ∀ (run : Runner) (y : Yield), EltIs (prims C run f y) (vs.length + 1) sc tgt elt k
    (bindAll xs (.obj (.ref k) :: cells)) s vs e

/-- **`any` and `all` over a generator expression.** The values are asked for in order until one decides. -/
theorem search_gen {C : Crypto} {f : Fn} {i : Nat} {cells : List V} {k : Nat} {s : St} {vs : List V} {e : V → V}
    (g : GenOf C f i cells k s vs e) (d : Nat) (stop : Bool) (p : V → Bool) (h : s.mode = .live)
    (hk : s.cell k = some (.iter vs))
    (hp : ∀ v ∈ vs, ∀ t : St, (∀ j, j ≠ k → t.cell j = s.cell j) → truthV t (e v) = some (p v)) :
    searchGen (call C (d + 1)) stop f i cells (.obj (.ref k)) s =
      (.ok (boolV (if vs.any (fun v => decide (p v = stop)) then stop else !stop)),
        s.setCell k (.iter (leftOver stop p vs))) := by
  have run : call C (d + 1) f (some i) (searchYield stop) [.obj (.ref k)] cells s =
      (if vs.any (fun v => decide (p v = stop)) then .error haltV else .ok noneV,
        (s.setCell k (.iter (leftOver stop p vs))).setMode
          (if vs.any (fun v => decide (p v = stop)) then .idle else .live)) := by
    refine of_tree g.same C d f (some i) g.code (searchYield stop) _ _ s g.sc g.xs true (vs.length + 1) rfl
      g.count g.scope g.plain rfl g.names (P := fun r => r = _) ?_
    have first : (bindAll g.xs (.obj (.ref k) :: cells)) dot0 = some (.obj (.ref k)) := by
      rw [← g.names]; rfl
    obtain ⟨L', l⟩ := search_loop (C := C) (run := call C d) (f := f) (stop := stop) vs (vs.length + 1)
      (bindAll g.xs (.obj (.ref k) :: cells)) s (Nat.lt_succ_self _) h hk (fun _ _ => rfl) (fun _ _ => rfl)
      (g.value _ _) hp
    refine ⟨_, ?_, rfl⟩
    rw [List.cons_append, List.nil_append, gen_eval _ _ _ _ _ _ _ _ (.obj (.ref k))]
    · rw [l]
      by_cases a : vs.any (fun v => decide (p v = stop)) = true
      · simp only [a, ite_true]
        unfold wrap
        simp only [bc]
        rfl
      · simp only [a, bc]
    · unfold Ops.loadName; rw [g.first, first]; rfl
    · simp only [bc, h, hk]
  have live' : (s.setCell k (.iter (leftOver stop p vs))).mode = .live := h
  show (match call C (d + 1) f (some i) (searchYield stop) [.obj (.ref k)] cells s with
    | (r, s) => match s.mode with
      | .idle => (.ok (boolV stop), s.setMode .live)
      | _ => match r with
        | .ok _ => (.ok (boolV !stop), s)
        | .error e => (.error e, s) : Res St) = _
  rw [run]
  by_cases a : vs.any (fun v => decide (p v = stop)) = true
  · simp only [a, ite_true]
    show ((.ok (boolV stop), ((s.setCell k _).setMode .idle).setMode .live) : Res St) = _
    rw [live_again live']
  · simp only [a, Bool.false_eq_true, ite_false, setMode_live live', live']

theorem any_gen {C : Crypto} {f : Fn} {i : Nat} {cells : List V} {k : Nat} {s : St} {vs : List V} {e : V → V}
    (g : GenOf C f i cells k s vs e) (d : Nat) (p : V → Bool) (h : s.mode = .live)
    (hk : s.cell k = some (.iter vs))
    (hp : ∀ v ∈ vs, ∀ t : St, (∀ j, j ≠ k → t.cell j = s.cell j) → truthV t (e v) = some (p v)) :
    searchGen (call C (d + 1)) true f i cells (.obj (.ref k)) s =
      (.ok (.lit (.bool (vs.any p))), s.setCell k (.iter (leftOver true p vs))) := by
  rw [search_gen g d true p h hk hp]
  simp only [Bool.decide_eq_true, boolV]
  cases vs.any p <;> rfl

theorem all_gen {C : Crypto} {f : Fn} {i : Nat} {cells : List V} {k : Nat} {s : St} {vs : List V} {e : V → V}
    (g : GenOf C f i cells k s vs e) (d : Nat) (p : V → Bool) (h : s.mode = .live)
    (hk : s.cell k = some (.iter vs))
    (hp : ∀ v ∈ vs, ∀ t : St, (∀ j, j ≠ k → t.cell j = s.cell j) → truthV t (e v) = some (p v)) :
    searchGen (call C (d + 1)) false f i cells (.obj (.ref k)) s =
      (.ok (.lit (.bool (vs.all p))), s.setCell k (.iter (leftOver false p vs))) := by
  rw [search_gen g d false p h hk hp]
  have e : (vs.any fun v => decide (p v = false)) = !vs.all p := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      have ih := ih
      simp only [List.any_cons, List.all_cons]
      cases p v <;> simp [List.any_eq_not_all_not]
  rw [e]
  cases vs.all p <;> rfl

/-- Replace the first `any` or `all` over a generator expression by its value. The arguments: the description
of the generator expression, and the truth of an element. -/
macro "search" g:term "," p:term : tactic => `(tactic| (
  first
    | rw [any_gen $g _ $p ?hlive ?hcell ?htruth]
    | rw [all_gen $g _ $p ?hlive ?hcell ?htruth]
  case hlive => first | assumption | simp only [bc, *]
  case hcell => first | exact cell_new _ _ | simp only [bc]
  case htruth => first
    | exact fun _ _ _ _ => rfl
    | (intro v hv t _
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
       rcases hv with hv | hv <;> subst hv <;> rfl)
    | (intro v hv t _
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
       rcases hv with hv | hv | hv <;> subst hv <;> rfl)))

/-! ### All values -/

/-- The `yield` of a generator whose values are collected. -/
def collectYield : Yield := fun v s => (.ok noneV, s.setOut (v :: s.out))

theorem collect_loop {C : Crypto} {run : Runner} {f : Fn} {n0 : Nat} {sc : Scope} {tgt elt : Expr} {k : Nat}
    {L0 : PyBC.Env Obj} {s : St} {e : V → V} : ∀ (vs : List V) (n : Nat) (L : PyBC.Env Obj) (t : St),
      vs.length < n → t.mode = .live → t.cell k = some (.iter vs) → (∀ j, j ≠ k → t.cell j = s.cell j) →
      Agree tgt.targets L0 L → EltIs (prims C run f collectYield) n0 sc tgt elt k L0 s vs e →
      ∃ L', Agree tgt.targets L0 L' ∧ (prims C run f collectYield).loop none (.obj (.ref k))
        (genRound (prims C run f collectYield) n0 sc tgt elt) n L t =
        some (.ok .go, L', (t.setCell k (.iter [])).setOut ((vs.map e).reverse ++ t.out))
  | _, 0, _, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | [], n + 1, L, t, _, ht, hk, _, ha, _ => ⟨L, ha, by
      simp only [bc, ht, hk, List.map_nil, List.reverse_nil]
      rw [setCell_same hk]; rfl⟩
  | v :: vs, n + 1, L, t, hn, ht, hk, hj, ha, he => by
    have live' : (t.setCell k (.iter vs)).mode = .live := ht
    have cells' : ∀ j, j ≠ k → (t.setCell k (.iter vs)).cell j = s.cell j := fun j x => by
      rw [cell_setCell, ite_eq_right x]; exact hj j x
    obtain ⟨L', ha', h1, h2⟩ := he v (List.mem_cons_self) L _ ha live' cells'
    have h3 := genRound_app _ n0 sc tgt elt v L L' _ _ h1 h2
    obtain ⟨L'', a'', g⟩ := collect_loop vs n L' ((t.setCell k (.iter vs)).setOut (e v :: t.out)) (by simpa using hn)
      live' (cell_same _ _ _) cells' ha' (fun v x => he v (List.mem_cons_of_mem _ x))
    refine ⟨L'', a'', ?_⟩
    rw [loop_succ]
    simp only [bc, ht, hk, h3, collectYield]
    rw [g]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 3
    show ((t.setCell k _).setCell k _).setOut _ = _
    rw [setCell_setCell]; rfl

/-- **All values of a generator expression**, in order. -/
theorem collect_gen {C : Crypto} {f : Fn} {i : Nat} {cells : List V} {k : Nat} {s : St} {vs : List V} {e : V → V}
    (g : GenOf C f i cells k s vs e) (d : Nat) (h : s.mode = .live) (hk : s.cell k = some (.iter vs)) :
    collectGen (call C (d + 1)) f i cells (.obj (.ref k)) s = (.ok (vs.map e), s.setCell k (.iter [])) := by
  have run : call C (d + 1) f (some i) collectYield [.obj (.ref k)] cells (s.setOut []) =
      (.ok noneV, (s.setCell k (.iter [])).setOut (vs.map e).reverse) := by
    refine of_tree g.same C d f (some i) g.code collectYield _ _ (s.setOut []) g.sc g.xs true (vs.length + 1) rfl
      g.count g.scope g.plain rfl g.names (P := fun r => r = _) ?_
    have first : (bindAll g.xs (.obj (.ref k) :: cells)) dot0 = some (.obj (.ref k)) := by
      rw [← g.names]; rfl
    obtain ⟨L', _, l⟩ := collect_loop (C := C) (run := call C d) (f := f) (s := s) vs (vs.length + 1)
      (bindAll g.xs (.obj (.ref k) :: cells)) (s.setOut []) (Nat.lt_succ_self _) h hk (fun _ _ => rfl)
      (fun _ _ => rfl) (g.value _ _)
    refine ⟨_, ?_, rfl⟩
    rw [List.cons_append, List.nil_append, gen_eval _ _ _ _ _ _ _ _ (.obj (.ref k))]
    · rw [l]
      simp only [bc, List.append_nil]
      rfl
    · unfold Ops.loadName; rw [g.first, first]; rfl
    · have h' : (s.setOut []).mode = .live := h
      have hk' : (s.setOut []).cell k = some (.iter vs) := hk
      simp only [bc, h', hk']
  unfold collectGen collect
  show (match call C (d + 1) f (some i) collectYield [.obj (.ref k)] cells (s.setOut []) with
    | (.ok _, t) => (.ok t.out.reverse, t.setOut s.out)
    | (.error e, t) => (.error e, t.setOut s.out) : Except V (List V) × St) = _
  rw [run]
  simp only [bc, List.reverse_reverse]
  rfl

end BCRun
