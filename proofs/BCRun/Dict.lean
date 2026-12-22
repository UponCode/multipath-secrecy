import BCRun.Loop
import BCRun.Gens2

set_option autoImplicit false

/-! A dictionary display with more than sixteen entries: CPython fills the dictionary in two parts. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto)

/-- `t` is `s` with more objects. -/
structure More (s t : St) : Prop where
  grow : Grow [] s t
  mode : t.mode = s.mode
  env : t.env = s.env
  world : t.world = s.world

theorem More.refl (s : St) : More s s := ⟨.refl _ _, rfl, rfl, rfl⟩
theorem More.alloc {s t : St} (h : More s t) (c : Cell) : More s (t.alloc c) := ⟨h.grow.alloc c, h.mode, h.env, h.world⟩
theorem More.setCell {s t : St} (h : More s t) (i : Nat) (c : Cell) (k : s.next ≤ i) : More s (t.setCell i c) :=
  ⟨h.grow.setCell i c (.inl k), h.mode, h.env, h.world⟩
theorem More.cell {s t : St} (h : More s t) {i : Nat} (k : i < s.next) : t.cell i = s.cell i :=
  h.grow.cells i k (by simp)

/-- An entry: the key, the expression and its value. -/
abbrev Entry := Name × Expr × V
/-- The expressions of a display, and those behind it. -/
def entries : List Entry → Exprs → Exprs
  | [], rest => rest
  | (x, e, _) :: es, rest => .cons (.const (.str x)) (.cons e (entries es rest))
/-- The contents of the dictionary. -/
def pairsOf (es : List Entry) : List (V × V) := es.map fun e => (strV e.1, e.2.2)
/-- The evaluated entries in one list. -/
def flatOf (es : List Entry) : List V := es.flatMap fun e => [strV e.1, e.2.2]
def namesOf (es : List Entry) : List Name := es.map (·.1)

theorem entries_count : ∀ es : List Entry, (entries es .nil).count = 2 * es.length
  | [] => rfl
  | e :: es => by
    show (entries es .nil).count + 1 + 1 = _
    rw [entries_count es, List.length_cons]; omega
theorem entries_append (rest : Exprs) : ∀ es fs : List Entry, entries (es ++ fs) rest = entries es (entries fs rest)
  | [], _ => rfl
  | e :: es, fs => by
    show Exprs.cons _ (.cons _ (entries (es ++ fs) rest)) = _
    rw [entries_append rest es fs]; rfl

theorem put_new (x : Name) (v : V) : ∀ es : List Entry, x ∉ namesOf es →
    dictPut (strV x) v (pairsOf es) = some (pairsOf es ++ [(strV x, v)])
  | [], _ => rfl
  | e :: es, h => by
    simp only [namesOf, List.map_cons, List.mem_cons, not_or] at h
    show dictPut (strV x) v ((strV e.1, e.2.2) :: pairsOf es) = _
    have hx : eqV (strV x) (strV e.1) = some false := by
      rw [strV, strV, eqV_lit]; exact congrArg some (decide_eq_false h.1)
    rw [dictPut_cons, hx, putStep_some, put_new x v es h.2]; rfl

theorem make_new : ∀ (fs es : List Entry), (namesOf (es ++ fs)).Nodup →
    dictMake (pairsOf es) (pairsOf fs) = some (pairsOf (es ++ fs))
  | [], es, _ => by rw [List.append_nil]; rfl
  | f :: fs, es, h => by
    have h' : (namesOf ((es ++ [f]) ++ fs)).Nodup := by simpa using h
    show (dictPut (strV f.1) f.2.2 (pairsOf es)).bind (dictMake · (pairsOf fs)) = _
    rw [put_new]
    · have := make_new fs (es ++ [f]) h'
      simp only [Option.bind_some]
      rw [show pairsOf es ++ [(strV f.1, f.2.2)] = pairsOf (es ++ [f]) by simp [pairsOf], this]
      simp
    · intro m
      simp only [namesOf, List.map_append, List.map_cons, List.nodup_append] at h
      exact h.2.2 _ m _ List.mem_cons_self rfl

@[bc] theorem empty_dict : (pairUp ([] : List V)).bind (dictMake []) = some [] := rfl

theorem pairUp_flat : ∀ es : List Entry, pairUp (flatOf es) = some (pairsOf es)
  | [] => rfl
  | e :: es => by
    show (pairUp (flatOf es)).map ((strV e.1, e.2.2) :: ·) = _
    rw [pairUp_flat es]; rfl

section
variable {C : Crypto} {run : Runner} {f : Fn} {y : Yield} {n : Nat} {sc : Scope} {L : PyBC.Env Obj} {s : St}

theorem dict_op {t : St} (hm : t.mode = .live) {acc : List V} {kvs : List (V × V)}
    (hp : (pairUp acc).bind (dictMake []) = some kvs) :
    (prims C run f y).opc .dict acc none t = (.ok (.obj (.ref t.next)), t.alloc (.dict kvs)) := by
  rw [opc_dict, gate_live hm]
  show (match (pairUp acc).bind (dictMake []) with | some kvs => new (.dict kvs) t | none => odd "dict" t) = _
  rw [hp]; rfl

/-- Every entry has its value, whatever has been added to the memory. -/
def Valued (C : Crypto) (run : Runner) (f : Fn) (y : Yield) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (s : St)
    (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ t, More s t → (evalE (prims C run f y) n sc e.2.1).val L none t = some (.ok e.2.2, t)

theorem add_first (h : s.mode = .live) {d : Nat} (hd : s.next ≤ d) (m : Nat) (rest : Exprs) :
    ∀ (es done : List Entry) (t : St), More s t → t.cell d = some (.dict (pairsOf done)) →
      (namesOf (done ++ es)).Nodup → Valued C run f y n sc L s es →
      evalAdd (prims C run f y) n sc (m + es.length) (.obj (.ref d)) [] (entries es rest) L none t =
        evalAdd (prims C run f y) n sc m (.obj (.ref d)) [] rest L none (t.setCell d (.dict (pairsOf (done ++ es))))
  | [], done, t, _, hc, _, _ => by rw [List.append_nil, setCell_same hc]; rfl
  | e :: es, done, t, ht, hc, nd, hv => by
    have nd' : (namesOf ((done ++ [e]) ++ es)).Nodup := by simpa using nd
    have new : e.1 ∉ namesOf done := by
      intro k
      simp only [namesOf, List.map_append, List.map_cons, List.nodup_append] at nd
      exact nd.2.2 _ k _ List.mem_cons_self rfl
    have hm : t.mode = .live := ht.mode.trans h
    show evalAdd (prims C run f y) n sc ((m + es.length) + 1) (.obj (.ref d)) []
      (.cons (.const (.str e.1)) (.cons e.2.1 (entries es rest))) L none t = _
    rw [evalAdd]
    simp only [bc, hv e List.mem_cons_self t ht, hm, hc]
    rw [show (Val.lit (Const.str e.1) : V) = strV e.1 from rfl, put_new _ _ _ new]
    have := add_first h hd m rest es (done ++ [e]) (t.setCell d (.dict (pairsOf done ++ [(strV e.1, e.2.2)])))
      (ht.setCell _ _ hd) (by simp [cell_same, pairsOf]) nd' (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    exact this.trans (by rw [setCell_setCell]; simp)

theorem add_late (h : s.mode = .live) (d : V) :
    ∀ (es : List Entry) (acc : List V) (t : St), More s t → Valued C run f y n sc L s es →
      evalAdd (prims C run f y) n sc 0 d acc (entries es .nil) L none t =
        evalAdd (prims C run f y) n sc 0 d (acc ++ flatOf es) .nil L none t
  | [], acc, t, _, _ => by simp [flatOf, entries]
  | e :: es, acc, t, ht, hv => by
    show evalAdd (prims C run f y) n sc 0 d acc (.cons (.const (.str e.1)) (.cons e.2.1 (entries es .nil))) L none t = _
    rw [evalAdd]
    simp only [bc, hv e List.mem_cons_self t ht]
    rw [add_late h d es _ t ht (fun x hx => hv x (List.mem_cons_of_mem _ hx))]
    simp [flatOf, strV]

theorem add_end (O : Ops Obj St) (d : V) (acc : List V) (t : St) : evalAdd O n sc 0 d acc .nil L none t =
    thenE (some (O.opc .dict acc none t)) fun r t => thenE (some (O.opc .dictUpdate [d, r] none t)) fun _ t =>
      some (.ok d, t) := by
  simp only [evalAdd, em_bind]
  congr 1; funext r t; simp only [em_bind]; rfl

/-- **A display with 19 to 33 entries.** -/
theorem eval_dict (es : List Entry) (h : s.mode = .live) (h1 : 19 ≤ es.length) (h2 : es.length ≤ 33)
    (nd : (namesOf es).Nodup) (hv : Valued C run f y n sc L s es) :
    ∃ t, (evalE (prims C run f y) n sc (.dict (entries es .nil))).val L none s = some (.ok (.obj (.ref s.next)), t) ∧
      More s t ∧ t.cell s.next = some (.dict (pairsOf es)) ∧ s.next < t.next := by
  have hc := entries_count es
  have split : es = es.take 17 ++ es.drop 17 := (List.take_append_drop 17 es).symm
  have len : (es.take 17).length = 17 := by rw [List.length_take]; omega
  have nd' : (namesOf (es.take 17 ++ es.drop 17)).Nodup := by rw [← split]; exact nd
  have m1 : More s (s.alloc (.dict [])) := (More.refl s).alloc _
  have first := add_first (C := C) (run := run) (f := f) (y := y) (n := n) (sc := sc) (L := L) h (Nat.le_refl s.next) 0
    (entries (es.drop 17) .nil) (es.take 17) [] (s.alloc (.dict [])) m1 (cell_new _ _)
    (by
      simp only [namesOf, List.map_append, List.nodup_append] at nd'
      simpa [namesOf] using nd'.1)
    (fun e he => hv e (List.mem_of_mem_take he))
  have m2 : More s ((s.alloc (.dict [])).setCell s.next (.dict (pairsOf ([] ++ es.take 17)))) :=
    m1.setCell _ _ (Nat.le_refl _)
  have late := add_late (C := C) (run := run) (f := f) (y := y) (n := n) (sc := sc) (L := L) h (.obj (.ref s.next))
    (es.drop 17) [] _ m2 (fun e he => hv e (List.mem_of_mem_drop he))
  have make := make_new (es.drop 17) (es.take 17) nd'
  rw [← split] at make
  refine ⟨((((s.alloc (.dict [])).setCell s.next (.dict (pairsOf (es.take 17)))).alloc (.dict (pairsOf (es.drop 17)))).setCell
    s.next (.dict (pairsOf es))), ?_, ?_, cell_same _ _ _, ?_⟩
  · simp only [evalE, EvE.of]
    rw [ite_eq_right (by rw [hc]; simp only [bigDict]; omega), ite_eq_right (by
      rw [hc]; intro hh
      rcases (Bool.or_eq_true _ _).mp hh with hh | hh <;> have hh := of_decide_eq_true hh <;> unfold bigDict at hh <;> omega)]
    have e1 : entries es .nil = entries (es.take 17) (entries (es.drop 17) .nil) := by rw [← entries_append, ← split]
    simp only [bc, h, empty_dict]
    rw [e1, show bigDict + 1 = 0 + (es.take 17).length by rw [len]; rfl, first, late, add_end]
    have second : dictMake [] (pairsOf (es.drop 17)) = some (pairsOf (es.drop 17)) := make_new (es.drop 17) [] (by
      simp only [namesOf, List.map_append, List.nodup_append] at nd'
      exact nd'.2.1)
    rw [dict_op (t := (s.alloc (.dict [])).setCell s.next (.dict (pairsOf ([] ++ es.take 17)))) (acc := [] ++ flatOf (es.drop 17))
      (kvs := pairsOf (es.drop 17)) h (by rw [List.nil_append, pairUp_flat]; exact second), thenE_ok]
    simp only [bc, h, make, List.nil_append]
  · exact ((m1.setCell _ _ (Nat.le_refl _)).alloc _).setCell _ _ (Nat.le_refl _)
  · simp only [bc]; omega
end

end BCRun
