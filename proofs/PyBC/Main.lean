/-
The final statement: a function's source tree and its captured code object behave alike.
-/
import PyBC.Correct
import PyBC.Walk
set_option autoImplicit false
namespace PyBC

/-- The code object `c` behaves as the source `src` in the surroundings `cx`, for every type of
    objects, every type of external states, every meaning of the primitive operations, all values
    of the parameters, all closure cells and every external state:

    * an outcome (the returned value or the exception that leaves the function, together with the
      final external state) is reached by the evaluator for some loop budget if and only if it is
      reached by the machine after some number of instructions;
    * the machine never gets into a state without a meaning.

    So if one side never ends, neither does the other, and `none` of the evaluator is never taken
    for an outcome. The numbers of parameters and closure cells must be right. Objects and states
    are types of the lowest universe. What is fixed about the primitives and about the machine is
    listed at the top of `Eval.lean` and `Machine.lean`. Code that only an asynchronous exception
    could reach is not compared. -/
def SameRuns (src : Src) (cx : Around) (c : Code) : Prop :=
  ∀ (X S : Type) (O : Ops X S) (args clos : List (Val X)) (s : S),
    args.length = src.params.length → clos.length = (src.closure cx.outer).length →
    (∀ (o : Outcome X) (s' : S), (∃ n, src.run O cx args clos s n = some (o, s')) ↔
      ∃ n, c.run O args clos s n = .done o s') ∧
    ∀ n, c.run O args clos s n ≠ .stuck

/-- The whole check for one code object. -/
def check (src : Src) (cx : Around) (c : Code) (segs : List Seg) : Bool :=
  nodup c.slots && decide (c.slots.take c.nargs = src.params) &&
    decide (c.slots.drop (c.slots.length - c.nfree) = src.closure cx.outer) &&
    decide (c.nargs + c.nfree ≤ c.slots.length) &&
    checkSegs c (src.compile cx) (src.compile cx).length c.table segs c.mask0

variable {X S : Type}

theorem bindAll_none : ∀ (xs : List Name) (vs : List (Val X)) (x : Name), x ∉ xs →
    bindAll xs vs x = none
  | [], _, _, _ => by simp [bindAll]
  | _ :: _, [], _, _ => by simp [bindAll]
  | y :: ys, v :: vs, x, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [bindAll, Env.set, h.1, ite_false]
    exact bindAll_none ys vs x h.2

theorem bindAll_get : ∀ (xs : List Name) (vs : List (Val X)) (i : Nat) (x : Name), xs.Nodup →
    xs[i]? = some x → bindAll xs vs x = vs[i]?
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _ => by simp [bindAll]
  | y :: ys, v :: vs, 0, x, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [bindAll, Env.set, h]
  | y :: ys, v :: vs, i + 1, x, hn, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    have hn := List.nodup_cons.mp hn
    have hx : x ≠ y := fun e => hn.1 (e ▸ List.mem_of_getElem? h)
    simp only [bindAll, Env.set, hx, ite_false]
    exact bindAll_get ys vs i x hn.2 h

theorem start_rel (c : Code) (ps fs : List Name) (args clos : List (Val X)) (s : S)
    (hn : c.slots.Nodup) (h1 : c.slots.take c.nargs = ps)
    (h2 : c.slots.drop (c.slots.length - c.nfree) = fs)
    (h3 : c.nargs + c.nfree ≤ c.slots.length)
    (ha : args.length = ps.length) (hc : clos.length = fs.length) :
    Rel c.slots c.mask0
      (⟨[], fun i =>
        if i < c.nargs then args[i]?
        else if c.slots.length - c.nfree ≤ i then clos[i - (c.slots.length - c.nfree)]?
        else none, none, s⟩ : Data X S)
      ⟨[], bindAll (ps ++ fs) (args ++ clos), none, s⟩ := by
  have hps : ps.length = c.nargs := by rw [← h1, List.length_take]; omega
  have hfs : fs.length = c.nfree := by rw [← h2, List.length_drop]; omega
  have hsub : (ps ++ fs).Sublist c.slots := by
    have h4 : c.slots = ps ++ c.slots.drop c.nargs := by
      rw [← h1]; exact (List.take_append_drop _ _).symm
    have h5 : fs = (c.slots.drop c.nargs).drop (c.slots.length - c.nfree - c.nargs) := by
      rw [List.drop_drop, ← h2]; congr 1; omega
    have h6 : (ps ++ fs).Sublist (ps ++ c.slots.drop c.nargs) := by
      refine List.Sublist.append_left ?_ ps
      rw [h5]; exact List.drop_sublist _ _
    rw [← h4] at h6; exact h6
  have hnd := hsub.nodup hn
  have hp : ∀ j, j < c.nargs → ps[j]? = c.slots[j]? := by
    intro j hj; rw [← h1, List.getElem?_take]; simp [hj]
  have hf : ∀ j, fs[j]? = c.slots[c.slots.length - c.nfree + j]? := by
    intro j; rw [← h2, List.getElem?_drop]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro i x hx
    dsimp only
    by_cases hi : i < c.nargs
    · rw [ite_eq_left hi, bindAll_get _ _ i x hnd
        (by rw [List.getElem?_append_left (by omega), hp i hi]; exact hx),
        List.getElem?_append_left (by omega)]
    · rw [ite_eq_right hi]
      by_cases hi2 : c.slots.length - c.nfree ≤ i
      · rw [ite_eq_left hi2]
        have h7 := bindAll_get (ps ++ fs) (args ++ clos)
          (ps.length + (i - (c.slots.length - c.nfree))) x hnd (by
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hf]
            rw [← hx]; congr 1; omega)
        rw [h7, List.getElem?_append_right (by omega)]
        congr 1; omega
      · rw [ite_eq_right hi2]
        refine (bindAll_none _ _ x ?_).symm
        rw [List.mem_append]
        rintro (hm | hm)
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
          have hj2 : j < ps.length := (List.getElem?_eq_some_iff.mp hj).1
          rw [hp j (by omega)] at hj
          have := slot_inj hn hj hx
          omega
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
          rw [hf] at hj
          have := slot_inj hn hj hx
          omega
  · intro i hi
    dsimp only
    simp only [Code.mask0, Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | ⟨hi, hi2⟩
    · rw [ite_eq_left hi]
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    · by_cases hi3 : i < c.nargs
      · rw [ite_eq_left hi3]
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      · rw [ite_eq_right hi3, ite_eq_left hi]
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- A successful check proves equal behaviour. -/
theorem check_sound {src : Src} {cx : Around} {c : Code} {segs : List Seg}
    (h : check src cx c segs = true) : SameRuns src cx c := by
  intro X S O args clos s ha hc
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, checkSegs] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := h
  have hn := nodup_ok _ h1
  have hrel := start_rel c src.params (src.closure cx.outer) args clos s hn h2 h3 h4 ha hc
  have hcomp := fun n => compile_ok (O := O) src cx args clos s n
  generalize src.compile cx = C at h5 h6 hcomp
  generalize hd1 : (⟨[], bindAll (src.params ++ src.closure cx.outer) (args ++ clos), none, s⟩ :
    Data X S) = d1 at hrel hcomp
  have hsafe : Safe O C (.run C d1) := by
    intro n hst
    have hr := hcomp n
    unfold RunOk at hr
    split at hr
    · unfold Busy at hr; rw [hst] at hr; cases hr
    · obtain ⟨m, hm⟩ := hr
      cases final_eq (cstep_absorb O C) hm hst rfl rfl
  have hstart := landsAt_ok (O := O) h6 hrel
  have hlab : lab C C.length = C := by simp [lab]
  rw [hlab] at hstart
  -- both runs
  have right : ∀ n, (c.run O args clos s n).isRun = false →
      ∃ o s', c.run O args clos s n = .done o s' ∧ Star (cstep O C) (.run C d1) (.done o s') := by
    intro n hr
    rcases hstart with ⟨o, s', n2, n1, g2, g1⟩ | ⟨n2, n1, _, _, g3⟩
    · exact ⟨o, s', (final_eq (code_absorb O c) g2 rfl rfl hr).symm, n1, g1⟩
    · by_cases hlt : n ≤ n2
      · obtain ⟨j, rfl⟩ := Nat.le.dest hlt
        obtain ⟨sg, _, e2, e1, g5, _, _⟩ := g3
        have g6 : steps (c.step O) j (c.run O args clos s n) = .run sg.pc e2 := by
          rw [← g5, steps_add]; rfl
        rw [steps_final (code_absorb O c) hr] at g6
        rw [g6] at hr; cases hr
      · obtain ⟨j, rfl⟩ := Nat.le.dest (Nat.le_of_not_le hlt)
        have g6 : c.run O args clos s (n2 + j) = steps (c.step O) j (steps (c.step O) n2
            (c.start args clos s)) := steps_add _ _ _ _
        rw [g6] at hr ⊢
        obtain ⟨o, s', g7, g8⟩ := linked_right hn h5 j j _ _ (Nat.le_refl j) g3
          (hsafe.steps rfl) hr
        exact ⟨o, s', g7, Star.trans ⟨n1, rfl⟩ g8⟩
  have left : ∀ o s', Star (cstep O C) (.run C d1) (.done o s') →
      ∃ n, c.run O args clos s n = .done o s' := by
    rintro o s' ⟨n, hr⟩
    rcases hstart with ⟨o2, s2, n2, n1, g2, g1⟩ | ⟨n2, n1, _, _, g3⟩
    · cases final_eq (cstep_absorb O C) g1 hr rfl rfl
      exact ⟨n2, g2⟩
    · by_cases hlt : n ≤ n1
      · obtain ⟨j, rfl⟩ := Nat.le.dest hlt
        obtain ⟨sg, _, e2, e1, _, g5, _⟩ := g3
        rw [steps_add, hr, steps_final (cstep_absorb O C) rfl] at g5
        cases g5
      · obtain ⟨j, rfl⟩ := Nat.le.dest (Nat.le_of_not_le hlt)
        rw [steps_add] at hr
        exact Star.trans ⟨n2, rfl⟩ (linked_left hn h5 j j _ _ (Nat.le_refl j) g3
          (hsafe.steps rfl) o s' hr)
  refine ⟨fun o s' => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨n, hr⟩
    have h9 := hcomp n
    rw [hr] at h9
    exact left o s' h9
  · rintro ⟨n, hr⟩
    obtain ⟨o2, s2, g1, m, g2⟩ := right n (by rw [hr]; rfl)
    rw [hr] at g1
    cases g1
    have h9 := hcomp m
    cases hr2 : src.run O cx args clos s m with
    | none =>
      rw [hr2] at h9
      have h9 : (steps (cstep O C) m (.run C d1)).isRun = true := h9
      rw [g2] at h9; cases h9
    | some r =>
      obtain ⟨o3, s3⟩ := r
      rw [hr2] at h9
      obtain ⟨m3, h9⟩ := h9
      cases final_eq (cstep_absorb O C) h9 g2 rfl rfl
      exact ⟨m, hr2⟩
  · intro n hr
    obtain ⟨o, s', g1, _⟩ := right n (by rw [hr]; rfl)
    rw [hr] at g1; cases g1

end PyBC
