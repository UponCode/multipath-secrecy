/-
Running the compiled code of a function agrees with evaluating the function.
-/
import PyBC.CorrectS
set_option autoImplicit false
namespace PyBC

variable {X S : Type} {O : Ops X S} {C : Cd} {n : Nat}

/-- Result of an evaluation against the run of the compiled code. -/
def RunOk (O : Ops X S) (C : Cd) (n : Nat) (r : Option (Outcome X × S)) (c : Cfg Cd X S) : Prop :=
  match r with
  | none => Busy (cstep O C) n c
  | some (o, s) => Star (cstep O C) c (.done o s)

theorem RunOk.star {r : Option (Outcome X × S)} {c c' : Cfg Cd X S}
    (h : Star (cstep O C) c c') (hr : RunOk O C n r c') : RunOk O C n r c := by
  match r, hr with
  | none, hr => exact Busy.of_star (abs O C) h hr
  | some (o, s), hr => exact Star.trans h hr

theorem makeCells_ok (cur : Option (Val X)) (k : Cd) : ∀ (xs : List Name) (L : Env X) (s : S),
    Star (cstep O C) (.run (xs.foldr (fun x k => li none .mkCell x :: k) k) ⟨[], L, cur, s⟩)
      (.run k ⟨[], (O.makeCells xs L s).1, cur, (O.makeCells xs L s).2⟩)
  | [], L, s => .refl _ _
  | x :: xs, L, s => by
    refine Star.head (b := .run (xs.foldr (fun x k => li none .mkCell x :: k) k)
      ⟨[], L.set x (some (O.newCell (L x) s).1), cur, (O.newCell (L x) s).2⟩) rfl ?_
    exact makeCells_ok cur k xs _ _

/-- Leaving a function whose blocks are all left. -/
theorem ret_done {v : Val X} {L : Env X} {s : S} {c' : Cfg Cd X S}
    (h : RetAt C [] [] none v L s c') : Star (cstep O C) c' (.done (.ret v) s) := by
  obtain ⟨o, kr, _, ho⟩ := h
  cases o with
  | none => subst ho; exact ⟨1, rfl⟩
  | some c => obtain ⟨rfl, rfl⟩ := ho; exact ⟨2, rfl⟩

theorem compile_ok (src : Src) (cx : Around) (args clos : List (Val X)) (s : S) (n : Nat) :
    RunOk O (src.compile cx) n (src.run O cx args clos s n)
      (.run (src.compile cx) ⟨[], bindAll (src.params ++ src.closure cx.outer) (args ++ clos),
        none, s⟩) := by
  generalize hC : src.compile cx = C
  have hC' := hC
  unfold Src.compile at hC'
  dsimp only at hC'
  unfold Src.run
  dsimp only
  generalize hsc : src.scope cx = sc at hC' ⊢
  generalize bindAll (src.params ++ src.closure cx.outer) (args ++ clos) = L0
  rw [← hC']
  refine RunOk.star (makeCells_ok none _ sc.cell L0 s) ?_
  rw [hC']
  generalize (O.makeCells sc.cell L0 s).1 = L
  generalize (O.makeCells sc.cell L0 s).2 = s
  have hsuf : ∀ {B : Cd}, sc.cell.foldr (fun x k => li none .mkCell x :: k) B = C → B <:+ C := by
    intro B h
    rw [← h]
    exact Pre.suffix (foldr_pre (A := Unit) (fun _ _ x => li none .mkCell x) sc.cell .id) () B
  have hbody := hsuf hC'
  clear hC'
  by_cases hy : src.info.yld = true
  · -- a generator: exceptions pass the last handler
    simp only [hy, ite_true] at hbody ⊢
    refine RunOk.star ⟨2, rfl⟩ ?_
    have hb := sfx1 (sfx1 hbody)
    have fin : ∀ (r : Option (Except (Val X) (Flow X) × Env X × S)) (B : Cd)
        (hB : (pi none (.const .none) :: pi none .ret :: genTail) <:+ B), B <:+ C →
        SimM (cstep O C) n r (.run B ⟨[], L, none, s⟩)
          (Ends C [] (pi none (.const .none) :: pi none .ret :: genTail) [] none)
          (thr C (some ⟨2, 0, true⟩) [] none) →
        RunOk O C n (match r with
          | none => none
          | some (.ok .go, _, s) => some (.ret (.lit .none), s)
          | some (.ok (.ret v), _, s) => some (.ret v, s)
          | some (.error e, _, s) =>
            match O.opc .stopIter [e] none s with
            | (.ok e, s) => some (.exc e, s)
            | (.error e, s) => some (.exc e, s)) (.run B ⟨[], L, none, s⟩) := by
      intro r B hB hBC h
      have ht : lab C 2 = genTail := lab_suffix (sfx1 (sfx1 (hB.trans hBC)))
      match r, h with
      | none, h => exact h
      | some (.ok .go, L, s), ⟨c', h1, h2⟩ =>
        cases h2; exact h1.trans ⟨2, rfl⟩
      | some (.ok (.ret v), L, s), ⟨c', h1, h2⟩ => exact h1.trans (ret_done h2)
      | some (.error e, L, s), h =>
        have h : Star _ _ _ := h
        rw [show thr C (some ⟨2, 0, true⟩) [] none e L s =
          .run (lab C 2) ⟨[.val e, .lasti], L, none, s⟩ from rfl, ht] at h
        dsimp only
        cases hr : O.opc .stopIter [e] none s with
        | mk r s' =>
          cases r with
          | ok e' =>
            exact h.trans ⟨2, by
              simp [steps, genTail, cstep, pi, exec, pexec, takeVals, hr, push, Act.withL,
                Act.cfg, unwind, Item.isLasti]⟩
          | error e' =>
            exact h.trans ⟨1, by
              simp [steps, genTail, cstep, pi, exec, pexec, takeVals, hr, push, Act.withL,
                Act.cfg, unwind]⟩
    cases src with
    | fn ps body =>
      refine fin _ _ (cSs_pre body sc).sfx hb ?_
      exact simSs body sc hb rfl (Nat.zero_le _)
    | genexp elt gens =>
      dsimp only at hb ⊢
      by_cases hg : gens.count = 0
      · simp only [Src.eval, hg, ite_true] at hb ⊢
        exact fin none _ (sfx1 (List.suffix_refl _)) hb (spin_busy hb _ n)
      · simp only [Src.eval, hg, ite_false] at hb ⊢
        have pb : PV (fun h d k => (cE sc elt).val h d (pi h (.op .yield 1) :: pi h .pop :: k)) :=
          (cE_pre elt sc).val.at _ _ (.cons _ (.cons _ .id))
        have pg := cGens_pre gens sc true 0 (body := fun _ h d k =>
          (cE sc elt).val h d (pi h (.op .yield 1) :: pi h .pop :: k)) fun _ => pb
        have s1 := (loadName_pre sc dot0).sfx.trans hb
        refine fin _ _ (pg.sfx.trans (loadName_pre sc dot0).sfx) hb ?_
        refine SimM.lift_bind (abs O C) loadName_ok (fun _ _ => rfl) fun i s' _ => ?_
        refine (simGens gens sc true 0 (cd := fun _ h d k =>
          (cE sc elt).val h d (pi h (.op .yield 1) :: pi h .pop :: k)) (P := fun _ => True)
          (fun _ => pb) ?_ (some i) rfl (fun _ => ?_) s1 rfl (Nat.zero_le _) fun _ _ => trivial).imp
          ?_ fun _ _ _ => rfl
        · intro h d k stk L s hs hd hh _
          refine SimM.lift_bind (abs O C) ((simE elt sc).val hs hd hh) (fun _ _ => rfl)
            fun v s' _ => ?_
          refine SimM.lift_bind (abs O C) (call_ok (stk := stk) rfl) (fun _ _ => rfl)
            fun v s' _ => ?_
          exact .pure ⟨1, rfl⟩ ⟨rfl, rfl⟩
        · intro h; subst h; exact hg rfl
        · rintro fl L s c' - ⟨rfl, h⟩
          exact h
  · simp only [hy, Bool.false_eq_true, ite_false] at hbody ⊢
    cases src with
    | genexp elt gens => exact absurd rfl hy
    | fn ps body =>
      dsimp only at hbody ⊢
      have h := simSs (O := O) (C := C) (n := n) body sc (bs := []) (cur := none) (L := L) (s := s)
        (stk := []) hbody rfl trivial
      simp only [Src.eval]
      match hr : evalSs O n sc body none L s with
      | none => rw [hr] at h; exact h
      | some (.ok .go, L, s) =>
        rw [hr] at h
        obtain ⟨c', h1, h2⟩ := h
        cases h2; exact h1.trans ⟨2, rfl⟩
      | some (.ok (.ret v), L, s) =>
        rw [hr] at h
        obtain ⟨c', h1, h2⟩ := h
        exact h1.trans (ret_done h2)
      | some (.error e, L, s) => rw [hr] at h; exact h

end PyBC
