/-
Soundness of the walk along both codes.
-/
import PyBC.Sound
set_option autoImplicit false
namespace PyBC

variable {X S : Type}

/-- `k` is the compiled code at position `p`. -/
def At (C : Cd) (p : Nat) (k : Cd) : Prop := p ≤ C.length ∧ k = lab C p

theorem At.lab {C : Cd} {l : Nat} (h : l ≤ C.length) : At C l (C.drop (C.length - l)) := ⟨h, rfl⟩

theorem At.tail {C : Cd} {p : Nat} {i : Ins} {k : Cd} (h : At C p (i :: k)) : At C (p - 1) k := by
  obtain ⟨h1, h2⟩ := h
  unfold PyBC.lab at h2
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h2
  refine ⟨by omega, ?_⟩
  unfold PyBC.lab
  have h3 : C.length - (p - 1) = (C.length - p) + 1 := by omega
  rw [h3, ← List.drop_drop, ← h2]
  rfl

theorem skip_ok (O : Ops X S) {C : Cd} : ∀ (f p : Nat) (k : Cd), At C p k →
    At C (skip C C.length f p k).1 (skip C C.length f p k).2 ∧
      ∀ d, Star (cstep O C) (.run k d) (.run (skip C C.length f p k).2 d)
  | 0, p, k, h => ⟨h, fun _ => .refl _ _⟩
  | f + 1, p, k, h => by
    unfold skip
    split
    · rename_i l h' r
      split
      · rename_i hl
        have ih := skip_ok O f l _ (At.lab hl)
        exact ⟨ih.1, fun d => Star.head (b := .run (lab C l) d) rfl (ih.2 d)⟩
      · exact ⟨h, fun _ => .refl _ _⟩
    · exact ⟨h, fun _ => .refl _ _⟩

theorem step_eq (O : Ops X S) (c : Code) {pc : Nat} {i : DIns} (h : c.decode pc = some i)
    (d : Data X S) : c.step O (.run pc d) =
      (execs O c.slotName i.ms d).cfg i.nxt id i.tgt (findHandler c.table i.pos) := by
  simp only [Code.step, h]

theorem quiet_ok (O : Ops X S) (c : Code) : ∀ (f pc : Nat) (d : Data X S),
    Star (c.step O) (.run pc d) (.run (quiet c f pc) d)
  | 0, _, _ => .refl _ _
  | f + 1, pc, d => by
    unfold quiet
    split
    · rename_i i hi
      split
      · rename_i hm
        exact Star.head (by rw [step_eq O c hi, hm]; rfl) (quiet_ok O c f _ d)
      · rename_i hm
        exact Star.head (by rw [step_eq O c hi, hm]; rfl) (quiet_ok O c f _ d)
      · exact .refl _ _
    · exact .refl _ _

/-! ### One operation -/

theorem quiet_noexc (O : Ops X S) (nm : Nat → Name) {m : PMic} (h : quietMic m = true)
    (d : Data X S) (e : Val X) (d' : Data X S) : exec O nm (.pur m) d ≠ .exc e d' := by
  intro he
  have key : ∀ e' p', pexec O m ⟨d.stk, d.cur, d.s⟩ ≠ .exc e' p' := by
    intro e' p' hp
    cases m <;> first
      | (cases h; done)
      | (unfold pexec at hp; repeat' (first | contradiction | (cases hp; done) | split at hp))
  unfold exec at he
  dsimp only at he
  cases hp : pexec O m ⟨d.stk, d.cur, d.s⟩ with
  | exc e' p' => exact key e' p' hp
  | _ => rw [hp] at he; cases he

theorem last_nonext (O : Ops X S) (nm : Nat → Name) {m : PMic} (h : lastMic m = true)
    (d : Data X S) (d' : Data X S) : exec O nm (.pur m) d ≠ .next d' := by
  intro he
  have hfail : ∀ (mk : S → PData X S) (r : Except (Val X) (Val X) × S) (p : PData X S),
      (fail mk r : Act (PData X S) X S) ≠ .next p := by
    intro mk r p hr
    obtain ⟨a, s⟩ := r
    cases a <;> cases hr
  have key : ∀ p', pexec O m ⟨d.stk, d.cur, d.s⟩ ≠ .next p' := by
    intro p' hp
    cases m <;> first
      | (cases h; done)
      | (unfold pexec at hp; repeat' (first | contradiction | (cases hp; done) | exact hfail _ _ _ hp | split at hp))
  unfold exec at he
  dsimp only at he
  cases hp : pexec O m ⟨d.stk, d.cur, d.s⟩ with
  | next p' => exact key p' hp
  | _ => rw [hp] at he; cases he

theorem other_nojump (O : Ops X S) (nm : Nat → Name) {m : PMic} (h1 : m ≠ .jmp)
    (h2 : ∀ b, m ≠ .pjump b) (h3 : m ≠ .forIter) (d : Data X S) (d' : Data X S) :
    exec O nm (.pur m) d ≠ .jump d' := by
  intro he
  have hfail : ∀ (mk : S → PData X S) (r : Except (Val X) (Val X) × S) (p : PData X S),
      (fail mk r : Act (PData X S) X S) ≠ .jump p := by
    intro mk r p hr
    obtain ⟨a, s⟩ := r
    cases a <;> cases hr
  have hpush : ∀ (st : List (Item X)) (cu : Option (Val X)) (r : Except (Val X) (Val X) × S)
      (p : PData X S), push st cu r ≠ .jump p := by
    intro st cu r p hr
    obtain ⟨a, s⟩ := r
    cases a <;> cases hr
  have hdrop : ∀ (st : List (Item X)) (cu : Option (Val X)) (r : Except (Val X) (Val X) × S)
      (p : PData X S), drop st cu r ≠ .jump p := by
    intro st cu r p hr
    obtain ⟨a, s⟩ := r
    cases a <;> cases hr
  have key : ∀ p', pexec O m ⟨d.stk, d.cur, d.s⟩ ≠ .jump p' := by
    intro p' hp
    cases m <;> first
      | exact h1 rfl
      | exact h2 _ rfl
      | exact h3 rfl
      | (unfold pexec at hp
         repeat' (first | contradiction | (cases hp; done) | exact hfail _ _ _ hp | exact hpush _ _ _ _ hp
                        | exact hdrop _ _ _ _ hp | split at hp))
  unfold exec at he
  dsimp only at he
  cases hp : pexec O m ⟨d.stk, d.cur, d.s⟩ with
  | jump p' => exact key p' hp
  | _ => rw [hp] at he; cases he

theorem lexec_nojump (O : Ops X S) (nm : Nat → Name) (a : LMic) (x : Nat) (d d' : Data X S) :
    lexec O nm a x d ≠ .jump d' := by
  have hfail : ∀ (mk : S → Data X S) (r : Except (Val X) (Val X) × S) (p : Data X S),
      (fail mk r : Act (Data X S) X S) ≠ .jump p := by
    intro mk r p hr
    obtain ⟨a, s⟩ := r
    cases a <;> cases hr
  intro h
  cases a <;> (unfold lexec at h
               repeat' (first | contradiction | (cases h; done) | exact hfail _ _ _ h | split at h))

theorem quietLoc_noexc (O : Ops X S) (nm : Nat → Name) {a : LMic} (h : quietLoc a = true)
    (x : Nat) (d : Data X S) (e : Val X) (d' : Data X S) : lexec O nm a x d ≠ .exc e d' := by
  intro he
  cases a <;> first
    | (cases h; done)
    | (unfold lexec at he; repeat' (first | contradiction | (cases he; done) | split at he))

theorem execs_next {O : Ops X S} {nm : Nat → Name} {m : Mic} {ms : List Mic} {d d' : Data X S}
    (h : exec O nm m d = .next d') : execs O nm (m :: ms) d = execs O nm ms d' := by
  cases ms with
  | nil => simp only [execs, h]
  | cons m2 ms => simp only [execs, h]

theorem execs_exc {O : Ops X S} {nm : Nat → Name} {m : Mic} {ms : List Mic} {d d' : Data X S}
    {e : Val X} (h : exec O nm m d = .exc e d') : execs O nm (m :: ms) d = .exc e d' := by
  cases ms with
  | nil => simp only [execs, h]
  | cons m2 ms => simp only [execs, h]

theorem execs_ret {O : Ops X S} {nm : Nat → Name} {m : Mic} {ms : List Mic} {d : Data X S}
    {v : Val X} {s : S} (h : exec O nm m d = .ret v s) : execs O nm (m :: ms) d = .ret v s := by
  cases ms with
  | nil => simp only [execs, h]
  | cons m2 ms => simp only [execs, h]

/-! ### Segments -/

section
variable (O : Ops X S) (c : Code) (C : Cd) (segs : List Seg)

/-- Both machines stand at the start of the same segment with related data. -/
def Linked (c2 : Cfg Nat X S) (c1 : Cfg Cd X S) : Prop :=
  ∃ sg ∈ segs, ∃ d2 d1, c2 = .run sg.pc d2 ∧ c1 = .run (lab C sg.lbl) d1 ∧
    Rel c.slots sg.mask d2 d1

/-- After at least `l2` and `l1` steps both machines have ended alike or start a segment. -/
def Out (l2 l1 : Nat) (c2 : Cfg Nat X S) (c1 : Cfg Cd X S) : Prop :=
  (∃ o s n2 n1, steps (c.step O) n2 c2 = .done o s ∧ steps (cstep O C) n1 c1 = .done o s) ∨
  ∃ n2 n1, l2 ≤ n2 ∧ l1 ≤ n1 ∧
    Linked c C segs (steps (c.step O) n2 c2) (steps (cstep O C) n1 c1)

/-- The compiled code never gets stuck from here. -/
def Safe (c1 : Cfg Cd X S) : Prop := ∀ n, steps (cstep O C) n c1 ≠ .stuck

end

variable {O : Ops X S} {c : Code} {C : Cd} {segs : List Seg}

theorem Out.pre {l2 l1 j2 j1 : Nat} {c2 c2' : Cfg Nat X S} {c1 c1' : Cfg Cd X S}
    (h2 : steps (c.step O) j2 c2 = c2') (h1 : steps (cstep O C) j1 c1 = c1')
    (h : Out O c C segs l2 l1 c2' c1') : Out O c C segs (l2 + j2) (l1 + j1) c2 c1 := by
  subst h2 h1
  rcases h with ⟨o, s, n2, n1, h3, h4⟩ | ⟨n2, n1, h3, h4, h5⟩
  · exact .inl ⟨o, s, j2 + n2, j1 + n1, by rw [steps_add]; exact h3, by rw [steps_add]; exact h4⟩
  · exact .inr ⟨j2 + n2, j1 + n1, by omega, by omega, by rw [steps_add, steps_add]; exact h5⟩

theorem Out.mono {l2 l1 k2 k1 : Nat} {c2 : Cfg Nat X S} {c1 : Cfg Cd X S}
    (h : Out O c C segs l2 l1 c2 c1) (h2 : k2 ≤ l2) (h1 : k1 ≤ l1) :
    Out O c C segs k2 k1 c2 c1 := by
  rcases h with h | ⟨n2, n1, h3, h4, h5⟩
  · exact .inl h
  · exact .inr ⟨n2, n1, by omega, by omega, h5⟩

theorem Safe.steps {c1 c1' : Cfg Cd X S} {n : Nat} (h : Safe O C c1)
    (hs : steps (cstep O C) n c1 = c1') : Safe O C c1' := by
  intro m hm
  apply h (n + m)
  rw [steps_add, hs, hm]

theorem Rel.mask {slots : List Name} {m m' : Nat} {d2 d1 : Data X S} (h : Rel slots m d2 d1)
    (hm : (m' &&& m == m') = true) : Rel slots m' d2 d1 where
  stk := h.stk
  cur := h.cur
  s := h.s
  L := h.L
  bound := by
    intro i hi
    have hm := beq_iff_eq.mp hm
    rw [← hm, Nat.testBit_and, Bool.and_eq_true] at hi
    exact h.bound i hi.2

theorem lands_ok {pc p : Nat} {k : Cd} {m : Nat} {d2 d1 : Data X S}
    (h : lands c C C.length segs pc p k m = true) (ha : At C p k) (hr : Rel c.slots m d2 d1) :
    Out O c C segs 0 0 (.run pc d2) (.run k d1) := by
  unfold lands at h
  split at h
  · rename_i sg hf
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hpc := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    obtain ⟨n2, hn2⟩ := quiet_ok O c 4 pc d2
    obtain ⟨hat, hst⟩ := skip_ok O (C := C) 8 p k ha
    obtain ⟨n1, hn1⟩ := hst d1
    refine .inr ⟨n2, n1, Nat.zero_le _, Nat.zero_le _, sg, hmem, d2, d1, ?_, ?_, hr.mask h2⟩
    · rw [hn2, beq_iff_eq.mp hpc]
    · rw [hn1, hat.2, beq_iff_eq.mp h1]
  · cases h

theorem landsAt_ok {pc l : Nat} {m : Nat} {d2 d1 : Data X S}
    (h : landsAt c C C.length segs pc l m = true) (hr : Rel c.slots m d2 d1) :
    Out O c C segs 0 0 (.run pc d2) (.run (lab C l) d1) := by
  simp only [landsAt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact lands_ok h.2 (At.lab h.1) hr

theorem unwind_ok {a b : Option Hd} {m : Nat} {d2 d1 : Data X S} {e : Val X}
    (h : matchHd c C C.length segs a b m = true) (hr : Rel c.slots m d2 d1)
    (hsafe : Safe O C (unwind (lab C) b e d1)) :
    Out O c C segs 0 0 (unwind id a e d2) (unwind (lab C) b e d1) := by
  unfold matchHd at h
  split at h
  · exact .inl ⟨.exc e, d1.s, 0, 0, by simp [steps, unwind, hr.s], rfl⟩
  · rename_i a b
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    by_cases hd : b.depth ≤ d1.stk.length
    · have hd2 : a.depth ≤ d2.stk.length := by rw [h1, hr.stk]; exact hd
      simp only [unwind, hd, hd2, ite_true]
      refine landsAt_ok h3 ⟨?_, hr.cur, hr.s, hr.L, hr.bound⟩
      simp only [h1, h2, hr.stk]
    · exact absurd (by simp [steps, unwind, hd]) (hsafe 0)
  · cases h

theorem slotName_ok (c : Code) (i : Nat) (x : Name) (h : c.slots[i]? = some x) :
    c.slotName i = x := by simp [Code.slotName, h]

/-- What following the micro operations of one instruction establishes. -/
def WalkOk (O : Ops X S) (c : Code) (C : Cd) (segs : List Seg) (nxt : Nat) (l1 : Nat)
    (c2 : Cfg Nat X S) (c1 : Cfg Cd X S) : Walk → Prop
  | .bad => True
  | .stop => Out O c C segs 0 1 c2 c1
  | .go p k m => Out O c C segs 0 1 c2 c1 ∨ ∃ d2 d1 n1, c2 = .run nxt d2 ∧ l1 ≤ n1 ∧
      steps (cstep O C) n1 c1 = .run k d1 ∧ At C p k ∧ Rel c.slots m d2 d1

theorem WalkOk.pre {nxt l1 j1 : Nat} {c2 : Cfg Nat X S} {c1 c1' : Cfg Cd X S} {w : Walk}
    (h1 : steps (cstep O C) j1 c1 = c1') (h : WalkOk O c C segs nxt l1 c2 c1' w) :
    WalkOk O c C segs nxt (l1 + j1) c2 c1 w := by
  cases w with
  | bad => trivial
  | stop => exact (Out.pre (j2 := 0) rfl h1 h).mono (Nat.zero_le _) (Nat.le_add_right _ _)
  | go p k m =>
    rcases h with h | ⟨d2, d1, n1, h2, h3, h4, h5, h6⟩
    · exact .inl ((Out.pre (j2 := 0) rfl h1 h).mono (Nat.zero_le _) (Nat.le_add_right _ _))
    · refine .inr ⟨d2, d1, j1 + n1, h2, by omega, ?_, h5, h6⟩
      rw [steps_add, h1, h4]

theorem WalkOk.of_out {nxt l1 : Nat} {c2 : Cfg Nat X S} {c1 : Cfg Cd X S} {w : Walk}
    (h : Out O c C segs 0 1 c2 c1) : WalkOk O c C segs nxt l1 c2 c1 w := by
  cases w with
  | bad => trivial
  | stop => exact h
  | go p k m => exact .inl h

theorem cstep_run (i : Ins) (k : Cd) (d : Data X S) :
    steps (cstep O C) 1 (.run (i :: k) d) = (exec O id i.m d).cfg k (lab C) i.tgt i.h := rfl

theorem WalkOk.mono {nxt l1 l1' : Nat} {c2 : Cfg Nat X S} {c1 : Cfg Cd X S} {w : Walk}
    (h : WalkOk O c C segs nxt l1 c2 c1 w) (hl : l1' ≤ l1) : WalkOk O c C segs nxt l1' c2 c1 w := by
  cases w with
  | bad => trivial
  | stop => exact h
  | go p k m =>
    rcases h with h | ⟨d2, d1, n1, h2, h3, h4, h5, h6⟩
    · exact .inl h
    · exact .inr ⟨d2, d1, n1, h2, by omega, h4, h5, h6⟩

/-- One operation that does not jump, done by both machines, then the rest. -/
theorem after_ok {nxt pc tgt : Nat} {mc : Mic} {ms : List Mic} {i : Ins} {k1 : Cd} {m m' : Nat}
    {d2 d1 : Data X S} {w : Walk}
    (h : ActRel c.slots m' m (exec O c.slotName mc d2) (exec O id i.m d1))
    (hexc : (∃ e d', exec O c.slotName mc d2 = .exc e d') →
      matchHd c C C.length segs (findHandler c.table pc) i.h m = true)
    (hjump : ∀ d', exec O c.slotName mc d2 ≠ .jump d')
    (hsafe : Safe O C (.run (i :: k1) d1))
    (hnext : ∀ d2' d1', exec O c.slotName mc d2 = .next d2' → Rel c.slots m' d2' d1' →
      Safe O C (.run k1 d1') → WalkOk O c C segs nxt 0
        ((execs O c.slotName ms d2').cfg nxt id tgt (findHandler c.table pc)) (.run k1 d1') w) :
    WalkOk O c C segs nxt 1
      ((execs O c.slotName (mc :: ms) d2).cfg nxt id tgt (findHandler c.table pc))
      (.run (i :: k1) d1) w := by
  have hrun := cstep_run (O := O) (C := C) i k1 d1
  cases h2 : exec O c.slotName mc d2 with
  | next d2' =>
    cases h1 : exec O id i.m d1 with
    | next d1' =>
      rw [h1] at hrun
      rw [h2, h1] at h
      rw [execs_next h2]
      exact WalkOk.pre (l1 := 0) hrun (hnext d2' d1' h2 h (hsafe.steps hrun))
    | _ => rw [h2, h1] at h; exact h.elim
  | jump d2' => exact absurd h2 (hjump d2')
  | exc e d2' =>
    cases h1 : exec O id i.m d1 with
    | exc e1 d1' =>
      rw [h1] at hrun
      rw [h2, h1] at h
      obtain ⟨rfl, hr⟩ := h
      rw [execs_exc h2]
      refine WalkOk.of_out ((Out.pre (j2 := 0) rfl hrun
        (unwind_ok (hexc ⟨_, _, h2⟩) hr (hsafe.steps hrun))).mono (Nat.zero_le _) (by omega))
    | _ => rw [h2, h1] at h; exact h.elim
  | ret v s2 =>
    cases h1 : exec O id i.m d1 with
    | ret v1 s1 =>
      rw [h1] at hrun
      rw [h2, h1] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [execs_ret h2]
      exact WalkOk.of_out (.inl ⟨.ret v, s2, 0, 1, rfl, hrun⟩)
    | _ => rw [h2, h1] at h; exact h.elim
  | stuck =>
    cases h1 : exec O id i.m d1 with
    | stuck => rw [h1] at hrun; exact absurd hrun (hsafe 1)
    | _ => rw [h2, h1] at h; exact h.elim

/-- A conditional jump on related data. -/
theorem pjump_cases (nm : Nat → Name) (b : Bool) (d : Data X S) :
    exec O nm (.pur (.pjump b)) d = .stuck ∨ ∃ t r, d.stk = .val (.lit (.bool t)) :: r ∧
      ∀ b', exec O nm (.pur (.pjump b')) d =
        if t = b' then .jump ⟨r, d.L, d.cur, d.s⟩ else .next ⟨r, d.L, d.cur, d.s⟩ := by
  obtain ⟨stk, L, cur, s⟩ := d
  match stk with
  | .val (.lit (.bool t)) :: r =>
    refine .inr ⟨t, r, rfl, fun b' => ?_⟩
    cases t <;> cases b' <;> rfl
  | [] => exact .inl rfl
  | .null :: _ => exact .inl rfl
  | .lasti :: _ => exact .inl rfl
  | .saved _ :: _ => exact .inl rfl
  | .val (.tup _) :: _ => exact .inl rfl
  | .val (.obj _) :: _ => exact .inl rfl
  | .val (.lit .none) :: _ => exact .inl rfl
  | .val (.lit (.int _)) :: _ => exact .inl rfl
  | .val (.lit (.str _)) :: _ => exact .inl rfl
  | .val (.lit (.bytes _)) :: _ => exact .inl rfl
  | .val (.lit (.code _)) :: _ => exact .inl rfl
  | .val (.lit (.tuple _)) :: _ => exact .inl rfl

theorem walkMics_ok (hn : c.slots.Nodup) (nxt pc tgt : Nat) :
    ∀ (ms : List Mic) (p : Nat) (k : Cd) (m : Nat) (d2 d1 : Data X S), At C p k →
    Rel c.slots m d2 d1 → Safe O C (.run k d1) →
    WalkOk O c C segs nxt (if ms.isEmpty then 0 else 1)
      ((execs O c.slotName ms d2).cfg nxt id tgt (findHandler c.table pc)) (.run k d1)
      (walkMics c C C.length c.table segs pc tgt ms p k m)
  | [], p, k, m, d2, d1, ha, hr, _ => .inr ⟨d2, d1, 0, rfl, Nat.le_refl _, rfl, ha, hr⟩
  | mc :: ms, p, k, m, d2, d1, ha, hr, hsafe => by
    have ih := walkMics_ok hn nxt pc tgt ms
    unfold walkMics
    obtain ⟨hat, hst⟩ := skip_ok O (C := C) 8 p k ha
    obtain ⟨n0, hn0⟩ := hst d1
    cases hsk : skip C C.length 8 p k with
    | mk p1 k1 =>
    rw [hsk] at hat hn0
    dsimp only at hat hn0
    cases k1 with
    | nil => trivial
    | cons i k1 =>
    have hsafe1 := hsafe.steps hn0
    refine (WalkOk.pre (l1 := 1) hn0 ?_).mono (by simp)
    have hat1 := hat.tail
    have hrun := cstep_run (O := O) (C := C) i k1 d1
    have hstuck : exec O id i.m d1 ≠ .stuck := by
      intro h; rw [h] at hrun; exact hsafe1 1 hrun
    dsimp only
    split
    · -- a slot operation
      rename_i a sl b x hb
      split
      · trivial
      · rename_i m' hm
        split
        · rename_i hq
          rw [hb] at hstuck
          refine after_ok (by rw [hb]; exact lexec_rel hn (slotName_ok c) hr hm hstuck) ?_
            (fun d' => lexec_nojump O _ a sl d2 d') hsafe1
            fun d2' d1' _ hr' hs' => (ih _ _ _ _ _ hat1 hr' hs').mono (Nat.zero_le _)
          rintro ⟨e, d', he⟩
          simp only [Bool.or_eq_true] at hq
          rcases hq with hq | hq
          · exact absurd he (quietLoc_noexc O _ hq sl d2 e d')
          · exact hq
        · trivial
    · -- conditional jumps
      rename_i a b hb
      split
      · trivial
      · rename_i hms
        have hms : ms = [] := by
          cases ms with
          | nil => rfl
          | cons _ _ => simp at hms
        subst hms
        rcases pjump_cases (O := O) id b d1 with hst | ⟨t, r, hstk, hx⟩
        · exact absurd (hb ▸ hst) hstuck
        · have hx2 : exec O c.slotName (.pur (.pjump a)) d2 =
              if t = a then .jump ⟨r, d2.L, d2.cur, d2.s⟩ else .next ⟨r, d2.L, d2.cur, d2.s⟩ := by
            rcases pjump_cases (O := O) c.slotName a d2 with hst | ⟨t', r', hstk', hx'⟩
            · obtain ⟨stk2, L2, cur2, s2⟩ := d2
              have : stk2 = .val (.lit (.bool t)) :: r := hr.stk.trans hstk
              subst this
              cases t <;> cases a <;> rfl
            · have h9 := (hstk'.symm.trans hr.stk).trans hstk
              cases h9
              exact hx' a
          have hx1 := hx b
          rw [← hb] at hx1
          have hr' : Rel c.slots m (⟨r, d2.L, d2.cur, d2.s⟩ : Data X S) ⟨r, d1.L, d1.cur, d1.s⟩ :=
            ⟨rfl, hr.cur, hr.s, hr.L, hr.bound⟩
          rw [hx1] at hrun
          by_cases hab : a = b
          · rw [ite_eq_left hab]
            by_cases hl : landsAt c C C.length segs tgt i.tgt m = true
            · rw [ite_eq_left hl]
              simp only [execs, hx2]
              by_cases ht : t = a
              · rw [ite_eq_left (ht.trans hab)] at hrun
                rw [ite_eq_left ht]
                exact WalkOk.of_out ((Out.pre (j2 := 0) rfl hrun (landsAt_ok hl hr')).mono
                  (Nat.zero_le _) (by omega))
              · rw [ite_eq_right (fun e => ht (e.trans hab.symm))] at hrun
                rw [ite_eq_right ht]
                exact .inr ⟨_, _, 1, rfl, Nat.le_refl _, hrun, hat1, hr'⟩
            · rw [ite_eq_right hl]; trivial
          · rw [ite_eq_right hab]
            by_cases hl : (decide (i.tgt ≤ C.length) &&
                lands c C C.length segs tgt (p1 - 1) k1 m) = true
            · rw [ite_eq_left hl]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
              simp only [execs, hx2]
              by_cases ht : t = a
              · have ht' : t ≠ b := fun e => hab (ht.symm.trans e)
                rw [ite_eq_left ht]
                rw [ite_eq_right ht'] at hrun
                exact WalkOk.of_out ((Out.pre (j2 := 0) rfl hrun (lands_ok hl.2 hat1 hr')).mono
                  (Nat.zero_le _) (by omega))
              · have ht' : t = b := by
                  cases t <;> cases a <;> cases b <;> simp_all
                rw [ite_eq_right ht]
                rw [ite_eq_left ht'] at hrun
                exact .inr ⟨_, _, 1, rfl, Nat.le_refl _, hrun, At.lab hl.1, hr'⟩
            · rw [ite_eq_right hl]; trivial
    · -- FOR_ITER
      rename_i hb
      split
      · rename_i hl
        simp only [Bool.and_eq_true] at hl
        obtain ⟨⟨hms, hl1⟩, hl2⟩ := hl
        have hms : ms = [] := by
          cases ms with
          | nil => rfl
          | cons _ _ => cases hms
        subst hms
        have hrel : ActRel c.slots m m (exec O c.slotName (.pur .forIter) d2)
            (exec O id i.m d1) := by rw [hb]; exact pexec_rel hr .forIter c.slotName id
        simp only [execs]
        cases h2 : exec O c.slotName (.pur .forIter) d2 with
        | next d2' =>
          cases h1 : exec O id i.m d1 with
          | next d1' =>
            rw [h1] at hrun; rw [h2, h1] at hrel
            exact .inr ⟨_, _, 1, rfl, Nat.le_refl _, hrun, hat1, hrel⟩
          | _ => rw [h2, h1] at hrel; exact hrel.elim
        | jump d2' =>
          cases h1 : exec O id i.m d1 with
          | jump d1' =>
            rw [h1] at hrun; rw [h2, h1] at hrel
            exact WalkOk.of_out ((Out.pre (j2 := 0) rfl hrun (landsAt_ok hl1 hrel)).mono
              (Nat.zero_le _) (by omega))
          | _ => rw [h2, h1] at hrel; exact hrel.elim
        | exc e d2' =>
          cases h1 : exec O id i.m d1 with
          | exc e1 d1' =>
            rw [h1] at hrun; rw [h2, h1] at hrel
            obtain ⟨rfl, hrel⟩ := hrel
            exact WalkOk.of_out ((Out.pre (j2 := 0) rfl hrun
              (unwind_ok hl2 hrel (hsafe1.steps hrun))).mono (Nat.zero_le _) (by omega))
          | _ => rw [h2, h1] at hrel; exact hrel.elim
        | ret v s2 =>
          cases h1 : exec O id i.m d1 with
          | ret v1 s1 =>
            rw [h1] at hrun; rw [h2, h1] at hrel
            obtain ⟨rfl, rfl⟩ := hrel
            exact WalkOk.of_out (.inl ⟨.ret v, s2, 0, 1, rfl, hrun⟩)
          | _ => rw [h2, h1] at hrel; exact hrel.elim
        | stuck =>
          cases h1 : exec O id i.m d1 with
          | stuck => exact absurd h1 hstuck
          | _ => rw [h2, h1] at hrel; exact hrel.elim
      · trivial
    · trivial
    · -- any other operation
      rename_i a b hpj hfi hjmp hb
      split
      · rename_i hab
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hab
        obtain ⟨hab, hhd⟩ := hab
        have hab := PMic.beq_eq a b hab
        subst hab
        have hrel : ActRel c.slots m m (exec O c.slotName (.pur a) d2)
            (exec O id i.m d1) := by rw [hb]; exact pexec_rel hr a c.slotName id
        have hnj : ∀ d', exec O c.slotName (.pur a) d2 ≠ .jump d' :=
          other_nojump O _ (fun e => hjmp e) (fun x e => hpj x x e e)
            (fun e => hfi e e) d2
        have hexc : (∃ e d', exec O c.slotName (.pur a) d2 = .exc e d') →
            matchHd c C C.length segs (findHandler c.table pc) i.h m = true := by
          rintro ⟨e, d', he⟩
          rcases hhd with hq | hq
          · exact absurd he (quiet_noexc O _ hq d2 e d')
          · exact hq
        split
        · rename_i hlast
          split
          · exact after_ok hrel hexc hnj hsafe1 fun d2' d1' h2 _ _ =>
              absurd h2 (last_nonext O _ hlast d2 d2')
          · trivial
        · exact after_ok hrel hexc hnj hsafe1 fun d2' d1' _ hr' hs' =>
            (ih _ _ _ _ _ hat1 hr' hs').mono (Nat.zero_le _)
      · trivial
    · trivial

/-- Following a segment. -/
theorem walk_ok (hn : c.slots.Nodup) : ∀ (n pc p : Nat) (k : Cd) (m : Nat) (moved : Bool)
    (d2 d1 : Data X S), walk c C C.length c.table segs n pc p k m moved = true → At C p k →
    Rel c.slots m d2 d1 → Safe O C (.run k d1) →
    Out O c C segs (min n 1) (if moved then 0 else 1) (.run pc d2) (.run k d1)
  | 0, pc, p, k, m, moved, d2, d1, h, ha, hr, _ => by
    simp only [walk, Bool.and_eq_true] at h
    rw [h.1]
    exact lands_ok h.2 ha hr
  | n + 1, pc, p, k, m, moved, d2, d1, h, ha, hr, hs => by
    have ih := walk_ok hn n
    unfold walk at h
    cases hd : c.decode pc with
    | none => simp [hd] at h
    | some i =>
    have hstep := step_eq O c hd d2
    have hone : steps (c.step O) 1 (.run pc d2) =
        (execs O c.slotName i.ms d2).cfg i.nxt id i.tgt (findHandler c.table i.pos) := hstep
    simp only [hd] at h
    split at h
    · rename_i hm
      rw [hm] at hone
      exact (Out.pre hone (j1 := 0) rfl (ih _ _ _ _ _ d2 d1 h ha hr hs)).mono (by omega) (by omega)
    · rename_i hm
      rw [hm] at hone
      exact (Out.pre hone (j1 := 0) rfl (ih _ _ _ _ _ d2 d1 h ha hr hs)).mono (by omega) (by omega)
    · rename_i hne _
      have hw := walkMics_ok (O := O) (segs := segs) hn i.nxt i.pos i.tgt i.ms p k m d2 d1 ha hr hs
      have hem : (if i.ms.isEmpty then 0 else 1) = 1 := by
        cases hms : i.ms with
        | nil => exact absurd hms hne
        | cons _ _ => rfl
      rw [hem] at hw
      split at h
      · cases h
      · rename_i hstop
        rw [hstop] at hw
        exact (Out.pre hone (j1 := 0) rfl hw).mono (by omega) (by split <;> omega)
      · rename_i p' k' m' hgo
        rw [hgo] at hw
        rcases hw with hw | ⟨d2', d1', n1, h2, h3, h4, h5, h6⟩
        · exact (Out.pre hone (j1 := 0) rfl hw).mono (by omega) (by split <;> omega)
        · rw [h2] at hone
          have := ih _ _ _ _ _ d2' d1' h h5 h6 (hs.steps h4)
          exact (Out.pre hone h4 this).mono (by omega) (by split <;> omega)

theorem seg_ok (hn : c.slots.Nodup)
    (hc : segs.all (checkSeg c C C.length c.table segs) = true)
    {c2 : Cfg Nat X S} {c1 : Cfg Cd X S} (h : Linked c C segs c2 c1) (hs : Safe O C c1) :
    Out O c C segs 1 1 c2 c1 := by
  obtain ⟨sg, hm, d2, d1, rfl, rfl, hr⟩ := h
  have h1 := List.all_eq_true.mp hc sg hm
  simp only [checkSeg, Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := walk_ok hn sg.cnt sg.pc sg.lbl _ sg.mask false d2 d1 h1.2 (At.lab h1.1) hr hs
  have h3 : sg.cnt ≠ 0 := by
    intro h0
    have := h1.2
    rw [h0] at this
    simp [walk] at this
  exact h2.mono (by omega) (Nat.le_refl _)

theorem final_eq {P : Type} {f : Cfg P X S → Cfg P X S} (hf : Absorb f) {n m : Nat}
    {a b : Cfg P X S} {c : Cfg P X S} (h1 : steps f n c = a) (h2 : steps f m c = b)
    (ha : a.isRun = false) (hb : b.isRun = false) : a = b := by
  have h3 : steps f (n + m) c = a := by rw [steps_add, h1, steps_final hf ha]
  have h4 : steps f (n + m) c = b := by rw [Nat.add_comm, steps_add, h2, steps_final hf hb]
  exact h3.symm.trans h4

/-- If the captured code ends, the compiled code ends in the same way; it does not get stuck. -/
theorem linked_right (hn : c.slots.Nodup)
    (hc : segs.all (checkSeg c C C.length c.table segs) = true) (n : Nat) :
    ∀ (l : Nat) (c2 : Cfg Nat X S) (c1 : Cfg Cd X S), l ≤ n → Linked c C segs c2 c1 → Safe O C c1 →
    (steps (c.step O) l c2).isRun = false →
    ∃ o s, steps (c.step O) l c2 = .done o s ∧ Star (cstep O C) c1 (.done o s) := by
  induction n with
  | zero =>
    intro l c2 c1 hl h hs hr
    obtain rfl : l = 0 := by omega
    obtain ⟨sg, _, d2, d1, rfl, _, _⟩ := h
    cases hr
  | succ n ih =>
    intro l c2 c1 hl h hs hr
    rcases seg_ok hn hc h hs with ⟨o, s, n2, n1, h2, h1⟩ | ⟨n2, n1, h2, h1, h3⟩
    · exact ⟨o, s, (final_eq (code_absorb O c) h2 rfl rfl hr).symm, n1, h1⟩
    · by_cases hlt : l ≤ n2
      · obtain ⟨j, rfl⟩ := Nat.le.dest hlt
        obtain ⟨sg, _, d2, d1, h5, _, _⟩ := h3
        rw [steps_add, steps_final (code_absorb O c) hr] at h5
        rw [h5] at hr; cases hr
      · obtain ⟨j, rfl⟩ := Nat.le.dest (Nat.le_of_not_le hlt)
        rw [steps_add] at hr ⊢
        obtain ⟨o, s, h4, h5⟩ := ih j _ _ (by omega) h3 (hs.steps rfl) hr
        exact ⟨o, s, h4, Star.trans ⟨n1, rfl⟩ h5⟩

/-- If the compiled code ends, the captured code ends in the same way. -/
theorem linked_left (hn : c.slots.Nodup)
    (hc : segs.all (checkSeg c C C.length c.table segs) = true) (n : Nat) :
    ∀ (l : Nat) (c2 : Cfg Nat X S) (c1 : Cfg Cd X S), l ≤ n → Linked c C segs c2 c1 → Safe O C c1 →
    ∀ o s, steps (cstep O C) l c1 = .done o s → Star (c.step O) c2 (.done o s) := by
  induction n with
  | zero =>
    intro l c2 c1 hl h hs o s hr
    obtain rfl : l = 0 := by omega
    obtain ⟨sg, _, d2, d1, _, rfl, _⟩ := h
    cases hr
  | succ n ih =>
    intro l c2 c1 hl h hs o s hr
    rcases seg_ok hn hc h hs with ⟨o', s', n2, n1, h2, h1⟩ | ⟨n2, n1, h2, h1, h3⟩
    · have := final_eq (cstep_absorb O C) h1 hr rfl rfl
      cases this
      exact ⟨n2, h2⟩
    · by_cases hlt : l ≤ n1
      · obtain ⟨j, rfl⟩ := Nat.le.dest hlt
        obtain ⟨sg, _, d2, d1, _, h5, _⟩ := h3
        rw [steps_add, hr, steps_final (cstep_absorb O C) rfl] at h5
        cases h5
      · obtain ⟨j, rfl⟩ := Nat.le.dest (Nat.le_of_not_le hlt)
        rw [steps_add] at hr
        exact Star.trans ⟨n2, rfl⟩ (ih j _ _ (by omega) h3 (hs.steps rfl) o s hr)

end PyBC
