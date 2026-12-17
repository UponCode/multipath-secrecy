import HostLogic

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! provision, for a new pair and for a successor: the statements of its one
transaction add up to freshDevice, and every early end leaves a named file state. -/

variable {w : World}

namespace Slot

/-- The file exists, without a committed transaction. -/
def begun : Slot → World → World
  | .final _, w => w
  | .staged r, w => {w with staged := put w.staged r (some none)}

def fill : Slot → World → Store → World
  | .final r, w, x => {w with store := put w.store r (some x)}
  | .staged r, w, x => {w with staged := put w.staged r (some (some x))}

def marked : Slot → World → Nat × Nat → World
  | .final r, w, m => {w with anchor := put w.anchor r (some m)}
  | .staged r, w, m => {w with stagedAnchor := put w.stagedAnchor r (some m)}

def erased : Slot → World → World
  | .final r, w => {w with store := put w.store r none}
  | .staged r, w => {w with staged := put w.staged r none}

theorem fill_fill (s : Slot) (w : World) (x y : Store) : s.fill (s.fill w x) y = s.fill w y := by
  cases s <;> simp [fill]

theorem restore_fill (s : Slot) (w : World) (x : Store) : (New.part s).restore w (s.fill w x) = w := by
  cases s <;> simp [fill,New.part,Part.restore]

theorem restore_self (s : Slot) (w : World) : (New.part s).restore w w = w := by
  cases s <;> simp [New.part,Part.restore]

end Slot

/-- The store that provision commits. -/
def madeStore (role : Role) (seed : Bytes) (label checks answers : Nat) (opening : Option Opening)
    (depth starts cap : Nat) (identity : Nat) : Store :=
  ⟨role,freshDevice seed label depth checks answers starts cap role opening,0,0,identity,none⟩

theorem sat_insert {Q : Unit → World → Prop} {E : World → Prop} (s : Slot) (f : Store → Store) (x : Store)
    (k : Q () (s.fill w (f x))) (e : E (s.fill w x)) : Sat (New.insert s f) (s.fill w x) Q E := by
  cases s with
  | final r =>
    refine sat_access _ ?_ e
    intro _ v h
    simp only [Slot.fill,put_same,Option.map_some,put_put,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.2]; exact k
  | staged r =>
    refine sat_access _ ?_ e
    intro _ v h
    simp only [Slot.fill,put_same,put_put,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.2]; exact k

theorem provision_run {Q : Unit → World → Prop} {E : World → Prop} (s : Slot) (role : Role) (seed : Bytes)
    (label checks answers : Nat) (opening : Option Opening) (depth starts cap : Nat)
    (e0 : E w) (e1 : E (s.begun w)) (x1 : E (s.erased (s.begun w)))
    (e2 : ∀ i, let v := s.fill (s.begun w) (madeStore role seed label checks answers opening depth starts cap (i+1));
      E v ∧ E (s.erased v) ∧ (∀ m, E (s.marked v m) ∧ E (s.erased (s.marked v m))) ∧
      ∀ m n, E (s.marked (s.marked v m) n) ∧ E (s.erased (s.marked (s.marked v m) n)))
    (k : seed.length = 2272 → ∀ i, Q () (s.marked (s.marked (s.fill (s.begun w)
      (madeStore role seed label checks answers opening depth starts cap (i+1))) (0,0)) (i+1,0))) :
    Sat (provision s role seed label checks answers opening depth starts cap) w Q E := by
  unfold provision
  refine sat_bind (sat_mayRefuse ?_ e0)
  dsimp only
  refine sat_ite (fun _ => sat_bind (sat_raise e0)) fun len => ?_
  have len : seed.length = 2272 := Decidable.not_not.mp len
  refine sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind
    (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse ?_ e0)) e0)) e0)) e0)) e0)) e0)
  refine sat_bind (Sat.mono (P := fun _ v => v = s.begun w) (F := E) ?_ ?_ fun _ h => h)
  · cases s with
    | final r =>
      unfold New.create
      exact sat_bind (sat_look _ (sat_ite (fun _ => sat_raise e0) fun _ => sat_pure _ rfl) e0)
    | staged r =>
      unfold New.create
      refine sat_bind (sat_look _ (sat_ite (fun _ => sat_raise e0) fun _ => ?_) e0)
      exact sat_durable _ rfl e0 e1
  rintro _ v ev
  have ev := ev.symm
  subst ev
  have gone : ∀ v, E v → E (s.erased v) → E v ∧ Sat (do let _ ← New.remove s; pure ()) v
      (fun _ => E) E := by
    intro v a b
    refine ⟨a,sat_bind ?_⟩
    cases s <;> exact sat_durable _ (sat_pure _ b) a b
  refine sat_cleanup _ _ ?_
  refine sat_bind (sat_mayRefuse ?_ (gone _ e1 x1))
  let E' : World → Prop := fun v => E ((New.part s).restore (s.begun w) v) ∧
    Sat (do let _ ← New.remove s; pure ()) ((New.part s).restore (s.begun w) v) (fun _ => E) E
  have eb : E' (s.begun w) := by
    show E _ ∧ _
    rw [s.restore_self]; exact gone _ e1 x1
  have ef : ∀ x, E' (s.fill (s.begun w) x) := by
    intro x
    show E _ ∧ _
    rw [s.restore_fill]; exact gone _ e1 x1
  refine sat_bind (sat_transaction _ _ ?_ (gone _ e1 x1))
  have start : ∀ {R : Unit → World → Prop}, R () (s.fill (s.begun w) New.blank) →
      Sat (New.tables s) (s.begun w) R E' := by
    intro R h
    cases s <;> unfold New.tables <;>
    · refine sat_access _ ?_ eb
      intro _ v e
      cases e; exact h
  refine sat_bind (start ?_)
  refine sat_bind (sat_insert _ _ _ ?_ (ef _))
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  unfold each each each each each each each each each
  refine sat_bind ?_
  iterate 8
    refine sat_bind (sat_bind (sat_insert _ _ _ (sat_pure _ ?_) (ef _)))
  refine sat_pure _ ?_
  refine sat_bind (sat_insert _ _ _ ?_ (ef _))
  refine sat_bind (sat_insert _ _ _ ?_ (ef _))
  refine sat_bind (sat_token (fun i => ?_) (ef _))
  refine sat_bind (sat_insert _ _ _ ?_ (ef _))
  refine sat_bind (sat_insert _ _ _ ?_ (ef _))
  refine sat_bind (sat_insert _ _ _ ?_ (ef _))
  refine sat_bind (sat_insert _ _ _ ?_ (ef _))
  refine sat_bind (Sat.mono (P := fun _ v => v = s.fill (s.begun w)
    (madeStore role seed label checks answers opening depth starts cap (i+1))) (F := E') ?_ ?_ fun _ h => h)
  · cases opening with
    | none => exact sat_ite (fun c => by cases c) fun _ => sat_pure _ rfl
    | some o =>
      refine sat_ite (fun _ => ?_) fun c => absurd rfl c
      exact sat_bind (sat_insert _ _ _ (sat_pure _ rfl) (ef _))
  rintro _ v rfl
  obtain ⟨a1,a2,a3,a4⟩ := e2 i
  refine sat_pure _ ⟨?_,gone _ a1 a2,ef _⟩
  have anchor : ∀ {R : Unit → World → Prop} {F : World → Prop}, (∀ m, F (s.marked (s.fill (s.begun w)
      (madeStore role seed label checks answers opening depth starts cap (i+1))) m)) →
      F (s.fill (s.begun w) (madeStore role seed label checks answers opening depth starts cap (i+1))) →
      (∀ m n, F (s.marked (s.marked (s.fill (s.begun w)
        (madeStore role seed label checks answers opening depth starts cap (i+1))) m) n)) →
      R () (s.marked (s.marked (s.fill (s.begun w)
        (madeStore role seed label checks answers opening depth starts cap (i+1))) (0,0)) (i+1,0)) →
      Sat (New.anchor s (i+1)) (s.fill (s.begun w)
        (madeStore role seed label checks answers opening depth starts cap (i+1))) R F := by
    intro R F f1 f0 f2 h
    cases s <;>
    · refine sat_bind (sat_durable _ ?_ f0 (f1 (0,0)))
      exact sat_durable _ h (f1 (0,0)) (f2 (0,0) (i+1,0))
  refine sat_bind (anchor (fun m => gone _ (a3 m).1 (a3 m).2) (gone _ a1 a2)
    (fun m n => gone _ (a4 m n).1 (a4 m n).2) ?_)
  exact sat_pure _ (k len i)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
