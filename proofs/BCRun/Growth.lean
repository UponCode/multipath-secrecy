import BCRun.Came

set_option autoImplicit false

/-!
How fast the marks of the files grow, on the translation alone and whatever the surroundings do.

The mark of a store moves in `Endpoint.step` and in `Endpoint.open` only, by one, and only after the store and the handle have
been compared. A new store begins with the mark 0. `level w x` is the greater of the marks of the store and of the staged store
of `x`: a staged store becomes the store when a handover is finished. One piece of `offer` or `rotate` raises a level by at
most 10 (`piece_within` in Marks.lean), `n` pieces by at most `n * 10` (`Came.within`). A handle takes its mark from its store, so it stays under
the greater of what it had and of the level, with the same allowance.

Of an endpoint outside `a, b, l, r` no level grows, no store that exists is changed, and the handle stays as it is, unless the
process is lost.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- The mark in the store file of `x`; 0 without a committed store. -/
def storeMark (w : World) (x : Ref) : Nat := ((w.store x).map Store.mark).getD 0
/-- The mark in the staged store of `x`; 0 without a committed one. -/
def stagedMark (w : World) (x : Ref) : Nat := (((w.staged x).getD none).map Store.mark).getD 0
/-- The greater of the two. -/
def level (w : World) (x : Ref) : Nat := max (storeMark w x) (stagedMark w x)

/-- From `w` to `v` the marks have grown by `k` at most, and only the endpoints of `S` have been worked on. -/
structure Grew (S : List Ref) (k : Nat) (w v : World) : Prop where
  level : ∀ x, level v x ≤ level w x + k
  handle : ∀ x, (v.handle x).mark ≤ max (w.handle x).mark (Host.level w x) + k
  still : ∀ x, x ∉ S → Host.level v x ≤ Host.level w x
  kept : ∀ x, x ∉ S → v.handle x = w.handle x ∨ v.handle x = .blank
  store : ∀ x, x ∉ S → ∀ z, w.store x = some z → v.store x = some z
  ctl : v.ctl = w.ctl
  stage : ∀ x, stagedMark v x ≤ stagedMark w x

theorem Grew.refl (S : List Ref) (k : Nat) (w : World) : Grew S k w w :=
  ⟨fun _ => by omega, fun _ => by omega, fun _ _ => Nat.le_refl _, fun _ _ => .inl rfl, fun _ _ _ e => e, rfl, fun _ => Nat.le_refl _⟩
theorem Grew.trans {S : List Ref} {j k : Nat} {w w1 w2 : World} (h : Grew S j w w1) (g : Grew S k w1 w2) :
    Grew S (j + k) w w2 := by
  refine ⟨fun x => ?_, fun x => ?_, fun x n => Nat.le_trans (g.still x n) (h.still x n), fun x n => ?_, fun x n z e => g.store x n z (h.store x n z e), g.ctl.trans h.ctl,
    fun x => Nat.le_trans (g.stage x) (h.stage x)⟩
  · have := h.level x; have := g.level x; omega
  · have := h.level x; have := h.handle x; have := g.handle x; omega
  · rcases g.kept x n with e | e
    · rw [e]; exact h.kept x n
    · exact .inr e
theorem Grew.mono {S : List Ref} {j k : Nat} {w v : World} (h : Grew S j w v) (l : j ≤ k) : Grew S k w v :=
  ⟨fun x => by have := h.level x; omega, fun x => by have := h.handle x; omega, h.still, h.kept, h.store, h.ctl, h.stage⟩
/-- A change of other parts of the world. -/
theorem Grew.of_same {S : List Ref} {k : Nat} {w v : World} (a : v.store = w.store) (b : v.staged = w.staged) (c : v.handle = w.handle)
    (d : v.ctl = w.ctl) :
    Grew S k w v := by
  have l : ∀ x, Host.level v x = Host.level w x := fun x => by unfold Host.level storeMark stagedMark; rw [a, b]
  exact ⟨fun x => by rw [l]; omega, fun x => by rw [c]; omega, fun x _ => by rw [l]; omega, fun x _ => .inl (by rw [c]), 
    fun x _ z e => by rw [a]; exact e, d, fun x => by unfold stagedMark; rw [b]; exact Nat.le_refl _⟩
theorem Grew.lost {S : List Ref} {k : Nat} {w v : World} (h : Grew S k w v) : Grew S k w v.lost :=
  ⟨h.level, fun _ => Nat.zero_le _, h.still, fun _ _ => .inr rfl, h.store, h.ctl, h.stage⟩
theorem le_level {w : World} {r : Ref} {s : Store} (e : w.store r = some s) : s.mark ≤ level w r := by
  have : storeMark w r = s.mark := by simp [storeMark, e]
  unfold level; omega
theorem level_put_staged (w : World) (r x : Ref) (y : Option (Option Store)) (h : ((y.getD none).map Store.mark).getD 0 ≤ level w r) :
    level {w with staged := put w.staged r y} x ≤ level w x := by
  by_cases e : x = r
  · subst e
    unfold level storeMark stagedMark at *
    simp only [put_same]; omega
  · unfold level storeMark stagedMark
    simp only [put_other _ _ _ _ e]; omega
/-- The staged file of an endpoint gets contents with no greater mark. -/
theorem Grew.staged {S : List Ref} {k : Nat} (w : World) (r : Ref) (y : Option (Option Store))
    (h : ((y.getD none).map Store.mark).getD 0 ≤ stagedMark w r) : Grew S k w {w with staged := put w.staged r y} := by
  have g : ((y.getD none).map Store.mark).getD 0 ≤ Host.level w r := Nat.le_trans h (Nat.le_max_right _ _)
  exact ⟨fun x => by have := level_put_staged w r x y g; omega, fun x => by show (w.handle x).mark ≤ _; omega,
    fun x _ => level_put_staged w r x y g, fun _ _ => .inl rfl, fun _ _ _ e => e, rfl, fun x => by
      unfold stagedMark at *
      by_cases e : x = r
      · subst e; simp only [put_same]; exact h
      · simp only [put_other _ _ _ _ e]; exact Nat.le_refl _⟩
/-- The store of an endpoint of `S` gets contents whose mark is at most `k` above the level. -/
theorem Grew.put_store {S : List Ref} {k : Nat} (w : World) (r : Ref) (y : Option Store) (m : r ∈ S)
    (h : (y.map Store.mark).getD 0 ≤ Host.level w r + k) : Grew S k w {w with store := put w.store r y} := by
  refine ⟨fun x => ?_, fun x => by show (w.handle x).mark ≤ _; omega, fun x n => ?_, fun _ _ => .inl rfl, fun x n z e => ?_, rfl, fun _ => Nat.le_refl _⟩
  · by_cases e : x = r
    · subst e
      unfold Host.level storeMark stagedMark at *
      simp only [put_same]; omega
    · unfold Host.level storeMark stagedMark
      simp only [put_other _ _ _ _ e]; omega
  · have e : x ≠ r := fun e => n (e ▸ m)
    unfold Host.level storeMark stagedMark
    simp only [put_other _ _ _ _ e]; omega
  · have e' : x ≠ r := fun e => n (e ▸ m)
    show put w.store r y x = _; rw [put_other _ _ _ _ e']; exact e
/-- The handle of an endpoint of `S` gets a mark at most `k` above the level. -/
theorem Grew.put_handle {S : List Ref} {k : Nat} (w : World) (r : Ref) (y : Handle) (m : r ∈ S)
    (h : y.mark ≤ max (w.handle r).mark (Host.level w r) + k) : Grew S k w {w with handle := put w.handle r y} := by
  refine ⟨fun x => Nat.le_add_right _ _, fun x => ?_, fun x _ => Nat.le_refl _, fun x n => .inl ?_, fun _ _ _ e => e, rfl, fun _ => Nat.le_refl _⟩
  · show (put w.handle r y x).mark ≤ _
    by_cases e : x = r
    · subst e; rw [put_same]; exact h
    · rw [put_other _ _ _ _ e]; omega
  · show put w.handle r y x = _; exact put_other _ _ _ _ fun e => n (e ▸ m)
/-- A transaction that is taken back. -/
theorem Grew.restore {S : List Ref} {k : Nat} {w v : World} (h : Grew S k w v) (p : Part) : Grew S k w (p.restore w v) := by
  have le : ∀ x, Host.level (p.restore w v) x ≤ max (Host.level v x) (Host.level w x) := by
    intro x
    cases p with
    | store r =>
      unfold Host.level storeMark stagedMark Part.restore
      by_cases e : x = r
      · subst e; simp only [put_same]; omega
      · simp only [put_other _ _ _ _ e]; omega
    | staged r =>
      unfold Host.level storeMark stagedMark Part.restore
      by_cases e : x = r
      · subst e; simp only [put_same]; omega
      · simp only [put_other _ _ _ _ e]; omega
    | policy => exact Nat.le_max_left _ _
    | site => exact Nat.le_max_left _ _
  have hh : (p.restore w v).handle = v.handle := by cases p <;> rfl
  refine ⟨fun x => ?_, fun x => by rw [hh]; exact h.handle x, fun x n => ?_, fun x n => by rw [hh]; exact h.kept x n, fun x n z e => ?_,
    Eq.trans (by cases p <;> rfl) h.ctl, fun x => ?_⟩
  · have := le x; have := h.level x; omega
  · have := le x; have := h.still x n; omega
  · cases p with
    | store r =>
      show put v.store r (w.store r) x = _
      by_cases e' : x = r
      · subst e'; rw [put_same]; exact e
      · rw [put_other _ _ _ _ e']; exact h.store x n z e
    | staged r => exact h.store x n z e
    | policy => exact h.store x n z e
    | site => exact h.store x n z e
  · cases p with
    | staged r =>
      unfold stagedMark Part.restore
      by_cases e' : x = r
      · subst e'; simp only [put_same]; exact Nat.le_refl _
      · simp only [put_other _ _ _ _ e']; exact h.stage x
    | store r => exact h.stage x
    | policy => exact h.stage x
    | site => exact h.stage x

/-- `m` raises marks by `k` at most, and works on the endpoints of `S` only, among which are those of the controller. -/
def Slow {α : Type} (S : List Ref) (k : Nat) (m : M α) : Prop :=
  ∀ w, w.ctl.a ∈ S ∧ w.ctl.b ∈ S → Sat m w (fun _ v => Grew S k w v) (fun v => Grew S k w v)

namespace Slow
variable {α β : Type} {S : List Ref} {k : Nat}

theorem mk {m : M α} (h : ∀ w, w.ctl.a ∈ S ∧ w.ctl.b ∈ S → Sat m w (fun _ v => Grew S k w v) (fun v => Grew S k w v)) : Slow S k m := h
theorem pure (a : α) : Slow S k (pure a) := fun _ _ => sat_pure _ (.refl _ _ _)
theorem raise : Slow S k (raise : M α) := fun _ _ => sat_raise (.refl _ _ _)
theorem mono {j : Nat} {m : M α} (h : Slow S j m) (l : j ≤ k) : Slow S k m :=
  fun w c => (h w c).mono (fun _ _ x => x.mono l) fun _ x => x.mono l
theorem bind_add {j : Nat} {m : M α} {f : α → M β} (h : Slow S j m) (g : ∀ a, Slow S k (f a)) : Slow S (k + j) (m >>= f) :=
  fun w c => sat_bind ((h w c).mono (fun a v x => (g a v (by rw [x.ctl]; exact c)).mono (fun _ _ y => (x.trans y).mono (by omega)) fun _ y => (x.trans y).mono (by omega))
    fun _ x => x.mono (by omega))
/-- A part that raises nothing. -/
theorem bind {m : M α} {f : α → M β} (h : Slow S 0 m) (g : ∀ a, Slow S k (f a)) : Slow S k (m >>= f) := bind_add h g
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Slow S k m) (g : Slow S k n) : Slow S k (if c then m else n) :=
  fun w c => sat_ite (fun _ => h w c) fun _ => g w c
theorem memory (f : World → α × World) (h : ∀ w, Grew S k w (f w).2) : Slow S k (memory f) := fun w _ => sat_memory _ (h w)
theorem attr (r : Ref) (f : Handle → α) : Slow S k (attr r f) := memory _ fun _ => .refl _ _ _
theorem self (f : Control → α) : Slow S k (self? f) := memory _ fun _ => .refl _ _ _
theorem setAttr (r : Ref) (f : Handle → Handle) (m : r ∈ S) (h : ∀ x, (f x).mark ≤ x.mark) : Slow S k (setAttr r f) :=
  memory _ fun w => .put_handle w r _ m (by have := h (w.handle r); omega)
theorem access (f : World → Option (α × World)) (h : ∀ w a v, f w = some (a,v) → Grew S k w v) : Slow S k (access f) :=
  fun w _ => sat_access _ (fun a v e => h w a v e) (.refl _ _ _)
theorem look (f : World → α) : Slow S k (look f) := access _ fun _ _ _ e => by cases e; exact .refl _ _ _
theorem find (f : World → Option α) : Slow S k (find f) := access _ fun w a v e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨_,_,_,rfl⟩ := e; exact .refl _ _ _
theorem mayRefuse : Slow S k mayRefuse := look _
theorem coin : Slow S k coin := fun _ _ => sat_coin (fun _ => .refl _ _ _) (.refl _ _ _)
theorem token : Slow S k token := fun _ _ => sat_token (fun _ => .refl _ _ _) (.refl _ _ _)
theorem choice : Slow S k choice := fun _ _ => sat_choice fun _ => .refl _ _ _
theorem ticketTest (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) :
    Slow S k (ticketTest me other old new count names text) := fun _ _ => sat_ticketTest _ _ _ _ _ _ _ (fun _ => .refl _ _ _) (.refl _ _ _)
theorem need (x : Option α) : Slow S k (need x) := fun _ _ => sat_need _ (fun _ _ => .refl _ _ _) (.refl _ _ _)
theorem xorB (x y : Bytes) : Slow S k (xorB x y) := fun _ _ => sat_xorB _ _ (fun _ => .refl _ _ _) (.refl _ _ _)
theorem durable (f : World → World) (h : ∀ w, Grew S k w (f w)) : Slow S k (durable f) := fun w _ =>
  sat_durable _ (h w) (.refl _ _ _) (h w)
theorem replace (f : World → World) (h : ∀ w, Grew S k w (f w)) : Slow S k (replace f) := fun w _ =>
  sat_replace _ (h w) (.refl _ _ _) (h w).lost
theorem exec (r : Ref) (f : Store → Option (α × Store)) (m : r ∈ S) (h : ∀ s a t, f s = some (a,t) → t.mark = s.mark) :
    Slow S k (Sql.exec r f) := access _ fun w a v e => by
  cases hs : w.store r with
  | none => simp [hs] at e
  | some s =>
    simp only [hs,Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨⟨b,t⟩,e,_,rfl⟩ := e
    refine .put_store w r _ m ?_
    have : storeMark w r = s.mark := by simp [storeMark, hs]
    simp only [Option.map_some, Option.getD_some, h _ _ _ e]
    unfold level; omega
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Slow S 0 (f s x)) (xs : List β) : ∀ s, Slow S k (each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih
theorem mapEach (f : α → M β) (h : ∀ x, Slow S 0 (f x)) (xs : List α) : Slow S k (mapEach f xs) := by
  refine mono (j := 0) ?_ (Nat.zero_le _)
  induction xs with
  | nil => exact pure _
  | cons x xs ih => exact bind (h x) fun _ => bind ih fun _ => pure _
theorem transaction (p : Part) {m : M α} (h : Slow S k m) : Slow S k (transaction p m) := fun w c =>
  sat_transaction _ _ ((h w c).mono (fun _ _ x => ⟨x,x,x.restore p⟩) fun _ x => x.restore p) (.refl _ _ _)
/-- A handler of `j` after a body of `k`. -/
theorem cleanup_add {j : Nat} {m : M α} {n : M Unit} (h : Slow S k m) (g : Slow S j n) : Slow S (k + j) (cleanup m n) := fun w c =>
  sat_cleanup _ _ ((h w c).mono (fun _ _ x => x.mono (by omega)) fun v x =>
    ⟨x.mono (by omega),(g v (by rw [x.ctl]; exact c)).mono (fun _ _ y => x.trans y) fun _ y => x.trans y⟩)
theorem cleanup {m : M α} {n : M Unit} (h : Slow S k m) (g : Slow S 0 n) : Slow S k (cleanup m n) := cleanup_add h g
theorem at_ {m : M α} (h : Slow S k m) (w : World) (c : w.ctl.a ∈ S ∧ w.ctl.b ∈ S) :
    Sat m w (fun _ v => Grew S k w v) (fun v => Grew S k w v) := h w c
end Slow

/-- A step of an endpoint: one more than what it does inside. -/
theorem Slow.step {α : Type} {S : List Ref} {k : Nat} (r : Ref) {m : M α} (i : r ∈ S) (h : Slow S k m) :
    Slow S (k + 1) (Endpoint.step r m) := by
  intro w cw
  unfold Endpoint.step
  have rf : Grew S (k + 1) w w := .refl _ _ _
  refine sat_bind (Sat.mono (P := fun x v => Grew S (k + 1) w v ∧ (x.1 = true → (v.handle r).mark ≤ level w r + k)) ?_ ?_ fun _ x => x)
  · refine sat_transaction _ _ (Sat.mono (F := fun v => Grew S (k + 1) w v) ?_
      (fun a v x => ⟨x, x.1, x.1.restore _⟩) fun v x => x.restore _) rf
    refine sat_bind (sat_bind (sat_row r (fun s hs => sat_pure _ ?_) rf))
    refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise rf) fun _ => ?_))
    refine sat_bind (sat_bind (sat_row r (fun s' hs' => sat_pure _ ?_) rf))
    refine sat_bind (sat_attr _ _ ?_)
    by_cases e : s'.mark = (w.handle r).mark
    · have hb : (w.handle r).mark ≤ level w r := e ▸ le_level hs'
      have body : Sat m w (fun _ v => Grew S k w v ∧ (v.handle r).mark ≤ level w r + k) (fun v => Grew S (k + 1) w v) :=
        (h w cw).mono (fun _ v x => ⟨x, by have := x.handle r; omega⟩) fun _ x => x.mono (by omega)
      refine sat_bind (Sat.mono (P := fun _ v => v = w) (F := fun v => v = w) ?_ ?_ fun v x => x ▸ rf)
      · refine sat_ite (fun _ => sat_pure _ rfl) fun _ => sat_bind (sat_find _ (fun a _ => sat_bind (sat_attr _ _ (sat_pure _ rfl))) rfl)
      rintro b _ rfl
      refine sat_ite (fun _ => sat_raise rf) fun _ => ?_
      refine sat_bind (sat_row r (fun s2 _ => ?_) rf)
      refine sat_bind (body.mono (fun a v x => ?_) fun _ x => x)
      obtain ⟨x, hv⟩ := x
      have x1 := x.mono (Nat.le_succ k)
      refine sat_bind (Sat.mono (P := fun _ u => u = v) (F := fun u => u = v) ?_ ?_ fun u y => y ▸ x1)
      · exact sat_bind (sat_row r (fun _ _ => sat_ite (fun _ => sat_choice fun _ => rfl) fun _ => sat_pure _ rfl) rfl)
      rintro c _ rfl
      refine sat_bind (sat_ite (fun _ => ?_) fun hc => sat_pure _ (sat_pure _ ⟨x1, fun q => absurd q hc⟩))
      refine sat_bind (sat_attr _ _ (sat_bind (sat_exec r _ (fun s3 _ t hs3 e3 => sat_pure _ (sat_pure _ ?_)) x1)))
      cases e3
      refine ⟨⟨fun y => ?_, x1.handle, fun y n => ?_, x1.kept, fun y n z ez => ?_, x1.ctl, x1.stage⟩, fun _ => hv⟩
      · have q := x1.level y
        by_cases ey : y = r
        · subst ey
          unfold level storeMark stagedMark at *
          simp only [put_same, Option.map_some, Option.getD_some]; omega
        · unfold level storeMark stagedMark at *
          simp only [put_other _ _ _ _ ey]; exact q
      · have ey : y ≠ r := fun e => n (e ▸ i)
        have q := x1.still y n
        unfold level storeMark stagedMark at *
        simp only [put_other _ _ _ _ ey]; exact q
      · have ey : y ≠ r := fun e => n (e ▸ i)
        show put _ r _ y = _; rw [put_other _ _ _ _ ey]; exact x1.store y n z ez
    · rw [ite_eq_left (by simpa using e)]
      exact sat_bind (sat_pure _ (sat_ite (fun _ => sat_raise rf) fun c => absurd rfl c))
  · rintro ⟨c, o⟩ v ⟨x, hv⟩
    dsimp only at hv ⊢
    refine sat_bind (sat_ite (fun hc => ?_) fun _ => sat_pure _ (sat_pure _ x))
    have hv := hv hc
    refine sat_bind (sat_setAttr _ _ ?_)
    have z : Grew S (k + 1) w {v with handle := put v.handle r {v.handle r with mark := (v.handle r).mark + 1}} := by
      refine ⟨x.level, fun y => ?_, x.still, fun y n => ?_, x.store, x.ctl, x.stage⟩
      · show (put v.handle r _ y).mark ≤ _
        by_cases ey : y = r
        · subst ey; rw [put_same]; show (v.handle y).mark + 1 ≤ _; omega
        · rw [put_other _ _ _ _ ey]; exact x.handle y
      · have ey : y ≠ r := fun e => n (e ▸ i)
        show put v.handle r _ y = _ ∨ put v.handle r _ y = _; rw [put_other _ _ _ _ ey]; exact x.kept y n
    unfold Endpoint.writeAnchor publishMark
    refine sat_bind (sat_bind (sat_replace _ (sat_pure _ (sat_pure _ (sat_pure _ ?_))) z ?_))
    · exact ⟨z.level, z.handle, z.still, z.kept, z.store, z.ctl, z.stage⟩
    · exact Grew.lost ⟨z.level, z.handle, z.still, z.kept, z.store, z.ctl, z.stage⟩

attribute [irreducible] Slow
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
