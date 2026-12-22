import BCRun.Final.Inert
import BCRun.Final.Smooth
import JournalGame

set_option autoImplicit false

/-!
Without failures nothing is left behind. This file is about the translation only.

A rollover writes the files of the next store under staging names, commits its record, and then moves the files to their final
names. A failure in between leaves staged files, a noted intent or a file without a record. `Tidy` says that nothing of this is there:
no staged file, no intent, a store or an anchor of an epoch from 1 on only if the store before it has a record, and for every record
both files under their final names, at the next place. Here it is proved that every world that undisturbed commands reach is tidy
(`Tidy.reached`), so a rollover finds the next place empty or its own files complete.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- **`_step` in undisturbed surroundings.** It raises before the block if the handle is not the owner of store and anchor. After the block
the mark moves if the contents of the store have changed, and only then. -/
theorem Smooth.step {α : Type} {r : Ref} {m : M α} {w : World} {Q : α → World → Prop} {E : World → Prop}
    (x : (∀ s, ¬ Fresh w r s) → E w) (run : ∀ s, Fresh w r s → Smooth m w (fun a v => ∃ t, v.store r = some t ∧ v.handle r = w.handle r ∧
      (t = s → Q a v) ∧ (t ≠ s → Q a (commit3 v r t))) (fun v => E ((Part.store r).restore w v))) :
    Smooth (Endpoint.step r m) w Q E := by
  unfold Endpoint.step
  dsimp only
  have here : (∀ s, Fresh w r s → False) → E ((Part.store r).restore w w) := by simpa [Part.restore] using x
  refine .bind (.transaction _ ?_)
  unfold Sql.generation
  refine .bind (.bind (.find _ (fun s hs => .pure _ ?_) fun h => here fun _ f => absurd (h.symm.trans f.here) nofun))
  refine .bind (.attr _ _ (.ite (fun h => .raise (here fun _ f => by
    cases hs.symm.trans f.here; exact absurd f.generation (by simpa using h))) fun hg => ?_))
  unfold Sql.mark
  refine .bind (.bind (.find _ (fun s' hs' => .pure _ ?_) fun h => absurd (hs.symm.trans h) nofun))
  cases hs.symm.trans hs'
  have go : Fresh w r s → Smooth (do
      let before ← Sql.row r
      let out ← m
      let changed ← Sql.changed r before
      let () ← (if changed then do
          let t ← Host.attr r Handle.mark
          let _ ← Sql.setMark r (t + 1)
          Pure.pure ()
        else do Pure.pure ())
      Pure.pure (changed,out)) w (fun a v => Smooth (do
        let () ← (if a.1 then do
            Host.setAttr r fun h => {h with mark := h.mark + 1}
            let _ ← Endpoint.writeAnchor r
            Pure.pure ()
          else do Pure.pure ())
        Pure.pure a.2) v Q E)
      (fun v => E ((Part.store r).restore w v)) := by
    intro fr
    refine .bind (.find _ (fun b hb => ?_) fun h => absurd (hs.symm.trans h) nofun)
    cases hs.symm.trans hb
    refine .bind ((run s fr).mono ?_ fun _ h => h)
    rintro a v ⟨t, ht, hh, same, moved⟩
    unfold Sql.changed
    refine .bind (.bind (.find _ (fun t' ht' => ?_) fun e => absurd (ht.symm.trans e) nofun))
    cases ht.symm.trans ht'
    by_cases e : t = s
    · refine .ite (fun _ => .choice ?_) fun h => absurd e h
      exact .bind (.ite (fun h => by cases h) fun _ => .pure _ (.pure _ (.bind (.ite (fun h => by cases h) fun _ => .pure _ (.pure _ (same e))))))
    · refine .ite (fun h => absurd h e) fun _ => .pure _ ?_
      refine .bind (.ite (fun _ => ?_) fun h => absurd rfl h)
      refine .bind (.attr _ _ ?_)
      unfold Sql.setMark Sql.exec
      refine .bind (.access _ (fun _ v1 h1 => ?_) fun h1 => ?_)
      · simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨-, rfl⟩ := h1
        refine .pure _ (.pure _ (.bind (.ite (fun _ => ?_) fun h => absurd rfl h)))
        refine .bind (.setAttr _ _ ?_)
        unfold Endpoint.writeAnchor
        refine .bind (.bind (.replace _ (.pure _ (.pure _ (.pure _ ?_)))))
        have := moved e
        simpa [commit3, commit2, commit1] using this
      · simp [ht] at h1
  have gen : s.generation = (w.handle r).generation := by simpa using hg
  refine .bind (.attr _ _ (.bind (.ite (fun hm => .pure _ (.ite (fun _ => .raise (here fun _ f => by
    cases hs.symm.trans f.here; exact absurd f.mark (by simpa using hm))) fun h => absurd rfl h)) fun hm => ?_)))
  have mk : s.mark = (w.handle r).mark := by simpa using hm
  unfold Endpoint.anchored readMark
  refine .bind (.find _ (fun n hn => ?_) fun h => here fun _ f => by simp [f.anchor] at h)
  refine .bind (.attr _ _ (.pure _ (.ite (fun h => .raise (here fun _ f => by simp_all [f.anchor])) fun h => ?_)))
  have eq : n = (w.handle r).mark := by simpa using h
  refine go ⟨hs, gen, mk, ?_⟩
  cases ha : w.anchor r with
  | none => simp [ha] at hn
  | some p =>
    obtain ⟨i, k⟩ := p
    simp only [ha] at hn
    by_cases hi : i = (w.handle r).identity
    · simp only [hi, ite_true, Option.some.injEq] at hn
      rw [hi, hn, eq]
    · simp [hi] at hn

/-- A block that only reads. -/
theorem Smooth.quiet {α : Type} {r : Ref} {m : M α} {w : World} {Q : α → World → Prop} {E : World → Prop}
    (x : (∀ s, ¬ Fresh w r s) → E w) (run : ∀ s, Fresh w r s → Smooth m w (fun a v => v = w ∧ Q a w) (fun v => v = w ∧ E w)) :
    Smooth (Endpoint.step r m) w Q E :=
  .step x fun s fr => (run s fr).mono (fun a v h => by
    obtain ⟨rfl, q⟩ := h
    exact ⟨s, fr.here, rfl, fun _ => q, fun k => absurd rfl k⟩) fun v h => by
    obtain ⟨rfl, q⟩ := h
    simpa [Part.restore] using q

/-- **Nothing is left behind.** No staged file, no noted intent; a store or an anchor of a next place only after a record; for every record
the files at the next place, which the record names. -/
structure Tidy (w : World) : Prop where
  clear : Clear w
  intent : ∀ r s, w.store r = some s → s.intent = none
  next : ∀ r, w.store r.next ≠ none ∨ w.anchor r.next ≠ none → ∃ s o, w.store r = some s ∧ s.dev.record = some o
  place : ∀ r s o, w.store r = some s → s.dev.record = some o → o.place = r.next ∧ w.store r.next ≠ none ∧ w.anchor r.next ≠ none

theorem Tame.record {w v : World} (c : Tame w v) {r : Ref} {t : Store} (h : v.store r = some t) :
    ∃ s, w.store r = some s ∧ s.dev.record = t.dev.record := by
  have := c.store r
  rw [h] at this
  cases hw : w.store r with
  | none => rw [hw] at this; cases this
  | some s => rw [hw] at this; exact ⟨s, rfl, (Option.some.inj this).symm⟩
theorem Tame.back {w v : World} (c : Tame w v) {r : Ref} {s : Store} (h : w.store r = some s) :
    ∃ t, v.store r = some t ∧ t.dev.record = s.dev.record := by
  have := c.store r
  rw [h] at this
  cases hw : v.store r with
  | none => rw [hw] at this; cases this
  | some s => rw [hw] at this; exact ⟨s, rfl, Option.some.inj this⟩

theorem Tidy.tame {w v : World} (h : Tidy w) (c : Tame w v) : Tidy v := by
  refine ⟨c.clear, fun r t ht => ?_, fun r hr => ?_, fun r t o ht ho => ?_⟩
  · cases hi : t.intent with
    | none => rfl
    | some p =>
      obtain ⟨s, a, b⟩ := c.intent r t p ht hi
      exact absurd ((h.intent r s a).symm.trans b) nofun
  · obtain ⟨s, o, a, b⟩ := h.next r (by
      rcases hr with k | k
      · exact .inl (c.exists.mp k)
      · exact (c.anchor _ k).symm)
    obtain ⟨t, d, e⟩ := c.back a
    exact ⟨t, o, d, e.trans b⟩
  · obtain ⟨s, a, b⟩ := c.record ht
    obtain ⟨i, j, k⟩ := h.place r s o a (b.trans ho)
    exact ⟨i, c.exists.mpr j, c.kept _ k⟩
theorem Tidy.files {w v : World} (h : Tidy w) (h1 : v.store = w.store) (h2 : v.anchor = w.anchor) (h3 : v.staged = w.staged)
    (h4 : v.stagedAnchor = w.stagedAnchor) : Tidy v := h.tame (.files h.clear h1 h2 h3 h4)
theorem Tidy.lost {w : World} (h : Tidy w) : Tidy w.lost := h.files rfl rfl rfl rfl

/-- An inert function keeps a tidy world tidy. -/
theorem Inert.tidy {α : Type} {m : M α} (p : Inert m) (a : Alive m) {w : World} (h : Tidy w) :
    Smooth m w (fun _ v => Tidy v ∧ Tame w v) Tidy :=
  (Smooth.of (p.at_ h.clear) a).mono (fun _ _ c => ⟨h.tame c, c⟩) fun _ c => h.tame c

/-- The store of `r` is there and has no record. -/
structure Going (r : Ref) (w : World) : Prop where
  tidy : Tidy w
  store : ∃ s, w.store r = some s ∧ s.dev.record = none
theorem Going.tame {r : Ref} {w v : World} (h : Going r w) (c : Tame w v) : Going r v := by
  obtain ⟨s, a, b⟩ := h.store
  obtain ⟨t, d, e⟩ := c.back a
  exact ⟨h.tidy.tame c, t, d, e.trans b⟩
theorem Inert.going {α : Type} {m : M α} (p : Inert m) (a : Alive m) {r : Ref} {w : World} (h : Going r w) :
    Smooth m w (fun _ v => Going r v) Tidy :=
  (Smooth.of (p.at_ h.tidy.clear) a).mono (fun _ _ c => h.tame c) fun _ c => h.tidy.tame c

/-- The store with its intent taken back. -/
def World.unnote (w : World) (r : Ref) (s : Store) : World := {w with store := put w.store r (some {s with intent := none})}

/-- The rollover has begun: the intent is noted, and nothing else has happened. -/
structure Noted (r : Ref) (w : World) (s : Store) : Prop where
  fresh : Fresh w r s
  record : s.dev.record = none
  intent : s.intent = some r.next
  tidy : Tidy (w.unnote r s)

/-- The files of `p` have moved to their final names. -/
def World.moved (w : World) (p : Ref) (u : Store) (i : Nat × Nat) : World :=
  ⟨put w.store p (some u), put w.anchor p (some i), put w.staged p none, put w.stagedAnchor p none, w.handle, w.policy, w.site, w.ctl⟩

/-- The record is committed, and the files of the next store still have their staging names. -/
structure Half (r : Ref) (w : World) (t : Store) (o : Handover) (u : Store) (i : Nat × Nat) : Prop where
  fresh : Fresh w r t
  record : t.dev.record = some o
  place : o.place = r.next
  store : w.store r.next = none
  anchor : w.anchor r.next = none
  staged : w.staged r.next = some (some u)
  stagedAnchor : w.stagedAnchor r.next = some i
  tidy : Tidy (w.moved r.next u i)

/-- What the transaction of a rollover does: it takes the intent back and has no record and no file, or it has written the record that names
the next place and both files under their staging names. -/
def Leaves {β : Type} (r : Ref) (w : World) (s : Store) (a : β ⊕ Unit) (v : World) : Prop :=
  Beyond r r.next w v ∧ ∃ t, v.store r = some t ∧ t.generation = s.generation ∧ t.intent = none ∧
    ((∃ x, a = .inl x) ∧ t.dev.record = none ∧ v.staged r.next = w.staged r.next ∧ v.stagedAnchor r.next = w.stagedAnchor r.next ∨
      a = .inr () ∧ ∃ o u i, t.dev.record = some o ∧ o.place = r.next ∧ v.staged r.next = some (some u) ∧ u.intent = none ∧
        u.dev.record = none ∧ v.stagedAnchor r.next = some i)

theorem Beyond.fields {r p : Ref} {w v : World} (b : Beyond r p w v) : (∀ q, q ≠ r → v.store q = w.store q) ∧ v.anchor = w.anchor ∧
    v.handle = w.handle ∧ (∀ q, q ≠ p → v.staged q = w.staged q) ∧ (∀ q, q ≠ p → v.stagedAnchor q = w.stagedAnchor q) := by
  unfold Beyond at b
  rw [b]
  exact ⟨fun q h => put_other _ _ _ _ h, rfl, rfl, fun q h => put_other _ _ _ _ h, fun q h => put_other _ _ _ _ h⟩

theorem fresh_commit {w v : World} {r : Ref} {s t : Store} (f : Fresh w r s) (g : t.generation = s.generation) (h : v.handle r = w.handle r) :
    Fresh (commit3 v r t) r {t with mark := (v.handle r).mark + 1} := by
  refine ⟨by simp [commit3, commit2, commit1], ?_, by simp [commit3, commit2], by simp [commit3, commit2]⟩
  simp only [commit3, commit2, commit1, put_same]
  rw [h, g, f.generation]

/-- After the transaction, without a record. -/
theorem Noted.kept {r : Ref} {w v : World} {s t : Store} (n : Noted r w s) (h1 : ∀ q, q ≠ r → v.store q = w.store q) (h2 : v.anchor = w.anchor)
    (h3 : v.staged = w.staged) (h4 : v.stagedAnchor = w.stagedAnchor) (i : t.intent = none) (nr : t.dev.record = none) :
    Tidy (commit3 v r t) := by
  refine n.tidy.tame ⟨⟨fun q => ?_, fun q => ?_⟩, fun q => ?_, fun q u p a b => ?_, fun q a => ?_, fun q a => ?_⟩
  · show v.staged q = none; rw [h3]; exact n.tidy.clear.store q
  · show v.stagedAnchor q = none; rw [h4]; exact n.tidy.clear.anchor q
  · by_cases hq : q = r
    · subst hq; simp [commit3, commit2, commit1, World.unnote, nr, n.record]
    · simp [commit3, commit2, commit1, World.unnote, put_other _ _ _ _ hq, h1 q hq]
  · by_cases hq : q = r
    · subst hq
      simp only [commit3, commit2, commit1, put_same, Option.some.injEq] at a
      subst a
      exact absurd (i.symm.trans b) nofun
    · simp only [commit3, commit2, commit1, put_other _ _ _ _ hq, h1 q hq] at a
      exact ⟨u, by simpa only [World.unnote, put_other _ _ _ _ hq] using a, b⟩
  · by_cases hq : q = r
    · subst hq; simp [commit3]
    · simp only [commit3, put_other _ _ _ _ hq]
      show v.anchor q ≠ none
      rw [h2]; exact a
  · by_cases hq : q = r
    · subst hq; exact .inr (by simp [World.unnote])
    · simp only [commit3, put_other _ _ _ _ hq] at a
      refine .inl ?_
      show w.anchor q ≠ none
      rw [← h2]; exact a

/-- After the transaction, with a record: only the names of the new files are missing. -/
theorem Noted.half {r : Ref} {w v : World} {s t u : Store} {o : Handover} {i : Nat × Nat} (n : Noted r w s) (b : Beyond r r.next w v)
    (g : t.generation = s.generation) (ti : t.intent = none) (tr : t.dev.record = some o) (op : o.place = r.next)
    (su : v.staged r.next = some (some u)) (ui : u.intent = none) (ur : u.dev.record = none) (sa : v.stagedAnchor r.next = some i) :
    Half r (commit3 v r t) {t with mark := (v.handle r).mark + 1} o u i := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := b.fields
  have nr := Ref.next_ne r
  have none_ : w.store r.next = none ∧ w.anchor r.next = none := by
    have := fun h => n.tidy.next r h
    simp only [World.unnote, put_same, put_other _ _ _ _ nr, Option.some.injEq] at this
    refine ⟨Decidable.byContradiction fun h => ?_, Decidable.byContradiction fun h => ?_⟩
    · obtain ⟨_, _, rfl, k⟩ := this (.inl h)
      exact absurd (n.record.symm.trans k) nofun
    · obtain ⟨_, _, rfl, k⟩ := this (.inr h)
      exact absurd (n.record.symm.trans k) nofun
  have st : ∀ q, q ≠ r → q ≠ r.next → ((commit3 v r t).moved r.next u i).store q = (w.unnote r s).store q := fun q h k => by
    simp only [World.moved, commit3, commit2, commit1, World.unnote, put_other _ _ _ _ h, put_other _ _ _ _ k, b1 q h]
  have an : ∀ q, q ≠ r → q ≠ r.next → ((commit3 v r t).moved r.next u i).anchor q = w.anchor q := fun q h k => by
    simp only [World.moved, commit3, commit2, commit1, put_other _ _ _ _ h, put_other _ _ _ _ k, b2]
  have str : ((commit3 v r t).moved r.next u i).store r = some {t with mark := (v.handle r).mark + 1} := by
    simp [World.moved, commit3, commit2, commit1, put_other _ _ _ _ nr.symm]
  have anr : ((commit3 v r t).moved r.next u i).anchor r ≠ none := by
    simp [World.moved, commit3, commit2, commit1, put_other _ _ _ _ nr.symm]
  have stp : ((commit3 v r t).moved r.next u i).store r.next = some u := put_same _ _ _
  have anp : ((commit3 v r t).moved r.next u i).anchor r.next ≠ none := by simp [World.moved]
  have olds : ∀ q, q ≠ r.next → ((commit3 v r t).moved r.next u i).store q ≠ none → (w.unnote r s).store q ≠ none := fun q k h => by
    by_cases hq : q = r
    · subst hq; simp [World.unnote]
    · rwa [st q hq k] at h
  have news : ∀ q, (w.unnote r s).store q ≠ none → ((commit3 v r t).moved r.next u i).store q ≠ none := fun q h => by
    by_cases hq : q = r
    · subst hq; rw [str]; nofun
    · by_cases hp : q = r.next
      · subst hp; rw [stp]; nofun
      · rw [st q hq hp]; exact h
  refine ⟨fresh_commit n.fresh g (by rw [b3]), tr, op, ?_, ?_, su, sa, ⟨⟨fun q => ?_, fun q => ?_⟩, fun q x hx => ?_, fun q h => ?_, fun q x y hx hy => ?_⟩⟩
  · simp only [commit3, commit2, commit1, put_other _ _ _ _ nr, b1 _ nr]; exact none_.1
  · simp only [commit3, commit2, commit1, put_other _ _ _ _ nr, b2]; exact none_.2
  · by_cases hp : q = r.next
    · subst hp; exact put_same _ _ _
    · simp only [World.moved, commit3, commit2, commit1, put_other _ _ _ _ hp, b4 q hp]; exact n.tidy.clear.store q
  · by_cases hp : q = r.next
    · subst hp; exact put_same _ _ _
    · simp only [World.moved, commit3, commit2, commit1, put_other _ _ _ _ hp, b5 q hp]; exact n.tidy.clear.anchor q
  · by_cases hq : q = r
    · subst hq; rw [str] at hx; cases hx; exact ti
    · by_cases hp : q = r.next
      · subst hp; rw [stp] at hx; cases hx; exact ui
      · rw [st q hq hp] at hx; exact n.tidy.intent q x hx
  · by_cases hq : q = r
    · subst hq; exact ⟨_, o, str, tr⟩
    · have ne : q.next ≠ r.next := fun h => hq (Ref.next_inj h)
      have old : (w.unnote r s).store q.next ≠ none ∨ (w.unnote r s).anchor q.next ≠ none := by
        rcases h with h | h
        · exact .inl (olds _ ne h)
        · by_cases hr : q.next = r
          · exact .inl (by rw [hr]; simp [World.unnote])
          · rw [an _ hr ne] at h; exact .inr h
      obtain ⟨x, y, hx, hy⟩ := n.tidy.next q old
      by_cases hp : q = r.next
      · subst hp
        simp only [World.unnote, put_other _ _ _ _ nr, none_.1] at hx
        cases hx
      · exact ⟨x, y, (st q hq hp).trans hx, hy⟩
  · by_cases hq : q = r
    · subst hq
      rw [str] at hx; cases hx
      cases tr.symm.trans hy
      exact ⟨op, by rw [stp]; nofun, anp⟩
    · by_cases hp : q = r.next
      · subst hp; rw [stp] at hx; cases hx
        exact absurd (ur.symm.trans hy) nofun
      · rw [st q hq hp] at hx
        obtain ⟨a, b, c⟩ := n.tidy.place q x y hx hy
        refine ⟨a, news _ b, ?_⟩
        by_cases hr : q.next = r
        · rw [hr]; exact anr
        · by_cases hn : q.next = r.next
          · rw [hn]; exact anp
          · rw [an _ hr hn]; exact c

theorem Smooth.ask {α : Type} {r : Ref} {f : Device → α} {w : World} {s : Store} {Q : α → World → Prop} {E : World → Prop} (h : w.store r = some s)
    (k : Q (f s.dev) w) : Smooth (Sql.ask r f) w Q E := by
  unfold Sql.ask
  exact .bind (.find _ (fun t ht => by cases h.symm.trans ht; exact .pure _ k) fun e => absurd (h.symm.trans e) nofun)
theorem Smooth.setIntent {r : Ref} {p : Option Ref} {w : World} {s : Store} {Q : Unit → World → Prop} {E : World → Prop} (h : w.store r = some s)
    (k : Q () {w with store := put w.store r (some {s with intent := p})}) : Smooth (Sql.setIntent r p) w Q E := by
  unfold Sql.setIntent Sql.exec
  refine .access _ (fun _ v e => ?_) fun e => ?_
  · simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact k
  · simp [h] at e

theorem Beyond.back {r p : Ref} {w v : World} (b : Beyond r p w v) : ((Part.store r).restore w v).store = w.store := by
  unfold Beyond at b; rw [b]; simp [Part.restore]

/-- `_sweep` after a rollover that has not been committed. -/
theorem Noted.sweep {r : Ref} {w v : World} {s : Store} (n : Noted r w s) (h : v.handle = w.handle) (h1 : v.store = w.store)
    (h2 : v.anchor = w.anchor) (h3 : ∀ q, q ≠ r.next → v.staged q = w.staged q) (h4 : ∀ q, q ≠ r.next → v.stagedAnchor q = w.stagedAnchor q) :
    Smooth (do let _ ← Endpoint.sweep r; Pure.pure ()) v (fun _ => Tidy) Tidy := by
  have fr : Fresh v r s := ⟨by rw [h1]; exact n.fresh.here, by rw [h]; exact n.fresh.generation, by rw [h]; exact n.fresh.mark,
    by rw [h2, h]; exact n.fresh.anchor⟩
  unfold Endpoint.sweep
  refine .bind (.bind (.quiet (fun x => absurd fr (x s)) fun s' fr' => ?_))
  cases fr.here.symm.trans fr'.here
  unfold Sql.intent
  refine .bind (.bind (.find _ (fun t ht => ?_) fun e => absurd (fr.here.symm.trans e) nofun))
  cases fr.here.symm.trans ht
  refine .pure _ (.bind (.ask fr.here (.pure _ ⟨rfl, ?_⟩)))
  rw [n.intent, n.record]
  dsimp only
  refine .bind (.ite (fun _ => ?_) fun h => absurd rfl h)
  unfold dropStaged
  refine .bind (.bind (.durable _ (.durable _ (.pure _ ?_))))
  refine .step (fun x => absurd ⟨fr.here, fr.generation, fr.mark, fr.anchor⟩ (x s)) fun s' fr' => ?_
  cases fr.here.symm.trans fr'.here
  refine .bind (.setIntent fr.here (.pure _ ⟨_, put_same _ _ _, rfl, fun e => ?_, fun _ => .pure _ ?_⟩))
  · exact absurd ((congrArg Store.intent e).trans n.intent) nofun
  · refine n.kept (fun q hq => ?_) h2 (funext fun q => ?_) (funext fun q => ?_) rfl n.record
    · simp only [put_other _ _ _ _ hq, h1]
    · by_cases hq : q = r.next
      · subst hq; simp only [put_same]; exact (n.tidy.clear.store _).symm
      · simp only [put_other _ _ _ _ hq, h3 q hq]
    · by_cases hq : q = r.next
      · subst hq; simp only [put_same]; exact (n.tidy.clear.anchor _).symm
      · simp only [put_other _ _ _ _ hq, h4 q hq]

/-- **The transaction of a rollover and what follows a failure of it.** -/
theorem Noted.roll {β : Type} {r : Ref} {w : World} {s : Store} {m : M (β ⊕ Unit)} (n : Noted r w s) (a : Alive m)
    (run : Sat m w (Leaves r w s) (Beyond r r.next w)) :
    Smooth (cleanup (Endpoint.step r m) (do let _ ← Endpoint.sweep r; Pure.pure ())) w
      (fun a v => (∃ x, a = .inl x) ∧ Tidy v ∨ a = .inr () ∧ ∃ t o u i, Half r v t o u i) Tidy := by
  refine .cleanup (.step (fun x => absurd n.fresh (x s)) fun s' fr => ?_)
  cases n.fresh.here.symm.trans fr.here
  refine (Smooth.of run a).mono ?_ fun v b => ?_
  · rintro a v ⟨b, t, ht, g, ti, h⟩
    refine ⟨t, ht, congrFun b.fields.2.2.1 r, fun e => absurd ((congrArg Store.intent e).symm.trans ti) (by rw [n.intent]; nofun), fun _ => ?_⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := b.fields
    rcases h with ⟨x, tr, k1, k2⟩ | ⟨rfl, o, u, i, tr, op, su, ui, ur, sa⟩
    · refine .inl ⟨x, n.kept b1 b2 (funext fun q => ?_) (funext fun q => ?_) ti tr⟩
      · by_cases hq : q = r.next
        · subst hq; exact k1
        · exact b4 q hq
      · by_cases hq : q = r.next
        · subst hq; exact k2
        · exact b5 q hq
    · exact .inr ⟨rfl, _, o, u, i, n.half b g ti tr op su ui ur sa⟩
  · obtain ⟨b1, b2, b3, b4, b5⟩ := b.fields
    exact n.sweep b3 b.back b2 b4 b5

theorem Beyond.of {r p : Ref} {α : Type} {m : M α} {w : World} (h : Near r p m) {Q : α → World → Prop} (k : Sat m w Q Any) :
    Sat m w (fun a v => Beyond r p w v ∧ Q a v) (Beyond r p w) := ((h.at w).both k).mono (fun _ _ x => x) fun _ x => x.1

/-- `provision` under a staging name leaves both files, without a record and without an intent. -/
theorem provision_files (p : Ref) (role : Role) (seed : Bytes) (a b c : Nat) (o : Option Opening) (d e f : Nat) (w : World) :
    Sat (provision (.staged p) role seed a b c o d e f) w (fun _ v => v.store = w.store ∧
      ∃ u i, v.staged p = some (some u) ∧ u.intent = none ∧ u.dev.record = none ∧ v.stagedAnchor p = some i) Any := by
  refine provision_run (.staged p) role seed a b c o d e f trivial trivial trivial
    (fun _ => ⟨trivial, trivial, fun _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩) fun _ i => ?_
  exact ⟨rfl, madeStore role seed a b c o d e f (i+1), (i+1, 0), by simp [Slot.begun, Slot.fill, Slot.marked], rfl, rfl,
    by simp [Slot.begun, Slot.fill, Slot.marked]⟩
theorem newStore_files (r p : Ref) (seed : Bytes) (label : Nat) (o : Option Opening) {w : World} {s : Store} (h : w.store r = some s) :
    Sat (Endpoint.newStore r p seed label o) w (fun _ v => v.store = w.store ∧
      ∃ u i, v.staged p = some (some u) ∧ u.intent = none ∧ u.dev.record = none ∧ v.stagedAnchor p = some i) Any := by
  unfold Endpoint.newStore
  refine sat_bind (ask_at _ h ?_ trivial)
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))))))
  exact (provision_files _ _ _ _ _ _ _ _ _ _ w).mono (fun _ _ x => sat_pure _ x) fun _ x => x

/-- The files of the next store are written, and the record is still missing. -/
structure Written (r : Ref) (s : Store) (v : World) : Prop where
  store : ∃ d, v.store r = some {s with dev := d} ∧ d.record = none
  files : ∃ u i, v.staged r.next = some (some u) ∧ u.intent = none ∧ u.dev.record = none ∧ v.stagedAnchor r.next = some i

/-- `_remember` completes them. -/
theorem Written.remember {β : Type} {r : Ref} {s : Store} {v : World} (h : Written r s v) (b : Bool) (n : Nat) (doc : Bytes) :
    Sat (do let _ ← Endpoint.remember r b n doc r.next; Pure.pure (Sum.inr ()) : M (β ⊕ Unit)) v (fun a v => ∃ t, v.store r = some t ∧
      t.generation = s.generation ∧ t.intent = none ∧ a = .inr () ∧ ∃ o u i, t.dev.record = some o ∧ o.place = r.next ∧
        v.staged r.next = some (some u) ∧ u.intent = none ∧ u.dev.record = none ∧ v.stagedAnchor r.next = some i) Any := by
  obtain ⟨⟨d, hd, _⟩, u, i, hu⟩ := h
  exact sat_bind (remember_sat hd _ _ _ _ fun _ => sat_pure _ ⟨_, put_same _ _ _, rfl, rfl, rfl, _, u, i, rfl, rfl, hu⟩)

theorem Written.drop {r : Ref} {s : Store} {v : World} (h : Written r s v) (ns : List Nat) :
    Sat (each (fun (_ : Unit) name => do let _ ← Endpoint.takeChunk r name .ticket; Pure.pure ()) () ns) v (fun _ => Written r s) Any := by
  obtain ⟨⟨d, hd, nr⟩, hu⟩ := h
  refine (gives_drop ns v _ hd).mono ?_ fun _ h => h
  rintro _ v2 ⟨_, rfl, rfl⟩
  exact ⟨⟨_, put_same _ _ _, nr⟩, hu⟩

theorem handover_rolls (C : Crypto) {r : Ref} {w : World} {s : Store} (hs : w.store r = some s) (nr : s.dev.record = none) :
    Sat (handoverBody C r) w (Leaves r w s) (Beyond r r.next w) := by
  refine (Beyond.of (handover_near C r) (Q := fun a v => ∃ t, v.store r = some t ∧ t.generation = s.generation ∧ t.intent = none ∧
    ((∃ x, a = .inl x) ∧ t.dev.record = none ∧ v.staged r.next = w.staged r.next ∧ v.stagedAnchor r.next = w.stagedAnchor r.next ∨
      a = .inr () ∧ ∃ o u i, t.dev.record = some o ∧ o.place = r.next ∧ v.staged r.next = some (some u) ∧ u.intent = none ∧
        u.dev.record = none ∧ v.stagedAnchor r.next = some i)) ?_).mono (fun _ _ x => x) fun _ x => x
  unfold handoverBody
  refine sat_bind (ask_at _ hs ?_ trivial)
  refine sat_ite (fun _ => ?_) fun _ => ?_
  · refine sat_bind (sat_exec _ _ (fun s' _ t hs' e => ?_) trivial)
    cases hs.symm.trans hs'
    cases e
    exact sat_pure _ ⟨_, put_same _ _ _, rfl, rfl, .inl ⟨⟨_, rfl⟩, nr, rfl, rfl⟩⟩
  dsimp only
  refine sat_ite (fun _ => sat_raise trivial) fun _ => ?_
  refine sat_bind (sat_need _ (fun last hl => ?_) trivial)
  obtain ⟨carrier, c⟩ := last
  dsimp only
  refine sat_ite (fun _ => sat_raise trivial) fun _ => ?_
  unfold Endpoint.successor nextLabel
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))
  refine sat_ite (fun _ => sat_raise trivial) fun _ => ?_
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise trivial))
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_pure _ ?_)))))))
  refine sat_bind (sat_bind (sat_attr _ _ ?_))
  refine (newStore_files r r.next _ _ _ hs).mono (fun _ v1 h1 => ?_) fun _ _ => trivial
  have wr : Written r s v1 := ⟨⟨s.dev, by rw [h1.1]; exact hs, nr⟩, h1.2⟩
  refine sat_bind ((wr.drop _).mono (fun _ v2 h2 => ?_) fun _ _ => trivial)
  exact (h2.remember _ _ _).mono (fun _ _ ⟨t, a, b, c, d⟩ => ⟨t, a, b, c, .inr d⟩) fun _ x => x

theorem takeover_rolls (C : Crypto) {r : Ref} {w : World} {s : Store} (hs : w.store r = some s) (nr : s.dev.record = none) (other : Role)
    (ticket payload : Bytes) (carrier : Nat) :
    Sat (takeoverBody C r other ticket 3 carrier payload) w (Leaves r w s) (Beyond r r.next w) := by
  let Q : Answer ⊕ Unit → World → Prop := fun a v => ∃ t, v.store r = some t ∧ t.generation = s.generation ∧ t.intent = none ∧
    ((∃ x, a = .inl x) ∧ t.dev.record = none ∧ v.staged r.next = w.staged r.next ∧ v.stagedAnchor r.next = w.stagedAnchor r.next ∨
      a = .inr () ∧ ∃ o u i, t.dev.record = some o ∧ o.place = r.next ∧ v.staged r.next = some (some u) ∧ u.intent = none ∧
        u.dev.record = none ∧ v.stagedAnchor r.next = some i)
  refine (Beyond.of (takeover_near C r other ticket payload carrier) (Q := Q) ?_).mono (fun _ _ x => x) fun _ x => x
  have no : ∀ (v : World) (d : Device), v.store r = some {s with dev := d} → d.record = none → v.staged = w.staged →
      v.stagedAnchor = w.stagedAnchor → Sat (do
        let t ← (do Sql.setIntent r none; Pure.pure (Answer.mk .refused []))
        Pure.pure (Sum.inl t) : M (Answer ⊕ Unit)) v Q Any := by
    intro v d hd dn h1 h2
    refine sat_bind (sat_bind (sat_exec _ _ (fun s' _ t' hs' e => ?_) trivial))
    cases hd.symm.trans hs'
    cases e
    exact sat_pure _ (sat_pure _ ⟨_, put_same _ _ _, rfl, rfl, .inl ⟨⟨_, rfl⟩, dn, congrFun h1 _, congrFun h2 _⟩⟩)
  unfold takeoverBody
  refine sat_ite (fun _ => no w s.dev hs nr rfl rfl) fun _ => ?_
  refine sat_ite (fun _ => no w s.dev hs nr rfl rfl) fun _ => ?_
  refine sat_bind ((gives_takeChunk hs carrier .ticket).mono ?_ fun _ h => h)
  rintro chunk v1 ⟨d, ev1, _, _, ex, d1, d2⟩
  have h1 : v1.store r = some {s with dev := d} := by rw [ev1]; simp
  have no1 := fun k => no v1 d h1 k (by rw [ev1]; rfl) (by rw [ev1]; rfl)
  cases chunk with
  | none => exact no1 (by rw [d2 rfl]; exact nr)
  | some c =>
  have dn : d.record = none := by rw [d1 (by simp)]; exact nr
  have no1 := no1 dn
  unfold Endpoint.successor nextLabel
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))
  refine sat_ite (fun _ => sat_raise trivial) fun _ => ?_
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise trivial))
  refine sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_)))
  dsimp only
  refine sat_ite (fun _ => no1) fun _ => ?_
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))
  refine sat_ite (fun _ => sat_raise trivial) fun _ => ?_
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise trivial))
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_ticketTest _ _ _ _ _ _ _ (fun b => ?_) trivial)))))
  refine sat_ite (fun _ => no1) fun _ => ?_
  refine sat_ite (fun _ => no1) fun _ => ?_
  have reads : ∀ ns, Sat (mapEach (Sql.chunk r) ns) v1 (fun _ v => v = v1) Any := by
    intro ns
    induction ns with
    | nil => exact sat_pure _ rfl
    | cons n ns ih =>
      unfold mapEach
      refine sat_bind (ask_at _ h1 ?_ trivial)
      exact sat_bind (ih.mono (fun _ _ x => sat_pure _ x) fun _ x => x)
  refine sat_bind ((reads _).mono ?_ fun _ h => h)
  rintro chunks _ rfl
  refine sat_ite (fun _ => no1) fun _ => ?_
  refine sat_bind ((newStore_files r r.next _ _ _ h1).mono (fun _ v2 h2 => ?_) fun _ _ => trivial)
  have wr : Written r s v2 := ⟨⟨d, by rw [h2.1]; exact h1, dn⟩, h2.2⟩
  refine sat_bind ((wr.drop _).mono (fun _ v3 h3 => ?_) fun _ _ => trivial)
  exact (h3.remember _ _ _).mono (fun _ _ ⟨t, a, b, c, d⟩ => ⟨t, a, b, c, .inr d⟩) fun _ x => x

/-- **The files get their final names.** -/
theorem Half.finish {r : Ref} {w : World} {t u : Store} {o : Handover} {i : Nat × Nat} (h : Half r w t o u i) :
    Smooth (Endpoint.finish r o) w (fun _ v => Tidy v ∧ Tame (w.moved r.next u i) v) Tidy := by
  unfold Endpoint.finish
  dsimp only
  rw [h.place]
  unfold moveStaged
  refine .bind (.bind (.look _ ?_))
  simp only [h.stagedAnchor, h.anchor, Option.isSome_some, Option.isNone_none, ite_true]
  refine .bind (.durable _ (.bind (.durable _ (.bind (.look _ ?_)))))
  simp only [h.staged, h.store, Option.isSome_some, Option.isNone_none, ite_true, Option.some.injEq, reduceCtorEq, ite_false, Option.getD_some]
  refine .bind (.durable _ (.durable _ ?_))
  refine Inert.tidy ?_ ?_ (w := w.moved r.next u i) h.tidy
  · inerts
  · alives

/-- The first step of a rollover reads the record of the store. -/
theorem Tidy.asked {r : Ref} {w : World} (h : Tidy w) : Smooth (Endpoint.step r (do
      let record ← Sql.ask r Device.record
      Pure.pure record)) w (fun a v => v = w ∧ ∃ s, w.store r = some s ∧ a = s.dev.record) Tidy :=
  .quiet (fun _ => h) fun s fr => .ask fr.here ⟨rfl, rfl, s, fr.here, rfl⟩

/-- `_paths` notes the intent. -/
theorem Going.paths {r : Ref} {w : World} (h : Going r w) :
    Smooth (Endpoint.paths r r.next) w (fun q v => q = r.next ∧ ∃ s, Noted r v s) Tidy := by
  unfold Endpoint.paths
  refine .bind (.mayRefuse (.bind (.mayRefuse (.bind (.mayRefuse (.bind (.mayRefuse (.bind ?_))))))))
  refine .step (fun _ => h.tidy) fun s fr => ?_
  obtain ⟨s', a, nr⟩ := h.store
  cases fr.here.symm.trans a
  have si := h.tidy.intent r s fr.here
  refine .bind (.setIntent fr.here (.pure _ ⟨_, put_same _ _ _, rfl, fun e => ?_, fun _ => .pure _ ⟨rfl,
    {s with intent := some r.next, mark := (w.handle r).mark + 1}, ?_⟩⟩))
  · exact absurd ((congrArg Store.intent e).trans si) nofun
  · refine ⟨fresh_commit fr rfl rfl, nr, rfl, h.tidy.tame ⟨⟨h.tidy.clear.store, h.tidy.clear.anchor⟩, fun q => ?_, fun q u p b c => ?_,
      fun q b => ?_, fun q b => ?_⟩⟩
    · by_cases hq : q = r
      · subst hq; simp [World.unnote, a]
      · simp [World.unnote, commit3, commit2, commit1, put_other _ _ _ _ hq]
    · by_cases hq : q = r
      · subst hq
        simp only [World.unnote, put_same, Option.some.injEq] at b
        subst b; cases c
      · simp only [World.unnote, commit3, commit2, commit1, put_other _ _ _ _ hq] at b
        exact ⟨u, b, c⟩
    · by_cases hq : q = r
      · subst hq; simp [World.unnote, commit3]
      · simp only [World.unnote, commit3, put_other _ _ _ _ hq]; exact b
    · by_cases hq : q = r
      · subst hq; exact .inr (by rw [a]; nofun)
      · simp only [World.unnote, commit3, put_other _ _ _ _ hq] at b; exact .inl b

/-- What follows the transaction of a rollover: the handle is closed, and the files get their final names. -/
theorem Half.tail {β : Type} {r : Ref} {w : World} {t u : Store} {o : Handover} {i : Nat × Nat} (h : Half r w t o u i) (f : Answer → β) :
    Smooth (do
      setAttr r fun h => {h with closed := true}
      let record ← Endpoint.step r (Sql.ask r Device.record)
      let record ← need record
      let state ← Endpoint.finish r record
      Pure.pure (f (Answer.mk state record.document))) w (fun _ => Tidy) Tidy := by
  refine .bind (.setAttr _ _ ?_)
  have fr : Fresh {w with handle := put w.handle r {w.handle r with closed := true}} r t :=
    ⟨h.fresh.here, by simpa using h.fresh.generation, by simpa using h.fresh.mark, by simpa using h.fresh.anchor⟩
  refine .bind (.quiet (fun x => absurd fr (x t)) fun s' fr' => .ask fr'.here ⟨rfl, ?_⟩)
  cases h.fresh.here.symm.trans fr'.here
  rw [h.record]
  refine .bind (.need _ (fun a e => ?_) nofun)
  cases e
  have h' : Half r {w with handle := put w.handle r {w.handle r with closed := true}} t o u i :=
    ⟨fr, h.record, h.place, h.store, h.anchor, h.staged, h.stagedAnchor, h.tidy.files rfl rfl rfl rfl⟩
  exact .bind (h'.finish.mono (fun _ _ x => .pure _ x.1) fun _ x => x)

alive_of handoverBody takeoverBody

/-- **hand_over leaves nothing behind.** -/
theorem Tidy.handOver (C : Crypto) (r : Ref) {w : World} (h : Tidy w) :
    Smooth (Endpoint.handOver C r r.next) w (fun _ => Tidy) Tidy := by
  unfold Endpoint.handOver
  refine .bind (h.asked.mono ?_ fun _ x => x)
  rintro record _ ⟨rfl, s, hs, rfl⟩
  refine .bind (.attr _ _ (.bind (.attr _ _ (.ite (fun _ => .raise h) fun _ => ?_))))
  cases nr : s.dev.record with
  | some o =>
    refine (Inert.tidy ?_ ?_ h).mono (fun _ _ x => x.1) fun _ x => x
    · inerts
    · alives
  | none =>
    have g : Going r _ := ⟨h, s, hs, nr⟩
    dsimp only
    refine .bind ((Inert.going (by inerts) (by alives) g).mono (fun _ v g => ?_) fun _ x => x)
    refine .bind (.mayRefuse (.bind ((Inert.going (by inerts) (by alives) g).mono (fun _ v g => ?_) fun _ x => x)))
    refine .bind (.bind (.attr _ _ (.ite (fun _ => .pure _ ?_) fun _ => .raise g.tidy)))
    refine .bind ((Inert.going (by inerts) (by alives) g).mono (fun _ v g => ?_) fun _ x => x)
    refine .ite (fun _ => .pure _ g.tidy) fun _ => ?_
    refine .bind (g.paths.mono ?_ fun _ x => x)
    rintro _ v ⟨rfl, x, n⟩
    refine .bind ((n.roll (AliveOf.handoverBody C r) (handover_rolls C n.fresh.here n.record)).mono ?_ fun _ x => x)
    rintro _ v (⟨⟨y, rfl⟩, d⟩ | ⟨rfl, t, o, u, i, d⟩)
    · exact .pure _ d
    · exact d.tail some

/-- **take_over leaves nothing behind.** -/
theorem Tidy.takeOver (C : Crypto) (r : Ref) (ticket : Bytes) {w : World} (h : Tidy w) :
    Smooth (Endpoint.takeOver C r ticket r.next) w (fun _ => Tidy) Tidy := by
  unfold Endpoint.takeOver
  refine .bind (h.asked.mono ?_ fun _ x => x)
  rintro record _ ⟨rfl, s, hs, rfl⟩
  refine .bind (.attr _ _ (.bind (.attr _ _ (.ite (fun _ => .raise h) fun _ => ?_))))
  cases nr : s.dev.record with
  | some o =>
    refine (Inert.tidy ?_ ?_ h).mono (fun _ _ x => x.1) fun _ x => x
    · inerts
    · alives
  | none =>
    have g : Going r _ := ⟨h, s, hs, nr⟩
    dsimp only
    refine .bind ((Inert.going (by inerts) (by alives) g).mono (fun _ v g => ?_) fun _ x => x)
    refine .bind ((Inert.going (by inerts) (by alives) g).mono (fun _ v g => ?_) fun _ x => x)
    refine .bind (.bind (.attr _ _ (.ite (fun _ => .pure _ ?_) fun _ => .raise g.tidy)))
    refine .bind ((Inert.going (by inerts) (by alives) g).mono (fun q v g => ?_) fun _ x => x)
    obtain ⟨carrier, payload⟩ := q
    refine .bind (.mayRefuse ?_)
    refine .bind (g.paths.mono ?_ fun _ x => x)
    rintro _ v ⟨rfl, x, n⟩
    refine .bind (.bind (.attr _ _ (.pure _ ?_)))
    have k := n.roll (AliveOf.takeoverBody ..) (takeover_rolls C n.fresh.here n.record (v.handle r).role.other ticket payload carrier)
    refine .bind (Smooth.mono k ?_ fun _ x => x)
    rintro _ v (⟨⟨y, rfl⟩, d⟩ | ⟨rfl, t, o, u, i, d⟩)
    · exact .pure _ d
    · exact d.tail id

/-! ### The commands -/

theorem Inert.then {α β : Type} {m : M α} {f : α → M β} (p : Inert m) (a : Alive m) {w : World} (h : Tidy w)
    (k : ∀ x v, Tidy v → Smooth (f x) v (fun _ => Tidy) Tidy) : Smooth (m >>= f) w (fun _ => Tidy) Tidy :=
  .bind ((p.tidy a h).mono (fun x v y => k x v y.1) fun _ y => y)
theorem Inert.last {α : Type} {m : M α} (p : Inert m) (a : Alive m) {w : World} (h : Tidy w) : Smooth m w (fun _ => Tidy) Tidy :=
  (p.tidy a h).mono (fun _ _ x => x.1) fun _ x => x

/-- `Core.offer_rotation` of the endpoint `r`, to its next place. -/
theorem Tidy.offerRotation (C : Crypto) (r : Ref) {w : World} (h : Tidy w) :
    Smooth (Core.offerRotation C r r.next) w (fun _ => Tidy) Tidy := by
  unfold Core.offerRotation Core.side
  refine .bind (.bind (.attr _ _ (.ite (fun _ => .raise h) fun _ => .pure _ ?_)))
  refine .bind (.attr _ _ (.ite (fun _ => .raise h) fun _ => ?_))
  refine Inert.then (by inerts) (by alives) h fun _ v h => ?_
  exact Inert.then (by inerts) (by alives) h fun _ v h => h.handOver C r
/-- `Core.take_rotation` of the endpoint `r`, to its next place. -/
theorem Tidy.takeRotation (C : Crypto) (r : Ref) (ticket : Bytes) {w : World} (h : Tidy w) :
    Smooth (Core.takeRotation C r ticket r.next) w (fun _ => Tidy) Tidy := by
  unfold Core.takeRotation Core.side
  refine Inert.then (by inerts) (by alives) h fun _ v h => ?_
  refine .bind (.bind (.attr _ _ (.ite (fun _ => .raise h) fun _ => .pure _ ?_)))
  refine Inert.then (by inerts) (by alives) h fun _ v h => ?_
  exact .ite (fun _ => .raise h) fun _ => h.takeOver C r ticket

theorem Steady.tidy {α : Type} {m : M α} (s : Steady m) (p : Inert m) (a : Alive m) {w : World} (h : Tidy w) (i : Wired w) :
    Smooth m w (fun _ v => Tidy v ∧ Wired v) Tidy :=
  ((p.tidy a h).both (Smooth.of (s.at_ w) a)).mono (fun _ _ x => ⟨x.1.1, wired_of i x.2⟩) fun _ x => x.1

/-- **offer.** The controller works on Alice's store of its epoch and names the place of the next one. -/
theorem Tidy.offer (C : Crypto) (req : Loose Request) {w : World} (h : Tidy w) (i : Wired w) :
    Smooth (Controller.offer C req) w (fun _ => Tidy) Tidy := by
  unfold Controller.offer Controller.guard
  refine .bind (.bind ((Steady.tidy (Wires.authorize req) (by inerts) (by alives) h i).mono (fun _ v x => ?_) fun _ x => x))
  obtain ⟨h, i⟩ := x
  refine .bind (.bind (.self _ (.bind (.self _ ?_))))
  have e : (⟨.alice, v.ctl.depth + 1⟩ : Ref) = v.ctl.a.next := by rw [i.a]; rfl
  rw [e]
  refine (h.offerRotation C _).mono (fun x v h => ?_) fun _ x => x
  refine (Inert.last ?_ ?_ h).mono (fun _ v h => ?_) fun _ x => x
  · inerts
  · alives
  · exact Inert.last (by inerts) (by alives) h

/-- **rotate.** -/
theorem Tidy.rotate (C : Crypto) (req : Loose Request) (ticket : Loose Bytes) {w : World} (h : Tidy w) (i : Wired w) :
    Smooth (Controller.rotate C req ticket) w (fun _ => Tidy) Tidy := by
  unfold Controller.rotate
  refine .bind ((Steady.tidy (Wires.authorize req) (by inerts) (by alives) h i).mono (fun _ v x => ?_) fun _ x => x)
  obtain ⟨h, i⟩ := x
  refine .bind (.self _ (.bind (.self _ ?_)))
  dsimp only
  refine .bind (h.asked.mono ?_ fun _ x => x)
  rintro record v ⟨rfl, _⟩
  cases record with
  | none => exact .raise h
  | some o =>
    refine .ite (fun _ => .raise h) fun _ => .bind (.self _ ?_)
    have e1 : (⟨.alice, v.ctl.depth + 1⟩ : Ref) = v.ctl.a.next := by rw [i.a]; rfl
    have e2 : (⟨.bob, v.ctl.depth + 1⟩ : Ref) = v.ctl.b.next := by rw [i.b]; rfl
    rw [e1, e2]
    refine .bind (.bind ((h.offerRotation C _).mono (fun x v h => ?_) fun _ x => x))
    refine Smooth.mono (Inert.last (by inerts) (by alives) h) (fun _ v h => ?_) fun _ x => x
    refine .ite (fun _ => .raise h) fun _ => ?_
    refine Inert.then (by inerts) (by alives) h fun _ v h => ?_
    refine Inert.then (by inerts) (by alives) h fun _ v h => ?_
    refine .bind (.bind ((Inert.tidy (m := ticket.need) (by inerts) (by alives) h).mono (fun t v h => ?_) fun _ x => x))
    refine (h.1.takeRotation C _ t).mono (fun x v h => ?_) fun _ x => x
    exact Inert.last (by inerts) (by alives) h

/-- What is left of a call, whatever has become of it. -/
theorem Smooth.end_ {α : Type} {m : M α} {w : World} {E : World → Prop} (h : Smooth m w (fun _ => E) E) {e : Env} (u : Undisturbed e) :
    E (m e w).2.2 := by
  rcases h.outcome u with ⟨a, e', v, k, _, x⟩ | ⟨e', v, k, _, x⟩ <;> rw [k] <;> exact x

/-- Every command other than a construction. -/
theorem Tidy.command (C : Crypto) (c : Command) {w : World} (h : Tidy w) (i : (∀ p, c ≠ .construct p) → Wired w) :
    Smooth (c.run C) w (fun _ => Tidy) Tidy := by
  cases c with
  | construct p => exact Inert.last (by unfold Command.run; inerts) (AliveOf.Command.run ..) h
  | offer r => exact .bind ((h.offer C r (i nofun)).mono (fun _ _ x => .pure _ x) fun _ x => x)
  | rotate r t => exact .bind ((h.rotate C r t (i nofun)).mono (fun _ _ x => .pure _ x) fun _ x => x)
  | _ => exact Inert.last (by unfold Command.run; inerts) (AliveOf.Command.run ..) h

/-- **One undisturbed command keeps a process tidy.** `settle` is not excluded. -/
theorem Tidy.process (C : Crypto) {p : Process} (h : Tidy p.world) (i : p.live = true → Wired p.world) (c : Command) {e : Env}
    (u : Undisturbed e) : Tidy (p.next C c e).1.world := by
  have go : ∀ c : Command, (∀ n, c ≠ .construct n) → Tidy (if p.live then
        match c.run C e p.world with
        | (.ok x,_,v) => ((⟨v,true⟩, x) : Process × Option Shown)
        | (.raised,_,v) => (⟨v,true⟩,none)
        | (.died,_,v) => (⟨v.lost,false⟩,none)
      else (p,none)).1.world := by
    intro c _
    cases hl : p.live with
    | false => exact h
    | true =>
      have k := (h.command C c fun _ => i hl).end_ u
      revert k
      simp only [ite_true]
      rcases c.run C e p.world with ⟨_ | _ | _, e', v⟩ <;> dsimp only
      · exact id
      · exact id
      · exact Tidy.lost
  cases c with
  | close => exact h.lost
  | construct n =>
    have k := (h.lost.command C (.construct n) fun x => absurd rfl (x _)).end_ u
    revert k
    unfold Process.next
    dsimp only
    rcases Command.run C (.construct n) e p.world.lost with ⟨_ | _ | _, e', v⟩ <;> dsimp only
    · exact id
    · exact Tidy.lost
    · exact Tidy.lost
  | _ => exact go _ (by simp)

/-! ### The boot -/

/-- Only the first epoch has files, and nobody has begun a rollover. -/
structure Early (w : World) : Prop where
  clear : Clear w
  store : ∀ r s, w.store r = some s → r.index = 0 ∧ s.intent = none ∧ s.dev.record = none
  anchor : ∀ r, w.anchor r ≠ none → r.index = 0
theorem Early.empty : Early .empty := ⟨⟨fun _ => rfl, fun _ => rfl⟩, nofun, fun _ h => absurd rfl h⟩
theorem Early.tidy {w : World} (h : Early w) : Tidy w := by
  refine ⟨h.clear, fun r s e => (h.store r s e).2.1, fun r k => ?_, fun r s o e k => ?_⟩
  · have : r.next.index = 0 := by
      rcases k with k | k
      · obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.mp k
        exact (h.store _ s e).1
      · exact h.anchor _ k
    exact absurd this (Nat.succ_ne_zero _)
  · exact absurd ((h.store r s e).2.2.symm.trans k) nofun
theorem Early.tame {w v : World} (h : Early w) (c : Tame w v) : Early v := by
  refine ⟨c.clear, fun r t e => ?_, fun r k => ?_⟩
  · obtain ⟨s, a, b⟩ := c.record e
    obtain ⟨x, _, z⟩ := h.store r s a
    refine ⟨x, ?_, b.symm.trans z⟩
    cases hi : t.intent with
    | none => rfl
    | some p =>
      obtain ⟨s', a', b'⟩ := c.intent r t p e hi
      exact absurd ((h.store r s' a').2.1.symm.trans b') nofun
  · rcases c.anchor r k with k | k
    · exact h.anchor r k
    · obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.mp k
      exact (h.store r s e).1
theorem Inert.early {α : Type} {m : M α} (p : Inert m) {w : World} (h : Early w) : Sat m w (fun _ => Early) Early :=
  (p.at_ h.clear).mono (fun _ _ c => h.tame c) fun _ c => h.tame c
theorem Inert.andThen {α β : Type} {m : M α} {f : α → M β} (p : Inert m) {w : World} (h : Early w)
    (k : ∀ a v, Early v → Sat (f a) v (fun _ => Early) Early) : Sat (m >>= f) w (fun _ => Early) Early :=
  sat_bind ((p.early h).mono k fun _ x => x)

/-- `create` writes a store of the first epoch, or a part of it. -/
theorem Early.create {w : World} (h : Early w) (role role' : Role) (seed : Bytes) (a b c d : Nat) :
    Sat (create (Ref.mk role 0) role' seed a b c d) w (fun _ => Early) Early := by
  have st : ∀ (v : World) (x : Option Store), Early v → (∀ s, x = some s → s.intent = none ∧ s.dev.record = none) →
      Early {v with store := put v.store ⟨role, 0⟩ x} := fun v x k hx => by
    refine ⟨⟨k.clear.store, k.clear.anchor⟩, fun r s e => ?_, k.anchor⟩
    by_cases hr : r = ⟨role, 0⟩
    · subst hr; exact ⟨rfl, hx s (by simpa using e)⟩
    · exact k.store r s (by simpa only [put_other _ _ _ _ hr] using e)
  have an : ∀ (v : World) (x : Option (Nat × Nat)), Early v → Early {v with anchor := put v.anchor ⟨role, 0⟩ x} := fun v x k => by
    refine ⟨⟨k.clear.store, k.clear.anchor⟩, k.store, fun r e => ?_⟩
    by_cases hr : r = ⟨role, 0⟩
    · subst hr; rfl
    · exact k.anchor r (by simpa only [put_other _ _ _ _ hr] using e)
  unfold Host.create
  refine Inert.andThen (by inerts) h fun _ v h => Inert.andThen (by inerts) h fun _ v h => Inert.andThen (by inerts) h fun _ v h =>
    Inert.andThen (by inerts) h fun _ v h => ?_
  refine sat_bind (Sat.mono (P := fun _ => Early) (F := Early) ?_ (fun _ _ x => sat_pure _ x) fun _ x => x)
  have fi : ∀ i, Early ((Slot.final ⟨role, 0⟩).fill v (madeStore role' seed a b b none 0 c d (i+1))) := fun i =>
    st v _ h fun s e => by cases e; exact ⟨rfl, rfl⟩
  have er : ∀ v : World, Early v → Early ((Slot.final ⟨role, 0⟩).erased v) := fun v k => st v none k nofun
  have ma : ∀ (v : World) (m : Nat × Nat), Early v → Early ((Slot.final ⟨role, 0⟩).marked v m) := fun v m k => an v _ k
  exact provision_run (.final ⟨role, 0⟩) role' seed a b b none 0 c d h h (er _ h)
    (fun i => ⟨fi i, er _ (fi i), fun m => ⟨ma _ m (fi i), er _ (ma _ m (fi i))⟩,
      fun m n => ⟨ma _ n (ma _ m (fi i)), er _ (ma _ n (ma _ m (fi i)))⟩⟩) fun _ i => ma _ _ (ma _ _ (fi i))

/-- Provisioning, in ANY surroundings. -/
theorem Early.provisionPair {w : World} (h : Early w) (a b c d e f : Nat) :
    Sat (provisionPair a b c d e f) w (fun _ => Early) Early := by
  unfold Host.provisionPair
  refine Inert.andThen (by inerts) h fun _ v h => Inert.andThen (by inerts) h fun _ v h => Inert.andThen (by inerts) h fun _ v h =>
    Inert.andThen (by inerts) h fun _ v h => Inert.andThen (by inerts) h fun _ v h => Inert.andThen (by inerts) h fun _ v h => ?_
  unfold each each each
  refine sat_bind (sat_bind (sat_bind ((h.create _ _ _ _ _ _ _).mono (fun _ v h => ?_) fun _ x => x)))
  refine sat_pure _ (sat_bind (sat_bind ((h.create _ _ _ _ _ _ _).mono (fun _ v h => ?_) fun _ x => x)))
  refine sat_pure _ (sat_pure _ ?_)
  exact Inert.early (by inerts) h

/-- **After provisioning a process is tidy, also if provisioning has failed or was interrupted.** -/
theorem Tidy.boot (b : Execution.Boot) : Tidy b.process.world := by
  have k := Early.empty.provisionPair b.client b.purpose b.label b.limit b.starts b.sessions b.env
  have : Early (provisionPair b.client b.purpose b.label b.limit b.starts b.sessions b.env .empty).2.2 := by
    revert k
    rcases provisionPair b.client b.purpose b.label b.limit b.starts b.sessions b.env .empty with ⟨_ | _ | _, _, _⟩ <;> exact id
  exact this.tidy.lost

/-! ### Histories -/

/-- **Without failures nothing is left behind.** From any boot, whatever has happened to it, undisturbed commands lead to tidy worlds
only: after every prefix of the list. The commands are arbitrary, `settle` included. -/
theorem Tidy.trace (C : Crypto) (cs : List Execution.Call) : ∀ {p : Process} {st : State}, Represents p st → Tidy p.world →
    (∀ c ∈ cs, Undisturbed c.2) → Tidy (Execution.trace C p cs).1.world := by
  induction cs with
  | nil => exact fun _ h _ => h
  | cons c cs ih =>
    intro p st r h u
    obtain ⟨st', _, r'⟩ := next_exact (C := C) p r c.1 c.2
    exact ih r' (h.process C r.2 c.1 (u c (by simp))) fun d hd => u d (List.mem_cons_of_mem _ hd)
theorem Tidy.reached (C : Crypto) (b : Execution.Boot) (cs : List Execution.Call) (u : ∀ c ∈ cs, Undisturbed c.2) :
    Tidy (Execution.trace C b.process cs).1.world := by
  obtain ⟨st, r, _⟩ := Execution.ready b
  exact Tidy.trace C cs r (Tidy.boot b) u

/-! ### What a rollover finds -/

/-- A store without a record: the next place is empty, and no intent names it. -/
theorem Tidy.free {w : World} (h : Tidy w) {r : Ref} {s : Store} (e : w.store r = some s) (n : s.dev.record = none) :
    (w.store r.next = none ∧ w.staged r.next = none ∧ w.anchor r.next = none ∧ w.stagedAnchor r.next = none) ∧ ∀ p, s.intent ≠ some p := by
  have no : ¬ (w.store r.next ≠ none ∨ w.anchor r.next ≠ none) := fun k => by
    obtain ⟨t, o, a, b⟩ := h.next r k
    cases e.symm.trans a
    exact absurd (n.symm.trans b) nofun
  refine ⟨⟨Decidable.byContradiction fun k => no (.inl k), h.clear.store _, Decidable.byContradiction fun k => no (.inr k), h.clear.anchor _⟩, fun p k => ?_⟩
  exact absurd ((h.intent r s e).symm.trans k) nofun
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
