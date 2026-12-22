import BCRun.Final.Rollover
import BCRun.Final.Labels

set_option autoImplicit false

/-!
The numbers and the widths at the later stages of `offer` and `rotate`, from the numbers at the beginning (`Fits`).

`offer_fits` and `turn_fits` give what Python tests there (`Rolls`, `TurnFits`), for a live process that the translation has reached. What they
ask for besides `Fits` is a fact about files: the place of the next store is free at the stage at which the store is made (`NextFree`).

The numbers go from the beginning to a stage with `Tight` at the level `levels`: the handles of the present epoch keep their four numbers, and
the stores of the next epoch can be opened once more. `Around.tight` starts it. A handle of the next epoch may be there from before; it has
the label of its store (`Labelled`, Labels.lean).
-/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Bytes Crypto Loose Request Lv Tight Nil)
namespace Final

/-- What `Fits` says about the four endpoints of `offer` and `rotate`, for `Tight`: the handles of the epoch `D` have the numbers that they
have now, and a store of the next epoch can be opened once more. -/
def levels (w : World) (D : Nat) : Ref → Lv := fun r =>
  ⟨if r.index = D then .held ((w.handle r).label, (w.handle r).depth, (w.handle r).startCap, (w.handle r).sessionCap)
    else if r.index = D + 1 then .door else .wild, Host.sold w r⟩

section
variable {C : Crypto} {w : World}

/-- `Fits` for `offer` and `rotate`, by the epoch of the endpoint. -/
structure Around (w : World) (D : Nat) : Prop where
  handle : ∀ o, HandleFits (w.handle ⟨o, D⟩)
  now : ∀ o, PlaceFits w ⟨o, D⟩
  next : ∀ o, PlaceFits w ⟨o, D + 1⟩
theorem around (h : Reached C ⟨w, true⟩) (f : Steps w ∧ (PlaceFits w w.ctl.a ∧ PlaceFits w w.ctl.b) ∧ PlaceFits w w.ctl.a.next ∧ PlaceFits w w.ctl.b.next) :
    Around w w.ctl.depth := by
  obtain ⟨⟨_, h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := f
  rw [h.wired.a] at h1 h3 h5
  rw [h.wired.b] at h2 h4 h6
  exact ⟨fun o => by cases o <;> assumption, fun o => by cases o <;> assumption, fun o => by cases o <;> assumption⟩

theorem Reached.labelled {p : Host.Process} (h : Reached C p) : Host.Labelled p.world := by obtain ⟨b, cs, rfl⟩ := h; exact .reached C b cs
/-- The numbers are known from here on. -/
theorem Around.tight {D : Nat} (a : Around w D) (h : Reached C ⟨w, true⟩) : Tight (levels w D) (Host.Solid.At w.ctl.depth) w := by
  have t := h.at_
  have place : ∀ r : Ref, (levels w D r).known → PlaceFits w r := by
    rintro ⟨o, n⟩ k
    unfold levels Lv.known at k
    dsimp only at k
    split at k
    · rename_i e; subst e; exact a.now o
    · split at k
      · rename_i e; subst e; exact a.next o
      · exact k.elim
  have up : ∀ (r : Ref) (s : Store), Host.StoreTight (Host.Zero (Host.sold w) r) r s → (s.dev.starts ≤ s.dev.startCap) → ((levels w D r).known → StoreFits s) →
      Host.StoreTight (levels w D r) r s := by
    intro r s x st f
    obtain ⟨d, i, o, _⟩ := x
    refine ⟨⟨d.names, d.floor, d.out, d.tries, d.place, d.phase, d.used, fun k => ⟨(f k).1, (f k).2.1, (f k).2.2.1⟩, fun k o e => (f k).2.2.2.2.2.at_ e⟩, i, o,
      fun k => ⟨(f ?_).2.2.2.2.1, st⟩⟩
    unfold Lv.known; rw [k]; trivial
  refine ⟨fun r s e => up r s (t.store r s e) (h.bounded.1 r s e).1 fun k => (place r k).1.at_ e,
    fun r s e => ⟨up r s (t.staged r s e).1 (by rw [(t.staged r s e).2.2]; exact Nat.zero_le _) fun k => (place r k).2.at_ (by rw [e]; rfl), (t.staged r s e).2⟩,
    fun r => ⟨fun k => ?_, fun x k => ?_⟩, t.role, t.policy, t.site, t.wires⟩
  · obtain ⟨o, n⟩ := r
    unfold levels Lv.known at k
    dsimp only at k
    split at k
    · rename_i e; subst e; exact (a.handle o).1.1
    · split at k
      · rename_i e; subst e
        rcases h.labelled ⟨o, D + 1⟩ with z | z
        · rw [z]; decide
        · obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.mp z
          rw [← e]; exact ((a.next o).1.at_ hs).1.1
      · exact k.elim
  · unfold levels at k
    dsimp only at k
    split at k
    · injection k
    · split at k <;> cases k
theorem levels_now (D : Nat) (o : Host.Role) : (levels w D ⟨o, D⟩).kind = .held ((w.handle ⟨o, D⟩).label, (w.handle ⟨o, D⟩).depth, (w.handle ⟨o, D⟩).startCap,
    (w.handle ⟨o, D⟩).sessionCap) := by unfold levels; simp
theorem levels_next (D : Nat) (o : Host.Role) : (levels w D ⟨o, D + 1⟩).kind = .door := by unfold levels; simp
theorem Around.up {D : Nat} (a : Around w D) (o : Host.Role) : Host.Solid.Up (levels w D) ⟨o, D⟩ := fun _ =>
  ⟨_, levels_now D o, (a.handle o).1⟩

/-! ### The widths at the stages -/

theorem _root_.BCRun.Gave.sized {q : Prop} {α : Type} {t : HM α} {x : α} {w1 : World} (g : Gave q t x w w1) (k : Host.Keeps C none t)
    (s : Host.Sized C w) : Host.Sized C w1 := (Gave.sat g (k.at_ s fun _ => nofun)).1
theorem _root_.BCRun.Turn.sized {q : Prop} {req : Loose Request} {D : Nat} {p : Stage} {w1 : World}
    (h : Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w p w1) (s : Host.Sized C w) : Host.Sized C w1 := by
  induction h with
  | asked k => exact k.sized (Host.Sizes.authorize _) s
  | read _ k _ ih => exact k.sized (Host.Sizes.step _ (Host.Yields.ask _ _ fun _ _ => trivial)) ih
  | offered _ k _ ih => exact k.sized (Host.Sizes.offerRotation C _ _ rfl rfl) ih
  | waits _ k _ ih => exact k.sized (Host.Sizes.status _) ih
  | freezes _ k _ k' ih => exact k'.sized (Host.Sizes.prepare _) (k.sized (Host.Sizes.status _) ih)
  | taken _ k _ ih => exact k.sized (Host.Sizes.takeRotation C _ _ _ rfl) ih

/-! ### The numbers at the stages -/

/-- A rollover of the present epoch at a stage `w1`, if its place is free there. -/
theorem rolls_at {D : Nat} (a : Around w D) (o : Host.Role) {θ : Ref × Ref × Nat → Prop} {w1 : World} (T : Tight (levels w D) θ w1) (S : Host.Sized C w1)
    (free : NextFree w1 ⟨o, D⟩) : Rolls w1 ⟨o, D⟩ ⟨o, D + 1⟩ := by
  refine ⟨fun x d hx hd => ?_, fun x hx nr l => ?_⟩
  · rw [(T.store _ x hx).dev.place d hd]
    exact (Each.at_ free hx).2 (by rw [hd]; exact nofun)
  · have n := (T.num ⟨o, D⟩).2 _ (levels_now D o)
    simp only [Prod.mk.injEq] at n
    obtain ⟨n1, n2, n3, n4⟩ := n
    have c := (T.store _ x hx).dev.caps (by unfold Lv.known; rw [levels_now]; trivial)
    obtain ⟨f, i⟩ := (Each.at_ free hx).1 nr
    refine ⟨f, by simp, i, ?_, c.2.1.2, c.2.2.2, (S.store _ x hx).dev.chunks⟩
    rw [n2, n4] at l
    rw [n1, n2, n3, n4]
    exact allotted_of ((a.handle o).1.next l)
/-- The marks of the next stores after at most 60 transactions. -/
theorem mark_of {D : Nat} (a : Around w D) (o : Host.Role) {S : List Ref} {w1 : World} (g : Host.Grew S 60 w w1) {z : Store}
    (e : w1.store ⟨o, D + 1⟩ = some z) : z.mark + 8 < 9223372036854775808 := by
  have h1 := g.level ⟨o, D + 1⟩
  have h2 := Host.le_level e
  have h3 : Host.storeMark w ⟨o, D + 1⟩ + 100 < 9223372036854775808 := by
    unfold Host.storeMark
    cases k : w.store ⟨o, D + 1⟩ with
    | none => decide
    | some s => exact ((a.next o).1.at_ k).2.2.2.1
  have h4 : Host.stagedMark w ⟨o, D + 1⟩ + 100 < 9223372036854775808 := by
    unfold Host.stagedMark
    cases k : w.staged ⟨o, D + 1⟩ with
    | none => decide
    | some s => cases s with
      | none => decide
      | some s => exact ((a.next o).2.at_ (by rw [k]; rfl)).2.2.2.1
  unfold Host.level at h1 h2; omega
/-- A next store can be opened. -/
theorem opens8_of {D : Nat} (a : Around w D) (o : Host.Role) {θ : Ref × Ref × Nat → Prop} {S : List Ref} {w1 : World} (T : Tight (levels w D) θ w1)
    (s : Host.Sized C w1) (g : Host.Grew S 60 w w1) : Opens8 w1 ⟨o, D + 1⟩ := by
  intro z e
  have t := T.store _ z e
  obtain ⟨al, c1, c2, c3⟩ := t.dev.caps (by unfold Lv.known; rw [levels_next]; trivial)
  obtain ⟨d1, d2⟩ := t.door (levels_next D o)
  exact ⟨loads_of s T e al d2 d1, mark_of a o g e, ⟨al.2.1, al.1⟩, ⟨c1.1, Nat.le_of_lt_succ c1.2⟩, c2, Nat.le_of_lt_succ c3⟩

/-! ### After the opening of the next stores -/

/-- What is left of `levels` when a store may be opened: its numbers are small. -/
def opening (w : World) (D : Nat) : Ref → Lv := fun r => ⟨if r.index = D + 1 then .small else .wild, Host.sold w r⟩
theorem opening_le (D : Nat) (r : Ref) : Lv.le (opening w D r) (levels w D r) := by
  refine ⟨?_, Nat.le_refl _⟩
  unfold opening levels
  dsimp only
  by_cases e : r.index = D + 1
  · refine .inr (.inr ⟨by simp [e], ?_⟩)
    unfold Lv.known; simp [e]; trivial
  · exact .inr (.inl (by simp [e]))
theorem opening_next (D : Nat) (o : Host.Role) : (opening w D ⟨o, D + 1⟩).kind = .small := by unfold opening; simp

/-- The secret of a store: a data key, a round key and eight masks. -/
theorem held_width {r : Ref} {d : Host.Device} (s : Host.DeviceSized C r.role d) {x : Bytes} (h : heldOf d = some x) : x.length = 2272 := by
  unfold heldOf at h
  dsimp only at h
  split at h
  · rename_i n
    cases h
    have k : ∀ xs : List Bytes, (∀ y ∈ xs, y.length = 16) → xs.flatten.length = 16 * xs.length := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro h
        rw [List.flatten_cons, List.length_append, h y (List.mem_cons_self ..), ih fun z hz => h z (List.mem_cons_of_mem _ hz), List.length_cons]; omega
    rw [List.length_append, List.length_append, s.dataKey, s.roundKey, k _ fun y hy => ?_, n]
    obtain ⟨i, _, e⟩ := List.mem_filterMap.mp hy
    exact Host.value_sized s.masks e
  · cases h
/-- The store of Alice waits for a receipt: what `open_with_receipt` tests in it. -/
theorem receipt_of (shapes : Host.Shapes C) {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} {r : Ref} (T : Tight κ θ w) (S : Host.Sized C w)
    (k : (κ r).kind = .small) {x : Store} {o : Host.Opening} (hx : w.store r = some x) (ho : x.dev.opening = some o) :
    ReceiptFits (w.handle r).label x.dev o := by
  have n : (κ r).known := by unfold Lv.known; rw [k]; trivial
  have s := (S.store r x hx).dev
  exact ⟨(s.opening shapes o ho).1, (s.opening shapes o ho).2, (T.store r x hx).dev.old n o ho, (T.num r).1 n, fun _ => held_width s,
    Nat.lt_of_le_of_lt (s.tries o ho) (by decide)⟩

/-! ### The conditions of the exact theorems -/

section
variable {q : Prop} {req : Loose Request}

/-- **The condition of `ok_offer`**, from the numbers at the beginning and a free place at the rollover. `Shapes` is not used. -/
theorem offer_fits {w1 : World} (_ : Host.Shapes C) (r : Reached C ⟨w, true⟩) (f : Fits ⟨w, true⟩ (.offer req))
    (g : Gave q (Host.Controller.authorize req) () w w1) (free : NextFree w1 ⟨.alice, w.ctl.depth⟩) :
    Rolls w1 ⟨.alice, w.ctl.depth⟩ ⟨.alice, w.ctl.depth + 1⟩ := by
  have a := around r (f rfl)
  have T := (Gave.tight (ρ := Nil) g (Host.Solid.authorize _) (a.tight r) (fun _ => nofun)).1
  exact rolls_at a _ T (g.sized (Host.Sizes.authorize _) r.sized) free

/-- **The condition of `ok_rotate`**, from the numbers at the beginning, the widths of the byte functions and free places at the two rollovers.
`Shapes` is used for the receipt only. -/
theorem turn_fits {ticket : Loose Bytes} (S : Host.Shapes C) (r : Reached C ⟨w, true⟩) (f : Fits ⟨w, true⟩ (.rotate req ticket))
    (free : (∀ t w1, Turn q C req ⟨.alice, w.ctl.depth⟩ ⟨.bob, w.ctl.depth⟩ ⟨.alice, w.ctl.depth + 1⟩ ⟨.bob, w.ctl.depth + 1⟩ w (.read t) w1 →
        NextFree w1 ⟨.alice, w.ctl.depth⟩) ∧
      ∀ t w1, Turn q C req ⟨.alice, w.ctl.depth⟩ ⟨.bob, w.ctl.depth⟩ ⟨.alice, w.ctl.depth + 1⟩ ⟨.bob, w.ctl.depth + 1⟩ w (.ready t) w1 →
        NextFree w1 ⟨.bob, w.ctl.depth⟩) :
    TurnFits q C req w.ctl.depth w := by
  have a := around r (f rfl)
  have k := r.wired
  have T := fun {p w1} g => Turn.tight (q := q) (C := C) (req := req) (p := p) (w1 := w1) (a.up _) (a.up _) g (a.tight r)
  refine ⟨fun t w1 g => rolls_at a _ (T g) (g.sized r.sized) (free.1 t w1 g), fun t w1 g => rolls_at a _ (T g) (g.sized r.sized) (free.2 t w1 g),
    fun w1 g => ⟨opens8_of a _ (T g) (g.sized r.sized) (g.within k.a k.b), opens8_of a _ (T g) (g.sized r.sized) (g.within k.a k.b)⟩,
    fun w1 w2 w3 g g2 g3 x o hx ho => ?_⟩
  have T1 := (T g).loose (opening_le w.ctl.depth) fun x => x
  have T2 := (Gave.opens (ρ := Nil) g2 (.inr (opening_next _ _)) T1 (fun _ => nofun)).1
  have T3 := (Gave.opens (ρ := Nil) g3 (.inr (opening_next _ _)) T2 (fun _ => nofun)).1
  exact receipt_of S T3 (g3.sized (Host.Sizes.coreOpen _ _) (g2.sized (Host.Sizes.coreOpen _ _) (g.sized r.sized))) (opening_next _ _) hx ho
end
end
end Final
end BCRun
