import BCRun.Pieces

set_option autoImplicit false

/-!
The marks after a piece of `offer` or `rotate`, after `n` of them, and at each stage of `rotate`.

All bounds are about the translation, for every `q`, every result of the call and every surroundings. `a` and `b` have to be the
endpoints of the controller (`authorize` works on those).
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Loose Request Bytes Part Store Alike)
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Slow Grew storeMark stagedMark level)

theorem Runs.slow {α : Type} {q : Prop} {S : List Ref} {k : Nat} {t : HM α} {w w' : World} {u u' : Supply} {x : HRes α}
    (h : Runs q t w u x w' u') (g : Slow S k t) (c : w.ctl.a ∈ S ∧ w.ctl.b ∈ S) : Grew S k w w' := by
  obtain ⟨p, c', h, _⟩ := h
  have k := g.at_ w c ⟨p ++ [], u.1, u.2, c' ++ []⟩
  rw [h [] []] at k
  rcases x with _ | _ | _ <;> exact k

/-- A piece costs 10 at most. -/
theorem Piece.slow {C : Crypto} {a b l r : Ref} {α : Type} {t : HM α} (p : Piece C a b l r t) : Slow [a, b, l, r] 10 t := by
  have ha : a ∈ [a, b, l, r] := by simp
  have hb : b ∈ [a, b, l, r] := by simp
  have hl : l ∈ [a, b, l, r] := by simp
  have hr : r ∈ [a, b, l, r] := by simp
  cases p with
  | authorize req => exact (Host.Pace.authorize req).mono (by decide)
  | record => exact (Slow.step a ha (k := 0) (Host.Pace.ask _ _)).mono (by decide)
  | offer => exact Host.Pace.offerRotation C l ha
  | status x h =>
    have hx : x ∈ [a, b, l, r] := by rcases h with rfl | rfl | rfl <;> assumption
    exact (Host.Pace.status hx).mono (by decide)
  | prepare => exact (Host.Pace.prepareRotation hb).mono (by decide)
  | take ticket => exact Host.Pace.takeRotation C ticket r hb
  | open_ x h =>
    have hx : x ∈ [a, b, l, r] := by rcases h with rfl | rfl <;> assumption
    exact (Host.Pace.coreOpen 0 hx).mono (by decide)
  | activate receipt old => exact (Host.Pace.activate C receipt old hl).mono (by decide)
  | resume session generation => exact (Host.Pace.resume session generation hr).mono (by decide)

theorem piece_within {q : Prop} {C : Crypto} {a b l r : Ref} {α : Type} {t : HM α} {w w1 : World} (p : Piece C a b l r t)
    (k : Ran q t w w1) (ha : w.ctl.a = a) (hb : w.ctl.b = b) : Grew [a, b, l, r] 10 w w1 := by
  obtain ⟨_, _, _, k⟩ := k
  exact k.slow p.slow (by rw [ha, hb]; simp)

theorem Came.within {q : Prop} {C : Crypto} {a b l r : Ref} {n : Nat} {w w1 : World} (h : Came q C a b l r n w w1)
    (ha : w.ctl.a = a) (hb : w.ctl.b = b) : Grew [a, b, l, r] (n * 10) w w1 := by
  induction h with
  | refl w => exact .refl _ _ _
  | step _ p k ih =>
    have i := ih ha hb
    exact (i.trans (piece_within p k (by rw [i.ctl]; exact ha) (by rw [i.ctl]; exact hb))).mono (by omega)

/-- At a stage of `rotate`: 60 at most. -/
theorem Turn.within {q : Prop} {C : Crypto} {req : Loose Request} {a b l r : Ref} {w w1 : World} {p : Stage}
    (h : Turn q C req a b l r w p w1) (ha : w.ctl.a = a) (hb : w.ctl.b = b) : Grew [a, b, l, r] 60 w w1 := by
  obtain ⟨n, hn, g⟩ := h.came
  have : p.pieces ≤ 6 := by cases p <;> simp [Stage.pieces]
  exact (g.within ha hb).mono (by omega)

/-- The opening of one of the endpoints costs 4 at most. -/
theorem Gave.opened {q : Prop} {S : List Ref} {r : Ref} {n : Nat} {w w1 : World} (h : Gave q (Host.Core.open r n) () w w1) (i : r ∈ S)
    (c : w.ctl.a ∈ S ∧ w.ctl.b ∈ S) : Grew S 4 w w1 := by
  obtain ⟨_, _, k⟩ := h
  exact k.slow (Host.Pace.coreOpen n i) c

/-- What `Grew` says about the store of `x`, when no staged store of `x` has a mark above 0: it is new and has a small mark, or
it was there and its mark has grown by `k` at most. -/
theorem _root_.Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Grew.storeMarks {S : List Ref} {k : Nat} {w v : World}
    (h : Grew S k w v) (x : Ref) (s : stagedMark w x = 0) (z1 : Store) (e : v.store x = some z1) :
    z1.mark ≤ k ∨ ∃ z, w.store x = some z ∧ z1.mark ≤ z.mark + k := by
  have a := h.level x
  have b := Host.le_level e
  cases ez : w.store x with
  | none =>
    have c : storeMark w x = 0 := by simp [storeMark, ez]
    left; unfold level at a b; omega
  | some z =>
    have c : storeMark w x = z.mark := by simp [storeMark, ez]
    exact .inr ⟨z, rfl, by unfold level at a b; omega⟩

/-- The same for the handle: its mark has grown by `k` at most, or it is at most `k` above the store that was there. -/
theorem _root_.Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Grew.handleMarks {S : List Ref} {k : Nat} {w v : World}
    (h : Grew S k w v) (x : Ref) (s : stagedMark w x = 0) :
    (v.handle x).mark ≤ (w.handle x).mark + k ∨ ∃ z, w.store x = some z ∧ (v.handle x).mark ≤ z.mark + k := by
  have a := h.handle x
  cases ez : w.store x with
  | none =>
    have c : storeMark w x = 0 := by simp [storeMark, ez]
    left; unfold level at a; omega
  | some z =>
    have c : storeMark w x = z.mark := by simp [storeMark, ez]
    unfold level at a
    rcases Nat.le_total (w.handle x).mark z.mark with l | l
    · exact .inr ⟨z, rfl, by omega⟩
    · exact .inl (by omega)

/-- One piece. The staged stores of the translation are made with the mark 0 and never get another one: that they have none
above 0 holds again afterwards. -/
theorem piece_marks {q : Prop} {C : Crypto} {a b l r : Ref} {α : Type} {t : HM α} {w w1 : World} (p : Piece C a b l r t)
    (k : Ran q t w w1) (ha : w.ctl.a = a) (hb : w.ctl.b = b) (x : Ref) (s : stagedMark w x = 0) :
    (∀ z1, w1.store x = some z1 → z1.mark ≤ 10 ∨ ∃ z, w.store x = some z ∧ z1.mark ≤ z.mark + 10) ∧
    ((w1.handle x).mark ≤ (w.handle x).mark + 10 ∨ ∃ z, w.store x = some z ∧ (w1.handle x).mark ≤ z.mark + 10) ∧
    stagedMark w1 x = 0 := by
  have h := piece_within p k ha hb
  exact ⟨h.storeMarks x s, h.handleMarks x s, by have := h.stage x; omega⟩

/-- `n` pieces. -/
theorem came_marks {q : Prop} {C : Crypto} {a b l r : Ref} {n : Nat} {w w1 : World} (g : Came q C a b l r n w w1)
    (ha : w.ctl.a = a) (hb : w.ctl.b = b) (x : Ref) (s : stagedMark w x = 0) :
    (∀ z1, w1.store x = some z1 → z1.mark ≤ n * 10 ∨ ∃ z, w.store x = some z ∧ z1.mark ≤ z.mark + n * 10) ∧
    ((w1.handle x).mark ≤ (w.handle x).mark + n * 10 ∨ ∃ z, w.store x = some z ∧ (w1.handle x).mark ≤ z.mark + n * 10) ∧
    stagedMark w1 x = 0 := by
  have h := g.within ha hb
  exact ⟨h.storeMarks x s, h.handleMarks x s, by have := h.stage x; omega⟩

/-- Every other endpoint: a store that is there is unchanged, and the handle is the same or, after the loss of the process, blank. A
store that is not there can only come from a staged one, so its mark is not above that one's. -/
theorem came_others {q : Prop} {C : Crypto} {a b l r : Ref} {n : Nat} {w w1 : World} (g : Came q C a b l r n w w1)
    (ha : w.ctl.a = a) (hb : w.ctl.b = b) (x : Ref) (hx : x ≠ a ∧ x ≠ b ∧ x ≠ l ∧ x ≠ r) :
    (∀ z, w.store x = some z → w1.store x = some z) ∧ (w1.handle x = w.handle x ∨ w1.handle x = .blank) ∧
    level w1 x ≤ level w x := by
  have h := g.within ha hb
  have n : x ∉ [a, b, l, r] := by simp [hx]
  exact ⟨h.store x n, h.kept x n, h.still x n⟩

end BCRun
