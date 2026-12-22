/-
A successful layout check implies that the captured code and the compiled code behave alike.
-/
import PyBC.Sim
import PyBC.Check
set_option autoImplicit false
namespace PyBC

variable {X S : Type}

mutual
theorem Const.beq_eq : ∀ a b : Const, a.beq b = true → a = b
  | .none, b, h => by cases b <;> first | rfl | cases h
  | .bool a, b, h => by cases b <;> first | (simp [Const.beq] at h; subst h; rfl) | cases h
  | .int a, b, h => by cases b <;> first | (simp [Const.beq] at h; subst h; rfl) | cases h
  | .str a, b, h => by cases b <;> first | (simp [Const.beq] at h; subst h; rfl) | cases h
  | .bytes a, b, h => by cases b <;> first | (simp [Const.beq] at h; subst h; rfl) | cases h
  | .code a, b, h => by cases b <;> first | (simp [Const.beq] at h; subst h; rfl) | cases h
  | .tuple a, b, h => by
    cases b with
    | tuple b => rw [Consts.beq_eq a b (by simpa [Const.beq] using h)]
    | _ => cases h
theorem Consts.beq_eq : ∀ a b : Consts, a.beq b = true → a = b
  | .nil, b, h => by cases b <;> first | rfl | cases h
  | .cons a as, b, h => by
    cases b with
    | nil => cases h
    | cons b bs =>
      simp only [Consts.beq, Bool.and_eq_true] at h
      rw [Const.beq_eq a b h.1, Consts.beq_eq as bs h.2]
end

theorem PMic.beq_eq (a b : PMic) (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | (cases h; done)
    | (simp only [PMic.beq] at h; rw [Const.beq_eq _ _ h])
    | (simp only [PMic.beq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
       simp only [h])

/-! ### Data on both sides -/

/-- Same stack, handled exception and external state; the slots of the captured code hold what the
    compiled code has under the slot names; the slots in `mask` are bound. -/
structure Rel (slots : List Name) (mask : Nat) (d2 d1 : Data X S) : Prop where
  stk : d2.stk = d1.stk
  cur : d2.cur = d1.cur
  s : d2.s = d1.s
  L : ∀ (i : Nat) (x : Name), slots[i]? = some x → d2.L i = d1.L x
  bound : ∀ i, mask.testBit i = true → ∃ v, d2.L i = some v

theorem hasBit_set {m i j : Nat} : (setBit m i).testBit j = (m.testBit j || decide (i = j)) := by
  simp [setBit, Nat.testBit_or, Nat.testBit_two_pow]

theorem hasBit_clear {m i j : Nat} (h : (clearBit m i).testBit j = true) :
    m.testBit j = true ∧ i ≠ j := by
  unfold clearBit at h
  split at h
  · rename_i hi
    rw [Nat.testBit_xor, Nat.testBit_two_pow] at h
    by_cases hij : i = j
    · subst hij; simp [hi] at h
    · simpa [hij] using h
  · rename_i hi
    refine ⟨h, fun e => hi ?_⟩
    rw [e]; exact h

theorem nodup_ok : ∀ xs : List Nat, nodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_ok xs h.2⟩

theorem slot_inj {slots : List Name} (hn : slots.Nodup) {i j : Nat} {x : Name}
    (hi : slots[i]? = some x) (hj : slots[j]? = some x) : i = j := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp hj
  exact hn.getElem_inj.mp (h2.trans h4.symm)

variable {slots : List Name} {mask : Nat} {O : Ops X S}

/-- A store to slot `i` named `x` on both sides. -/
theorem Rel.store {d2 d1 : Data X S} (hn : slots.Nodup) (h : Rel slots mask d2 d1) {i : Nat}
    {x : Name} (hx : slots[i]? = some x) (v : Option (Val X)) {st : List (Item X)} {s : S}
    {m : Nat} (hm : ∀ j, m.testBit j = true →
      (j = i ∧ v.isSome = true) ∨ (mask.testBit j = true ∧ i ≠ j)) :
    Rel slots m ⟨st, Env.set d2.L i v, d2.cur, s⟩ ⟨st, Env.set d1.L x v, d1.cur, s⟩ where
  stk := rfl
  cur := h.cur
  s := rfl
  L := by
    intro j y hy
    by_cases hj : j = i
    · subst hj
      have : x = y := Option.some.inj (hx.symm.trans hy)
      simp [Env.set, this]
    · have : y ≠ x := fun e => hj (slot_inj hn (e ▸ hy) hx)
      simp [Env.set, hj, this, h.L j y hy]
  bound := by
    intro j hj
    rcases hm j hj with ⟨rfl, hv⟩ | ⟨h1, h2⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
      exact ⟨w, by simp [Env.set, hw]⟩
    · obtain ⟨w, hw⟩ := h.bound j h1
      exact ⟨w, by simp [Env.set, Ne.symm h2, hw]⟩

/-- Results of one operation on both sides: `m` are the known slots after a normal end, `mask`
    those before, which are still right when an exception is raised. -/
def ActRel (slots : List Name) (m mask : Nat) (a2 a1 : Act (Data X S) X S) : Prop :=
  match a2, a1 with
  | .next d2, .next d1 => Rel slots m d2 d1
  | .jump d2, .jump d1 => Rel slots m d2 d1
  | .exc e2 d2, .exc e1 d1 => e2 = e1 ∧ Rel slots mask d2 d1
  | .ret v2 s2, .ret v1 s1 => v2 = v1 ∧ s2 = s1
  | .stuck, .stuck => True
  | _, _ => False

theorem pexec_rel {d2 d1 : Data X S} (h : Rel slots mask d2 d1) (m : PMic) (nm2 nm1 : Nat → Name) :
    ActRel slots mask mask (exec O nm2 (.pur m) d2) (exec O nm1 (.pur m) d1) := by
  unfold exec
  dsimp only
  rw [h.stk, h.cur, h.s]
  cases pexec O m ⟨d1.stk, d1.cur, d1.s⟩ with
  | next p => exact ⟨rfl, rfl, rfl, h.L, h.bound⟩
  | jump p => exact ⟨rfl, rfl, rfl, h.L, h.bound⟩
  | exc e p => exact ⟨rfl, rfl, rfl, rfl, h.L, h.bound⟩
  | ret v s => exact ⟨rfl, rfl⟩
  | stuck => trivial

theorem fail_rel {m : Nat} {mk2 mk1 : S → Data X S} (r : Except (Val X) (Val X) × S)
    (h : ∀ s, Rel slots mask (mk2 s) (mk1 s)) :
    ActRel slots m mask (fail mk2 r) (fail mk1 r) := by
  obtain ⟨a, s⟩ := r
  cases a <;> exact ⟨rfl, h s⟩

theorem lexec_rel (hn : slots.Nodup) {nm : Nat → Name} (hnm : ∀ i x, slots[i]? = some x → nm i = x)
    {d2 d1 : Data X S} (h : Rel slots mask d2 d1) {a b : LMic} {i : Nat} {x : Name} {m : Nat}
    (hm : matchLoc slots mask a i b x = some m) (hs : lexec O id b x d1 ≠ .stuck) :
    ActRel slots m mask (lexec O nm a i d2) (lexec O id b x d1) := by
  unfold matchLoc at hm
  split at hm
  case isFalse => cases hm
  case isTrue hx =>
  have hL := h.L i x hx
  have hnm := hnm i x hx
  obtain ⟨st2, L2, cur2, s2⟩ := d2
  obtain ⟨st1, L1, cur1, s1⟩ := d1
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5 hL
  subst h1 h2 h3
  have hR : Rel slots mask (⟨st2, L2, cur2, s2⟩ : Data X S) ⟨st2, L1, cur2, s2⟩ :=
    ⟨rfl, rfl, rfl, h4, h5⟩
  have hK : ∀ (st : List (Item X)) (s : S),
      Rel slots mask (⟨st, L2, cur2, s⟩ : Data X S) ⟨st, L1, cur2, s⟩ :=
    fun _ _ => ⟨rfl, rfl, rfl, h4, h5⟩
  have hset : ∀ (v : Val X) (st : List (Item X)) (s : S), Rel slots (setBit mask i)
      (⟨st, Env.set L2 i (some v), cur2, s⟩ : Data X S) ⟨st, Env.set L1 x (some v), cur2, s⟩ := by
    intro v st s
    refine hR.store hn hx (some v) fun j hj => ?_
    rw [hasBit_set] at hj
    by_cases hij : j = i
    · exact .inl ⟨hij, rfl⟩
    · exact .inr ⟨by simpa [Ne.symm hij] using hj, Ne.symm hij⟩
  have hclr : ∀ (v : Option (Val X)) (st : List (Item X)) (s : S), Rel slots (clearBit mask i)
      (⟨st, Env.set L2 i v, cur2, s⟩ : Data X S) ⟨st, Env.set L1 x v, cur2, s⟩ := by
    intro v st s
    exact hR.store hn hx v fun j hj => .inr (hasBit_clear hj)
  split at hm
  · -- fast
    split at hm
    · rename_i hb
      cases hm
      obtain ⟨v, hv⟩ := h5 i hb
      have hv1 := hL.symm.trans hv
      simp only [lexec, hv, hv1]
      exact hK _ _
    · cases hm
  · -- fastChk
    cases hm
    cases hv : L2 i with
    | some v =>
      have hv1 := hL.symm.trans hv
      simp only [lexec, hv, hv1]
      refine ⟨rfl, rfl, rfl, h4, fun j hj => ?_⟩
      rw [hasBit_set] at hj
      by_cases hij : i = j
      · subst hij; exact ⟨v, hv⟩
      · exact h5 j (by simpa [hij] using hj)
    | none =>
      have hv1 := hL.symm.trans hv
      simp only [lexec, hv, hv1, hnm, id]
      exact fail_rel _ fun s => hK _ s
  · -- set, setV
    cases hm
    cases st2 with
    | nil => exact absurd rfl hs
    | cons it r =>
      cases it with
      | val v => exact hset v r s2
      | _ => exact absurd rfl hs
  · -- set, set
    cases hm
    cases st2 with
    | nil => exact absurd rfl hs
    | cons it r =>
      cases it with
      | val v => exact hclr (some v) r s2
      | null => exact hclr none r s2
      | _ => exact absurd rfl hs
  · -- del
    cases hm
    cases hv : L2 i with
    | some v =>
      have hv1 := hL.symm.trans hv
      simp only [lexec, hv, hv1]
      exact hclr none _ _
    | none =>
      have hv1 := hL.symm.trans hv
      simp only [lexec, hv, hv1, hnm, id]
      exact fail_rel _ fun s => hK _ s
  · -- clear
    cases hm
    simp only [lexec, hL]
    exact hclr none _ _
  · -- deref
    split at hm
    · rename_i hb
      cases hm
      obtain ⟨v, hv⟩ := h5 i hb
      have hv1 := hL.symm.trans hv
      simp only [lexec, hv, hv1]
      cases O.cellGet v s2 with
      | some w => exact hK _ _
      | none => simp only [hnm, id]; exact fail_rel _ fun s => hK _ s
    · cases hm
  · -- setDeref
    split at hm
    · rename_i hb
      cases hm
      obtain ⟨v, hv⟩ := h5 i hb
      have hv1 := hL.symm.trans hv
      cases st2 with
      | nil => exact absurd rfl hs
      | cons it r =>
        cases it with
        | val w => simp only [lexec, hv, hv1]; exact hK _ _
        | _ => exact absurd rfl hs
    · cases hm
  · -- mkCell
    cases hm
    simp only [lexec, hL]
    exact hset _ _ _
  · cases hm

end PyBC
