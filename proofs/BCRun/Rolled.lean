import BCRun.Side
import BCRun.Answers
import BCRun.Raw.paths
import BCRun.Raw.epFinish
import BCRun.Raw.provision

set_option autoImplicit false

/-! What `hand_over` and `take_over` have in common: the record of the transition, and what the steps that only read leave
as it is. -/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref)

/-- The variable `record` after `record = self._record()`; the dictionary is not older than `b`. -/
def RecAt (b : Nat) (o : Option Host.Handover) (v : V) (s : St) : Prop :=
  match o with
  | none => v = noneV
  | some h => ∃ i, v = .obj (.ref i) ∧ b ≤ i ∧ i < s.next ∧ s.cell i = some (recordCell h)
theorem RecAt.keep {b : Nat} {o : Option Host.Handover} {v : V} {s s' : St} (h : RecAt b o v s) (n : s.next ≤ s'.next)
    (c : ∀ i, b ≤ i → i < s.next → s'.cell i = s.cell i) : RecAt b o v s' := by
  cases o with
  | none => exact h
  | some o =>
    obtain ⟨i, h1, h2, h3, h4⟩ := h
    exact ⟨i, h1, h2, Nat.lt_of_lt_of_le h3 n, (c i h2 h3).trans h4⟩

/-- The record of the store of `r`. -/
def RecOf (r : Ref) (w : World) (o : Option Host.Handover) : Prop := ∃ z, w.store r = some z ∧ z.dev.record = o

/-- Between `w` and `w'` nothing but the mark of `r` has been written. -/
structure OnlyRead (r : Ref) (w w' : World) : Prop where
  side : Side r w w'
  conf : config (w'.handle r) = config (w.handle r)
  store : ∀ x, w.store r = some x → ∃ m, w'.store r = some {x with mark := m}

theorem OnlyRead.refl (r : Ref) (w : World) : OnlyRead r w w := ⟨.refl r w, rfl, fun x h => ⟨x.mark, h⟩⟩
theorem OnlyRead.bump {r : Ref} {w w1 w2 : World} (h : OnlyRead r w w1) (b : Bump r w1 w2) : OnlyRead r w w2 := by
  refine ⟨h.side.bump b, ?_, fun x hx => ?_⟩
  · rcases b with rfl | rfl
    · exact h.conf
    · refine Eq.trans ?_ h.conf
      unfold markAnchor markHandle markStore
      dsimp only
      rw [Host.put_same]; rfl
  · obtain ⟨m, hm⟩ := h.store x hx
    rcases b with rfl | rfl
    · exact ⟨m, hm⟩
    · refine ⟨(w1.handle r).mark + 1, ?_⟩
      unfold markAnchor markHandle markStore
      dsimp only
      rw [Host.put_same, hm]; rfl
theorem OnlyRead.recOf {r : Ref} {w w' : World} {o : Option Host.Handover} (h : OnlyRead r w w') (k : RecOf r w o) : RecOf r w' o := by
  obtain ⟨z, h1, h2⟩ := k
  obtain ⟨m, hm⟩ := h.store z h1
  exact ⟨_, hm, h2⟩

theorem RecOf.bump {r : Ref} {w w' : World} {o : Option Host.Handover} (h : RecOf r w o) (b : Bump r w w') : RecOf r w' o :=
  ((OnlyRead.refl r w).bump b).recOf h

/-- `OneFile` for another place than that of `r`, in a run that has changed only `r`. -/
theorem OnlyRead.oneFile {r p : Ref} {w w' : World} {s : St} (h : OnlyRead r w w') (f : Files s.world w') (hp : p ≠ r)
    (k : OneFile w p) : OneFile s.world p := by
  have a1 := (congrFun f.stagedAnchor p).symm.trans (congrFun h.side.stagedAnchor p)
  have a2 := (congrFun f.anchor p).symm.trans (h.side.anchor p hp)
  have a3 := (congrFun f.staged p).symm.trans (congrFun h.side.staged p)
  have a4 := (congrFun f.store p).symm.trans (h.side.store p hp)
  exact ⟨by rw [a1, a2]; exact k.anchor, by rw [a3, a4]; exact k.store⟩

/-- `raw_samePlace` for a caller that is a method of an endpoint. -/
theorem samePlace_post {q : Prop} (C : Host.Crypto) (d : Nat) (y : Yield) {c n : Nat} {r : Ref} {a : Adr} {s0 s : St} {w0 w : World}
    (p2 : PostM c r a n s0 w0 s w) (h : s.mode = .live) (hq : q → Quiet s.env) (i : Nat) (k : Host.Handover)
    (hr : s.cell i = some (recordCell k)) (hi : i < s.next) (p : Ref) :
    Ends q s.txns (Host.Endpoint.samePlace k p) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ w' = w ∧ PostM c r a n s0 w0 s' w' ∧ Grow [] s s')
      (fun s' w' => PostM c r a n s0 w0 s' w')
      (call C (d + 1) .Endpoint_samePlace none y [.obj (.ref i), storeV p, anchorV p] [] s) :=
  (raw_samePlace q C d y s w h hq i k hr hi p).imp (fun _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h2 ▸ p2.grow0 h4 h3, h4⟩)
    (fun _ _ ⟨h2, h3, h4⟩ => h2 ▸ p2.grow0 h4 h3)

@[bc] theorem bind_role (r : Host.Role) : (some (roleV r)).bind roleOf = some r := by cases r <;> rfl

/-- A row `(name, value)` of the data keys. -/
def rowV (x : Nat × Host.Bytes) : V := .tup [nat x.1, bytesV x.2]
theorem wholeRows_eq (d : Host.Device) : wholeRows d = (Host.Sql.whole d).map rowV := by
  unfold wholeRows Host.Sql.whole Host.Sql.ordered Host.Sql.names Host.Sql.value keys
  rw [List.map_filterMap]
  congr 1
  funext i
  simp only [Option.map_map]; rfl
theorem whole_mem {d : Host.Device} {x : Nat × Host.Bytes} (h : x ∈ Host.Sql.whole d) : x ∈ d.chunks := by
  unfold Host.Sql.whole Host.Sql.value Host.dictGet at h
  rw [List.mem_filterMap] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Option.map_map, Option.map_eq_some_iff, Function.comp] at hi
  obtain ⟨y, hy, rfl⟩ := hi
  have h1 := List.mem_of_find?_eq_some hy
  have h2 := List.find?_some hy
  simp only [decide_eq_true_eq] at h2
  subst h2; exact h1

/-- **What an undisturbed rollover of the endpoint `r` to the new place `p` needs.** No file of the new store is there and it
is not the store of `r`; the new session has a label, an epoch and limits that Python and SQLite accept; the data keys have
their full width. -/
structure RollFits (r p : Ref) (w : World) (x : Host.Store) : Prop where
  free : FreePlace w p
  other : p ≠ r
  fresh : x.intent ≠ some p
  allotted : Allotted ((w.handle r).label + 1) ((w.handle r).depth + 1) (w.handle r).startCap (w.handle r).sessionCap
  checks : x.dev.checkCap < 9223372036854775808
  answers : x.dev.answerCap < 9223372036854775808
  chunks : ∀ c ∈ x.dev.chunks, c.2.length = 1040

theorem FreePlace.files {w : World} {s : St} {p : Ref} (h : FreePlace w p) (f : Files s.world w) : FreePlace s.world p :=
  ⟨f.store ▸ h.store, f.staged ▸ h.staged, f.anchor ▸ h.anchor, f.stagedAnchor ▸ h.stagedAnchor⟩

theorem RollFits.keep {r p : Ref} {w w' : World} {x : Host.Store} (h : RollFits r p w x) (hx : w.store r = some x)
    (k : OnlyRead r w w') : ∃ y, w'.store r = some y ∧ RollFits r p w' y := by
  have c := k.conf
  obtain ⟨m, hm⟩ := k.store x hx
  refine ⟨_, hm, ⟨(k.side.store p h.other).trans h.free.store, (congrFun k.side.staged p).trans h.free.staged,
    (k.side.anchor p h.other).trans h.free.anchor, (congrFun k.side.stagedAnchor p).trans h.free.stagedAnchor⟩, h.other, h.fresh, ?_,
    h.checks, h.answers, h.chunks⟩
  rw [config_label c, config_depth c, config_startCap c, config_sessionCap c]; exact h.allotted

/-- `RollFits` when the block that writes the new store begins, for whatever the store of `r` holds then. -/
structure StepFits (r p : Ref) (w : World) : Prop where
  free : FreePlace w p
  allotted : Allotted ((w.handle r).label + 1) ((w.handle r).depth + 1) (w.handle r).startCap (w.handle r).sessionCap
  store : ∀ x, w.store r = some x → x.dev.checkCap < 9223372036854775808 ∧ x.dev.answerCap < 9223372036854775808 ∧
    ∀ c ∈ x.dev.chunks, c.2.length = 1040

theorem RollFits.step {r p : Ref} {w w' : World} {x : Host.Store} (h : RollFits r p w x) (hx : w.store r = some x)
    (k : Side r w w') (c : config (w'.handle r) = config (w.handle r)) : StepFits r p w' := by
  refine ⟨⟨(k.store p h.other).trans h.free.store, (congrFun k.staged p).trans h.free.staged,
    (k.anchor p h.other).trans h.free.anchor, (congrFun k.stagedAnchor p).trans h.free.stagedAnchor⟩, ?_, fun z hz => ?_⟩
  · rw [config_label c, config_depth c, config_startCap c, config_sessionCap c]; exact h.allotted
  · obtain ⟨x0, h0, a, b, d⟩ := k.caps z hz
    rw [hx] at h0; injection h0 with h0; subst h0
    exact ⟨a ▸ h.checks, b ▸ h.answers, fun c hc => h.chunks c (d c hc)⟩
end BCRun
