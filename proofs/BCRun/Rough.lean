import BCRun.Guard
import BCRun.Came
import BCRun.Duo
import BCRun.Raw.close

set_option autoImplicit false

/-! The controller object while `Controller.__init__` builds it. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Part Alike Control)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- An unfinished controller object, with all that `close` needs of it. `T` are the open transactions. -/
def Unfinished (o : Nat) (T : List (Nat × Part × World)) (s : St) (w : World) : Prop :=
  Files s.world w ∧ s.txns = T ∧ ∃ p fs n va vb la lb, Desk s o p fs n ∧ s.txns.lookup p = none ∧
    fs.lookup n!"_a" = some va ∧ fs.lookup n!"_b" = some vb ∧ Half s w va la ∧ Half s w vb lb ∧ (o :: p :: la ++ lb).Nodup

/-- The object in the cell `o` has the attributes `fs`, the connection to the policy is open in the cell `p`, and no other cell of
the caller `s0` has changed. -/
structure Rough (s0 : St) (o p : Nat) (fs : List (Name × V)) (s : St) (w : World) : Prop where
  desk : ∃ n, Desk s o p fs n
  files : Files s.world w
  grow : Grow [o] s0 s
  old : o < s0.next
  new : s0.next ≤ p
  below : ∀ t ∈ s0.txns, t.1 < s0.next

/-- The attributes in the order in which `__init__` sets them. -/
def fields0 (p : Nat) (va vb : V) : List (Name × V) :=
  [(n!"_root", .obj (.path .root)), (n!"_policy", .obj (.ref p)), (n!"_a", va), (n!"_b", vb)]
def fields1 (p : Nat) (va vb : V) : List (Name × V) := fields0 p va vb ++ [(n!"_registry", .obj (.path .site))]
def fields2 (p : Nat) (va vb : V) (label owner stamp : Nat) : List (Name × V) :=
  fields1 p va vb ++ [(n!"_label", labelV label), (n!"_owner", namedV owner), (n!"_disabled", boolV false), (n!"_stamp", namedV stamp)]

section
variable {s0 s s1 : St} {w w1 : World} {o p : Nat} {fs gs : List (Name × V)}

/-- A later step may also change cells that are newer than `s0`. -/
theorem Grow.later {A B : List Nat} (h : Grow A s0 s) (g : Grow B s s1) (k : ∀ l ∈ B, l ∈ A ∨ s0.next ≤ l) : Grow A s0 s1 :=
  ⟨Nat.le_trans h.next g.next, fun l a b => (g.cells l (Nat.lt_of_lt_of_le a h.next) fun c => by
    rcases k l c with k | k
    · exact b k
    · omega).trans (h.cells l a b), g.txns.trans h.txns, g.out.trans h.out, h.saves.trans g.saves⟩

theorem Rough.lookup (h : Rough s0 o p fs s w) (j : Nat) (k : s0.next ≤ j) : s.txns.lookup j = none := by
  rw [h.grow.txns]; exact lookup_new h.below j k
theorem Rough.under (h : Rough s0 o p fs s w) : ∀ t ∈ s.txns, t.1 < s.next := by
  rw [h.grow.txns]; exact fun t k => Nat.lt_of_lt_of_le (h.below t k) h.grow.next

/-- A step that changes no cell. -/
theorem Rough.step (h : Rough s0 o p fs s w) (g : Grow [] s s1) (f : Files s1.world w1) : Rough s0 o p fs s1 w1 := by
  obtain ⟨n, a, b, c, d, e⟩ := h.desk
  exact ⟨⟨n, (g.cells o d (by simp)).trans a, b, (g.cells p e (by simp)).trans c, Nat.lt_of_lt_of_le d g.next,
    Nat.lt_of_lt_of_le e g.next⟩, f, h.grow.trans (g.mono (by simp)), h.old, h.new, h.below⟩

/-- A step that changes only cells that are newer than `s0`. -/
theorem Rough.wider {A : List Nat} (h : Rough s0 o p fs s w) (g : Grow A s s1) (k : ∀ l ∈ A, s0.next ≤ l) (no : p ∉ A)
    (f : Files s1.world w1) : Rough s0 o p fs s1 w1 := by
  obtain ⟨n, a, b, c, d, e⟩ := h.desk
  have old := h.old
  exact ⟨⟨n, (g.cells o d (fun x => by have := k o x; omega)).trans a, b, (g.cells p e no).trans c, Nat.lt_of_lt_of_le d g.next,
    Nat.lt_of_lt_of_le e g.next⟩, f, h.grow.later g fun l x => .inr (k l x), h.old, h.new, h.below⟩

/-- An endpoint has been opened in new cells, or its constructor has raised. -/
theorem Rough.opening {r : Ref} {c : Cell} (h : Rough s0 o p fs s w) (k : Opening r s.next (s.alloc c) w s1 w1) : Rough s0 o p fs s1 w1 := by
  obtain ⟨n, d⟩ := h.desk
  exact h.wider ((Grow.alloc (.refl [s.next] _) c).trans k.grow) (by simpa using h.grow.next)
    (by have := d.pol_lt; simp only [List.mem_singleton]; omega) k.files

/-- The object gets new attributes. -/
theorem Rough.set (h : Rough s0 o p fs s w) (k : gs.lookup n!"_policy" = fs.lookup n!"_policy") (f : Files s.world w1) :
    Rough s0 o p gs (s.setCell o (.inst .Controller gs)) w1 := by
  obtain ⟨n, a, b, c, d, e⟩ := h.desk
  have := h.old; have := h.new
  exact ⟨⟨n, cell_same _ _ _, k.trans b, by rw [cell_setCell, ite_eq_right (by omega)]; exact c, d, e⟩, f,
    h.grow.setCell _ _ (.inr (by simp)), h.old, h.new, h.below⟩

theorem Rough.torn0 {va vb : V} {la lb : List Nat} (h : Rough s0 o p fs s w) (ha : fs.lookup n!"_a" = some va)
    (hb : fs.lookup n!"_b" = some vb) (ka : Half s w va la) (kb : Half s w vb lb) (nd : (o :: p :: la ++ lb).Nodup) :
    Unfinished o s0.txns s w := by
  obtain ⟨n, d⟩ := h.desk
  exact ⟨h.files, h.grow.txns, p, fs, n, va, vb, la, lb, d, h.lookup p h.new, ha, hb, ka, kb, nd⟩

theorem Held.half {r : Ref} {i : Nat} {a : Adr} (h : Held r i a s w) : Half s w (.obj (.ref i)) (i :: a.own) := by
  obtain ⟨n, e⟩ := h.ep; exact .core i a r n h.co e h.idle

/-- An open endpoint outside the cells `A` that change. -/
theorem Held.grow {r : Ref} {i : Nat} {a : Adr} {A : List Nat} (h : Held r i a s w) (g : Grow A s s1) (far : ∀ l ∈ i :: a.own, l ∉ A)
    (e : w1.handle r = w.handle r) : Held r i a s1 w1 := by
  obtain ⟨n, k⟩ := h.ep
  refine h.along (fun l hl => g.cells l ?_ (far l hl)) g.next e g.txns
  simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
  have := h.co.lt; have := k.obj_lt; have := k.db_lt; have := k.pend_lt
  omega

theorem Held.nodup {r : Ref} {i : Nat} {a : Adr} (h : Held r i a s w) : (i :: a.own).Nodup := by
  obtain ⟨n, _, _, _, _, _, _, d1, d2, d3⟩ := h.ep
  have := h.co.own
  simp only [Adr.own, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff, List.nodup_nil, and_true] at *
  omega
theorem Held.lt {r : Ref} {i : Nat} {a : Adr} (h : Held r i a s w) : ∀ l ∈ i :: a.own, l < s.next := by
  obtain ⟨n, k⟩ := h.ep
  intro l hl
  simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
  have := h.co.lt; have := k.obj_lt; have := k.db_lt; have := k.pend_lt
  omega

/-- A finished controller can be closed. -/
theorem Ct.torn {c : CAdr} {na nb : Nat} (h : Ct s w c na nb) (f : Files s.world w) (tp : s.txns.lookup c.pol = none)
    (ta : s.txns.lookup c.a.db = none) (tb : s.txns.lookup c.b.db = none) : Unfinished c.obj s.txns s w := by
  obtain ⟨n, pc⟩ := h.pc
  refine ⟨f, rfl, c.pol, _, n, _, _, _, _, pc.desk, tp, rfl, rfl, .core c.ca c.a _ _ h.ca h.ea ta, .core c.cb c.b _ _ h.cb h.eb tb, ?_⟩
  have := h.apart
  have perm : (c.obj :: c.pol :: (c.ca :: c.a.own) ++ (c.cb :: c.b.own)).Perm c.own := by
    have e : c.own = c.obj :: c.pol :: c.ca :: c.cb :: (c.a.own ++ c.b.own) := by simp [CAdr.own]
    rw [e]
    simp only [List.cons_append]
    exact ((List.perm_middle.cons _).cons _).cons _
  exact perm.nodup_iff.mpr this
end

/-- `Core(store, anchor, minimum=m)`: the call of the constructor on the new object. -/
theorem open_core_min (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (m : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (hz : q → ∀ z, w.store r = some z → Openable (k + 1) z) (h_open : OpensStore q C d k r m w) :
    Ends q s.txns (Host.Core.open r m) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ ∃ a, Held r s.next a s' w' ∧ (Opening r s.next (s.alloc (.inst .Core [])) w s' w' ∧ Alike w w' ∧
        (∃ n, IsOpen q r (k + 1) (s.alloc (.inst .Core [])) w s' w' a n) ∧ s.next < a.obj ∧ a.loaded = 0) ∧ Gave q (Host.Core.open r m) () w w')
      (fun s' w' => Opening r s.next (s.alloc (.inst .Core [])) w s' w' ∧ Alike w w')
      (call C (d + 5) .Core_open none y [.obj (.ref s.next), storeV r, anchorV r, nat m] [] (s.alloc (.inst .Core []))) := by
  have t := ((raw_coreOpenFull q C d y (s.alloc (.inst .Core [])) w r s.next m k h hq f (by simp only [bc]) (Nat.lt_succ_self _)
    (fun j k => lookup_new hl j (Nat.le_of_succ_le k)) (fun x z e => (hz x z e).1) (fun x z e => (hz x z e).2) h_open).alike
      (Host.In.coreOpen _ _)).gave
  refine t.imp (fun _ v s' w' => ?_) fun s' w' e => e
  rintro ⟨⟨⟨rfl, o, a, n, co, is, fresh, l0⟩, al⟩, ran⟩
  exact ⟨rfl, a, ⟨co, ⟨n, is.ep⟩, by rw [o.grow.txns]; exact lookup_new hl _ (Nat.le_of_succ_le is.db)⟩, ⟨o, al, ⟨n, is⟩, fresh, l0⟩, ran⟩

/-- What a `Sat` theorem says about the result holds after a return. -/
theorem Ends.sat {α B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → B → St → World → Prop} {E : St → World → Prop} {out : Except V B × St} {Q : α → World → Prop}
    (h : Ends q txns t w u K E out) (k : Host.Sat t w Q fun _ => True) : Ends q txns t w u (fun x v s w' => K x v s w' ∧ Q x w') E out := by
  rcases out with ⟨v | v, s⟩
  · exact h
  · obtain ⟨m, qu, x, w1, r, e⟩ := h
    exact ⟨m, qu, x, w1, r, e, r.sat k⟩

theorem witness_some (pair epoch serial : Nat) (marks : Nat × Nat) (publish claim : Bool) (owner successor : Nat) (expected names : List Nat)
    (label : Option Nat) (plain : publish = false → names = []) (w : World) :
    Host.Sat (Host.witness pair epoch serial marks publish false owner claim expected successor names label) w
      (fun a _ => ∃ st, a = some st) fun _ => True :=
  Host.witness_sat (w := w) (Q := fun a _ => ∃ st, a = some st) (E := fun _ => True) pair epoch serial marks publish false owner claim expected
    successor names label plain trivial fun row _ _ _ _ _ _ => ⟨trivial, row.stamp, rfl⟩
end BCRun
