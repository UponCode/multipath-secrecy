import BCRun.Txn2
import BCRun.CoreObj
import BCRun.Step
import BCRun.Aside

set_option autoImplicit false

/-!
The controller object and its relation to the memory `World.ctl` of the translation.

A `Controller` has a cell with its attributes, a connection to the policy database, and two `Core` cells;
each `Core` has one attribute, `_ep`, the endpoint of `Ep`. The registry is a path: every call of
`site_ledger` opens its own connection and closes it.

`Ct s w c na nb`: the objects at the addresses `c` represent `w.ctl` and the handles `w.ctl.a` and
`w.ctl.b`. What a controller method leaves behind is `PostC`, after a value and after an exception
alike; a lost process leaves files only, which is a part of `Ends`.

`PostC` keeps the wiring (which handles the controller names, and its epoch), every handle but the two,
and every cell that is not one of the controller. A method that does not touch the endpoints leaves
`PostP`, which is stronger: all handles are the same, and of the old cells only the controller object and
the policy connection have changed.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Fault Bytes Part Crypto Handle Control Store Device Policy SiteRow dictGet token transaction OnlyAt)

/-- Addresses of the objects of a controller. -/
structure CAdr where
  obj : Nat
  pol : Nat
  ca : Nat
  cb : Nat
  a : Adr
  b : Adr

/-- The attributes of a controller in the order in which `__init__` sets them. -/
def ctFields (k : Control) (c : CAdr) : List (Name × V) :=
  [(n!"_root", .obj (.path .root)), (n!"_policy", .obj (.ref c.pol)), (n!"_a", .obj (.ref c.ca)),
   (n!"_b", .obj (.ref c.cb)), (n!"_registry", .obj (.path .site)), (n!"_label", labelV k.label),
   (n!"_owner", namedV k.owner), (n!"_disabled", boolV k.disabled), (n!"_stamp", namedV k.stamp),
   (n!"_pair", siteV k.pair), (n!"_depth", nat k.depth)]

@[bc] theorem set_stamp (k : Control) (c : CAdr) (m : Nat) :
    setField n!"_stamp" (.obj (.named false m)) (ctFields k c) = ctFields {k with stamp := m} c := rfl
@[bc] theorem set_disabled (k : Control) (c : CAdr) (b : Bool) :
    setField n!"_disabled" (.lit (.bool b)) (ctFields k c) = ctFields {k with disabled := b} c := rfl

/-- The cells of a controller. -/
def CAdr.own (c : CAdr) : List Nat := [c.obj, c.pol, c.ca, c.cb] ++ c.a.own ++ c.b.own

attribute [tr] Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Policy.read
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Policy.edit
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Policy.guarded
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Site.read

/-! ### Statements on the policy and on the registry -/

/-- A statement on the policy database with the contents `x`. -/
def policyOp (x : Option Policy) (q : Name) (ps : List V) (w : World) : Did :=
  match x with
  | none =>
    if q = createBinding then (if ps.isEmpty then .done 0 w else .odd)
    else if q = insertBinding then
      match ps with
      | [a, b, c, l, x, y] =>
        (Ans.named a fun a => Ans.named b fun b => Ans.named c fun c => Ans.label l fun l => Ans.named x fun x =>
          Ans.named y fun y => .done 1 (⟨a, b, c, 0, 0, false, l, x, y, 0, 0, 0, 0⟩ : Policy)).did
            fun p => {w with policy := some p}
      | _ => .odd
    else .fail .SqlOperational
  | some x =>
    match policyTable.lookup q with
    | some f => (f ps x).did fun y => {w with policy := some y}
    | none => if q = createBinding then .fail .SqlOperational else .odd
@[bc] theorem runSql_policy (q : Name) (ps : List V) (w : World) (hq : isPragma q = false) :
    runSql .policy q ps w = policyOp w.policy q ps w := by
  unfold runSql; simp only [hq]; rfl
@[bc] theorem policyOp_none (q : Name) (ps : List V) (w : World) : policyOp none q ps w =
    if q = createBinding then (if ps.isEmpty then .done 0 w else .odd)
    else if q = insertBinding then
      match ps with
      | [a, b, c, l, x, y] =>
        (Ans.named a fun a => Ans.named b fun b => Ans.named c fun c => Ans.label l fun l => Ans.named x fun x =>
          Ans.named y fun y => .done 1 (⟨a, b, c, 0, 0, false, l, x, y, 0, 0, 0, 0⟩ : Policy)).did
            fun p => {w with policy := some p}
      | _ => .odd
    else .fail .SqlOperational := rfl
@[bc] theorem policyOp_some (x : Policy) (q : Name) (ps : List V) (w : World) : policyOp (some x) q ps w =
    match policyTable.lookup q with
    | some f => (f ps x).did fun y => {w with policy := some y}
    | none => if q = createBinding then .fail .SqlOperational else .odd := rfl
attribute [bc] createBinding insertBinding

/-- A statement on the registry with the contents `x`. -/
def siteOp (x : Option SiteRow) (q : Name) (ps : List V) (w : World) : Did :=
  match siteTable.lookup q with
  | some f => (f ps x).did fun y => {w with site := y}
  | none => .odd
@[bc] theorem runSql_site (q : Name) (ps : List V) (w : World) (hq : isPragma q = false) :
    runSql .site q ps w = siteOp w.site q ps w := by
  unfold runSql; simp only [hq]; rfl

/-! ### Objects -/

/-- The object at `o` is a `Controller`, perhaps an unfinished one, whose attribute `_policy` is the open
connection at `p`. -/
structure Desk (s : St) (o p : Nat) (fs : List (Name × V)) (n : Nat) : Prop where
  obj : s.cell o = some (.inst .Controller fs)
  policy : fs.lookup n!"_policy" = some (.obj (.ref p))
  conn : s.cell p = some (.conn .policy true n)
  obj_lt : o < s.next
  pol_lt : p < s.next

/-- Nothing but unused memory has changed. -/
structure Mem (s : St) (w : World) (s' : St) (w' : World) : Prop where
  world : w' = w
  files : s'.world = s.world
  grow : Grow [] s s'

theorem Mem.refl (s : St) (w : World) : Mem s w s w := ⟨rfl, rfl, .refl _ _⟩

/-- Closes `Mem s w t w` for a written out `t`. -/
macro "same_files" : tactic => `(tactic| exact ⟨rfl, by first | rfl | simp only [bc], by grows⟩)

/-- The part of a controller that needs no endpoint: its object and its connection to the policy. -/
structure Pc (s : St) (w : World) (c : CAdr) (n : Nat) : Prop where
  obj : s.cell c.obj = some (.inst .Controller (ctFields w.ctl c))
  conn : s.cell c.pol = some (.conn .policy true n)
  obj_lt : c.obj < s.next
  pol_lt : c.pol < s.next
  ne : c.obj ≠ c.pol
  /-- `_owner` is a drawn string, which is not empty -/
  owner : w.ctl.owner ≠ 0

theorem Pc.desk {s : St} {w : World} {c : CAdr} {n : Nat} (h : Pc s w c n) :
    Desk s c.obj c.pol (ctFields w.ctl c) n := ⟨h.obj, rfl, h.conn, h.obj_lt, h.pol_lt⟩

theorem Pc.env {s : St} {w : World} {c : CAdr} {n : Nat} (h : Pc s w c n) (e : HEnv) : Pc (s.setEnv e) w c n :=
  ⟨h.obj, h.conn, h.obj_lt, h.pol_lt, h.ne, h.owner⟩

/-- What Python tests in the rows of the policy and the translation replaces by a refusal: the two marks of the
checkpoint are at least 1 and the two stamps of the history are not empty. -/
def PolicyOk (w : World) : Prop :=
  ∀ x, w.policy = some x → (1 ≤ x.sender ∧ 1 ≤ x.receiver) ∧ x.prior ≠ 0 ∧ x.pending ≠ 0
/-- The rows of the two databases are as Python expects them. -/
def Sound (w : World) : Prop := PolicyOk w ∧ SiteOk w

/-- What a method leaves behind that touches the policy, the registry and the controller object only: no
store, no handle and no cell of an endpoint has changed, and the wiring is the same. -/
structure PostP (c : CAdr) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  files : Files s'.world w'
  grow : Grow [c.obj, c.pol] s s'
  only : w' = {w with policy := w'.policy, site := w'.site, ctl := w'.ctl}
  pc : ∃ n, Pc s' w' c n
  /-- only the stamp and the mark of a disabled controller change -/
  same : w'.ctl = {w.ctl with stamp := w'.ctl.stamp, disabled := w'.ctl.disabled}
  /-- the rows stay sound -/
  sound : Sound w → Sound w'

/-- `PostP` for a written out state in which the policy connection may have counted a change. -/
theorem PostP.of {c : CAdr} {n n' : Nat} {s s' : St} {w w' : World} (p : Pc s w c n) (f : Files s'.world w')
    (g : Grow [c.obj, c.pol] s s') (obj : s'.cell c.obj = some (.inst .Controller (ctFields w'.ctl c)))
    (conn : s'.cell c.pol = some (.conn .policy true n'))
    (only : w' = {w with policy := w'.policy, site := w'.site, ctl := w'.ctl})
    (same : w'.ctl = {w.ctl with stamp := w'.ctl.stamp, disabled := w'.ctl.disabled})
    (sound : Sound w → Sound w') : PostP c s w s' w' :=
  ⟨f, g, only, ⟨n', obj, conn, Nat.lt_of_lt_of_le p.obj_lt g.next, Nat.lt_of_lt_of_le p.pol_lt g.next, p.ne,
    by rw [same]; exact p.owner⟩, same, sound⟩

theorem PostP.refl {c : CAdr} {n : Nat} {s : St} {w : World} (p : Pc s w c n) (f : Files s.world w) :
    PostP c s w s w := ⟨f, .refl _ _, rfl, ⟨n, p⟩, rfl, id⟩

theorem PostP.trans {c : CAdr} {s s1 s2 : St} {w w1 w2 : World} (h : PostP c s w s1 w1)
    (k : PostP c s1 w1 s2 w2) : PostP c s w s2 w2 :=
  ⟨k.files, h.grow.trans k.grow, by rw [k.only, h.only], k.pc, by rw [k.same, h.same], k.sound ∘ h.sound⟩

theorem Mem.postP {c : CAdr} {n : Nat} {s s' : St} {w w' : World} (h : Mem s w s' w') (p : Pc s w c n)
    (f : Files s.world w) : PostP c s w s' w' := by
  obtain ⟨rfl, hf, g⟩ := h
  exact .of p (by rw [hf]; exact f) (g.mono (by simp)) (by rw [g.cells _ p.obj_lt (by simp)]; exact p.obj)
    (by rw [g.cells _ p.pol_lt (by simp)]; exact p.conn) rfl rfl id

theorem PostS.postP {c : CAdr} {n : Nat} {s s' : St} {w w' : World} (h : PostS s w s' w') (p : Pc s w c n) :
    PostP c s w s' w' := by
  have o := h.only
  refine .of p h.files (h.grow.mono (by simp)) ?_ (by rw [h.grow.cells _ p.pol_lt (by simp)]; exact p.conn)
    (by rw [o]) (by rw [o]) (fun x => ⟨fun z e => x.1 z (by rw [o] at e; exact e), h.ok x.2⟩)
  rw [h.grow.cells _ p.obj_lt (by simp), o]; exact p.obj

/-- Closes `PostP` for a written out state. The context has `Pc s w c n` and the inequalities of its addresses.
After `with` stands the proof that the rows stay sound. -/
macro "paper" f:term "with" k:term : tactic => `(tactic|
  exact PostP.of ‹Pc _ _ _ _› $f (by grows) (by first | assumption | rfl | (simp only [bc, *]; try rfl))
    (by first | assumption | rfl | (simp only [bc, *]; try rfl)) rfl rfl $k)
macro "paper" f:term : tactic => `(tactic| paper $f with id)

/-- Closes the relation of the two states after an exception. -/
syntax "closing" : tactic
macro_rules | `(tactic| closing) => `(tactic| first | same_files | assumption | paper ‹Files _ _›)

/-- The files after a rollback; the open transactions may be known by an equation. -/
theorem Files.undoneAt {a w : World} {l l' : List (Nat × Part × World)} (h : Files a w) (e : l = l') :
    Files (BCRun.undone l a) (BCRun.undone l' w) := e ▸ h.undone

theorem Fine.still {q : Prop} {e e' : HEnv} (he : Fine e e') (hq : q → Quiet e) : q → Quiet e' :=
  fun x => he.quiet (hq x)

/-- Split on the decision of the first disk operation of a controller method. The two failures are closed; in
the remaining case the context has `supply e = ...` and `q → Quiet e`. After `with` stands the proof of the
relation of the states after the exception. -/
macro "dop" e:ident "with" t:tacticSeq : tactic => `(tactic| (
  disk $e he
  rotate_left 1
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) ‹_› (isExc _ _)
        (fun nq => by first | exact Runs.bind_raised (Runs.refused nq) | exact Runs.refused nq)
        (by $t)
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl
        (fun nq => by first | exact Runs.bind_died (Runs.lost nq) | exact Runs.lost nq)
        (Files.undoneAt ‹Files _ _› (by first | rfl | assumption | simp only [bc, *]))
  try simp only [bc] at he
  have hue := he.supply
  have hqe := Fine.still he (by calm)
  clear he
  try go))
section
variable {q : Prop} {w : World} {e : HEnv}
theorem Runs.token_of {t : Nat} {ts : List Nat} (h : e.tokens = t :: ts) :
    Runs q token w (supply e) (.ok (t + 1)) w (supply {e with tokens := ts}) := by
  unfold supply; rw [h]; exact .token
theorem Runs.no_token_of (h : e.tokens = []) : Runs q token w (supply e) .raised w (supply e) := by
  unfold supply; rw [h]; exact .no_token
end

/-- The same change of the policy on both sides. -/
theorem Files.setPolicy {a w : World} (h : Files a w) (x : Option Policy) :
    Files {a with policy := x} {w with policy := x} :=
  ⟨h.store, h.anchor, h.staged, h.stagedAnchor, rfl, h.site⟩
/-- The same change of the registry on both sides. -/
theorem Files.setSite {a w : World} (h : Files a w) (x : Option SiteRow) :
    Files {a with site := x} {w with site := x} :=
  ⟨h.store, h.anchor, h.staged, h.stagedAnchor, h.policy, rfl⟩

/-- The files do not depend on the memory of the controller. -/
theorem Files.setCtl {a w : World} (h : Files a w) (k : Control) : Files a {w with ctl := k} :=
  ⟨h.store, h.anchor, h.staged, h.stagedAnchor, h.policy, h.site⟩

macro "dop" e:ident : tactic => `(tactic| dop $e with closing)

/-- One storage operation of the translation alone. -/
macro "tdone" : tactic => `(tactic| refine Done.step (.done (by first | rfl | (simp only [bc, *]; rfl))) ?_)

/-! ### The whole controller -/

/-- The controller object at `c` represents the controller of `w`. The numbers are the change counts of the
connections of the two endpoints. -/
structure Ct (s : St) (w : World) (c : CAdr) (na nb : Nat) : Prop where
  pc : ∃ n, Pc s w c n
  ca : Co s c.ca c.a
  cb : Co s c.cb c.b
  ea : Ep s w w.ctl.a c.a na
  eb : Ep s w w.ctl.b c.b nb
  wa : w.ctl.a = ⟨.alice, w.ctl.depth⟩
  wb : w.ctl.b = ⟨.bob, w.ctl.depth⟩
  apart : c.own.Nodup

/-- What a controller method leaves behind that may work with the endpoints: the controller in relation, the same
wiring, every other handle and every cell outside the controller untouched. The two marks have grown by at most `ma`
and `mb`. -/
structure PostC (ma mb : Nat) (c : CAdr) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  files : Files s'.world w'
  grow : Grow c.own s s'
  ct : ∃ na nb, Ct s' w' c na nb
  same : w'.ctl = {w.ctl with stamp := w'.ctl.stamp, disabled := w'.ctl.disabled}
  sound : Sound w → Sound w'
  others : ∀ r, r ≠ w.ctl.a → r ≠ w.ctl.b → w'.handle r = w.handle r
  marks : (w'.handle w.ctl.a).mark ≤ (w.handle w.ctl.a).mark + ma ∧ (w'.handle w.ctl.b).mark ≤ (w.handle w.ctl.b).mark + mb

section
variable {c : CAdr} {s s' s1 s2 : St} {w w' w1 w2 : World} {na nb n ma mb m1 m2 n1 n2 : Nat}

theorem PostC.refl (h : Ct s w c na nb) (f : Files s.world w) : PostC ma mb c s w s w :=
  ⟨f, .refl _ _, ⟨na, nb, h⟩, rfl, id, fun _ _ _ => rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem PostC.mono (h : PostC m1 n1 c s w s1 w1) (k : m1 ≤ ma) (k' : n1 ≤ mb) : PostC ma mb c s w s1 w1 :=
  ⟨h.files, h.grow, h.ct, h.same, h.sound, h.others, Nat.le_trans h.marks.1 (by omega), Nat.le_trans h.marks.2 (by omega)⟩

theorem PostC.trans (h : PostC m1 n1 c s w s1 w1) (k : PostC m2 n2 c s1 w1 s2 w2) (hm : m1 + m2 ≤ ma)
    (hn : n1 + n2 ≤ mb) : PostC ma mb c s w s2 w2 := by
  have ea : w1.ctl.a = w.ctl.a := by rw [h.same]
  have eb : w1.ctl.b = w.ctl.b := by rw [h.same]
  have k1 := k.marks; have h1 := h.marks
  rw [ea, eb] at k1
  exact ⟨k.files, h.grow.trans k.grow, k.ct, by rw [k.same, h.same], k.sound ∘ h.sound,
    fun r x y => (k.others r (by rw [ea]; exact x) (by rw [eb]; exact y)).trans (h.others r x y),
    by omega, by omega⟩

theorem Ep.cells {r : Ref} {a : Adr} (e : Ep s w r a n) (g : Grow [] s s' ∨ ∀ i ∈ a.own, s'.cell i = s.cell i)
    (l : s.next ≤ s'.next) (hw : w'.handle r = w.handle r) : Ep s' w' r a n := by
  have k : ∀ i ∈ a.own, s'.cell i = s.cell i := by
    rcases g with g | g
    · intro i hi
      refine g.cells i ?_ (by simp)
      simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact e.obj_lt
      · exact e.db_lt
      · exact e.pend_lt
    · exact g
  exact ⟨by rw [k _ (by simp [Adr.own]), hw]; exact e.obj, by rw [k _ (by simp [Adr.own])]; exact e.conn,
    by rw [k _ (by simp [Adr.own]), hw]; exact e.pend, Nat.lt_of_lt_of_le e.obj_lt l,
    Nat.lt_of_lt_of_le e.db_lt l, Nat.lt_of_lt_of_le e.pend_lt l, e.obj_db, e.obj_pend, e.db_pend⟩

theorem Ct.below (h : Ct s w c na nb) : ∀ i ∈ c.own, i < s.next := by
  obtain ⟨n, hp⟩ := h.pc
  intro i hi
  simp only [CAdr.own, Adr.own, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ((rfl | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl
  · exact hp.obj_lt
  · exact hp.pol_lt
  · exact h.ca.lt
  · exact h.cb.lt
  · exact h.ea.obj_lt
  · exact h.ea.db_lt
  · exact h.ea.pend_lt
  · exact h.eb.obj_lt
  · exact h.eb.db_lt
  · exact h.eb.pend_lt

/-- The same memory in another state. -/
theorem Ct.same (h : Ct s w c na nb) (hn : s'.next = s.next) (hj : ∀ j, s'.cell j = s.cell j) : Ct s' w c na nb := by
  obtain ⟨n, p⟩ := h.pc
  exact ⟨⟨n, by rw [hj]; exact p.obj, by rw [hj]; exact p.conn, by rw [hn]; exact p.obj_lt, by rw [hn]; exact p.pol_lt,
      p.ne, p.owner⟩, ⟨by rw [hj]; exact h.ca.cell, by rw [hn]; exact h.ca.lt, h.ca.own⟩,
    ⟨by rw [hj]; exact h.cb.cell, by rw [hn]; exact h.cb.lt, h.cb.own⟩,
    h.ea.cells (.inr fun i _ => hj i) (Nat.le_of_eq hn.symm) rfl, h.eb.cells (.inr fun i _ => hj i) (Nat.le_of_eq hn.symm) rfl,
    h.wa, h.wb, h.apart⟩

/-- After a method that touches no endpoint. -/
theorem Ct.paper (h : Ct s w c na nb) (p : PostP c s w s' w') : Ct s' w' c na nb := by
  have ap := h.apart
  have keep : ∀ i ∈ c.own, i ≠ c.obj → i ≠ c.pol → s'.cell i = s.cell i := fun i hi x y =>
    p.grow.cells i (h.below i hi) (by simp [x, y])
  have ea : w'.ctl.a = w.ctl.a := by rw [p.same]
  have eb : w'.ctl.b = w.ctl.b := by rw [p.same]
  have ed : w'.ctl.depth = w.ctl.depth := by rw [p.same]
  have hh : w'.handle = w.handle := by rw [p.only]
  simp only [CAdr.own, Adr.own, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or,
    List.not_mem_nil, or_false] at ap
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b2, b3, b4, b5, b6, b7, b8, b9⟩, _⟩ := ap
  refine ⟨p.pc, ⟨?_, Nat.lt_of_lt_of_le h.ca.lt p.grow.next, h.ca.own⟩, ⟨?_, Nat.lt_of_lt_of_le h.cb.lt p.grow.next, h.cb.own⟩,
    ?_, ?_, by rw [ea, ed]; exact h.wa, by rw [eb, ed]; exact h.wb, h.apart⟩
  · rw [keep _ (by simp [CAdr.own]) (Ne.symm a2) (Ne.symm b2)]; exact h.ca.cell
  · rw [keep _ (by simp [CAdr.own]) (Ne.symm a3) (Ne.symm b3)]; exact h.cb.cell
  · rw [ea]
    refine h.ea.cells (.inr fun i hi => ?_) p.grow.next (by rw [hh])
    refine keep i (by simp only [CAdr.own, List.mem_append]; exact .inl (.inr hi)) ?_ ?_ <;>
      (simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hi
       rcases hi with rfl | rfl | rfl <;> (apply Ne.symm; assumption))
  · rw [eb]
    refine h.eb.cells (.inr fun i hi => ?_) p.grow.next (by rw [hh])
    refine keep i (by simp only [CAdr.own, List.mem_append]; exact .inr hi) ?_ ?_ <;>
      (simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hi
       rcases hi with rfl | rfl | rfl <;> (apply Ne.symm; assumption))

theorem PostP.postC (p : PostP c s w s' w') (h : Ct s w c na nb) : PostC 0 0 c s w s' w' :=
  ⟨p.files, p.grow.mono (by simp [CAdr.own]), ⟨na, nb, h.paper p⟩, p.same, p.sound, fun _ _ _ => by rw [p.only],
    by rw [p.only]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
end

theorem Mem.postC {c : CAdr} {s s' : St} {w w' : World} {na nb : Nat} (h : Mem s w s' w') (k : Ct s w c na nb)
    (f : Files s.world w) : PostC 0 0 c s w s' w' := by
  obtain ⟨n, p⟩ := k.pc; exact (h.postP p f).postC k
theorem PostS.postC {c : CAdr} {s s' : St} {w w' : World} {na nb : Nat} (h : PostS s w s' w') (k : Ct s w c na nb) :
    PostC 0 0 c s w s' w' := by
  obtain ⟨n, p⟩ := k.pc; exact (h.postP p).postC k

/-! ### Methods of the two endpoints -/

/-- A raw theorem about a method of the endpoint `r`, with what the method leaves alone. -/
theorem Ends.onlyAt {α B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → B → St → World → Prop} {E : St → World → Prop} {out : Except V B × St} {r : Ref}
    (h : Ends q txns t w u K E out) (a : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Aside r t) :
    Ends q txns t w u (fun x v s w' => K x v s w' ∧ OnlyAt r w w') (fun s w' => E s w' ∧ OnlyAt r w w') out := by
  rcases out with ⟨v | v, s⟩
  · rcases h with ⟨m, qu, x, w1, r, e⟩ | h
    · exact .inl ⟨m, qu, x, w1, r, e, r.onlyAt a⟩
    · exact .inr h
  · obtain ⟨m, qu, x, w1, r, e⟩ := h
    exact ⟨m, qu, x, w1, r, e, r.onlyAt a⟩

/-- `AsideAt` for the body of a block that reads attributes of the controller. -/
macro "atside" : tactic => `(tactic| (repeat' first
  | with_reducible refine Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.AsideAt.self ?_
  | with_reducible refine Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.AsideAt.bind ?_ ?_
  | with_reducible refine Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.AsideAt.ite ?_ ?_
  | intro _
  | (refine Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.AsideAt.of ?_; aside_leaf; done)
  | exact Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.AsideAt.of
      (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Aside.find fun w => w.store _)
  | (refine Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.AsideAt.of ?_; aside_core; done)
  | split))

/-- The same for a block `with x._step():` of the controller, which may read the controller object again. -/
theorem Done.onlyAtL {α : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}
    {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)} {r : Ref} (h : Done (EndsL q txns t w u K E) o)
    (a : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.AsideAt w.ctl r t) :
    Done (EndsL q txns t w u (fun x fl L s w' => K x fl L s w' ∧ OnlyAt r w w') (fun L s w' => E L s w' ∧ OnlyAt r w w')) o := by
  obtain ⟨⟨v | v, L, s⟩, e, h⟩ := h
  · refine ⟨_, e, ?_⟩
    rcases h with ⟨m, qu, x, w1, r, e⟩ | h
    · exact .inl ⟨m, qu, x, w1, r, e, r.onlyFrom a⟩
    · exact .inr h
  · refine ⟨_, e, ?_⟩
    obtain ⟨m, qu, x, w1, r, e⟩ := h
    exact ⟨m, qu, x, w1, r, e, r.onlyFrom a⟩

section
variable {c : CAdr} {s s' : St} {w w' : World} {na nb n m : Nat}

theorem CAdr.apart {c : CAdr} (h : c.own.Nodup) :
    (∀ i ∈ c.a.own, i ≠ c.obj ∧ i ≠ c.pol ∧ i ≠ c.ca ∧ i ≠ c.cb ∧ i ∉ c.b.own) ∧
    (∀ i ∈ c.b.own, i ≠ c.obj ∧ i ≠ c.pol ∧ i ≠ c.ca ∧ i ≠ c.cb ∧ i ∉ c.a.own) := by
  unfold CAdr.own at h
  rw [List.nodup_append, List.nodup_append] at h
  obtain ⟨⟨_, _, h1⟩, _, h2⟩ := h
  constructor
  · intro i hi
    refine ⟨fun e => h1 c.obj (by simp) i hi e.symm, fun e => h1 c.pol (by simp) i hi e.symm,
      fun e => h1 c.ca (by simp) i hi e.symm, fun e => h1 c.cb (by simp) i hi e.symm,
      fun k => h2 i (List.mem_append_right _ hi) i k rfl⟩
  · intro i hi
    have k := fun j (hj : j ∈ [c.obj, c.pol, c.ca, c.cb]) => h2 j (List.mem_append_left _ hj) i hi
    exact ⟨fun e => k c.obj (by simp) e.symm, fun e => k c.pol (by simp) e.symm, fun e => k c.ca (by simp) e.symm,
      fun e => k c.cb (by simp) e.symm, fun j => h2 i (List.mem_append_right _ j) i hi rfl⟩

theorem Ct.refs (h : Ct s w c na nb) : w.ctl.a ≠ w.ctl.b := by
  rw [h.wa, h.wb]; intro e; cases e

theorem Sound.onlyAt {r : Ref} (o : OnlyAt r w w') (x : Sound w) : Sound w' :=
  ⟨fun z e => x.1 z (by rw [← o.policy]; exact e), fun z e => x.2 z (by rw [← o.site]; exact e)⟩

/-- After a method of the first endpoint that keeps the policy and the registry in order. -/
theorem PostM.withA (p : PostM m w.ctl.a c.a na s w s' w') (h : Ct s w c na nb) (keep_sound : Sound w → Sound w') :
    PostC m 0 c s w s' w' := by
  obtain ⟨n, hp⟩ := h.pc
  obtain ⟨na', ea, _, _⟩ := p.ep
  have ap := (CAdr.apart h.apart)
  have g := p.grow
  have keep : ∀ i, i < s.next → i ∉ c.a.own → s'.cell i = s.cell i := g.cells
  have k := fun i hi => (ap.1 i hi)
  refine ⟨p.files, g.mono fun i hi => by simp only [CAdr.own, List.mem_append]; exact .inl (.inr hi), ?_, by rw [p.ctl],
    keep_sound, fun r x _ => p.others r x, p.mark, ?_⟩
  · refine ⟨na', nb, ⟨n, ?_, ?_, Nat.lt_of_lt_of_le hp.obj_lt g.next, Nat.lt_of_lt_of_le hp.pol_lt g.next, hp.ne, ?_⟩,
      ⟨?_, Nat.lt_of_lt_of_le h.ca.lt g.next, h.ca.own⟩, ⟨?_, Nat.lt_of_lt_of_le h.cb.lt g.next, h.cb.own⟩, ?_, ?_, ?_, ?_, h.apart⟩
    · rw [keep _ hp.obj_lt fun i => (k _ i).1 rfl, p.ctl]; exact hp.obj
    · rw [keep _ hp.pol_lt fun i => (k _ i).2.1 rfl]; exact hp.conn
    · rw [p.ctl]; exact hp.owner
    · rw [keep _ h.ca.lt fun i => (k _ i).2.2.1 rfl]; exact h.ca.cell
    · rw [keep _ h.cb.lt fun i => (k _ i).2.2.2.1 rfl]; exact h.cb.cell
    · rw [p.ctl]; exact ea
    · rw [p.ctl]
      exact h.eb.cells (.inr fun i hi => keep i (h.below i (by simp only [CAdr.own, List.mem_append]; exact .inr hi))
        (ap.2 i hi).2.2.2.2) g.next (p.others _ h.refs.symm)
    · rw [p.ctl]; exact h.wa
    · rw [p.ctl]; exact h.wb
  · rw [p.others _ h.refs.symm]; exact Nat.le_add_right _ _

/-- After a method of the second endpoint that keeps the policy and the registry in order. -/
theorem PostM.withB (p : PostM m w.ctl.b c.b nb s w s' w') (h : Ct s w c na nb) (keep_sound : Sound w → Sound w') :
    PostC 0 m c s w s' w' := by
  obtain ⟨n, hp⟩ := h.pc
  obtain ⟨nb', eb, _, _⟩ := p.ep
  have ap := (CAdr.apart h.apart)
  have g := p.grow
  have keep : ∀ i, i < s.next → i ∉ c.b.own → s'.cell i = s.cell i := g.cells
  have k := fun i hi => (ap.2 i hi)
  refine ⟨p.files, g.mono fun i hi => by simp only [CAdr.own, List.mem_append]; exact .inr hi, ?_, by rw [p.ctl],
    keep_sound, fun r _ x => p.others r x, ?_, p.mark⟩
  · refine ⟨na, nb', ⟨n, ?_, ?_, Nat.lt_of_lt_of_le hp.obj_lt g.next, Nat.lt_of_lt_of_le hp.pol_lt g.next, hp.ne, ?_⟩,
      ⟨?_, Nat.lt_of_lt_of_le h.ca.lt g.next, h.ca.own⟩, ⟨?_, Nat.lt_of_lt_of_le h.cb.lt g.next, h.cb.own⟩, ?_, ?_, ?_, ?_, h.apart⟩
    · rw [keep _ hp.obj_lt fun i => (k _ i).1 rfl, p.ctl]; exact hp.obj
    · rw [keep _ hp.pol_lt fun i => (k _ i).2.1 rfl]; exact hp.conn
    · rw [p.ctl]; exact hp.owner
    · rw [keep _ h.ca.lt fun i => (k _ i).2.2.1 rfl]; exact h.ca.cell
    · rw [keep _ h.cb.lt fun i => (k _ i).2.2.2.1 rfl]; exact h.cb.cell
    · rw [p.ctl]
      exact h.ea.cells (.inr fun i hi => keep i (h.below i (by simp only [CAdr.own, List.mem_append]; exact .inl (.inr hi)))
        (ap.1 i hi).2.2.2.2) g.next (p.others _ h.refs)
    · rw [p.ctl]; exact eb
    · rw [p.ctl]; exact h.wa
    · rw [p.ctl]; exact h.wb
  · rw [p.others _ h.refs]; exact Nat.le_add_right _ _

/-- After a method of the first endpoint. -/
theorem PostM.ofA (p : PostM m w.ctl.a c.a na s w s' w') (h : Ct s w c na nb) (o : OnlyAt w.ctl.a w w') :
    PostC m 0 c s w s' w' := p.withA h fun x => x.onlyAt o
/-- After a method of the second endpoint. -/
theorem PostM.ofB (p : PostM m w.ctl.b c.b nb s w s' w') (h : Ct s w c na nb) (o : OnlyAt w.ctl.b w w') :
    PostC 0 m c s w s' w' := p.withB h fun x => x.onlyAt o
end

/-! ### The block `with transaction(self._policy):` -/

/-- A relation that a transaction on the policy keeps: it holds again after the commit and after the rollback,
where the files `a'` and `w'` differ in the policy only from the ones that the body has left. -/
structure Keeps (w : World) (Q : St → St → World → Prop) : Prop where
  files : ∀ {s s2 : St} {w2 : World}, Q s s2 w2 → Files s2.world w2
  txns : ∀ {s s2 : St} {w2 : World}, Q s s2 w2 → s2.txns = s.txns
  closed : ∀ {s s2 : St} {w2 a' w' : World} {e0 e : HEnv} {l : List (Nat × Part × World)},
    Q ((s.setEnv e0).setTxns l) s2 w2 → Files a' w' → w' = {w2 with policy := w'.policy} →
      w'.policy = w2.policy ∨ w'.policy = w.policy →
      Q s (s2.closed e a' s.txns) w'

theorem sound_closed {w w2 w' : World} (o : w' = {w2 with policy := w'.policy})
    (hp : w'.policy = w2.policy ∨ w'.policy = w.policy) (h : Sound w → Sound w2) : Sound w → Sound w' := fun x => by
  have hs : w'.site = w2.site := by rw [o]
  refine ⟨fun z e => ?_, fun z e => (h x).2 z (by rw [← hs]; exact e)⟩
  rcases hp with hp | hp <;> rw [hp] at e
  · exact (h x).1 z e
  · exact x.1 z e

theorem PostP.keeps (c : CAdr) (w : World) : Keeps w (fun s s2 w2 => PostP c s w s2 w2) where
  files h := h.files
  txns h := h.grow.txns
  closed {s s2 w2 a' w' e0 e l} h f o hp := by
    obtain ⟨n, p⟩ := h.pc
    have hk : w'.ctl = w2.ctl := by rw [o]
    refine ⟨f, ⟨h.grow.next, h.grow.cells, rfl, h.grow.out, h.grow.saves⟩, ?_, ⟨n, ?_, p.conn, p.obj_lt, p.pol_lt, p.ne, ?_⟩, ?_, sound_closed o hp h.sound⟩
    · rw [o, h.only]
    · rw [hk]; exact p.obj
    · rw [hk]; exact p.owner
    · rw [hk]; exact h.same

theorem Ep.same_handle {s s' : St} {w w' : World} {r : Ref} {a : Adr} {n : Nat} (e : Ep s w r a n)
    (hc : ∀ i, s'.cell i = s.cell i) (hn : s'.next = s.next) (hw : w'.handle r = w.handle r) : Ep s' w' r a n :=
  e.cells (.inr fun i _ => hc i) (Nat.le_of_eq hn.symm) hw

theorem PostC.keeps (ma mb : Nat) (c : CAdr) (w : World) : Keeps w (fun s s2 w2 => PostC ma mb c s w s2 w2) where
  files h := h.files
  txns h := h.grow.txns
  closed {s s2 w2 a' w' e0 e l} h f o hp := by
    obtain ⟨na, nb, k⟩ := h.ct
    obtain ⟨n, p⟩ := k.pc
    have hk : w'.ctl = w2.ctl := by rw [o]
    have hh : w'.handle = w2.handle := by rw [o]
    refine ⟨f, ⟨h.grow.next, h.grow.cells, rfl, h.grow.out, h.grow.saves⟩,
      ⟨na, nb, ⟨n, by rw [hk]; exact p.obj, p.conn, p.obj_lt, p.pol_lt, p.ne, by rw [hk]; exact p.owner⟩, ⟨k.ca.cell, k.ca.lt, k.ca.own⟩,
        ⟨k.cb.cell, k.cb.lt, k.cb.own⟩, ?_, ?_, by rw [hk]; exact k.wa, by rw [hk]; exact k.wb, k.apart⟩, ?_, sound_closed o hp h.sound, ?_, ?_⟩
    · rw [hk]; exact k.ea.same_handle (fun _ => rfl) rfl (by rw [hh])
    · rw [hk]; exact k.eb.same_handle (fun _ => rfl) rfl (by rw [hh])
    · rw [hk]; exact h.same
    · rw [hh]; exact h.others
    · rw [hh]; exact h.marks

section
variable {α : Type} {q : Prop} {t : HM α} {w : World} {L : PyBC.Env Obj} {cur : Option V} {s : St} {C : Crypto}
  {run : Runner} {fn : Fn} {y : Yield}

/-- **The block on the policy.** `Q` is what the body and the whole block leave, after a value and after an
exception. The body starts in a state `s1` with the transaction open. `RE` is what an exception leaves of the
local variables. -/
theorem policy_withL {k : Nat} {sc : Scope} {cl : Expr} {body : SM Obj St (Flow Obj)} {c : CAdr} {n : Nat}
    {Q : St → St → World → Prop} {R : α → Flow Obj → PyBC.Env Obj → World → Prop} {RE : PyBC.Env Obj → Prop}
    (kp : Keeps w Q) (hL : RE L) (hRE : ∀ a fl L2 w2, R a fl L2 w2 → RE L2)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hc : Pc s w c n)
    (ht : s.txns.lookup c.pol = none) (hr : ∀ e l, Pc ((s.setEnv e).setTxns l) w c n → Files s.world w → Q ((s.setEnv e).setTxns l) ((s.setEnv e).setTxns l) w)
    (he : (evalE (prims C run fn y) k sc cl).val L cur s = some (.ok (.obj (.txn c.pol)), s))
    (hb : ∀ s1 : St, s1.mode = .live → (q → Quiet s1.env) → supply s1.env = supply s.env → s1.world = s.world →
      Pc s1 w c n → s1.txns = (c.pol, .policy, s.world) :: s.txns → s1.next = s.next → (∀ j, s1.cell j = s.cell j) →
      Done (EndsL q s1.txns t w (supply s1.env) (fun a fl L2 s2 w2 => Q s1 s2 w2 ∧ R a fl L2 w2) (fun L2 s2 w2 => Q s1 s2 w2 ∧ RE L2))
        (body L s1)) :
    Done (EndsL q s.txns (transaction .policy t) w (supply s.env) (fun a fl L2 s3 w3 => Q s s3 w3 ∧ R a fl L2 w3)
        (fun L2 s3 w3 => Q s s3 w3 ∧ RE L2))
      (evalWith (prims C run fn y) k sc (.cons cl .absent .nil) body cur L s) := by
  refine with_txn (n := n)
    (KB := fun a fl L2 s2 w2 => (∃ e', Q ((s.setEnv e').setTxns ((c.pol, .policy, s.world) :: s.txns)) s2 w2) ∧ R a fl L2 w2)
    (EB := fun L2 s2 w2 => (∃ e', Q ((s.setEnv e').setTxns ((c.pol, .policy, s.world) :: s.txns)) s2 w2) ∧ RE L2)
    h hq f hc.conn ht he ?_ (fun _ _ _ _ _ b => ?_) (fun _ _ _ b => ?_) (fun _ _ _ _ _ e b => ?_) (fun e => ?_)
    (fun _ _ _ _ _ e b => ?_) (fun _ _ _ _ _ e b => ?_) (fun _ _ _ b => ?_)
  · intro e hs hq'
    obtain ⟨o, o1, o2⟩ := hb ((s.setEnv e).setTxns ((c.pol, .policy, s.world) :: s.txns)) h hq' hs rfl
      ⟨hc.obj, hc.conn, hc.obj_lt, hc.pol_lt, hc.ne, hc.owner⟩ rfl rfl (fun _ => rfl)
    refine ⟨o, o1, ?_⟩
    rw [← hs]
    exact EndsL.mono o2 (fun _ _ _ _ _ b => ⟨⟨e, b.1⟩, b.2⟩) fun _ _ _ b => ⟨⟨e, b.1⟩, b.2⟩
  · obtain ⟨⟨e', b⟩, _⟩ := b; exact ⟨kp.files b, kp.txns b⟩
  · obtain ⟨⟨e', b⟩, _⟩ := b; exact kp.txns b
  · obtain ⟨⟨e', b⟩, z⟩ := b
    exact ⟨kp.closed b (kp.files b) rfl (.inl rfl), z⟩
  · exact ⟨kp.closed (e0 := e) (l := s.txns) (s2 := (s.setEnv e).setTxns s.txns)
      (hr _ _ ⟨hc.obj, hc.conn, hc.obj_lt, hc.pol_lt, hc.ne, hc.owner⟩ f) f rfl (.inl rfl), hL⟩
  · obtain ⟨⟨e', b⟩, z⟩ := b; exact ⟨kp.closed b (kp.files b) rfl (.inl rfl), hRE _ _ _ _ z⟩
  · obtain ⟨⟨e', b⟩, z⟩ := b
    exact ⟨kp.closed b (by rw [restore_files f]; exact (kp.files b).restore _) rfl (.inr rfl), hRE _ _ _ _ z⟩
  · obtain ⟨⟨e', b⟩, z⟩ := b
    exact ⟨kp.closed b (by rw [restore_files f]; exact (kp.files b).restore _) rfl (.inr rfl), z⟩

/-- The same without a statement about the local variables after an exception. -/
theorem policy_with {k : Nat} {sc : Scope} {cl : Expr} {body : SM Obj St (Flow Obj)} {c : CAdr} {n : Nat}
    {Q : St → St → World → Prop} {R : α → Flow Obj → PyBC.Env Obj → World → Prop} (kp : Keeps w Q)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hc : Pc s w c n)
    (ht : s.txns.lookup c.pol = none) (hr : ∀ e l, Pc ((s.setEnv e).setTxns l) w c n → Files s.world w → Q ((s.setEnv e).setTxns l) ((s.setEnv e).setTxns l) w)
    (he : (evalE (prims C run fn y) k sc cl).val L cur s = some (.ok (.obj (.txn c.pol)), s))
    (hb : ∀ s1 : St, s1.mode = .live → (q → Quiet s1.env) → supply s1.env = supply s.env → s1.world = s.world →
      Pc s1 w c n → s1.txns = (c.pol, .policy, s.world) :: s.txns → s1.next = s.next → (∀ j, s1.cell j = s.cell j) →
      Done (EndsL q s1.txns t w (supply s1.env) (fun a fl L2 s2 w2 => Q s1 s2 w2 ∧ R a fl L2 w2) (fun _ s2 w2 => Q s1 s2 w2))
        (body L s1)) :
    Done (EndsL q s.txns (transaction .policy t) w (supply s.env) (fun a fl L2 s3 w3 => Q s s3 w3 ∧ R a fl L2 w3)
        (fun _ s3 w3 => Q s s3 w3))
      (evalWith (prims C run fn y) k sc (.cons cl .absent .nil) body cur L s) := by
  exact Done.weaken (policy_withL (RE := fun _ => True) (R := R) kp trivial (fun _ _ _ _ _ => trivial) h hq f hc ht hr he
    fun s1 a b c d e f g h => Done.weaken (hb s1 a b c d e f g h) (fun _ _ _ _ _ x => x) fun _ _ _ x => ⟨x, trivial⟩)
    (fun _ _ _ _ _ x => x) fun _ _ _ x => x.1
end

end BCRun
