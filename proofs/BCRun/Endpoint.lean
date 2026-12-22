import BCRun.State

set_option autoImplicit false

/-!
The object of an open endpoint and the relation of its attributes to the handle of the translation.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Fault Bytes Part Crypto Handle Control Material Store Device dictGet)

/-- Addresses of the objects of one endpoint, and the value of its attribute `loaded`. -/
structure Adr where
  obj : Nat
  db : Nat
  pend : Nat
  loaded : Nat

/-- The attributes of an endpoint in the order in which `__init__` sets them. -/
def epFields (r : Ref) (h : Handle) (a : Adr) : List (Name × V) :=
  [(n!"db", .obj (.ref a.db)), (n!"pending", .obj (.ref a.pend)), (n!"anchor", .obj (.path (.anchor r false))),
   (n!"mark", nat h.mark), (n!"profile", .obj .pilot6), (n!"role", roleV h.role),
   (n!"generation", nat h.generation), (n!"round_hash", .obj (.hash h.roundKey 1088 16)),
   (n!"data_hash", .obj (.hash h.dataKey 1024 16)), (n!"direction", direction), (n!"session", labelV h.label),
   (n!"limited", boolV true), (n!"rotation_starts", nat h.startCap), (n!"session_cap", nat h.sessionCap),
   (n!"stream", boolV true), (n!"managed", boolV true), (n!"anchor_id", namedV h.identity),
   (n!"strict", boolV true), (n!"status", boolV false), (n!"closed", boolV h.closed),
   (n!"locked", boolV h.locked), (n!"abandoned", boolV h.abandoned), (n!"control", nat 2),
   (n!"depth", nat h.depth), (n!"loaded", nat a.loaded)]

/-! Attributes that change after `__init__`. -/
@[bc] theorem set_mark (r : Ref) (h : Handle) (a : Adr) (m : Nat) :
    setField n!"mark" (.lit (.int m)) (epFields r h a) = epFields r {h with mark := m} a := rfl
@[bc] theorem set_closed (r : Ref) (h : Handle) (a : Adr) (b : Bool) :
    setField n!"closed" (.lit (.bool b)) (epFields r h a) = epFields r {h with closed := b} a := rfl
@[bc] theorem set_locked (r : Ref) (h : Handle) (a : Adr) (b : Bool) :
    setField n!"locked" (.lit (.bool b)) (epFields r h a) = epFields r {h with locked := b} a := rfl
@[bc] theorem set_abandoned (r : Ref) (h : Handle) (a : Adr) (b : Bool) :
    setField n!"abandoned" (.lit (.bool b)) (epFields r h a) = epFields r {h with abandoned := b} a := rfl

def materialV (m : Material) : V :=
  .obj (.inst .Material [bytesV m.chunk, bytesV m.ack, bytesV m.first, bytesV m.second])

/-- The dictionary `pending` and the pending material of the handle: the same entries, in any order. -/
structure Pending (kvs : List (V × V)) (p : List (Nat × Material)) : Prop where
  find : ∀ i, dictFind (nat i) kvs = some ((dictGet p i).map materialV)
  empty : kvs = [] ↔ p = []
  keys : ∀ e ∈ kvs, ∃ i : Nat, e.1 = nat i

theorem eqV_nat (i j : Nat) : eqV (nat i) (nat j) = some (decide (i = j)) := by unfold eqV; rfl

/-- Both are empty together: a first entry is found under its key on both sides. -/
theorem pending_empty {kvs : List (V × V)} {p : List (Nat × Material)}
    (find : ∀ i, dictFind (nat i) kvs = some ((dictGet p i).map materialV))
    (keys : ∀ e ∈ kvs, ∃ i : Nat, e.1 = nat i) : kvs = [] ↔ p = [] := by
  constructor
  · intro h
    subst h
    cases p with
    | nil => rfl
    | cons x p =>
      have := find x.1
      simp [dictFind, dictGet] at this
  · intro h
    subst h
    cases kvs with
    | nil => rfl
    | cons x kvs =>
      obtain ⟨m, hm⟩ := keys x List.mem_cons_self
      obtain ⟨k, v⟩ := x
      dsimp only at hm
      subst hm
      have := find m
      rw [dictFind, eqV_nat, decide_eq_true rfl] at this
      simp [dictGet] at this

theorem dictFind_drop (i j : Nat) : ∀ kvs : List (V × V), (∀ e ∈ kvs, ∃ i : Nat, e.1 = nat i) →
    dictFind (nat j) (dictDrop (nat i) kvs) = if j = i then some none else dictFind (nat j) kvs
  | [], _ => by unfold dictDrop dictFind; simp
  | (k, v) :: kvs, h => by
    obtain ⟨m, hm⟩ := h (k, v) List.mem_cons_self
    have ih := dictFind_drop i j kvs fun e he => h e (List.mem_cons_of_mem _ he)
    dsimp only at hm
    subst hm
    unfold dictDrop at ih ⊢
    rw [List.filter_cons, eqV_nat]
    by_cases a : i = m
    · subst a
      simp only [decide_true, bne_self_eq_false, Bool.false_eq_true, ite_false, ih]
      by_cases b : j = i
      · rw [ite_eq_left b, ite_eq_left b]
      · rw [ite_eq_right b, ite_eq_right b, dictFind, eqV_nat, decide_eq_false b]
    · have : (some (decide (i = m)) != some true) = true := by simp [a]
      rw [ite_eq_left this, dictFind, eqV_nat, ih]
      by_cases b : j = m
      · subst b
        rw [decide_eq_true rfl, ite_eq_right (Ne.symm a), ite_eq_right (Ne.symm a), dictFind, eqV_nat, decide_eq_true rfl]
      · rw [decide_eq_false b]
        by_cases c : j = i
        · rw [ite_eq_left c, ite_eq_left c]
        · rw [ite_eq_right c, ite_eq_right c, dictFind, eqV_nat, decide_eq_false b]

theorem dictGet_pop {β : Type} (p : List (Nat × β)) (i j : Nat) :
    dictGet (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.dictPop p i) j =
      if j = i then none else dictGet p j := by
  unfold dictGet Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.dictPop
  rw [List.find?_filter]
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, List.find?_eq_none.mpr (by simp)]; rfl
  · rw [ite_eq_right h]
    congr 2
    funext x
    by_cases a : x.1 = j
    · simp [a, h]
    · simp [a]

/-- `del pending[i]` on both sides. -/
theorem Pending.pop {kvs : List (V × V)} {p : List (Nat × Material)} (h : Pending kvs p) (i : Nat) :
    Pending (dictDrop (nat i) kvs) (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.dictPop p i) := by
  have hf : ∀ j, dictFind (nat j) (dictDrop (nat i) kvs) =
      some ((dictGet (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.dictPop p i) j).map materialV) := fun j => by
    rw [dictFind_drop i j kvs h.keys, dictGet_pop]
    by_cases a : j = i
    · rw [ite_eq_left a, ite_eq_left a]; rfl
    · rw [ite_eq_right a, ite_eq_right a]; exact h.find j
  have hk : ∀ e ∈ dictDrop (nat i) kvs, ∃ i : Nat, e.1 = nat i := fun e he => h.keys e (List.mem_filter.mp he).1
  exact ⟨hf, pending_empty hf hk, hk⟩

/-- The endpoint object at `a` represents the handle `r` of `w`; `n` is the change count of its
connection. -/
structure Ep (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat) : Prop where
  obj : s.cell a.obj = some (.inst .Store (epFields r (w.handle r) a))
  conn : s.cell a.db = some (.conn (.store r) true n)
  pend : ∃ kvs, s.cell a.pend = some (.dict kvs) ∧ Pending kvs (w.handle r).pending
  obj_lt : a.obj < s.next
  db_lt : a.db < s.next
  pend_lt : a.pend < s.next
  obj_db : a.obj ≠ a.db
  obj_pend : a.obj ≠ a.pend
  db_pend : a.db ≠ a.pend

/-- Memory only grows, except for the cells `A`. -/
structure Grow (A : List Nat) (s s' : St) : Prop where
  next : s.next ≤ s'.next
  cells : ∀ i, i < s.next → i ∉ A → s'.cell i = s.cell i
  txns : s'.txns = s.txns
  out : s'.out = s.out
  saves : s.saves <:+ s'.saves

theorem Grow.refl (A : List Nat) (s : St) : Grow A s s :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, rfl, rfl, List.suffix_rfl⟩

theorem Grow.trans {A : List Nat} {s t u : St} (a : Grow A s t) (b : Grow A t u) : Grow A s u :=
  ⟨Nat.le_trans a.next b.next,
   fun i h k => (b.cells i (Nat.lt_of_lt_of_le h a.next) k).trans (a.cells i h k), b.txns.trans a.txns,
   b.out.trans a.out, a.saves.trans b.saves⟩

theorem Grow.mono {A B : List Nat} {s t : St} (h : Grow A s t) (k : ∀ i ∈ A, i ∈ B) : Grow B s t :=
  ⟨h.next, fun i a b => h.cells i a fun c => b (k i c), h.txns, h.out, h.saves⟩

/-- The cells that belong to an endpoint. -/
def Adr.own (a : Adr) : List Nat := [a.obj, a.db, a.pend]

/-- `None` or a number. -/
def optN : Option Nat → V
  | none => noneV
  | some i => nat i

theorem optN_match (x : Option Nat) :
    (match (generalizing := false) x with | some i => Val.lit (Const.int i) | none => Val.lit Const.none) = optN x := by
  cases x <;> rfl

/-- What a method of the endpoint `r` leaves behind: the same files on both sides, the endpoint object
in relation, everything else in memory untouched. `n` was the change count; if it has not grown, the
store is the same. The method contains at most `c` blocks `with self._step():`, so the mark has grown by at
most `c`. -/
structure PostM (c : Nat) (r : Ref) (a : Adr) (n : Nat) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  files : Files s'.world w'
  grow : Grow a.own s s'
  ep : ∃ n', Ep s' w' r a n' ∧ n ≤ n' ∧ (n' = n → s'.world.store r = s.world.store r)
  others : ∀ r', r' ≠ r → w'.handle r' = w.handle r'
  ctl : w'.ctl = w.ctl
  mark : (w'.handle r).mark ≤ (w.handle r).mark + c

/-- `PostM` for a method without a block `with self._step():`. -/
abbrev Post := PostM 0

theorem PostM.refl {c : Nat} {r : Ref} {a : Adr} {n : Nat} {s : St} {w : World} (f : Files s.world w)
    (e : Ep s w r a n) : PostM c r a n s w s w :=
  ⟨f, .refl _ _, ⟨n, e, Nat.le_refl _, fun _ => rfl⟩, fun _ _ => rfl, rfl, Nat.le_add_right _ _⟩
theorem Post.refl {r : Ref} {a : Adr} {n : Nat} {s : St} {w : World} (f : Files s.world w)
    (e : Ep s w r a n) : Post r a n s w s w := PostM.refl f e

theorem PostM.trans {c c1 c2 : Nat} {r : Ref} {a : Adr} {n : Nat} {s s1 s2 : St} {w w1 w2 : World}
    (h : PostM c1 r a n s w s1 w1) (k : ∀ n1, Ep s1 w1 r a n1 → PostM c2 r a n1 s1 w1 s2 w2)
    (hc : c1 + c2 ≤ c) : PostM c r a n s w s2 w2 := by
  obtain ⟨n1, e1, l1, t1⟩ := h.ep
  have k := k n1 e1
  obtain ⟨n2, e2, l2, t2⟩ := k.ep
  have := h.mark
  have := k.mark
  exact ⟨k.files, h.grow.trans k.grow, ⟨n2, e2, Nat.le_trans l1 l2, fun q => (t2 (by omega)).trans (t1 (by omega))⟩,
    fun r' x => (k.others r' x).trans (h.others r' x), k.ctl.trans h.ctl, by omega⟩
theorem Post.trans {r : Ref} {a : Adr} {n : Nat} {s s1 s2 : St} {w w1 w2 : World}
    (h : Post r a n s w s1 w1) (k : ∀ n1, Ep s1 w1 r a n1 → Post r a n1 s1 w1 s2 w2) :
    Post r a n s w s2 w2 := PostM.trans h k (Nat.le_refl _)
theorem PostM.mono {c c1 : Nat} {r : Ref} {a : Adr} {n : Nat} {s s1 : St} {w w1 : World}
    (h : PostM c1 r a n s w s1 w1) (hc : c1 ≤ c) : PostM c r a n s w s1 w1 :=
  ⟨h.files, h.grow, h.ep, h.others, h.ctl, by have := h.mark; omega⟩

/-- A state in which only the connection and the files of `r` have changed. -/
theorem Post.of {r : Ref} {a : Adr} {n n' c : Nat} {s s' : St} {w w' : World} (e : Ep s w r a n)
    (f : Files s'.world w') (cells : ∀ i, i < s.next → i ≠ a.db → s'.cell i = s.cell i)
    (conn : s'.cell a.db = some (.conn (.store r) true n')) (le : n ≤ n')
    (same : n' = n → s'.world.store r = s.world.store r) (next : s.next ≤ s'.next) (txns : s'.txns = s.txns)
    (out : s'.out = s.out) (saves : s'.saves = s.saves) (handle : w'.handle = w.handle) (ctl : w'.ctl = w.ctl) :
    PostM c r a n s w s' w' := by
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  refine ⟨f, ⟨next, fun i h k => cells i h fun x => k (by simp [Adr.own, x]), txns, out, by rw [saves]; exact List.suffix_rfl⟩,
    ⟨n', ⟨?_, conn, ⟨kvs, ?_, ?_⟩, Nat.lt_of_lt_of_le l1 next, Nat.lt_of_lt_of_le l2 next,
      Nat.lt_of_lt_of_le l3 next, n1, n2, n3⟩, le, same⟩, fun r' _ => by rw [handle], ctl, by rw [handle]; omega⟩
  · rw [cells _ l1 n1, handle]; exact eo
  · rw [cells _ l3 (Ne.symm n3)]; exact ep
  · rw [handle]; exact hp

end BCRun
