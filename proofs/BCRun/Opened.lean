import BCRun.CoreObj
import BCRun.Config
import BCRun.Gens2
import BCRun.StatusUse
import HostLogic

set_option autoImplicit false

/-! What the constructors of an endpoint and of a `Core` leave behind. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Role Store Handle Bytes Crypto)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- What holds after `Endpoint.__init__` or `Core.__init__` for the store of `r`, also after an exception. `i`: the object
that is being made. Nothing else in the memory of the machine has changed, and no handle but that of `r`. -/
structure Opening (r : Ref) (i : Nat) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  files : Files s'.world w'
  grow : Grow [i] s s'
  others : ∀ r', r' ≠ r → w'.handle r' = w.handle r'
  ctl : w'.ctl = w.ctl

/-- The configuration that a store gives to its endpoint. -/
def configOf (z : Store) : Role × Nat × Nat × Bytes × Bytes × Nat × Nat :=
  (z.role, z.dev.label, z.dev.depth, z.dev.roundKey, z.dev.dataKey, z.dev.startCap, z.dev.sessionCap)

theorem configOf_label {h : Handle} {z : Store} (e : config h = configOf z) : h.label = z.dev.label := by
  simp only [config, configOf, Prod.mk.injEq] at e; exact e.2.1
@[bc] theorem rollbackOf_none (i : Nat) (s : St) : rollbackOf none i s = s := rfl

/-- An endpoint has been opened: a new connection, a new dictionary; the device is as before; the change count has moved
`k` times at most. No block with a name of the application was loaded (this only bounds the size of a name). -/
structure IsOpen (q : Prop) (r : Ref) (k : Nat) (s : St) (w : World) (s' : St) (w' : World) (a : Adr) (n : Nat) : Prop where
  ep : Ep s' w' r a n
  db : s.next ≤ a.db
  pend : s.next ≤ a.pend
  loaded : q → a.loaded = 0
  store : ∃ z z', w.store r = some z ∧ w'.store r = some z' ∧ z'.dev = z.dev ∧ z'.role = z.role ∧
    config (w'.handle r) = configOf z ∧ (w'.handle r).mark ≤ z.mark + k

theorem Opening.inner {r : Ref} {c : Nat} {s s' : St} {w w' : World} {x : Cell}
    (h : Opening r s.next (s.alloc x) w s' w') : Opening r c s w s' w' := by
  refine ⟨h.files, ⟨Nat.le_of_succ_le h.grow.next, fun j hj _ => ?_, h.grow.txns, h.grow.out, h.grow.saves⟩, h.others, h.ctl⟩
  rw [h.grow.cells j (Nat.lt_succ_of_lt hj) (by simp; omega)]
  simp only [bc, Nat.ne_of_lt hj]

/-- The endpoint goes into the object that is being made. -/
theorem Opening.set {r : Ref} {c : Nat} {s s' : St} {w w' : World} (h : Opening r c s w s' w') (x : Cell) :
    Opening r c s w (s'.setCell c x) w' :=
  ⟨h.files, ⟨h.grow.next, fun j hj hk => (by rw [cell_setCell, ite_eq_right (by simpa using hk)]; exact h.grow.cells j hj hk),
    h.grow.txns, h.grow.out, h.grow.saves⟩, h.others, h.ctl⟩

theorem Ep.setCell {r : Ref} {a : Adr} {n i : Nat} {s : St} {w : World} (e : Ep s w r a n) (own : i ∉ a.own) (x : Cell) :
    Ep (s.setCell i x) w r a n := by
  obtain ⟨e1, e2, ⟨kvs, e3, e3'⟩, e4, e5, e6, e7, e8, e9⟩ := e
  have ne : ∀ j ∈ a.own, j ≠ i := fun j hj e => own (e ▸ hj)
  have cell : ∀ j, j ≠ i → (s.setCell i x).cell j = s.cell j := fun j hj => by rw [cell_setCell, ite_eq_right hj]
  exact ⟨(cell _ (ne _ (by simp [Adr.own]))).trans e1, (cell _ (ne _ (by simp [Adr.own]))).trans e2,
    ⟨kvs, (cell _ (ne _ (by simp [Adr.own]))).trans e3, e3'⟩, e4, e5, e6, e7, e8, e9⟩

/-- A property of the results of the translation holds for the results of its runs. -/
theorem Runs.sat {α : Type} {q : Prop} {t : HM α} {w w' : World} {u u' : Supply} {a : α} {Q : α → World → Prop}
    (h : Runs q t w u (.ok a) w' u') (k : Host.Sat t w Q fun _ => True) : Q a w' := by
  obtain ⟨p, c, h, _⟩ := h
  have := k ⟨p ++ [], u.1, u.2, c ++ []⟩
  rw [h] at this; exact this

/-- A query in a block of its own gives what the store has, and moves at most the change count. -/
theorem step_ask {β : Type} (r : Ref) (f : Host.Device → β) {w : World} {z : Store} (hz : w.store r = some z) :
    Host.Sat (Host.Endpoint.step r (Host.Sql.ask r f)) w (fun x v => x = f z.dev ∧ Marked r w v) fun _ => True := by
  refine Host.sat_endpointG trivial fun s fr => ?_
  refine Host.sat_ask _ _ (fun s' hs => ?_) trivial
  rw [hz] at hs; cases hs
  refine ⟨trivial, fun t ht => ?_⟩
  have back : (Host.Part.store r).restore w w = w := by simp [Host.Part.restore]
  rw [hz] at ht; cases ht
  rw [back]
  refine ⟨fun _ => ⟨rfl, .refl _ _⟩, trivial, trivial, trivial, rfl, ?_⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hz] at hx; cases hx
    exact ⟨(w.handle r).mark + 1, by simp [Host.commit1, Host.commit2, Host.commit3]⟩
  · exact ⟨_, by simp [Host.commit1, Host.commit2, Host.commit3]; rfl⟩

theorem limits_run {q : Prop} {r : Ref} {w w' : World} {u u' : Supply} {x : Nat × Nat} {z : Store}
    (h : Runs q (Host.Endpoint.sessionLimits r) w u (.ok x) w' u') (hz : w.store r = some z) :
    x = (z.dev.checkCap, z.dev.answerCap) ∧ Marked r w w' := Runs.sat h (step_ask r _ hz)

/-- After a method of the new endpoint. -/
theorem Opening.next {r : Ref} {c k n : Nat} {a : Adr} {s s2 s3 : St} {w w2 w3 : World} (h : Opening r c s w s2 w2)
    (p : PostM k r a n s2 w2 s3 w3) (own : ∀ i ∈ a.own, s.next ≤ i) : Opening r c s w s3 w3 :=
  ⟨p.files, ⟨Nat.le_trans h.grow.next p.grow.next, fun j hj hk =>
      (p.grow.cells j (Nat.lt_of_lt_of_le hj h.grow.next) (fun e => by have := own j e; omega)).trans (h.grow.cells j hj hk),
    p.grow.txns.trans h.grow.txns, p.grow.out.trans h.grow.out, h.grow.saves.trans p.grow.saves⟩,
    fun r' hr => (p.others r' hr).trans (h.others r' hr), p.ctl.trans h.ctl⟩

/-- `ep.close()` of the new endpoint. -/
theorem Opening.shut {r : Ref} {c i j : Nat} {s s3 : St} {w w3 : World} (h : Opening r c s w s3 w3) (hi : s.next ≤ i)
    (hj : s.next ≤ j) (x y : Cell) (k : Handle) :
    Opening r c s w ((s3.setCell i x).setCell j y) {w3 with handle := Host.put w3.handle r k} := by
  obtain ⟨f, g, ot, ct⟩ := h
  refine ⟨⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩, ⟨g.next, fun l hl hk => ?_, g.txns, g.out, g.saves⟩,
    fun r' hr => (Host.put_other _ _ _ _ hr).trans (ot r' hr), ct⟩
  rw [cell_setCell, ite_eq_right (by omega), cell_setCell, ite_eq_right (by omega)]
  exact g.cells l hl hk

@[bc] theorem eqV_pilot6 : eqV (.obj .pilot6) (.obj .pilot6) = some true := by unfold eqV; rfl

@[bc] theorem eqTop_direction (s : St) : eqTop s direction (.lit (.str n!"alice-to-bob")) = some true := by
  unfold direction strV eqTop; simp only [bc, eqV_lit, constEq]
theorem labelBytes_zero : labelBytes 0 = List.replicate 8 0 := by
  unfold labelBytes; rw [ite_eq_left (by omega)]; rfl
/-- `ep.session == bytes(8)` -/
theorem label_isZero (l : Nat) : (labelBytes l = List.replicate 8 0) = (l = 0) := by
  rw [← labelBytes_zero, labelBytes_eq]

/-- `type(x) is not int or not 1 <= x <= MAX_COUNT` -/
def badLimit (v : V) : Bool := match v with | .lit (.int n) => !(decide (1 ≤ n) && decide (n ≤ 9223372036854775807)) | _ => true

def limits_gen (C : Crypto) (k : Nat) (s : St) (a b : Nat) :
    GenOf C .Core_open 0 [] k s [nat a, nat b] (fun v => boolV (badLimit v)) where
  tgt := .name n!"x"
  itr := .name n!"limits"
  elt := Core_open_0_elt
  cx := Core_open_0_around
  c := Core_open_0_code
  same := Core_open_0_same
  code := rfl
  sc := ⟨[dot0, n!"x"], [], [n!"self", n!"store", n!"anchor", n!"minimum", n!"ep", n!"limits"], Core_open_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"x" (some v), ha.set _, by simp only [bc], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · by_cases h1 : 1 ≤ a <;> by_cases h2 : a ≤ 9223372036854775807 <;>
        simp only [bc, Core_open_0_elt, ht, badLimit, h1, h2]
    · by_cases h1 : 1 ≤ b <;> by_cases h2 : b ≤ 9223372036854775807 <;>
        simp only [bc, Core_open_0_elt, ht, badLimit, h1, h2]

end BCRun
