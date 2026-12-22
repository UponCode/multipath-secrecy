import BCRun.Final.Tight
import BCRun.Final.Step
import HostClaims

set_option autoImplicit false

/-!
The number of keys that a store has released is far below `2^63`, in every history and whatever the surroundings did.

SQLite keeps the number in a column of eight bytes. One command releases at most 16000 keys (`Host.next_tight`), so it is enough
to count the commands that release any. `stock` is what a store can still give: its blocks, and the blocks that its unused masks and
its open attempt can become. No action increases it, and an action that releases keys makes it smaller by at least one. A fresh
store has less than `2^31` of it.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- The number of names below `2^31` in the tree of `i`: `i`, its children `2*i` and `2*i+1`, and so on. -/
def weight (i : Nat) : Nat := if i = 0 then 0 else 2 ^ (31 - i.log2) - 1
theorem weight_split {i : Nat} (a : i ≠ 0) (b : i < parentLimit) : weight (2 * i) + weight (2 * i + 1) + 1 = weight i := by
  have l : i.log2 < 31 := (Nat.log2_lt a).2 b
  have half : ∀ j, j / 2 = i → 2 ≤ j → j.log2 = i.log2 + 1 := fun j e h => by
    rw [Nat.log2_def]
    simp only [h, ite_true, e]
  have e := half (2 * i) (by omega) (by omega)
  have e' := half (2 * i + 1) (by omega) (by omega)
  unfold weight
  rw [ite_eq_right (by omega : ¬2 * i = 0), ite_eq_right (by omega : ¬2 * i + 1 = 0), ite_eq_right a, e, e']
  obtain ⟨k, hk⟩ : ∃ k, 31 - i.log2 = k + 1 := ⟨30 - i.log2, by omega⟩
  rw [hk, show 31 - (i.log2 + 1) = k by omega, Nat.pow_succ]
  have := Nat.two_pow_pos k
  omega

/-- The blocks that the masks of a table can become. -/
def reach (t : Table) : Nat := (t.map fun x => weight x.1).sum
theorem reach_filter (t : Table) (p : Nat × Bytes → Bool) : reach (t.filter p) ≤ reach t := by
  unfold reach
  induction t with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega
theorem reach_without {t : Table} {i : Nat} {v : Bytes} (h : Sql.value t i = some v) :
    reach (Sql.without t i) + weight i ≤ reach t := by
  unfold Sql.value dictGet at h
  unfold Sql.without dictPop
  induction t with
  | nil => cases h
  | cons x t ih =>
    by_cases e : x.1 = i
    · have := reach_filter t fun y => decide (y.1 ≠ i)
      rw [List.filter_cons]
      simp only [ne_eq] at this
      simp only [e, ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false]
      simp only [reach, List.map_cons, List.sum_cons, e] at *
      omega
    · simp only [List.find?_cons, e, decide_false] at h
      have := ih h
      rw [List.filter_cons]
      simp only [ne_eq] at this
      simp only [ne_eq, e, not_false_eq_true, decide_true, ite_true]
      simp only [reach, List.map_cons, List.sum_cons] at *
      omega
theorem filter_lt {t : Table} {ns : List Nat} {n : Nat} {v : Bytes} (m : n ∈ ns) (h : Sql.value t n = some v) :
    (t.filter fun x => x.1 ∉ ns).length < t.length := by
  refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) fun e => ?_
  unfold Sql.value dictGet at h
  obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.1 h
  have a := List.mem_of_find?_eq_some hx
  have b := List.find?_some hx
  have k := (List.length_filter_eq_length_iff.1 e) x a
  simp only [decide_eq_true_eq] at b k
  exact k (b ▸ m)

/-- What a store can still give. -/
def stock (d : Device) : Nat := d.chunks.length + reach d.masks + weight d.outstanding
/-- The start value: every name below `2^31`. -/
def full : Nat := 2147483648
/-- The numbers of released keys and of blocks to give. A store that does not exist yet counts as full. -/
def goods : Option Device → Nat × Nat | some d => (d.released, stock d) | none => (0, full)
/-- Nothing was released and nothing was added, or there is less to give. -/
def Down (a b : Nat × Nat) : Prop := b.1 = a.1 ∧ b.2 ≤ a.2 ∨ b.2 < a.2
theorem Down.refl (a : Nat × Nat) : Down a a := .inl ⟨rfl, Nat.le_refl _⟩
theorem Down.trans {a b c : Nat × Nat} (h : Down a b) (k : Down b c) : Down a c := by unfold Down at *; omega

/-- A store that nobody has used: nothing is released, and it is not more than full. -/
def Unused (d : Device) : Prop := d.released = 0 ∧ stock d ≤ full
theorem unused_fresh (seed : Bytes) (label depth checkCap answerCap startCap sessionCap : Nat) (role : Role) (o : Option Opening) :
    Unused (freshDevice seed label depth checkCap answerCap startCap sessionCap role o) := by
  refine ⟨rfl, ?_⟩
  show 0 + reach ((List.range 8).reverse.map fun i => (8+i,slice seed (2144+16*i) (2144+16*i+16))) + 0 ≤ full
  unfold reach
  rw [List.map_map]
  exact (by decide : ((List.range 8).reverse.map fun i => weight (8 + i)).sum ≤ full) |> fun h => by simpa [Function.comp_def] using h

/-- No action adds to the stock of a device, and one that releases keys takes from it. -/
structure Falls (s t : State) : Prop where
  dev : ∀ r, Down (goods (s.dev r)) (goods (t.dev r))
  ready : (∀ r d, s.ready r = some d → Unused d) → ∀ r d, t.ready r = some d → Unused d
theorem Falls.refl (s : State) : Falls s s := ⟨fun _ => .refl _, fun h => h⟩
theorem Falls.trans {s t u : State} (h : Falls s t) (k : Falls t u) : Falls s u :=
  ⟨fun r => (h.dev r).trans (k.dev r), fun x => k.ready (h.ready x)⟩
section
variable {s t : State}
theorem falls_put {r : Ref} {d d' : Device} (at_ : s.dev r = some d) (dev : t.dev = put s.dev r (some d'))
    (ready : t.ready = s.ready) (h : d'.released = d.released ∧ stock d' ≤ stock d ∨ stock d' < stock d) : Falls s t := by
  refine ⟨fun q => ?_, fun x => by rw [ready]; exact x⟩
  rw [dev]
  by_cases e : q = r
  · subst e; rw [put_same, at_]; exact h
  · rw [put_other _ _ _ _ e]; exact .refl _
theorem falls_both {r p : Ref} {d d' e : Device} (at_ : s.dev r = some d) (dev : t.dev = put s.dev r (some d'))
    (ready : t.ready = put s.ready p (some e)) (h : d'.released = d.released ∧ stock d' ≤ stock d ∨ stock d' < stock d)
    (k : Unused e) : Falls s t := by
  refine ⟨(falls_put (t := {t with ready := s.ready}) at_ dev rfl h).dev, fun x q y hy => ?_⟩
  rw [ready] at hy
  by_cases e : q = p
  · subst e; rw [put_same] at hy; cases hy; exact k
  · rw [put_other _ _ _ _ e] at hy; exact x q y hy
end

theorem stock_grant {d : Device} {i : Nat} {m : Material} (a : i ≠ 0) (b : i < parentLimit) :
    stock (Spec.grant d i m) = stock d + weight i := by
  have := weight_split a b
  simp only [stock, Spec.grant, reach, List.map_cons, List.sum_cons, List.length_cons] at *
  omega
theorem stock_receive {C : Crypto} {d : Device} {i : Nat} {raw claimed : Bytes} (a : i ≠ 0) (b : i < parentLimit) :
    (Spec.receive C d i raw claimed).2.released = d.released ∧ stock (Spec.receive C d i raw claimed).2 ≤ stock d := by
  unfold Spec.receive
  dsimp only
  split
  · exact ⟨rfl, Nat.le_refl _⟩
  · split
    · exact ⟨rfl, Nat.le_refl _⟩
    · rename_i pad hp
      have k := reach_without hp
      split
      · refine ⟨rfl, ?_⟩
        have g := stock_grant (d := {d with checks := d.checks + 1, masks := Sql.without d.masks i}) (m := Spec.cut raw) a b
        simp only [stock, Spec.grant] at g ⊢
        omega
      · refine ⟨rfl, ?_⟩
        simp only [stock]
        omega
theorem stock_take {d : Device} {ns : List Nat} {keys : List Bytes} (h : Spec.Keys d ns keys) :
    (Spec.take d ns).released = d.released ∧ stock (Spec.take d ns) ≤ stock d ∨ stock (Spec.take d ns) < stock d := by
  cases ns with
  | nil => exact .inl ⟨rfl, Nat.add_le_add_right (Nat.add_le_add_right (List.length_filter_le _ _) _) _⟩
  | cons n ns =>
    obtain ⟨blocks, e, _⟩ := h
    cases blocks with
    | nil => cases e
    | cons b blocks =>
      have := filter_lt (List.mem_cons_self (a := n) (l := ns)) (List.cons.inj e).1
      refine .inr ?_
      simp only [stock, Spec.take]
      omega
theorem stock_closing {d : Device} {issuer : Bool} {doc : Bytes} {place : Ref} :
    (Spec.closing d issuer doc place).released = d.released ∧ stock (Spec.closing d issuer doc place) ≤ stock d :=
  ⟨rfl, Nat.add_le_add_right (Nat.add_le_add_right (List.length_filter_le _ _) _) _⟩
theorem unused_heir {C : Crypto} {d : Device} {x y z : Bytes} {role : Role} : Unused (Spec.heir C d x y z role) :=
  unused_fresh _ _ _ _ _ _ _ _ _

theorem Step.falls {C : Crypto} : ∀ {s t : State}, Step C s t →
    (∀ r d, s.ready r = some d → Unused d) → Falls s t
  | _, _, .start (at_ := a) (idle := z) (mask := m) .., _ => falls_put a rfl rfl (.inl ⟨rfl, by
      have := reach_without m
      simp only [stock, Spec.start, z]
      omega⟩)
  | _, _, .receive (at_ := a) (lo := l) (hi := h) .., _ => falls_put a rfl rfl (.inl (stock_receive (by omega) h))
  | _, _, .finish (d := d) (i := i) (echo := echo) live _ a _ _ _ g, _ => falls_put a rfl rfl (.inl (by
      revert g
      unfold Spec.finish
      cases live with
      | none => exact fun _ => ⟨rfl, Nat.le_refl _⟩
      | some m =>
        dsimp only
        intro g
        split
        · rename_i c
          rw [ite_eq_left c] at g
          obtain ⟨e, l, h, _⟩ := g rfl
          refine ⟨rfl, ?_⟩
          have k := stock_grant (d := {d with answers := d.answers + 1, recovery := if i < 12 then dictPop d.recovery i else d.recovery})
            (m := m) (by omega) h
          simp only [stock, Spec.grant, e] at k ⊢
          simp only [weight, ite_true] at k ⊢
          omega
        · exact ⟨rfl, Nat.le_refl _⟩))
  | _, _, .fence (at_ := a) .., _ => falls_put a rfl rfl (.inl ⟨rfl, Nat.le_refl _⟩)
  | _, _, .settle (at_ := a) .., _ => falls_put a rfl rfl (.inl ⟨rfl, Nat.le_add_right _ _⟩)
  | _, _, .recover .., _ => ⟨fun _ => .refl _, fun h => h⟩
  | _, _, .resend .., _ => ⟨fun _ => .refl _, fun h => h⟩
  | _, _, .issue (at_ := a) (has := h) .., _ => falls_put a rfl rfl (stock_take h)
  | _, _, .fetch (at_ := a) (has := h) .., _ => falls_put a rfl rfl (stock_take h)
  | _, _, .mismatch (at_ := a) (has := h) .., _ => falls_put a rfl rfl (stock_take h)
  | _, _, .site .., _ => ⟨fun _ => .refl _, fun h => h⟩
  | _, _, .spend .., _ => ⟨fun _ => .refl _, fun h => h⟩
  | _, _, .stop, _ => ⟨fun _ => .refl _, fun h => h⟩
  | _, _, .retired _, _ => ⟨fun _ => .refl _, fun h => h⟩
  | _, _, .freeze (at_ := a) .., _ => falls_put a rfl rfl (.inl ⟨rfl, Nat.le_refl _⟩)
  | _, _, .handOver (at_ := a) .., _ => falls_both a rfl rfl (.inl stock_closing) unused_heir
  | _, _, .offered .., _ => ⟨fun _ => .refl _, fun h => h⟩
  | _, _, .takeOver (at_ := a) .., _ => falls_both a rfl rfl (.inl stock_closing) unused_heir
  | _, _, .refuse (at_ := a) .., _ => falls_put a rfl rfl (.inl ⟨rfl,
      Nat.add_le_add_right (Nat.add_le_add_right (List.length_filter_le _ _) _) _⟩)
  | _, _, .adopt (r := r) (at_ := a) (empty := n) .., u => ⟨fun q => by
      show Down _ (goods (put _ _ _ q))
      by_cases e : q = r
      · subst e; rw [put_same, n]; exact .inl (u _ _ a)
      · rw [put_other _ _ _ _ e]; exact .refl _, fun h => h⟩
  | _, _, .activate (at_ := a) .., _ => falls_put a rfl rfl (.inl ⟨rfl, Nat.le_refl _⟩)
  | _, _, .reject (at_ := a) .., _ => falls_put a rfl rfl (.inl (by split <;> exact ⟨rfl, Nat.le_refl _⟩))
  | _, _, .resume (at_ := a) .., _ => falls_put a rfl rfl (.inl ⟨rfl, Nat.le_refl _⟩)
  | _, _, .advance .., _ => ⟨fun _ => .refl _, fun h => h⟩
  | _, _, .drop, _ => ⟨fun _ => .refl _, fun h => h⟩

theorem History.falls {C : Crypto} {s t : State} {xs : List Shown} (k : History C s xs t)
    (h : ∀ r d, s.ready r = some d → Unused d) : Falls s t := by
  induction k with
  | refl => exact .refl _
  | step _ k ih => exact ih.trans (k.falls (ih.ready h))
  | show_ _ _ ih => exact ⟨ih.dev, ih.ready⟩

/-- A batch that the registry has confirmed: its identifiers name the label and the blocks, and the label is one of the pair. -/
def Fine (st : State) (b : Batch) : Prop := b.identifiers = keyIds b.label b.names ∧ ∃ y, st.site = some y ∧ b.label ≤ y.high
/-- Every batch that is ready to be shown is `Fine`. -/
structure Fair (st : State) : Prop where
  hold : ∀ b k, st.hold = some (b, k) → b.identifiers = keyIds b.label b.names
  box : ∀ b, st.box = some (.batch b) → Fine st b
theorem siteApply_high {x y : SiteRow} {q : Commit.Request} (h : siteApply x q = some y) : y.high = x.high := by
  unfold siteApply at h
  obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl
theorem Step.fine {C : Crypto} {s t : State} (k : Step C s t) (b : Batch) (h : Fine s b) : Fine t b := by
  obtain ⟨i, y, e, l⟩ := h
  rcases step_kinds k with ⟨e1, _, _⟩ | ⟨q, x, z, hx, _, ap, rfl⟩ | ⟨q, x, z, c, hx, _, _, _, _, _, _, ap, rfl⟩
  · exact ⟨i, y, e1.trans e, l⟩
  · cases e.symm.trans hx
    exact ⟨i, z, rfl, by rw [siteApply_high ap]; exact l⟩
  · cases e.symm.trans hx
    exact ⟨i, z, rfl, by rw [siteApply_high ap]; exact l⟩
theorem Step.fair {C : Crypto} {s t : State} (k : Step C s t) (h : Fair s) : Fair t := by
  rcases step_kinds k with ⟨e1, e2, e3⟩ | ⟨q, x, y, hx, _, ap, rfl⟩ | ⟨q, x, y, c, hx, _, held, _, _, _, range, ap, rfl⟩
  · refine ⟨fun b k' e => (e3 b k' e).elim (fun ⟨k', e'⟩ => h.hold b k' e') id, fun b e => ?_⟩
    rcases e2 with e2 | e2
    · exact k.fine b (h.box b (e2 ▸ e))
    · exact absurd e (e2 b)
  · exact ⟨h.hold, fun b e => k.fine b (h.box b e)⟩
  · refine ⟨nofun, fun b e => ?_⟩
    cases e
    exact ⟨h.hold _ _ held, y, rfl, by rw [siteApply_high ap]; exact range⟩
theorem History.fair {C : Crypto} {s t : State} {xs : List Shown} (k : History C s xs t) (h : Fair s) :
    Fair t ∧ ∀ b, .batch b ∈ xs → Fine t b := by
  induction k with
  | refl => exact ⟨h, nofun⟩
  | step _ k ih => exact ⟨k.fair ih.1, fun b m => k.fine b (ih.2 b m)⟩
  | show_ _ k ih =>
    refine ⟨⟨ih.1.hold, nofun⟩, fun b m => ?_⟩
    rcases List.mem_append.1 m with m | m
    · exact ih.2 b m
    · rw [List.mem_singleton] at m
      subst m; exact ih.1.box b k

theorem Initial.fair {label limit starts sessions : Nat} {st : State} (h : Initial label limit starts sessions st) : Fair st :=
  ⟨fun _ _ e => (by rw [h.hold] at e; cases e), fun _ e => (by rw [h.box] at e; cases e)⟩

/-- The keys that the store of `r` has released. -/
def sold (w : World) (r : Ref) : Nat := match w.store r with | some s => s.dev.released | none => 0
theorem Tight.again {u : Ref → Nat} {θ : Ref × Ref × Nat → Prop} {w : World} (h : Tight (Zero u) θ w) : Tight (Zero (sold w)) θ w := by
  refine ⟨fun r s e => ?_, fun r s e => ?_, h.num, h.role, h.policy, h.site, h.wires⟩
  · have k := h.store r s e
    refine ⟨⟨k.dev.names, k.dev.floor, k.dev.out, k.dev.tries, k.dev.place, k.dev.phase, ?_, nofun, nofun⟩, k.aim, k.role, nofun⟩
    show s.dev.released ≤ sold w r
    rw [sold, e]; exact Nat.le_refl _
  · obtain ⟨k, z⟩ := h.staged r s e
    refine ⟨⟨⟨k.dev.names, k.dev.floor, k.dev.out, k.dev.tries, k.dev.place, k.dev.phase, ?_, nofun, nofun⟩, k.aim, k.role, nofun⟩, z⟩
    rw [z.1]; exact Nat.zero_le _

/-- What holds for the files, the controller and the released keys of every reached process. -/
structure Bounds (p : Process) (st : State) : Prop where
  rep : Represents p st
  ready : ∀ r d, st.ready r = some d → Unused d
  tight : Tight (Zero (sold p.world)) Wild p.world
  fair : Fair st
  few : ∀ r, (goods (st.dev r)).1 + 16000 * (goods (st.dev r)).2 ≤ 16000 * full
theorem goods_sold {w : World} {st : State} (h : Rep w st) (r : Ref) : (goods (st.dev r)).1 = sold w r := by
  rw [h.dev r, sold]; cases w.store r <;> rfl

theorem Bounds.boot (b : Execution.Boot) : ∃ st, Bounds b.process st := by
  have t := (provision_tight b.client b.purpose b.label b.limit b.starts b.sessions b.env)
  obtain ⟨st0, st, i, h, r⟩ := every_history ⟨fun _ _ _ => [], fun _ _ _ _ _ _ _ => [], fun _ => [], fun _ => [], fun _ => [],
    fun _ _ _ _ _ _ => []⟩ b.client b.purpose b.label b.limit b.starts b.sessions b.env []
  have n : ∀ r d, st0.ready r = some d → Unused d := fun r d e => by rw [i.ready r] at e; cases e
  have f := h.falls n
  refine ⟨st, r, f.ready n, t.again, (h.fair i.fair).1, fun q => ?_⟩
  have g : (goods (st0.dev q)).1 = 0 ∧ (goods (st0.dev q)).2 ≤ full := by
    obtain ⟨seed, _, k⟩ := i.dev
    rcases k q with e | ⟨_, e⟩
    · rw [e]; exact ⟨rfl, Nat.le_refl _⟩
    · rw [e]; exact unused_fresh _ _ _ _ _ _ _ _ _
  have a : (goods (st.dev q)).1 = 0 := by
    rw [show (goods (st.dev q)).1 = sold b.process.world q from goods_sold r.1 q, sold]
    cases hs : b.process.world.store q with
    | none => rfl
    | some s => exact Nat.le_zero.1 (t.store q s hs).dev.used
  have d := f.dev q
  unfold Down at d
  omega

theorem Bounds.next {C : Crypto} {p : Process} {st : State} (h : Bounds p st) (c : Command) (e : Env) :
    ∃ st', Bounds (p.next C c e).1 st' := by
  have t := next_tight (C := C) h.tight h.rep.2 c e
  obtain ⟨st', k, r⟩ := next_exact (C := C) p h.rep c e
  have f := k.falls h.ready
  refine ⟨st', r, f.ready h.ready, t.again, (k.fair h.fair).1, fun q => ?_⟩
  have d := f.dev q
  have w := h.few q
  have a := goods_sold h.rep.1 q
  have b := goods_sold r.1 q
  have m : sold (p.next C c e).1.world q ≤ sold p.world q + 16000 := by
    unfold sold
    cases hs : (p.next C c e).1.world.store q with
    | none => exact Nat.zero_le _
    | some s => exact Nat.le_trans (t.store q s hs).dev.used (Nat.le_of_eq (Nat.add_assoc _ 8000 8000))
  unfold Down at d
  omega

/-- A batch that a command has shown. -/
theorem Bounds.batch {C : Crypto} {p : Process} {st : State} (h : Bounds p st) (c : Command) (e : Env) {b : Batch}
    (k : (p.next C c e).2 = some (.batch b)) : b.identifiers = keyIds b.label b.names ∧ b.label < 18446744073709551616 := by
  have t := next_tight (C := C) h.tight h.rep.2 c e
  obtain ⟨st', a, r⟩ := next_exact (C := C) p h.rep c e
  obtain ⟨i, y, e, l⟩ := (a.fair h.fair).2 b (by rw [k]; exact List.mem_singleton.2 rfl)
  exact ⟨i, Nat.lt_of_le_of_lt l (t.site y (r.1.site.symm.trans e))⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
