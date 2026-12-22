import BCRun.WithCore

set_option autoImplicit false

/-!
A controller method that opens the endpoints of the next epoch: `rotate`. While the two blocks `with Core(..)` run there are
four endpoints, the two of the controller and the two new ones.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Alike)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

variable {q : Prop} {c : CAdr} {s s1 s2 s3 : St} {w w1 w2 w3 : World} {na nb ma mb m m1 m2 n1 n2 : Nat} {ls : List Ref}

/-- `PostC` for a method that also works with the endpoints `ls`. Nothing is said about their handles. -/
structure PostN (ls : List Ref) (ma mb : Nat) (c : CAdr) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  files : Files s'.world w'
  grow : Grow c.own s s'
  ct : ∃ na nb, Ct s' w' c na nb
  same : w'.ctl = {w.ctl with stamp := w'.ctl.stamp, disabled := w'.ctl.disabled}
  sound : Sound w → Sound w'
  others : ∀ r, r ≠ w.ctl.a → r ≠ w.ctl.b → r ∉ ls → w'.handle r = w.handle r
  marks : (w'.handle w.ctl.a).mark ≤ (w.handle w.ctl.a).mark + ma ∧ (w'.handle w.ctl.b).mark ≤ (w.handle w.ctl.b).mark + mb

theorem PostC.wide (p : PostC ma mb c s w s1 w1) : PostN ls ma mb c s w s1 w1 :=
  ⟨p.files, p.grow, p.ct, p.same, p.sound, fun r x y _ => p.others r x y, p.marks⟩

/-- When the endpoints `ls` had no open handle before and have none after it, this is `PostC`. -/
theorem PostN.postC (p : PostN ls ma mb c s w s1 w1) (h : ∀ r ∈ ls, w1.handle r = w.handle r) : PostC ma mb c s w s1 w1 :=
  ⟨p.files, p.grow, p.ct, p.same, p.sound, fun r x y => by
    by_cases k : r ∈ ls
    · exact h r k
    · exact p.others r x y k, p.marks⟩

theorem PostN.mono (h : PostN ls m1 n1 c s w s1 w1) (k : m1 ≤ ma) (k' : n1 ≤ mb) : PostN ls ma mb c s w s1 w1 :=
  ⟨h.files, h.grow, h.ct, h.same, h.sound, h.others, Nat.le_trans h.marks.1 (by omega), Nat.le_trans h.marks.2 (by omega)⟩

theorem PostN.trans (h : PostN ls m1 n1 c s w s1 w1) (k : PostN ls m2 n2 c s1 w1 s2 w2) (hm : m1 + m2 ≤ ma)
    (hn : n1 + n2 ≤ mb) : PostN ls ma mb c s w s2 w2 := by
  have ea : w1.ctl.a = w.ctl.a := by rw [h.same]
  have eb : w1.ctl.b = w.ctl.b := by rw [h.same]
  have k1 := k.marks; have h1 := h.marks
  rw [ea, eb] at k1
  exact ⟨k.files, h.grow.trans k.grow, k.ct, by rw [k.same, h.same], k.sound ∘ h.sound,
    fun r x y z => (k.others r (by rw [ea]; exact x) (by rw [eb]; exact y) z).trans (h.others r x y z),
    by omega, by omega⟩

/-- `PostM.inA` and `PostM.inB` with the name that the endpoint had at the beginning of the method. -/
theorem PostM.forA {r : Ref} (p : PostM m r c.a na s1 w1 s2 w2) (h : Ct s1 w1 c na nb) (e : w1.ctl.a = r) (o : Alike w1 w2) :
    PostC m 0 c s1 w1 s2 w2 := by subst e; exact p.inA h o
theorem PostM.forB {r : Ref} (p : PostM m r c.b nb s1 w1 s2 w2) (h : Ct s1 w1 c na nb) (e : w1.ctl.b = r) (o : Alike w1 w2) :
    PostC 0 m c s1 w1 s2 w2 := by subst e; exact p.inB h o

/-- A controller survives everything that leaves its cells and its two handles alone. -/
theorem Ct.along (h : Ct s1 w1 c na nb) (g : ∀ i ∈ c.own, s2.cell i = s1.cell i) (l : s1.next ≤ s2.next) (e : w2.ctl = w1.ctl)
    (ha : w2.handle w1.ctl.a = w1.handle w1.ctl.a) (hb : w2.handle w1.ctl.b = w1.handle w1.ctl.b) : Ct s2 w2 c na nb := by
  obtain ⟨n, p⟩ := h.pc
  have own : ∀ i, i ∈ c.own ↔ i = c.obj ∨ i = c.pol ∨ i = c.ca ∨ i = c.cb ∨ i ∈ c.a.own ∨ i ∈ c.b.own := by
    intro i; simp only [CAdr.own, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  refine ⟨⟨n, ?_, ?_, Nat.lt_of_lt_of_le p.obj_lt l, Nat.lt_of_lt_of_le p.pol_lt l, p.ne, by rw [e]; exact p.owner⟩,
    ⟨?_, Nat.lt_of_lt_of_le h.ca.lt l, h.ca.own⟩, ⟨?_, Nat.lt_of_lt_of_le h.cb.lt l, h.cb.own⟩, ?_, ?_, by rw [e]; exact h.wa,
    by rw [e]; exact h.wb, h.apart⟩
  · rw [g _ ((own _).mpr (by simp)), e]; exact p.obj
  · rw [g _ ((own _).mpr (by simp))]; exact p.conn
  · rw [g _ ((own _).mpr (by simp))]; exact h.ca.cell
  · rw [g _ ((own _).mpr (by simp))]; exact h.cb.cell
  · rw [e]; exact h.ea.cells (.inr fun i hi => g i ((own _).mpr (by simp [hi]))) l ha
  · rw [e]; exact h.eb.cells (.inr fun i hi => g i ((own _).mpr (by simp [hi]))) l hb

/-- An open `Core` survives everything that leaves its cells and its handle alone. -/
theorem Held.along {r : Ref} {i : Nat} {a : Adr} (h : Held r i a s1 w1) (g : ∀ j ∈ i :: a.own, s2.cell j = s1.cell j)
    (l : s1.next ≤ s2.next) (e : w2.handle r = w1.handle r) (t : s2.txns = s1.txns) : Held r i a s2 w2 := by
  obtain ⟨n, p⟩ := h.ep
  exact ⟨⟨(g _ (by simp)).trans h.co.cell, Nat.lt_of_lt_of_le h.co.lt l, h.co.own⟩,
    ⟨n, p.cells (.inr fun j hj => g j (by simp [hj])) l e⟩, by rw [t]; exact h.idle⟩

/-- An open `Core` survives the opening of another one. -/
theorem Held.opening {r r' : Ref} {i : Nat} {a : Adr} {s1 s2 : St} {w1 w2 : World} {o : Cell} (k : Held r i a s1 w1) (ne : r ≠ r')
    (p : Opening r' s1.next (s1.alloc o) w1 s2 w2) : Held r i a s2 w2 := by
  obtain ⟨n, e⟩ := k.ep
  have g := (Grow.alloc (.refl [s1.next] _) o).trans p.grow
  refine k.along (fun l hl => g.cells l ?_ ?_) g.next (p.others r ne) g.txns
  all_goals
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    have := k.co.lt; have := e.obj_lt; have := e.db_lt; have := e.pend_lt
    omega

/-- A step that changes only cells that did not exist when the method began, and only the handle of an endpoint of `ls`. -/
theorem PostN.beyond (h : PostN ls ma mb c s w s1 w1) (hc : ∀ i ∈ c.own, i < s.next) (new : ∀ r ∈ ls, r ≠ w.ctl.a ∧ r ≠ w.ctl.b)
    {A : List Nat} (g : Grow A s1 s2) (hA : ∀ i ∈ A, s.next ≤ i) (f : Files s2.world w2) (al : Alike w1 w2)
    (hw : ∀ r, r ∉ ls → w2.handle r = w1.handle r) : PostN ls ma mb c s w s2 w2 := by
  obtain ⟨na, nb, k⟩ := h.ct
  have ea : w1.ctl.a = w.ctl.a := by rw [h.same]
  have eb : w1.ctl.b = w.ctl.b := by rw [h.same]
  have ha : w2.handle w.ctl.a = w1.handle w.ctl.a := hw _ fun x => (new _ x).1 rfl
  have hb : w2.handle w.ctl.b = w1.handle w.ctl.b := hw _ fun x => (new _ x).2 rfl
  refine ⟨f, ⟨Nat.le_trans h.grow.next g.next, fun i hi hk => ?_, g.txns.trans h.grow.txns, g.out.trans h.grow.out,
    h.grow.saves.trans g.saves⟩, ⟨na, nb, k.along (fun i hi => ?_) g.next al.ctl (by rw [ea]; exact ha) (by rw [eb]; exact hb)⟩,
    by rw [al.ctl]; exact h.same, fun x => Sound.alike al (h.sound x), fun r x y z => (hw r z).trans (h.others r x y z),
    by rw [ha, hb]; exact h.marks⟩
  · exact (g.cells i (Nat.lt_of_lt_of_le hi h.grow.next) fun x => by have := hA i x; omega).trans (h.grow.cells i hi hk)
  · exact g.cells i (Nat.lt_of_lt_of_le (hc i hi) h.grow.next) fun x => by have := hA i x; have := hc i hi; omega

theorem PostN.opening {r : Ref} {x : Cell} (h : PostN ls ma mb c s w s1 w1) (hc : ∀ i ∈ c.own, i < s.next)
    (new : ∀ r ∈ ls, r ≠ w.ctl.a ∧ r ≠ w.ctl.b) (hr : r ∈ ls) (o : Opening r s1.next (s1.alloc x) w1 s2 w2) (al : Alike w1 w2) :
    PostN ls ma mb c s w s2 w2 := by
  have g : Grow [s1.next] s1 s2 := (Grow.alloc (.refl _ _) x).trans o.grow
  exact h.beyond hc new g (by intro i hi; simp only [List.mem_singleton] at hi; rw [hi]; exact h.grow.next) o.files al
    fun r' k => o.others r' fun e => k (e ▸ hr)

theorem PostN.side {r : Ref} {a : Adr} {n : Nat} (h : PostN ls ma mb c s w s1 w1) (hc : ∀ i ∈ c.own, i < s.next)
    (new : ∀ r ∈ ls, r ≠ w.ctl.a ∧ r ≠ w.ctl.b) (hr : r ∈ ls) (fresh : ∀ i ∈ a.own, s.next ≤ i)
    (p : PostM m r a n s1 w1 s2 w2) (al : Alike w1 w2) : PostN ls ma mb c s w s2 w2 :=
  h.beyond hc new p.grow fresh p.files al fun r' k => p.others r' fun e => k (e ▸ hr)

theorem Shut.files {r : Ref} {a : Adr} (h : Shut r a s1 w1 s2 w2) (f : Files s1.world w1) : Files s2.world w2 := by
  obtain ⟨⟨n, rfl⟩, rfl⟩ := h; exact ⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩
theorem Shut.grow {r : Ref} {a : Adr} (h : Shut r a s1 w1 s2 w2) : Grow [a.db, a.pend] s1 s2 := by
  obtain ⟨⟨n, rfl⟩, -⟩ := h
  exact ((Grow.refl _ _).setCell _ _ (.inr (by simp))).setCell _ _ (.inr (by simp))
theorem Shut.alike {r : Ref} {a : Adr} (h : Shut r a s1 w1 s2 w2) : Alike w1 w2 := by
  obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
theorem Shut.others {r r' : Ref} {a : Adr} (h : Shut r a s1 w1 s2 w2) (k : r' ≠ r) : w2.handle r' = w1.handle r' := by
  obtain ⟨-, rfl⟩ := h; exact Host.put_other _ _ _ _ k

theorem PostN.shut {r : Ref} {a : Adr} (h : PostN ls ma mb c s w s1 w1) (hc : ∀ i ∈ c.own, i < s.next)
    (new : ∀ r ∈ ls, r ≠ w.ctl.a ∧ r ≠ w.ctl.b) (hr : r ∈ ls) (fresh : ∀ i ∈ a.own, s.next ≤ i)
    (p : Shut r a s1 w1 s2 w2) : PostN ls ma mb c s w s2 w2 :=
  h.beyond hc new p.grow (fun i hi => fresh i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; simp [Adr.own, hi]))
    (p.files h.files) p.alike fun _ k => p.others fun e => k (e ▸ hr)

/-- What stays the same while the two blocks run: the addresses of the two new endpoints are new and different, and the two
endpoints are not those of the controller. -/
structure Apart (c : CAdr) (s : St) (w : World) (la lb : Ref) (i j : Nat) (x y : Adr) : Prop where
  below : ∀ k ∈ c.own, k < s.next
  new : ∀ r ∈ [la, lb], r ≠ w.ctl.a ∧ r ≠ w.ctl.b
  ne : la ≠ lb
  fx : ∀ k ∈ i :: x.own, s.next ≤ k
  fy : ∀ k ∈ j :: y.own, s.next ≤ k
  dis : ∀ k ∈ i :: x.own, k ∉ j :: y.own

/-- The state between two calls while both blocks run. -/
structure Duo (c : CAdr) (s : St) (w : World) (la lb : Ref) (i j : Nat) (x y : Adr) (ma mb mx my : Nat) (s1 : St) (w1 : World) :
    Prop where
  post : PostN [la, lb] ma mb c s w s1 w1
  hx : Held la i x s1 w1
  hy : Held lb j y s1 w1
  kx : (w1.handle la).mark ≤ mx
  ky : (w1.handle lb).mark ≤ my

section
variable {la lb : Ref} {i j n mx my k : Nat} {x y : Adr}

/-- A call of the first new endpoint. -/
theorem Duo.onX (d : Duo c s w la lb i j x y ma mb mx my s1 w1) (A : Apart c s w la lb i j x y)
    (p : PostM m la x n s1 w1 s2 w2) (al : Alike w1 w2) (hk : mx + m ≤ k) : Duo c s w la lb i j x y ma mb k my s2 w2 := by
  obtain ⟨n', e, _⟩ := p.ep
  have := p.mark; have := d.kx
  refine ⟨d.post.side A.below A.new (by simp) (fun i hi => A.fx i (by simp [hi])) p al,
    ⟨d.hx.co.grow p.grow, ⟨n', e⟩, by rw [p.grow.txns]; exact d.hx.idle⟩,
    d.hy.along (fun j hj => p.grow.cells j ?_ fun h => A.dis j (by simp [h]) hj) p.grow.next (p.others _ A.ne.symm) p.grow.txns,
    by omega, by rw [p.others _ A.ne.symm]; exact d.ky⟩
  obtain ⟨_, e⟩ := d.hy.ep
  simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact d.hy.co.lt
  · exact e.obj_lt
  · exact e.db_lt
  · exact e.pend_lt

/-- A call of the second new endpoint. -/
theorem Duo.onY (d : Duo c s w la lb i j x y ma mb mx my s1 w1) (A : Apart c s w la lb i j x y)
    (p : PostM m lb y n s1 w1 s2 w2) (al : Alike w1 w2) (hk : my + m ≤ k) : Duo c s w la lb i j x y ma mb mx k s2 w2 := by
  obtain ⟨n', e, _⟩ := p.ep
  have := p.mark; have := d.ky
  refine ⟨d.post.side A.below A.new (by simp) (fun i hi => A.fy i (by simp [hi])) p al,
    d.hx.along (fun i hi => p.grow.cells i ?_ fun h => A.dis i hi (by simp [h])) p.grow.next (p.others _ A.ne) p.grow.txns,
    ⟨d.hy.co.grow p.grow, ⟨n', e⟩, by rw [p.grow.txns]; exact d.hy.idle⟩,
    by rw [p.others _ A.ne]; exact d.kx, by omega⟩
  obtain ⟨_, e⟩ := d.hx.ep
  simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact d.hx.co.lt
  · exact e.obj_lt
  · exact e.db_lt
  · exact e.pend_lt

/-- A call that works on the policy and on the registry. -/
theorem Duo.paper (d : Duo c s w la lb i j x y ma mb mx my s1 w1) (A : Apart c s w la lb i j x y)
    (p : PostP c s1 w1 s2 w2) : Duo c s w la lb i j x y ma mb mx my s2 w2 := by
  obtain ⟨na, nb, k⟩ := d.post.ct
  have ho : w2.handle = w1.handle := by rw [p.only]
  have far : ∀ l, s.next ≤ l → l ∉ [c.obj, c.pol] := by
    intro l hl h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    have := A.below l (by simp only [CAdr.own, List.mem_append, List.mem_cons]; rcases h with h | h <;> simp [h])
    omega
  have lx : ∀ l ∈ i :: x.own, l < s1.next := by
    obtain ⟨_, e⟩ := d.hx.ep
    intro l hl
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact d.hx.co.lt
    · exact e.obj_lt
    · exact e.db_lt
    · exact e.pend_lt
  have ly : ∀ l ∈ j :: y.own, l < s1.next := by
    obtain ⟨_, e⟩ := d.hy.ep
    intro l hl
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact d.hy.co.lt
    · exact e.obj_lt
    · exact e.db_lt
    · exact e.pend_lt
  exact ⟨d.post.trans (p.postC k).wide (Nat.le_refl _) (Nat.le_refl _),
    d.hx.along (fun l hl => p.grow.cells l (lx l hl) (far l (A.fx l hl))) p.grow.next (by rw [ho]) p.grow.txns,
    d.hy.along (fun l hl => p.grow.cells l (ly l hl) (far l (A.fy l hl))) p.grow.next (by rw [ho]) p.grow.txns,
    by rw [ho]; exact d.kx, by rw [ho]; exact d.ky⟩

/-- A call that changes no file. -/
theorem Duo.mem (d : Duo c s w la lb i j x y ma mb mx my s1 w1) (A : Apart c s w la lb i j x y)
    (p : Mem s1 w1 s2 w2) : Duo c s w la lb i j x y ma mb mx my s2 w2 := by
  obtain ⟨na, nb, k⟩ := d.post.ct
  obtain ⟨n, k⟩ := k.pc
  exact d.paper A (p.postP k d.post.files)
end
end BCRun
