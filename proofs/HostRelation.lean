import HostSpec

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Representation of a specification state by files and process memory. It is
proved to hold after provisioning and to survive every outcome of every
controller command. The marks matter only through Fresh: a handle whose mark is
not the one in both files cannot act, so nothing is required of its memory.
-/

theorem Ref.next_ne (r : Ref) : r.next ≠ r := by
  intro h
  have := congrArg Ref.index h
  simp [Ref.next] at this

theorem Ref.next_inj {q r : Ref} (h : q.next = r.next) : q = r := by
  cases q; cases r
  simp only [Ref.next,Ref.mk.injEq,Nat.add_right_cancel_iff] at h ⊢
  exact h

/-- What the handle copied from its store when it was opened. -/
structure Coherent (h : Handle) (role : Role) (d : Device) : Prop where
  role : h.role = role
  label : h.label = d.label
  depth : h.depth = d.depth
  roundKey : h.roundKey = d.roundKey
  dataKey : h.dataKey = d.dataKey
  startCap : h.startCap = d.startCap
  sessionCap : h.sessionCap = d.sessionCap
  closed : h.closed = d.closed
  locked : h.locked = d.locked
  abandoned : h.abandoned = d.abandoned

/-- The send that a recovery row of the sender describes. -/
def savedSend (x : Nat × Bytes × Bytes) : Nat × Material :=
  (x.1,Spec.cut (xorBytes (slice x.2.1 4 1092) (slice x.2.2 4 1092)))

structure Own (st : State) (w : World) (r : Ref) (role : Role) (d : Device) : Prop where
  role : role = r.role
  saved : r.role = .alice → ∀ x ∈ d.recovery,
    st.sent r = some (savedSend x) ∧ 8 ≤ x.1 ∧ x.1 < 12 ∧ d.outstanding = x.1
  place : ∀ h, d.record = some h → h.place = r.next
  successor : ∀ h t, d.record = some h → w.store r.next = none → w.staged r.next = some (some t) →
    st.ready r.next = some t.dev ∧ t.role = r.role ∧ t.dev.recovery = [] ∧ t.dev.record = none ∧
      t.intent = none

structure Rep (w : World) (st : State) : Prop where
  dev : ∀ r, st.dev r = (w.store r).map (·.dev)
  own : ∀ r s, w.store r = some s → Own st w r s.role s.dev
  cached : ∀ r s, (w.handle r).identity ≠ 0 → Fresh w r s → Coherent (w.handle r) s.role s.dev
  live : ∀ r s, r.role = .alice → (w.handle r).identity ≠ 0 → Fresh w r s →
    ∀ x ∈ (w.handle r).pending, st.sent r = some x
  site : st.site = w.site
  policy : ∀ p, w.policy = some p → st.epoch = p.epoch ∧ st.off = p.revoked
  /-- A handle is opened on an existing store. -/
  opened : ∀ r, (w.handle r).identity ≠ 0 → (w.store r).isSome = true
  /-- A handle that still matches its store has its anchor file. -/
  backed : ∀ r s, (w.handle r).identity ≠ 0 → w.store r = some s →
    s.generation = (w.handle r).generation → s.mark = (w.handle r).mark → (w.anchor r).isSome = true
  /-- An unfinished handoff concerns the next epoch of the same device. -/
  aim : ∀ r s p, w.store r = some s → s.intent = some p → p = r.next

/-- Everything an exception or a lost process can leave behind. -/
def Safe (C : Crypto) (st : State) (w : World) : Prop := ∃ st', Reach C st st' ∧ Rep w st'

theorem Safe.self {C : Crypto} {st : State} {w : World} (h : Rep w st) : Safe C st w := ⟨st,.refl,h⟩

theorem Safe.after {C : Crypto} {st st' : State} {w : World} (r : Reach C st st') (h : Safe C st' w) :
    Safe C st w := by
  obtain ⟨u,a,b⟩ := h
  exact ⟨u,r.trans a,b⟩

/-- Process memory may be lost at any time. -/
theorem Rep.lost {w : World} {st : State} (h : Rep w st) : Rep w.lost st where
  dev := h.dev
  own := fun r s hs => ⟨(h.own r s hs).role,(h.own r s hs).saved,(h.own r s hs).place,(h.own r s hs).successor⟩
  cached := fun _ _ k => absurd rfl k
  live := fun _ _ _ k => absurd rfl k
  site := h.site
  policy := h.policy
  opened := fun _ k => absurd rfl k
  backed := fun _ _ k => absurd rfl k
  aim := h.aim

/-- v has the same contents and the same handles as w, up to marks. -/
structure Same (w v : World) : Prop where
  policy : v.policy = w.policy
  site : v.site = w.site
  ctl : v.ctl = w.ctl
  staged : v.staged = w.staged
  store : ∀ q, (v.store q).map (fun s => (s.role,s.dev)) = (w.store q).map fun s => (s.role,s.dev)
  handle : ∀ q, v.handle q = {w.handle q with mark := (v.handle q).mark}

theorem Same.refl (w : World) : Same w w := ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem Same.trans {u v w : World} (a : Same u v) (b : Same v w) : Same u w where
  policy := b.policy.trans a.policy
  site := b.site.trans a.site
  ctl := b.ctl.trans a.ctl
  staged := b.staged.trans a.staged
  store := fun q => (b.store q).trans (a.store q)
  handle := fun q => by
    have x := a.handle q
    have y := b.handle q
    rw [x] at y
    exact y

theorem Same.dev {w v : World} (h : Same w v) {r : Ref} {s : Store} (hs : w.store r = some s) :
    ∃ t, v.store r = some t ∧ t.dev = s.dev ∧ t.role = s.role := by
  have := h.store r
  rw [hs] at this
  cases hv : v.store r with
  | none => simp [hv] at this
  | some t =>
    simp only [hv,Option.map_some,Option.some.injEq,Prod.mk.injEq] at this
    exact ⟨t,rfl,this.2,this.1⟩

section Moves
variable {w : World} {st : State} {r : Ref} {s : Store}

/-- The store r moves to the contents of t while the specification moves to st'. -/
theorem Rep.move (h : Rep w st) (hs : w.store r = some s) {role : Role} {d : Device} {st' : State}
    (hd : st'.dev = put st.dev r (some d)) (hr : ∀ q, q ≠ r.next → st'.ready q = st.ready q)
    (hsite : st'.site = st.site) (he : st'.epoch = st.epoch) (ho : st'.off = st.off)
    (hsent : ∀ q, q ≠ r → st'.sent q = st.sent q)
    {v : World} {t : Store} (td : t.dev = d) (tr : t.role = role)
    (vs : v.store = put w.store r (some t)) (vg : ∀ q, q ≠ r.next → v.staged q = w.staged q)
    (vp : v.policy = w.policy) (vsite : v.site = w.site)
    (vo : ∀ q, q ≠ r → v.handle q = w.handle q ∧ v.anchor q = w.anchor q)
    (own : Own st' v r role d)
    (va : (v.anchor r).isSome = true) (ai : ∀ p, t.intent = some p → p = r.next)
    (vr : (v.handle r).identity ≠ 0 → Fresh v r t → Coherent (v.handle r) role d ∧
      (r.role = .alice → ∀ x ∈ (v.handle r).pending, st'.sent r = some x)) : Rep v st' where
  dev := by
    intro q
    rw [hd,vs]
    by_cases e : q = r
    · subst e; simp [td]
    · rw [put_other _ _ _ _ e,put_other _ _ _ _ e]; exact h.dev q
  own := by
    intro q u hu
    by_cases e : q = r
    · subst e
      rw [vs,put_same] at hu
      cases hu
      rw [tr,td]; exact own
    · rw [vs,put_other _ _ _ _ e] at hu
      have o := h.own q u hu
      refine ⟨o.role,fun a x hx => ?_,o.place,fun k t' hk hn ht' => ?_⟩
      · rw [hsent q e]; exact o.saved a x hx
      · have ne : q.next ≠ r := by
          intro c; rw [vs,c,put_same] at hn; cases hn
        have nn : q.next ≠ r.next := fun c => e (Ref.next_inj c)
        rw [vs,put_other _ _ _ _ ne] at hn
        rw [vg _ nn] at ht'
        rw [hr _ nn]
        exact o.successor k t' hk hn ht'
  cached := by
    intro q u k f
    by_cases e : q = r
    · subst e
      have : u = t := by
        have := f.here; rw [vs,put_same] at this; exact (Option.some.inj this).symm
      subst this
      rw [tr,td]; exact (vr k f).1
    · obtain ⟨a,b⟩ := vo q e
      rw [a] at k ⊢
      refine h.cached q u k ⟨?_,?_,?_,?_⟩
      · rw [← put_other w.store r q (some t) e,← vs]; exact f.here
      · rw [← a]; exact f.generation
      · rw [← a]; exact f.mark
      · rw [← a,← b]; exact f.anchor
  live := by
    intro q u al k f x hx
    by_cases e : q = r
    · subst e
      have : u = t := by
        have := f.here; rw [vs,put_same] at this; exact (Option.some.inj this).symm
      subst this
      exact (vr k f).2 al x hx
    · obtain ⟨a,b⟩ := vo q e
      rw [a] at k hx
      rw [hsent q e]
      refine h.live q u al k ⟨?_,?_,?_,?_⟩ x hx
      · rw [← put_other w.store r q (some t) e,← vs]; exact f.here
      · rw [← a]; exact f.generation
      · rw [← a]; exact f.mark
      · rw [← a,← b]; exact f.anchor
  site := by rw [hsite,vsite]; exact h.site
  policy := by intro p hp; rw [he,ho]; exact h.policy p (vp ▸ hp)
  opened := by
    intro q k
    rw [vs]
    by_cases e : q = r
    · subst e; simp
    · rw [put_other _ _ _ _ e]
      rw [(vo q e).1] at k
      exact h.opened q k
  backed := by
    intro q u k hu g m
    by_cases e : q = r
    · subst e; exact va
    · obtain ⟨a,b⟩ := vo q e
      rw [vs,put_other _ _ _ _ e] at hu
      rw [a] at k g m
      rw [b]
      exact h.backed q u k hu g m
  aim := by
    intro q u p hu hp
    by_cases e : q = r
    · subst e
      rw [vs,put_same] at hu
      cases hu
      exact ai p hp
    · rw [vs,put_other _ _ _ _ e] at hu
      exact h.aim q u p hu hp

/-- One committed transaction on the store r and its counterpart. -/
structure Moved (C : Crypto) (w : World) (st : State) (r : Ref) (t : Store) (st' : State) : Prop where
  reach : Reach C st st'
  dev : st'.dev = put st.dev r (some t.dev)
  ready : st'.ready = st.ready
  site : st'.site = st.site
  epoch : st'.epoch = st.epoch
  off : st'.off = st.off
  sent : ∀ q, q ≠ r → st'.sent q = st.sent q
  own : Own st' w r t.role t.dev
  coherent : (w.handle r).identity ≠ 0 → Coherent (w.handle r) t.role t.dev
  live : r.role = .alice → (w.handle r).identity ≠ 0 → ∀ x ∈ (w.handle r).pending, st'.sent r = some x
  aim : ∀ p, t.intent = some p → p = r.next

/-- The world in which a method continues after its transaction. -/
structure After (w v : World) (r : Ref) (t : Store) : Prop where
  policy : v.policy = w.policy
  site : v.site = w.site
  ctl : v.ctl = w.ctl
  staged : v.staged = w.staged
  store : ∃ m, v.store = put w.store r (some {t with mark := m})
  handle : ∃ m, v.handle = put w.handle r {w.handle r with mark := m}

theorem own_world {st' : State} {v : World} {role : Role} {d : Device} (o : Own st' w r role d)
    (a : v.store r.next = w.store r.next) (b : v.staged = w.staged) : Own st' v r role d :=
  ⟨o.role,o.saved,o.place,fun h t hh hn ht => o.successor h t hh (a ▸ hn) (b ▸ ht)⟩

theorem Moved.rep {C : Crypto} {t : Store} {st' : State} (h : Rep w st) (fr : Fresh w r s)
    (m : Moved C w st r t st') :
    Rep (commit1 w r t) st' ∧ Rep (commit2 w r t) st' ∧ Rep (commit3 w r t) st' := by
  have nx : ∀ u, put w.store r u r.next = w.store r.next := fun u => put_other _ _ _ _ (Ref.next_ne r)
  have other : ∀ (β : Type) (f : Ref → β) (u : β) q, q ≠ r → put f r u q = f q :=
    fun _ f u q e => put_other f r q u e
  refine ⟨?_,?_,?_⟩
  · refine h.move fr.here m.dev (fun q _ => by rw [m.ready]) m.site m.epoch m.off m.sent
      (t := {t with mark := (w.handle r).mark + 1}) rfl rfl rfl (fun _ _ => rfl) rfl rfl
      (fun _ _ => ⟨rfl,rfl⟩) (own_world m.own (nx _) rfl) (by simp [commit1,fr.anchor]) m.aim ?_
    intro _ f
    have := f.mark
    simp [commit1] at this
  · refine h.move fr.here m.dev (fun q _ => by rw [m.ready]) m.site m.epoch m.off m.sent
      (t := {t with mark := (w.handle r).mark + 1}) rfl rfl rfl (fun _ _ => rfl) rfl rfl
      (fun q e => ⟨other _ _ _ q e,rfl⟩) (own_world m.own (nx _) rfl)
      (by simp [commit2,commit1,fr.anchor]) m.aim ?_
    intro _ f
    have := f.anchor
    simp [commit2,commit1,fr.anchor] at this
  · refine h.move fr.here m.dev (fun q _ => by rw [m.ready]) m.site m.epoch m.off m.sent
      (t := {t with mark := (w.handle r).mark + 1}) rfl rfl rfl (fun _ _ => rfl) rfl rfl
      (fun q e => ⟨other _ _ _ q e,other _ _ _ q e⟩) (own_world m.own (nx _) rfl)
      (by simp [commit3]) m.aim ?_
    intro k _
    have hh : (commit3 w r t).handle r = {w.handle r with mark := (w.handle r).mark + 1} := by
      simp [commit3,commit2]
    rw [hh] at k ⊢
    have c := m.coherent k
    exact ⟨⟨c.role,c.label,c.depth,c.roundKey,c.dataKey,c.startCap,c.sessionCap,c.closed,c.locked,c.abandoned⟩,
      fun a => m.live a k⟩

/-- Contents that did not change keep the old world. -/
theorem Moved.still {C : Crypto} {st' : State} (h : Rep w st) (fr : Fresh w r s)
    (m : Moved C w st r s st') : Rep w st' := by
  refine h.move fr.here m.dev (fun q _ => by rw [m.ready]) m.site m.epoch m.off m.sent
    (t := s) rfl rfl (by rw [← fr.here]; simp) (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl,rfl⟩) m.own (by simp [fr.anchor]) m.aim ?_
  exact fun k _ => ⟨m.coherent k,fun a => m.live a k⟩

/-- The rule for a device method that is one transaction. -/
theorem sat_moveE {C : Crypto} {α : Type} {body : M α} {Q : α → World → Prop} {E : World → Prop}
    (h : Rep w st) (loc : Local r body) (x : E w)
    (run : ∀ s, Fresh w r s → Sat body w (fun a v => ∀ t, v.store r = some t →
      ∃ st', Moved C w st r t st' ∧ (∀ v, Rep v st' → v.policy = w.policy → E v) ∧
        ∀ v, After w v r t → Rep v st' → Q a v) Any) :
    Sat (Endpoint.step r body) w Q E := by
  refine sat_endpoint loc x fun s fr => (run s fr).mono ?_ fun _ h => h
  intro a v k t ht
  obtain ⟨st',m,e,q⟩ := k t ht
  obtain ⟨r1,r2,r3⟩ := m.rep h fr
  refine ⟨?_,e _ r1 rfl,e _ r2 rfl,e _ r3.lost rfl,?_⟩
  · rintro rfl
    refine q w ⟨rfl,rfl,rfl,rfl,⟨t.mark,?_⟩,⟨(w.handle r).mark,by simp⟩⟩ (m.still h fr)
    show w.store = put w.store r (some t)
    rw [← fr.here]; simp
  · exact q _ ⟨rfl,rfl,rfl,rfl,⟨_,rfl⟩,⟨_,rfl⟩⟩ r3

theorem sat_move {C : Crypto} {α : Type} {body : M α} {Q : α → World → Prop} (h : Rep w st)
    (loc : Local r body)
    (run : ∀ s, Fresh w r s → Sat body w (fun a v => ∀ t, v.store r = some t →
      ∃ st', Moved C w st r t st' ∧ ∀ v, After w v r t → Rep v st' → Q a v) Any) :
    Sat (Endpoint.step r body) w Q (Safe C st) :=
  sat_moveE (C := C) h loc (Safe.self h) fun s fr => (run s fr).mono (fun _ _ k t ht =>
    (k t ht).elim fun st' m => ⟨st',m.1,fun _ a _ => ⟨st',m.1.reach,a⟩,m.2⟩) fun _ h => h

theorem moved_still (C : Crypto) (h : Rep w st) (fr : Fresh w r s) : Moved C w st r s st where
  reach := .refl
  dev := by
    have : st.dev r = some s.dev := by rw [h.dev,fr.here]; rfl
    rw [← this]; simp
  ready := rfl
  site := rfl
  epoch := rfl
  off := rfl
  sent := fun _ _ => rfl
  own := h.own r s fr.here
  coherent := fun k => h.cached r s k fr
  live := fun a k => h.live r s a k fr
  aim := fun p => h.aim r s p fr.here

theorem After.same {v : World} {t : Store} (h : After w v r t) (hs : w.store r = some s)
    (d : t.dev = s.dev) (ro : t.role = s.role) : Same w v where
  policy := h.policy
  site := h.site
  ctl := h.ctl
  staged := h.staged
  store := by
    obtain ⟨m,e⟩ := h.store
    intro q
    rw [e]
    by_cases k : q = r
    · subst k; simp [hs,d,ro]
    · rw [put_other _ _ _ _ k]
  handle := by
    obtain ⟨m,e⟩ := h.handle
    intro q
    rw [e]
    by_cases k : q = r
    · subst k; simp
    · rw [put_other _ _ _ _ k]

/-- A transaction that only reads. -/
theorem sat_queryE {C : Crypto} {α : Type} {body : M α} {Q : α → World → Prop} {E : World → Prop}
    (h : Rep w st) (loc : Local r body) (P : α → Device → Prop)
    (e : ∀ v, Rep v st → v.policy = w.policy → E v)
    (run : ∀ s, Fresh w r s → Sat body w (fun a v => v = w ∧ P a s.dev) Any)
    (k : ∀ a v s, Fresh w r s → Same w v → Rep v st → P a s.dev → Q a v) :
    Sat (Endpoint.step r body) w Q E := by
  refine sat_moveE (C := C) h loc (e _ h rfl) fun s fr => (run s fr).mono ?_ fun _ h => h
  rintro a v ⟨rfl,p⟩ t ht
  cases fr.here.symm.trans ht
  exact ⟨st,moved_still C h fr,e,fun v af rp => k a v s fr (af.same fr.here rfl rfl) rp p⟩

theorem sat_query {C : Crypto} {α : Type} {body : M α} {Q : α → World → Prop} (h : Rep w st)
    (loc : Local r body) (P : α → Device → Prop)
    (run : ∀ s, Fresh w r s → Sat body w (fun a v => v = w ∧ P a s.dev) Any)
    (k : ∀ a v s, Fresh w r s → Same w v → Rep v st → P a s.dev → Q a v) :
    Sat (Endpoint.step r body) w Q (Safe C st) :=
  sat_queryE (C := C) h loc P (fun _ a _ => Safe.self a) run k

end Moves

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
