import HostTake

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Opening a store: the handle is filled inside the transaction that advances
the mark and the generation, and an unresolved control send is loaded again. -/

variable {C : Crypto} {w : World} {st : State} {r : Ref} {s : Store}

/-- A handle with another generation than its store cannot act. -/
theorem Rep.unready (h : Rep w st) (k : Handle)
    (bad : k.identity ≠ 0 → ∃ s, w.store r = some s ∧ s.generation ≠ k.generation) :
    Rep {w with handle := put w.handle r k} st where
  dev := h.dev
  own := fun q s hs => ⟨(h.own q s hs).role,(h.own q s hs).saved,(h.own q s hs).place,(h.own q s hs).successor⟩
  cached := by
    intro q u i f
    by_cases e : q = r
    · subst e
      have g := f.generation
      simp only [put_same] at i g
      obtain ⟨s,hs,ne⟩ := bad i
      cases hs.symm.trans f.here
      exact absurd g ne
    · have a := f.generation; have b := f.mark; have c := f.anchor
      simp only [put_other _ _ _ _ e] at i a b c ⊢
      exact h.cached q u i ⟨f.here,a,b,c⟩
  live := by
    intro q u al i f x hx
    by_cases e : q = r
    · subst e
      have g := f.generation
      simp only [put_same] at i g
      obtain ⟨s,hs,ne⟩ := bad i
      cases hs.symm.trans f.here
      exact absurd g ne
    · have a := f.generation; have b := f.mark; have c := f.anchor
      simp only [put_other _ _ _ _ e] at i hx a b c
      exact h.live q u al i ⟨f.here,a,b,c⟩ x hx
  site := h.site
  policy := h.policy
  opened := by
    intro q i
    by_cases e : q = r
    · subst e
      simp only [put_same] at i
      obtain ⟨s,hs,_⟩ := bad i
      show (w.store q).isSome = true
      rw [hs]; rfl
    · simp only [put_other _ _ _ _ e] at i; exact h.opened q i
  backed := by
    intro q u i hu g m
    by_cases e : q = r
    · subst e
      simp only [put_same] at i g
      obtain ⟨s,hs,ne⟩ := bad i
      cases hs.symm.trans hu
      exact absurd g ne
    · simp only [put_other _ _ _ _ e] at i g m; exact h.backed q u i hu g m
  aim := h.aim

theorem Rep.closed (h : Rep w st) (r : Ref) : Rep {w with handle := put w.handle r .blank} st :=
  h.unready _ fun i => absurd rfl i

/-- Everything outside the devices, and the other handles, stay. -/
structure Opens (w v : World) (r : Ref) : Prop where
  policy : v.policy = w.policy
  site : v.site = w.site
  ctl : v.ctl = w.ctl
  others : ∀ q, q ≠ r → (v.handle q).identity = (w.handle q).identity

theorem closeHandle_sat (h : Rep w st) {Q : Unit → World → Prop} {E : World → Prop}
    (k : Rep {w with handle := put w.handle r .blank} st →
      Q () {w with handle := put w.handle r .blank}) : Sat (closeHandle r) w Q E :=
  sat_setAttr _ _ (k (h.closed r))

/-- What the handle holds while its store is being read. -/
def filled (s : Store) (k : Handle) (p : List (Nat × Material)) : Handle :=
  {k with role := s.role, generation := s.generation + 1, roundKey := s.dev.roundKey,
          dataKey := s.dev.dataKey, label := s.dev.label, startCap := s.dev.startCap,
          sessionCap := s.dev.sessionCap, identity := s.identity, closed := s.dev.closed,
          locked := s.dev.locked, abandoned := s.dev.abandoned, depth := s.dev.depth, pending := p}

theorem reload_sat (w : World) (i : Nat) (row : Nat × Bytes × Bytes) {Q : Unit → World → Prop}
    {E : World → Prop} (x : E w) (k : (w.handle r).pending = [] →
      Q () {w with handle := put w.handle r {w.handle r with pending := [savedSend row]}}) :
    Sat (Endpoint.reload r i row) w Q E := by
  unfold Endpoint.reload
  refine sat_bind (sat_attr _ _ ?_)
  dsimp only
  refine sat_ite (fun _ => sat_bind (sat_raise x)) fun ok => ?_
  have pe : (w.handle r).pending = [] := by
    have := (not_or.mp (not_or.mp (not_or.mp ok).2).2).2
    simpa using this
  refine sat_bind (sat_xorB _ _ (fun _ => ?_) x)
  unfold fromRaw
  refine sat_bind (sat_ite (fun _ => sat_raise x) fun _ => sat_pure _ ?_)
  refine sat_setAttr _ _ ?_
  have := k pe
  rw [pe]
  exact this

/-- w with the handle of r replaced. -/
def holding (w : World) (r : Ref) (k : Handle) : World := {w with handle := put w.handle r k}

theorem sat_setOn {Q : Unit → World → Prop} {E : World → Prop} (k : Handle) (f : Handle → Handle)
    (h : Q () (holding w r (f k))) : Sat (setAttr r f) (holding w r k) Q E := by
  refine sat_setAttr _ _ ?_
  have : ({holding w r k with handle := put (holding w r k).handle r (f ((holding w r k).handle r))} :
      World) = holding w r (f k) := by simp [holding]
  rw [this]; exact h

theorem endpoint_open (h : Rep w st) (minimum : Nat) {Q : Unit → World → Prop}
    (k : ∀ v, Rep v st → Opens w v r → Q () v) :
    Sat (Endpoint.open r minimum) w Q (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Endpoint.open
  refine sat_bind (sat_mayRefuse ?_ E)
  refine sat_bind (sat_setAttr _ _ ?_)
  have h1 : Rep {w with handle := put w.handle r {w.handle r with pending := []}} st :=
    h.pending r [] fun _ _ hx => by cases hx
  have o1 : Opens w {w with handle := put w.handle r {w.handle r with pending := []}} r :=
    ⟨rfl,rfl,rfl,fun q e => by simp [put_other _ _ _ _ e]⟩
  have pu : (({w with handle := put w.handle r {w.handle r with pending := []}} : World).handle r).pending
      = [] := by simp
  generalize ({w with handle := put w.handle r {w.handle r with pending := []}} : World) = u at h1 o1 pu
  have hand : ∀ x, Safe C st x → Safe C st x ∧ Sat (do let _ ← closeHandle r; pure ()) x
      (fun _ => Safe C st) (Safe C st) := by
    rintro x ⟨s1,a,b⟩
    exact ⟨⟨s1,a,b⟩,sat_bind (closeHandle_sat b fun c => sat_pure _ ⟨s1,a,c⟩)⟩
  refine sat_cleanup _ _ (Sat.mono (F := Safe C st) ?_ (fun _ _ h => h) hand)
  have E1 := Safe.self (C := C) h1
  refine sat_bind (sat_mayRefuse ?_ E1)
  refine sat_bind (sat_transaction _ _ ?_ E1)
  have E0 : Safe C st ((Part.store r).restore u u) := by simpa [Part.restore] using E1
  refine sat_bind (sat_row _ (fun s hs => ?_) E0)
  -- From here on the handle has the next generation.
  have bad : ∀ key : Handle, key.generation = s.generation + 1 → Rep (holding u r key) st :=
    fun key e => h1.unready key fun _ => ⟨s,hs,by rw [e]; omega⟩
  have Eb : ∀ key : Handle, key.generation = s.generation + 1 → ∀ x,
      Safe C st ((Part.store r).restore u {holding u r key with store := put u.store r x}) := by
    intro key e x
    have : (Part.store r).restore u {holding u r key with store := put u.store r x} = holding u r key := by
      simp [Part.restore,holding]
    rw [this]; exact Safe.self (bad key e)
  have Ec : ∀ key : Handle, key.generation = s.generation + 1 →
      Safe C st ((Part.store r).restore u (holding u r key)) := by
    intro key e
    have := Eb key e (u.store r)
    have same : ({holding u r key with store := put u.store r (u.store r)} : World) = holding u r key := by
      simp [holding]
    rwa [same] at this
  have hsh : ∀ key, (holding u r key).store r = some s := fun _ => hs
  refine sat_bind (sat_mayRefuse ?_ E0)
  refine sat_bind (sat_setAttr _ _ ?_)
  show Sat _ (holding u r _) _ _
  refine sat_bind (sat_row _ (fun s' hs' => ?_) (Ec _ rfl))
  cases hs.symm.trans hs'
  refine sat_bind (sat_setOn _ _ ?_)
  refine sat_bind (sat_mayRefuse ?_ (Ec _ rfl))
  dsimp only
  refine sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse ?_ (Ec _ rfl)))
    (Ec _ rfl))) (Ec _ rfl))
  refine sat_bind (sat_setOn _ _ ?_)
  refine sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse ?_ (Ec _ rfl))) (Ec _ rfl))
  refine sat_bind (sat_attr _ _ ?_)
  let K : List (Nat × Material) → Handle := filled s (u.handle r)
  refine sat_bind (Sat.mono (P := fun _ v => ∃ p, v = holding u r (K p) ∧
      (r.role = .alice → ∀ y ∈ p, ∃ x ∈ s.dev.recovery, y = savedSend x))
    (F := fun v => Safe C st ((Part.store r).restore u v)) ?_ ?_ fun _ h => h)
  · have K0 : ∀ X : Handle, X = K [] → ∀ {α : Type} (m : M α) (Q : α → World → Prop) (E : World → Prop),
        Sat m (holding u r (K [])) Q E → Sat m (holding u r X) Q E := by
      rintro X rfl _ m Q E k; exact k
    refine K0 _ (by simp only [K,filled,pu]) _ _ _ ?_
    refine sat_ite (fun _ => ?_) fun no => sat_pure _ ⟨[],rfl,fun _ y hy => by cases hy⟩
    refine sat_bind (sat_ask _ _ (fun s' hs' => ?_) (Ec _ rfl))
    cases hs.symm.trans hs'
    refine sat_bind (sat_each _ (fun xs _ v => (∀ x ∈ xs, x ∈ s.dev.recovery) ∧
      ∃ p, v = holding u r (K p) ∧ ∀ y ∈ p, ∃ x ∈ s.dev.recovery, y = savedSend x) _ _
      ⟨fun _ h => h,[],rfl,fun y hy => by cases hy⟩ ?_ ?_)
    · rintro x xs _ v ⟨all,p,rfl,hp⟩
      refine reload_sat _ _ _ (Ec _ rfl) fun _ => ⟨fun y hy => all y (by simp [hy]),[savedSend x],?_,?_⟩
      · simp [holding,K,filled]
      · intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        exact ⟨x,all x (by simp),hy⟩
    · rintro _ v ⟨_,p,rfl,hp⟩
      exact sat_pure _ ⟨p,rfl,fun _ => hp⟩
  rintro _ v ⟨p,rfl,hp⟩
  refine sat_ite (fun _ => sat_bind (sat_raise (Ec _ rfl))) fun _ => ?_
  unfold Endpoint.anchored readMark
  refine sat_bind (sat_find _ (fun n hn => ?_) (Ec _ rfl))
  refine sat_ite (fun _ => sat_raise (Ec _ rfl)) fun same => ?_
  have same : n = s.mark := by simpa using same
  refine sat_ite (fun _ => sat_raise (Ec _ rfl)) fun _ => ?_
  refine sat_bind (sat_setOn _ _ ?_)
  refine sat_bind (sat_attr _ _ ?_)
  let K2 : Handle := {K p with mark := s.mark + 1}
  have hk2 : (holding u r K2).handle r = K2 := by simp [holding]
  show Sat _ (holding u r K2) _ _
  unfold Sql.setMark Sql.setGeneration
  refine sat_bind (sat_exec _ _ (fun s' _ t hs' e => ?_) (Ec _ rfl))
  cases hs.symm.trans hs'
  cases e
  refine sat_bind (sat_attr _ _ ?_)
  refine sat_bind (sat_exec _ _ (fun s' _ t hs' e => ?_) (Eb _ rfl _))
  simp only [put_same,Option.some.injEq] at hs'
  subst hs'
  cases e
  rw [hk2]
  let t : Store := {s with mark := s.mark + 1, generation := s.generation + 1}
  let v0 : World := {holding u r K2 with store := put u.store r (some t)}
  refine sat_pure _ ?_
  have wv : ({holding u r K2 with store := put (put (holding u r K2).store r
      (some {s with mark := K2.mark})) r (some {s with mark := K2.mark, generation := K2.generation})} :
      World) = v0 := by simp [v0,holding,K2,K,filled,t]
  rw [wv]
  have anchor0 : u.anchor r = some (s.identity,s.mark) := by
    have hi : ((holding u r (K p)).handle r).identity = s.identity := by simp [holding,K,filled]
    have ha : (holding u r (K p)).anchor r = u.anchor r := rfl
    rw [ha,hi] at hn
    cases hu : u.anchor r with
    | none => simp [hu] at hn
    | some q =>
      obtain ⟨i,m⟩ := q
      simp only [hu] at hn
      split at hn
      · next e => cases hn; rw [e,same]
      · cases hn
  have own1 := h1.own r s hs
  have co : Coherent K2 s.role s.dev := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have devs : st.dev = put st.dev r (some s.dev) := by
    have : st.dev r = some s.dev := by rw [h1.dev,hs]; rfl
    rw [← this]; simp
  have rep0 : Rep v0 st := by
    refine h1.move hs devs (fun _ _ => rfl) rfl rfl rfl (fun _ _ => rfl) (t := t) rfl rfl rfl
      (fun _ _ => rfl) rfl rfl (fun q e => ⟨by simp [v0,holding,put_other _ _ _ _ e],rfl⟩)
      (own_world own1 (put_other _ _ _ _ (Ref.next_ne r)) rfl) (by simp [v0,holding,anchor0])
      (fun p => h1.aim r s p hs) ?_
    intro _ f
    have a := f.anchor
    have b : (v0.handle r) = K2 := hk2
    have c : v0.anchor r = some (s.identity,s.mark) := anchor0
    rw [b,c] at a
    simp [K2] at a
  have undo : Safe C st ((Part.store r).restore u v0) := by
    have : (Part.store r).restore u v0 = holding u r K2 := by simp [Part.restore,v0,holding]
    rw [this]; exact Safe.self (bad _ rfl)
  refine ⟨?_,Safe.self rep0,undo⟩
  let v1 : World := {v0 with anchor := put v0.anchor r (some (K2.identity,K2.mark))}
  have rep1 : Rep v1 st := by
    refine h1.move hs devs (fun _ _ => rfl) rfl rfl rfl (fun _ _ => rfl) (t := t) rfl rfl rfl
      (fun _ _ => rfl) rfl rfl (fun q e => ⟨by simp [v1,v0,holding,put_other _ _ _ _ e],
        by simp [v1,v0,holding,put_other _ _ _ _ e]⟩)
      (own_world own1 (put_other _ _ _ _ (Ref.next_ne r)) rfl) (by simp [v1])
      (fun p => h1.aim r s p hs) ?_
    intro _ _
    have b : (v1.handle r) = K2 := hk2
    rw [b]
    refine ⟨co,fun al x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := hp al x hx
    exact (own1.saved al y hy).1
  unfold Endpoint.writeAnchor
  have write : ({v0 with anchor := put v0.anchor r (some ((v0.handle r).identity,(v0.handle r).mark))} :
      World) = v1 := by
    have b : (v0.handle r) = K2 := hk2
    rw [b]
  refine sat_bind (sat_bind (sat_replace _ ?_ (Safe.self rep0)
    (by rw [write]; exact Safe.self rep1.lost)))
  rw [write]
  refine sat_pure _ (sat_bind (sweep_sat rep1 fun v rv ov => sat_pure _ (k v rv ?_)))
  refine ⟨ov.policy.trans o1.policy,ov.site.trans o1.site,ov.ctl.trans o1.ctl,fun q e => ?_⟩
  rw [ov.identity]
  have : (v1.handle q) = u.handle q := by simp [v1,v0,holding,put_other _ _ _ _ e]
  rw [this]
  exact o1.others q e

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
