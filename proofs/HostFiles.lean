import HostRelease

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Successor files: staging, moving into place and sweeping after a failure. -/

variable {C : Crypto} {w : World} {st : State} {r : Ref} {s : Store}

/-- Other anchors and staging files, the same stores and memory. -/
theorem Rep.files (h : Rep w st) {v : World} (vs : v.store = w.store) (vh : v.handle = w.handle)
    (vp : v.policy = w.policy) (vsite : v.site = w.site)
    (va : ∀ r, (w.anchor r).isSome = true → v.anchor r = w.anchor r)
    (vg : ∀ r s k, w.store r = some s → s.dev.record = some k → w.store r.next = none →
      v.staged r.next = w.staged r.next) : Rep v st := by
  have fr : ∀ r s, (v.handle r).identity ≠ 0 → Fresh v r s → Fresh w r s := by
    intro r s k f
    have a := f.here; have b := f.generation; have c := f.mark; have d := f.anchor
    rw [vs] at a
    rw [vh] at k b c d
    refine ⟨a,b,c,?_⟩
    rw [← va r (h.backed r s k a b c)]; exact d
  exact {
    dev := fun r => by rw [vs]; exact h.dev r
    own := fun r s hs => by
      rw [vs] at hs
      have o := h.own r s hs
      refine ⟨o.role,o.saved,o.place,fun k t hk hn ht => ?_⟩
      rw [vs] at hn
      rw [vg r s k hs hk hn] at ht
      exact o.successor k t hk hn ht
    cached := fun r s k f => by
      have g := fr r s k f
      rw [vh] at k ⊢; exact h.cached r s k g
    live := fun r s a k f x hx => by
      have g := fr r s k f
      rw [vh] at k hx; exact h.live r s a k g x hx
    site := h.site.trans vsite.symm
    policy := fun p hp => h.policy p (vp ▸ hp)
    opened := fun r k => by rw [vh] at k; rw [vs]; exact h.opened r k
    backed := fun r s k hs g m => by
      rw [vh] at k g m
      rw [vs] at hs
      have := h.backed r s k hs g m
      rw [va r this]; exact this
    aim := fun r s p hs => h.aim r s p (vs ▸ hs) }

/-- The successor file appears under its final name. -/
theorem Rep.adopt (h : Rep w st) {k : Handover} {t : Store} (hs : w.store r = some s)
    (hk : s.dev.record = some k) (none_ : w.store r.next = none)
    (ht : w.staged r.next = some (some t)) :
    Rep {w with store := put w.store r.next (some t)} (st.withDev r.next t.dev) := by
  obtain ⟨_,ro,rows,re,it⟩ := (h.own r s hs).successor k t hk none_ ht
  have zero : (w.handle r.next).identity = 0 := by
    by_cases z : (w.handle r.next).identity = 0
    · exact z
    · have := h.opened _ z; rw [none_] at this; cases this
  exact {
    dev := fun q => by
      by_cases e : q = r.next
      · subst e; simp [State.withDev]
      · simp only [State.withDev,put_other _ _ _ _ e]; exact h.dev q
    own := fun q u hu => by
      by_cases e : q = r.next
      · subst e
        simp only [put_same,Option.some.injEq] at hu
        subst hu
        refine ⟨ro,fun _ x hx => ?_,fun c hc => ?_,fun c _ hc => ?_⟩
        · rw [rows] at hx; cases hx
        · rw [re] at hc; cases hc
        · rw [re] at hc; cases hc
      · simp only [put_other _ _ _ _ e] at hu
        have o := h.own q u hu
        refine ⟨o.role,o.saved,o.place,fun c t' hc hn ht' => ?_⟩
        have ne : q.next ≠ r.next := by
          intro x
          simp only [x,put_same] at hn
          cases hn
        simp only [put_other _ _ _ _ ne] at hn
        exact o.successor c t' hc hn ht'
    cached := fun q u i f => by
      by_cases e : q = r.next
      · subst e; exact absurd zero i
      · have a := f.here
        simp only [put_other _ _ _ _ e] at a
        exact h.cached q u i ⟨a,f.generation,f.mark,f.anchor⟩
    live := fun q u al i f x hx => by
      by_cases e : q = r.next
      · subst e; exact absurd zero i
      · have a := f.here
        simp only [put_other _ _ _ _ e] at a
        exact h.live q u al i ⟨a,f.generation,f.mark,f.anchor⟩ x hx
    site := h.site
    policy := h.policy
    opened := fun q i => by
      by_cases e : q = r.next
      · subst e; exact absurd zero i
      · simp only [put_other _ _ _ _ e]; exact h.opened q i
    backed := fun q u i hu g m => by
      by_cases e : q = r.next
      · subst e; exact absurd zero i
      · simp only [put_other _ _ _ _ e] at hu; exact h.backed q u i hu g m
    aim := fun q u p hu hp => by
      by_cases e : q = r.next
      · subst e
        simp only [put_same,Option.some.injEq] at hu
        subst hu
        rw [it] at hp; cases hp
      · simp only [put_other _ _ _ _ e] at hu; exact h.aim q u p hu hp }

/-- What file operations for the successor of r leave alone. -/
structure Beside (C : Crypto) (w : World) (st : State) (r : Ref) (v : World) (st' : State) : Prop where
  reach : Reach C st st'
  rep : Rep v st'
  epoch : st'.epoch = st.epoch
  off : st'.off = st.off
  dev : ∀ q, q ≠ r.next → st'.dev q = st.dev q
  sent : st'.sent = st.sent
  ready : st'.ready = st.ready
  store : ∀ q, q ≠ r.next → v.store q = w.store q
  handle : v.handle = w.handle
  out : Out w v

theorem Beside.refl (h : Rep w st) : Beside C w st r w st :=
  ⟨.refl,h,rfl,rfl,fun _ _ => rfl,rfl,rfl,fun _ _ => rfl,rfl,Out.refl w⟩

theorem moveStaged_sat (h : Rep w st) (on : st.off = false) (hs : w.store r = some s) {k : Handover}
    (hk : s.dev.record = some k) (cur : r = st.alice ∨ r = st.bob) :
    Sat (moveStaged r.next) w (fun _ v => ∃ st', Beside C w st r v st') (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold moveStaged
  refine sat_bind (sat_look _ ?_ E)
  dsimp only
  have anchorPart : ∀ (K : M Unit) (Q : Unit → World → Prop), (∀ v, Rep v st → v.store = w.store →
      v.staged = w.staged → v.handle = w.handle → Out w v → Sat K v Q (Safe C st)) →
      Sat (if (w.stagedAnchor r.next).isSome = true then
          if (w.anchor r.next).isNone = true then do
            let _ ← durable fun w' => {w' with anchor := put w'.anchor r.next (w.stagedAnchor r.next)}
            let _ ← durable fun w' => {w' with stagedAnchor := put w'.stagedAnchor r.next none}
            K
          else do
            let _ ← mayRefuse
            let _ ← durable fun w' => {w' with stagedAnchor := put w'.stagedAnchor r.next none}
            K
        else K) w Q (Safe C st) := by
    intro K Q q
    refine sat_ite (fun _ => ?_) fun _ => q w h rfl rfl rfl (Out.refl w)
    have fin : ∀ v, Rep v st → v.store = w.store → v.staged = w.staged → v.handle = w.handle →
        Out w v → Sat (do
          let _ ← durable fun w' => {w' with stagedAnchor := put w'.stagedAnchor r.next none}
          K) v Q (Safe C st) := by
      intro v rv e1 e2 e3 o
      have rv' : Rep {v with stagedAnchor := put v.stagedAnchor r.next none} st :=
        rv.files rfl rfl rfl rfl (fun _ _ => rfl) fun _ _ _ _ _ _ => rfl
      exact sat_bind (sat_durable _ (q _ rv' e1 e2 e3 (o.trans ⟨rfl,rfl,rfl,fun _ => rfl⟩))
        (Safe.self rv) (Safe.self rv'))
    refine sat_ite (fun z => ?_) fun _ => ?_
    · have rv : Rep {w with anchor := put w.anchor r.next (w.stagedAnchor r.next)} st := by
        refine h.files rfl rfl rfl rfl (fun q hq => ?_) fun _ _ _ _ _ _ => rfl
        by_cases e : q = r.next
        · subst e
          cases ha : w.anchor r.next <;> simp [ha] at z hq
        · exact put_other _ _ _ _ e
      exact sat_bind (sat_durable _ (fin _ rv rfl rfl rfl ⟨rfl,rfl,rfl,fun _ => rfl⟩) E (Safe.self rv))
    · exact sat_bind (sat_mayRefuse (fin w h rfl rfl rfl (Out.refl w)) E)
  refine anchorPart _ _ fun v rv e1 e2 e3 o => ?_
  have Ev := Safe.self (C := C) rv
  refine sat_bind (sat_look _ ?_ Ev)
  dsimp only
  have hv : v.store r = some s := by rw [e1]; exact hs
  refine sat_ite (fun _ => sat_bind (sat_raise Ev)) fun full => ?_
  refine sat_ite (fun some_ => ?_) fun _ => sat_pure _ ⟨st,.refl,rv,rfl,rfl,fun _ _ => rfl,rfl,rfl,
    fun _ _ => by rw [e1],e3,o⟩
  obtain ⟨t,ht⟩ : ∃ t, v.staged r.next = some (some t) := by
    cases hg : v.staged r.next with
    | none => rw [hg] at some_; cases some_
    | some x =>
      cases x with
      | none => exact absurd hg full
      | some t => exact ⟨t,rfl⟩
  have dropped : ∀ (u : World) (st' : State), Rep u st' → (u.store r.next).isSome = true →
      Rep {u with staged := put u.staged r.next none} st' := by
    intro u st' ru so
    refine ru.files rfl rfl rfl rfl (fun _ _ => rfl) fun q a k ha hk hn => ?_
    by_cases e : q.next = r.next
    · rw [e] at hn; rw [hn] at so; cases so
    · exact put_other _ _ _ _ e
  refine sat_ite (fun z => ?_) fun z => ?_
  · have none_ : v.store r.next = none := by
      cases hn : v.store r.next <;> simp [hn] at z ⊢
    have ra := rv.adopt hv hk none_ ht
    have dn : st.dev r.next = none := by rw [rv.dev,none_]; rfl
    have rdy := ((rv.own r s hv).successor k t hk none_ ht).1
    have step : Step C st (st.withDev r.next t.dev) := Step.adopt on rdy dn (by
      rcases cur with e|e
      · exact .inl (by rw [e])
      · exact .inr (by rw [e]))
    rw [ht]
    refine sat_bind (sat_durable _ ?_ Ev ⟨_,Reach.one step,ra⟩)
    have rb := dropped _ _ ra (by simp)
    refine sat_durable _ ⟨_,Reach.one step,rb,rfl,rfl,fun q e => ?_,rfl,rfl,fun q e => ?_,e3,
      o.trans ⟨rfl,rfl,rfl,fun _ => rfl⟩⟩ ⟨_,Reach.one step,ra⟩ ⟨_,Reach.one step,rb⟩
    · simp [State.withDev,put_other _ _ _ _ e]
    · simp only [Option.getD_some,put_other _ _ _ _ e,e1]
  · refine sat_bind (sat_mayRefuse ?_ Ev)
    have so : (v.store r.next).isSome = true := by
      cases hn : v.store r.next <;> simp [hn] at z ⊢
    have rb := dropped _ _ rv so
    exact sat_durable _ ⟨st,.refl,rb,rfl,rfl,fun _ _ => rfl,rfl,rfl,fun _ _ => by rw [← e1],e3,
      o.trans ⟨rfl,rfl,rfl,fun _ => rfl⟩⟩ Ev (Safe.self rb)

/-- _finish: the recorded successor stands in its place, or a new pair is needed. -/
theorem finish_files (h : Rep w st) (on : st.off = false) (hs : w.store r = some s) {k : Handover}
    (hk : s.dev.record = some k) (cur : r = st.alice ∨ r = st.bob) :
    Sat (Endpoint.finish r k) w (fun x v => (x = .handedOut → k.issuer = true) ∧
      (x = .taken → k.issuer = false) ∧ ∃ st', Beside C w st r v st') (Safe C st) := by
  unfold Endpoint.finish
  have pl : k.place = r.next := (h.own r s hs).place k hk
  dsimp only
  rw [pl]
  refine sat_bind ((moveStaged_sat h on hs hk cur).mono ?_ fun _ h => h)
  rintro _ v ⟨st',b⟩
  have E : Safe C st v := ⟨st',b.reach,b.rep⟩
  refine sat_bind (sat_look _ ?_ E)
  refine sat_ite (fun _ => sat_pure _ ⟨by simp,by simp,st',b⟩) fun _ => ?_
  refine sat_bind (sat_find _ (fun _ _ => ?_) E)
  refine sat_bind (sat_attr _ _ ?_)
  refine sat_ite (fun _ => sat_bind (sat_raise E)) fun _ => ?_
  refine sat_ite (fun _ => sat_pure _ ⟨by simp,by simp,st',b⟩) fun _ => ?_
  refine sat_pure _ ⟨fun e => ?_,fun e => ?_,st',b⟩ <;> cases hi : k.issuer <;> simp [hi] at e ⊢

/-- A reading transaction, with facts about the whole store row. -/
theorem sat_reading {α : Type} {body : M α} {Q : α → World → Prop} (h : Rep w st)
    (loc : Local r body) (P : α → Store → Prop)
    (run : ∀ s, Fresh w r s → Sat body w (fun a v => v = w ∧ P a s) Any)
    (k : ∀ a v s, Fresh w r s → Same w v → Rep v st → P a s → Q a v) :
    Sat (Endpoint.step r body) w Q (Safe C st) := by
  refine sat_move h loc fun s fr => (run s fr).mono ?_ fun _ h => h
  rintro a v ⟨rfl,p⟩ t ht
  cases fr.here.symm.trans ht
  exact ⟨st,moved_still C h fr,fun v af rp => k a v s fr (af.same fr.here rfl rfl) rp p⟩

/-- Recording where a successor will be written, or that nothing is pending. -/
theorem intent_sat (h : Rep w st) (p : Option Ref) (hp : ∀ q, p = some q → q = r.next)
    {Q : Unit → World → Prop} (k : ∀ v, Rep v st → Same w v → Q () v) :
    Sat (Endpoint.step r (do let _ ← Sql.setIntent r p; pure ())) w Q (Safe C st) := by
  refine sat_move h (by locally) fun s fr => ?_
  refine sat_bind (sat_exec _ _ (fun s' _ t hs' e => ?_) trivial)
  cases fr.here.symm.trans hs'
  cases e
  refine sat_pure _ fun t ht => ?_
  simp only [put_same,Option.some.injEq] at ht
  subst ht
  have m := moved_still C h fr
  exact ⟨st,⟨m.reach,m.dev,m.ready,m.site,m.epoch,m.off,m.sent,m.own,m.coherent,m.live,hp⟩,
    fun v af rp => k v rp (af.same fr.here rfl rfl)⟩

/-- _sweep deletes staging files only for a handoff that did not commit. -/
theorem sweep_sat (h : Rep w st) {Q : Unit → World → Prop} (k : ∀ v, Rep v st → Out w v → Q () v) :
    Sat (Endpoint.sweep r) w Q (Safe C st) := by
  unfold Endpoint.sweep
  refine sat_bind (sat_reading h (by unfold Sql.intent; locally)
    (fun a s => ∃ b, a = .inr (s.intent,b) ∧ (b = false → s.dev.record = none)) ?_ ?_)
  · intro s fr
    unfold Sql.intent
    refine sat_bind (sat_bind (row_at fr.here (sat_pure _ ?_) trivial))
    refine sat_bind (ask_at _ fr.here (sat_pure _ ⟨rfl,_,rfl,fun e => ?_⟩) trivial)
    cases hr : s.dev.record <;> simp [hr] at e ⊢
  rintro a v s fr sm rv ⟨b,rfl,hb⟩
  dsimp only
  cases hi : s.intent with
  | none => exact sat_pure _ (k v rv sm.out)
  | some p =>
    have pn := h.aim r s p fr.here hi
    subst pn
    have last : ∀ u, Rep u st → Out w u → Sat (Endpoint.step r (do
        let _ ← Sql.setIntent r none; pure ())) u Q (Safe C st) := fun u ru ou =>
      intent_sat ru none (by simp) fun x rx sx => k x rx (ou.trans sx.out)
    refine sat_bind (sat_ite (fun nc => ?_) fun _ => sat_pure _ (last v rv sm.out))
    have nr : s.dev.record = none := hb (by simpa using nc)
    obtain ⟨t,ht,ed,_⟩ := sm.dev fr.here
    unfold dropStaged
    have r1 : Rep {v with staged := put v.staged r.next none} st := by
      refine rv.files rfl rfl rfl rfl (fun _ _ => rfl) fun q a c ha hc _ => ?_
      by_cases e : q.next = r.next
      · have := Ref.next_inj e
        subst this
        cases ht.symm.trans ha
        rw [ed,nr] at hc; cases hc
      · exact put_other _ _ _ _ e
    have r2 : Rep {v with
        staged := put v.staged r.next none, stagedAnchor := put v.stagedAnchor r.next none} st :=
      r1.files rfl rfl rfl rfl (fun _ _ => rfl) fun _ _ _ _ _ _ => rfl
    refine sat_bind (sat_bind (sat_durable _ ?_ (Safe.self rv) (Safe.self r1)))
    refine sat_durable _ ?_ (Safe.self r1) (Safe.self r2)
    exact sat_pure _ (last _ r2 (sm.out.trans ⟨rfl,rfl,rfl,fun _ => rfl⟩))

/-- _paths only records the place of the successor. -/
theorem paths_sat (h : Rep w st) {Q : Ref → World → Prop}
    (k : ∀ v, Rep v st → Same w v → Q r.next v) :
    Sat (Endpoint.paths r r.next) w Q (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Endpoint.paths
  refine sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind
    (sat_mayRefuse ?_ E)) E)) E)) E)
  refine sat_bind (intent_sat h (some r.next) (by simp) fun v rv sv => ?_)
  exact sat_pure _ (k v rv sv)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
