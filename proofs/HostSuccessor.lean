import HostOpen

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Opening both successors, the receipt check and the activation notice. -/

variable {C : Crypto} {w : World} {st : State} {r : Ref} {s : Store}

theorem core_open (h : Rep w st) (minimum : Nat) {Q : Unit → World → Prop}
    (k : ∀ v, Rep v st → Opens w v r → Q () v) : Sat (Core.open r minimum) w Q (Safe C st) := by
  unfold Core.open
  refine sat_bind (endpoint_open h minimum fun v rv ov => ?_)
  have hand : ∀ x, Safe C st x → Safe C st x ∧ Sat (do let _ ← closeHandle r; pure ()) x
      (fun _ => Safe C st) (Safe C st) := by
    rintro x ⟨s1,a,b⟩
    exact ⟨⟨s1,a,b⟩,sat_bind (closeHandle_sat b fun c => sat_pure _ ⟨s1,a,c⟩)⟩
  refine sat_cleanup _ _ (Sat.mono (F := Safe C st) ?_ (fun _ _ h => h) hand)
  have Ev := Safe.self (C := C) rv
  refine sat_bind (sat_mayRefuse ?_ Ev)
  unfold Endpoint.sessionLimits
  refine sat_bind (sat_query rv (by locally) (fun _ _ => True) ?_ ?_)
  · intro s fr; exact ask_at _ fr.here ⟨rfl,trivial⟩ trivial
  rintro _ u _ _ su ru -
  refine sat_bind (sat_mayRefuse (sat_pure _ (k u ru ?_)) (Safe.self ru))
  have o := su.out
  exact ⟨o.policy.trans ov.policy,o.site.trans ov.site,o.ctl.trans ov.ctl,
    fun q e => (o.identity q).trans (ov.others q e)⟩

/-- A with block: the handle is closed again on every way out. -/
theorem with_core {α : Type} (h : Rep w st) (body : Ref → M α) (P : α → State → Prop)
    (k : ∀ v, Rep v st → Opens w v r →
      Sat (body r) v (fun a u => ∃ st', Reach C st st' ∧ Rep u st' ∧ P a st') (Safe C st)) :
    Sat (withCore r body) w (fun a u => ∃ st', Reach C st st' ∧ Rep u st' ∧ P a st') (Safe C st) := by
  unfold withCore
  refine sat_bind (core_open h 0 fun v rv ov => ?_)
  refine sat_bind (sat_cleanup _ _ ((k v rv ov).mono ?_ ?_))
  · rintro a u ⟨st',r1,p1,q1⟩
    exact sat_bind (closeHandle_sat p1 fun c => sat_pure _ ⟨st',r1,c,q1⟩)
  · rintro u ⟨s1,a,b⟩
    exact ⟨⟨s1,a,b⟩,closeHandle_sat b fun c => ⟨s1,a,c⟩⟩

/-- The sender's successor checks the receipt that the receiver's store recorded. -/
theorem activate_sat (h : Rep w st) (on : st.off = false) (hr : r = st.alice.next)
    (kn : (w.handle r).identity ≠ 0) (tag : Bytes) (old : Nat) (taker : Left st st.bob false tag)
    {Q : Word → World → Prop}
    (k : ∀ x v st', Reach C st st' → Rep v st' → st'.epoch = st.epoch → st'.off = st.off → Out w v →
      Q x v) : Sat (Core.activate C r tag old) w Q (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.activate
  refine sat_bind (sat_side _ (fun ro => ?_) E)
  unfold Endpoint.openWithReceipt
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _
    (k _ w st .refl h rfl rfl (Out.refl w))) fun ha => ?_))
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise E) fun hc => ?_))
  have ha : (w.handle r).abandoned = false := by simpa using ha
  have hc : (w.handle r).closed = false := by simpa using hc
  refine sat_bind (sat_endpoint (by unfold Sql.heldSecret; locally) E fun s fr => ?_)
  have hs := fr.here
  have co := h.cached r s kn fr
  have dv : st.dev st.alice.next = some s.dev := by rw [← hr,h.dev,hs]; rfl
  have own0 := h.own r s hs
  have al : r.role = .alice := by rw [hr]; rfl
  have lv := h.live r s al kn fr
  -- Any new contents that keep the recovery rows and the record.
  have commits : ∀ (d : Device) (st' : State), Reach C st st' → st' = st.withDev r d →
      d.recovery = s.dev.recovery → d.outstanding = s.dev.outstanding → d.record = s.dev.record →
      Safe C st (commit1 w r {s with dev := d}) ∧ Safe C st (commit2 w r {s with dev := d}) ∧
      Safe C st (commit3 w r {s with dev := d}).lost ∧
      ∀ q : Handle, Coherent q s.role d → q.pending = (w.handle r).pending →
        Rep {commit3 w r {s with dev := d} with
          handle := put (commit3 w r {s with dev := d}).handle r q} st' := by
    rintro d st' re rfl e1 e2 e3
    have own1 : Own (st.withDev r d) w r s.role d :=
      ⟨own0.role,fun a x hx => by rw [e2]; exact own0.saved a x (e1 ▸ hx),
        fun k hk => own0.place k (e3 ▸ hk),fun k t hk => own0.successor k t (e3 ▸ hk)⟩
    obtain ⟨r1,r2,r3,r4⟩ := rep_commits h fr (t := {s with dev := d}) (st' := st.withDev r d) rfl
      (fun _ _ => rfl) rfl rfl rfl rfl own1 (fun p => h.aim r s p hs)
    exact ⟨⟨_,re,r1⟩,⟨_,re,r2⟩,⟨_,re,r3⟩,fun q a b => r4 q a fun _ x hx => lv x (b ▸ hx)⟩
  have h3 : ∀ d, (commit3 w r {s with dev := d}).handle r =
      {w.handle r with mark := (w.handle r).mark + 1} := by intro d; simp [commit3,commit2]
  refine Gives.run (r := r) (s := s) (P := fun o d =>
    (o = .inl .opened ∧ d = s.dev) ∨
    (∃ op left, s.dev.opening = some op ∧ o = .inr (left,.opened) ∧
      d = {s.dev with opening := none, locked := false} ∧
      (Spec.secretOf s.dev).map (C.receipt .alice op.key op.masks op.old s.dev.label) = some tag) ∨
    (∃ op left, s.dev.opening = some op ∧ ¬ op.left ≤ 1 ∧ o = .inr (left,.waitingReceipt) ∧
      d = {s.dev with opening := some {op with left := op.left - 1}}) ∨
    (∃ op left, s.dev.opening = some op ∧ op.left ≤ 1 ∧ o = .inr (left,.needsNew) ∧
      d = {s.dev with opening := none, abandoned := true, closed := true})) ?_ ?_
  · refine gives_next hs (P := fun _ => True) (gives_read hs (sat_mayRefuse ⟨rfl,trivial,rfl⟩ trivial)) ?_
    rintro _ -
    refine gives_next hs (P := fun _ => True) (gives_read hs (sat_mayRefuse ⟨rfl,trivial,rfl⟩ trivial)) ?_
    rintro _ -
    refine gives_next hs (gives_ask hs _) ?_
    rintro _ rfl
    cases hop : s.dev.opening with
    | none =>
      refine gives_next hs (gives_attr hs _ _) ?_
      rintro _ rfl
      exact gives_ite (fun _ => gives_raise) fun _ => gives_pure hs (.inl ⟨rfl,rfl⟩)
    | some op =>
      dsimp only
      refine gives_ite (fun _ => gives_raise) fun _ => gives_ite (fun _ => gives_raise) fun _ => ?_
      refine gives_next hs (P := fun x => x = Spec.secretOf s.dev) (gives_ask hs _) ?_
      rintro _ rfl
      refine gives_next hs (gives_attr hs _ _) ?_
      rintro _ rfl
      refine gives_next hs (gives_attr hs _ _) ?_
      rintro _ rfl
      rw [ro,co.label]
      refine gives_then (P := fun o d =>
        (o.1 = .opened ∧ d = {s.dev with opening := none, locked := false} ∧
          (Spec.secretOf s.dev).map (C.receipt .alice op.key op.masks op.old s.dev.label) = some tag) ∨
        (¬ op.left ≤ 1 ∧ o.1 = .waitingReceipt ∧
          d = {s.dev with opening := some {op with left := op.left - 1}}) ∨
        (op.left ≤ 1 ∧ o.1 = .needsNew ∧
          d = {s.dev with opening := none, abandoned := true, closed := true})) ?_ ?_
      · refine gives_ite (fun ok => ?_) fun _ => ?_
        · refine gives_then (gives_setDev hs _) ?_
          rintro _ v1 s1 d1 q1 _
          refine gives_then (gives_setDev q1 _) ?_
          rintro _ v2 s2 d2 q2 _
          exact gives_pure q2 (.inl ⟨rfl,by rw [d2,d1],by simpa using ok⟩)
        · refine gives_then (gives_setDev hs _) ?_
          rintro _ v1 s1 d1 q1 _
          rw [hop] at d1
          refine gives_then (P := fun o d => (¬ op.left ≤ 1 ∧ o = .waitingReceipt ∧
              d = {s.dev with opening := some {op with left := op.left - 1}}) ∨
            (op.left ≤ 1 ∧ o = .needsNew ∧
              d = {s.dev with opening := none, abandoned := true, closed := true})) ?_ ?_
          · refine gives_ite (fun z => ?_) fun z => gives_pure q1 (.inl ⟨?_,rfl,d1⟩)
            · refine gives_then (gives_setDev q1 _) ?_
              rintro _ v2 s2 d2 q2 _
              refine gives_then (gives_setDev q2 _) ?_
              rintro _ v3 s3 d3 q3 _
              exact gives_pure q3 (.inr ⟨by simp at z; omega,rfl,by rw [d3,d2,d1]⟩)
            · simp at z; omega
          · rintro o v2 s2 p2 q2 _
            exact gives_pure q2 (.inr p2)
      · rintro ⟨o,left⟩ v2 s2 p2 q2 _
        refine gives_pure q2 ?_
        rcases p2 with ⟨e,d,c⟩|⟨z,e,d⟩|⟨z,e,d⟩ <;> dsimp only at e <;> subst e
        · exact .inr (.inl ⟨op,left,rfl,rfl,d,c⟩)
        · exact .inr (.inr (.inl ⟨op,left,rfl,z,rfl,d⟩))
        · exact .inr (.inr (.inr ⟨op,left,rfl,z,rfl,d⟩))
  rintro o d p t ht
  have td := device_at ht
  subst td
  have ends : ∀ (d : Device) (st' : State) (q : Handle) (x : Word), Reach C st st' →
      st' = st.withDev r d → Rep {commit3 w r {s with dev := d} with
        handle := put (commit3 w r {s with dev := d}).handle r q} st' →
      q.identity = (w.handle r).identity → Q x {commit3 w r {s with dev := d} with
        handle := put (commit3 w r {s with dev := d}).handle r q} := by
    rintro d st' q x re rfl rq iq
    exact k x _ _ re rq rfl rfl (closed_out w r _ q iq)
  rcases p with ⟨rfl,rfl⟩|⟨op,left,hop,rfl,rfl,ok⟩|⟨op,left,hop,z,rfl,rfl⟩|⟨op,left,hop,z,rfl,rfl⟩
  · have same : st = st.withDev r s.dev := by
      have : st.dev r = some s.dev := by rw [h.dev,hs]; rfl
      simp [State.withDev,← this]
    obtain ⟨c1,c2,c3,c4⟩ := commits s.dev st .refl same rfl rfl rfl
    refine ⟨fun _ => sat_pure _ (k _ w st .refl h rfl rfl (Out.refl w)),c1,c2,c3,sat_pure _ ?_⟩
    have := ends s.dev st ((commit3 w r {s with dev := s.dev}).handle r) .opened .refl same
      (c4 _ (by rw [h3]; exact ⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,
        co.sessionCap,co.closed,co.locked,co.abandoned⟩) (by rw [h3])) (by rw [h3])
    simpa using this
  · obtain ⟨b,hd,hb,hk,_,doc⟩ := taker
    have step : Step C st (st.withDev st.alice.next {s.dev with opening := none, locked := false}) :=
      Step.activate on dv hop (by rw [← co.closed]; exact hc) hb hk (by rw [doc]; exact ok)
    rw [← hr] at step
    obtain ⟨c1,c2,c3,c4⟩ := commits _ _ (Reach.one step) rfl rfl rfl rfl
    refine ⟨fun e => ?_,c1,c2,c3,?_⟩
    · have := congrArg (fun s => s.dev.opening) e
      rw [hop] at this; cases this
    refine sat_bind (sat_ite (fun _ => ?_) fun c => absurd (by decide) c)
    refine sat_bind (sat_setAttr _ _ (sat_pure _ (sat_pure _ ?_)))
    refine ends _ _ _ _ (Reach.one step) rfl (c4 _ ?_ ?_) ?_ <;> rw [h3]
    exact ⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,co.sessionCap,co.closed,rfl,
      co.abandoned⟩
  · have step := Step.reject (C := C) on dv hop (by rw [← co.closed]; exact hc)
    rw [ite_eq_right z,← hr] at step
    obtain ⟨c1,c2,c3,c4⟩ := commits _ _ (Reach.one step) rfl rfl rfl rfl
    refine ⟨fun e => ?_,c1,c2,c3,?_⟩
    · have := congrArg (fun s => s.dev.opening) e
      rw [hop] at this
      simp only [Option.some.injEq] at this
      have := congrArg Opening.left this
      dsimp only at this
      omega
    refine sat_bind (sat_ite (fun c => absurd c (by decide)) fun _ => ?_)
    refine sat_bind (sat_ite (fun c => absurd c (by decide)) fun _ => sat_pure _ (sat_pure _ (sat_pure _ ?_)))
    have := ends _ _ ((commit3 w r {s with dev := {s.dev with opening := some {op with left := op.left - 1}}}).handle r)
      .waitingReceipt (Reach.one step) rfl (c4 _ (by rw [h3]; exact ⟨co.role,co.label,co.depth,co.roundKey,
        co.dataKey,co.startCap,co.sessionCap,co.closed,co.locked,co.abandoned⟩) (by rw [h3])) (by rw [h3])
    simpa using this
  · have step := Step.reject (C := C) on dv hop (by rw [← co.closed]; exact hc)
    rw [ite_eq_left z,← hr] at step
    obtain ⟨c1,c2,c3,c4⟩ := commits _ _ (Reach.one step) rfl rfl rfl rfl
    refine ⟨fun e => ?_,c1,c2,c3,?_⟩
    · have := congrArg (fun s => s.dev.opening) e
      rw [hop] at this; cases this
    refine sat_bind (sat_ite (fun c => absurd c (by decide)) fun _ => ?_)
    refine sat_bind (sat_ite (fun _ => ?_) fun c => absurd (by decide) c)
    refine sat_bind (sat_setAttr _ _ (sat_pure _ (sat_pure _ (sat_pure _ ?_))))
    refine ends _ _ _ _ (Reach.one step) rfl (c4 _ ?_ ?_) ?_ <;> rw [h3]
    exact ⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,co.sessionCap,rfl,co.locked,rfl⟩

/-- Freezing the receiver for the one recorded ticket. -/
theorem prepare_sat (h : Rep w st) (on : st.off = false) (hr : r = st.bob)
    (kn : (w.handle r).identity ≠ 0) {Q : Unit → World → Prop}
    (k : ∀ v st', Reach C st st' → Rep v st' → Out w v → (∀ q, q ≠ r → st'.dev q = st.dev q) →
      Q () v) : Sat (Core.prepareRotation r) w Q (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.prepareRotation
  refine sat_bind (sat_stream _ (fun ro ha hl hc => ?_) E)
  unfold Core.rotationAllowed Core.transition
  refine sat_bind (sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_pure _ ?_))))))
  refine sat_ite (fun _ => sat_raise E) fun more => sat_pure _ ?_
  refine sat_move h (by locally) fun s fr => ?_
  have hs := fr.here
  have co := h.cached r s kn fr
  have dv : st.dev st.bob = some s.dev := by rw [← hr,h.dev,hs]; rfl
  refine Gives.run (r := r) (s := s) (P := fun _ d => s.dev.phase ≤ 1 ∧ d = {s.dev with phase := 1})
    ?_ ?_
  · refine gives_then (gives_guarded hs _ _) ?_
    rintro n v1 s1 (⟨rfl,p,d1⟩|⟨rfl,_⟩) h1 _
    · exact gives_ite (fun _ => gives_raise) fun _ => gives_pure h1 ⟨by simpa using p,d1⟩
    · exact gives_ite (fun _ => gives_raise) fun c => absurd (by decide) c
  rintro _ d ⟨ph,rfl⟩ t ht
  have td := device_at ht
  subst td
  have step : Step C st (st.withDev st.bob {s.dev with phase := 1}) :=
    Step.freeze on dv (co.usable ha hl hc) ph (by rw [← co.depth,← co.sessionCap]; simpa using more)
  rw [← hr] at step
  exact ⟨_,moved_plain h fr (Reach.one step) rfl rfl rfl rfl rfl rfl ⟨rfl,rfl⟩ rfl (.inl rfl),
    fun v af rp => k v _ (Reach.one step) rp af.out fun q e => put_other _ _ _ _ e⟩

/-- The receiver's successor starts after the sender's successor is open. -/
theorem resume_sat (h : Rep w st) (on : st.off = false) (hr : r = st.bob.next)
    (kn : (w.handle r).identity ≠ 0) (label depth : Nat) {Q : Unit → World → Prop}
    (k : ∀ v st', Reach C st st' → Rep v st' → st'.epoch = st.epoch → st'.off = st.off → Out w v →
      Q () v) : Sat (Core.resume r label depth) w Q (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.resume
  refine sat_bind (sat_stream _ (fun ro ha hl hc => ?_) E)
  refine sat_bind (sat_attr _ _ (sat_bind (sat_orAttr _ _ _ ?_)))
  refine sat_ite (fun _ => sat_raise E) fun _ => ?_
  refine sat_move h (by locally) fun s fr => ?_
  have hs := fr.here
  have co := h.cached r s kn fr
  have dv : st.dev st.bob.next = some s.dev := by rw [← hr,h.dev,hs]; rfl
  refine Gives.run (r := r) (s := s) (P := fun _ d => s.dev.phase = 2 ∧ d = {s.dev with phase := 0})
    ?_ ?_
  · refine gives_then (gives_guarded hs _ _) ?_
    rintro n v1 s1 (⟨rfl,p,d1⟩|⟨rfl,_⟩) h1 _
    · exact gives_ite (fun _ => gives_raise) fun _ => gives_pure h1 ⟨by simpa using p,d1⟩
    · exact gives_ite (fun _ => gives_raise) fun c => absurd (by decide) c
  rintro _ d ⟨ph,rfl⟩ t ht
  have td := device_at ht
  subst td
  have step : Step C st (st.withDev st.bob.next {s.dev with phase := 0}) :=
    Step.resume on dv (co.usable ha hl hc) ph
  rw [← hr] at step
  exact ⟨_,moved_plain h fr (Reach.one step) rfl rfl rfl rfl rfl rfl ⟨rfl,rfl⟩ rfl (.inl rfl),
    fun v af rp => k v _ (Reach.one step) rp rfl rfl af.out⟩

/-- Core.offer_rotation on the current sender. -/
theorem offer_sat (h : Rep w st) (on : st.off = false) (hr : r = st.alice)
    (kn : (w.handle r).identity ≠ 0) {Q : Option Answer → World → Prop}
    (k : ∀ o v st', Reach C st st' → Rep v st' → st'.epoch = st.epoch → st'.off = st.off → Out w v →
      (∀ a, o = some a → a.state = .handedOut → Left st' r true a.document) →
      (∀ d, st.dev r = some d → d.record ≠ none → st'.dev r = some d) → Q o v) :
    Sat (Core.offerRotation C r r.next) w Q (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.offerRotation
  refine sat_bind (sat_side _ (fun ro => ?_) E)
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise E) fun pe => ?_))
  have pe : (w.handle r).pending = [] := by simpa using pe
  unfold Core.rotationAllowed Core.transition
  refine sat_bind (sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_pure _ ?_))))))
  refine sat_ite (fun _ => sat_raise E) fun _ => sat_pure _ ?_
  unfold Core.settled
  refine sat_bind (sat_bind (sat_bind (status_sat h fun i v s0 f0 sm rp re => sat_pure _ ?_)))
  refine sat_ite (fun _ => sat_raise (Safe.self rp)) fun idle => sat_pure _ ?_
  have idle : s0.dev.outstanding = 0 := by
    rw [re.outstanding,spotOf] at idle
    by_cases z : s0.dev.outstanding = 0
    · exact z
    · simp [z] at idle
  refine handover_sat rp on hr (by rw [sm.out.identity]; exact kn)
    (by rw [same_attr sm Handle.pending (fun _ _ => rfl)]; exact pe) (fun s hs => ?_)
    fun o u st' a b c d e f g => k o u st' a b c d (sm.out.trans e) f g
  obtain ⟨t,ht,ed⟩ := sm.contents hs
  cases f0.here.symm.trans ht
  rw [ed]; exact idle

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
