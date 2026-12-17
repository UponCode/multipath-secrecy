import HostAnswer

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Fences, settlement, local issue on both sides and phase changes. -/

variable {C : Crypto} {w : World} {st : State} {r : Ref} {s : Store}

/-- Fields that a handle caches, and the handoff record, did not change. -/
def Kept (d e : Device) : Prop :=
  (e.label,e.depth,e.roundKey,e.dataKey,e.startCap,e.sessionCap) =
    (d.label,d.depth,d.roundKey,d.dataKey,d.startCap,d.sessionCap) ∧
  (e.closed,e.locked,e.abandoned,e.record) = (d.closed,d.locked,d.abandoned,d.record)

theorem Coherent.kept {h : Handle} {role : Role} {d e : Device} (c : Coherent h role d)
    (k : Kept d e) : Coherent h role e := by
  obtain ⟨a,b⟩ := k
  simp only [Prod.mk.injEq] at a b
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := a
  obtain ⟨b1,b2,b3,_⟩ := b
  exact ⟨c.role,c.label.trans a1.symm,c.depth.trans a2.symm,c.roundKey.trans a3.symm,
    c.dataKey.trans a4.symm,c.startCap.trans a5.symm,c.sessionCap.trans a6.symm,
    c.closed.trans b1.symm,c.locked.trans b2.symm,c.abandoned.trans b3.symm⟩

/-- A step that changes no cached field, no recovery row and no pending send. -/
theorem moved_plain {st' : State} {d : Device} (h : Rep w st) (fr : Fresh w r s)
    (reach : Reach C st st') (dev : st'.dev = put st.dev r (some d)) (ready : st'.ready = st.ready)
    (site : st'.site = st.site) (epoch : st'.epoch = st.epoch) (off : st'.off = st.off)
    (sent : st'.sent = st.sent) (kept : Kept s.dev d) (rows : d.recovery = s.dev.recovery)
    (idle : d.outstanding = s.dev.outstanding ∨ s.dev.recovery = []) :
    Moved C w st r {s with dev := d} st' := by
  have own0 := h.own r s fr.here
  have rec_ : d.record = s.dev.record := (congrArg (·.2.2.2) kept.2)
  refine ⟨reach,dev,ready,site,epoch,off,fun _ _ => by rw [sent],⟨own0.role,fun al x hx => ?_,
    fun k hk => own0.place k (rec_ ▸ hk),fun k t hk a b => ?_⟩,
    fun kn => (h.cached r s kn fr).kept kept,fun al kn x hx => ?_,fun p => h.aim r s p fr.here⟩
  · rw [rows] at hx
    have o := own0.saved al x hx
    rcases idle with i|i
    · rw [sent,i]; exact o
    · rw [i] at hx; cases hx
  · rw [ready]; exact own0.successor k t (rec_ ▸ hk) a b
  · rw [sent]; exact h.live r s al kn fr x hx

theorem sat_orAttr {β : Type} {Q : Bool → World → Prop} {E : World → Prop} (c : Bool) (f : Handle → β)
    (g : β → Bool) (k : Q (c || g (f (w.handle r))) w) :
    Sat (if c = true then pure true else do let t ← attr r f; pure (g t)) w Q E := by
  cases c with
  | true => exact sat_ite (fun _ => sat_pure _ k) fun c => absurd rfl c
  | false =>
    refine sat_ite (fun c => by cases c) fun _ => sat_bind (sat_attr _ _ (sat_pure _ ?_))
    simpa using k

/-- Facts on the store at the start of a transaction, from an earlier reading. -/
theorem later {v : World} {s0 : Store} (kn : (w.handle r).identity ≠ 0)
    (f0 : Fresh w r s0) (sm : Same w v) (rp : Rep v st) (fr : Fresh v r s) :
    s.dev = s0.dev ∧ Coherent (w.handle r) s.role s.dev ∧ st.dev r = some s.dev := by
  obtain ⟨s1,hs1,ed⟩ := sm.contents fr.here
  cases f0.here.symm.trans hs1
  have kn' : (v.handle r).identity ≠ 0 := by rw [sm.out.identity]; exact kn
  have co := rp.cached r s kn' fr
  refine ⟨ed,?_,by rw [rp.dev,fr.here]; rfl⟩
  rw [sm.handle r] at co
  exact ⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,co.sessionCap,co.closed,
    co.locked,co.abandoned⟩

theorem core_fence (h : Rep w st) (on : st.off = false) (hr : r = st.bob)
    (kn : (w.handle r).identity ≠ 0) (a : Spot) :
    Sat (Core.fence r a) w (fun b v => b = a ∧ ∃ st' e, Reach C st st' ∧ Rep v st' ∧
      st'.dev st.bob = some e ∧ a.name ≤ e.floor ∧ Out w v) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.fence
  refine sat_bind (sat_stream _ (fun ro _ _ _ => ?_) E)
  refine sat_bind (sat_active h ro fun v s0 f0 sm rp op => ?_)
  have E1 := Safe.self (C := C) rp
  obtain ⟨ha,hc,hl,p2,p1,_,_⟩ := stateOf_open op
  refine sat_bind (sat_attr _ _ (sat_bind (sat_orAttr _ _ _ ?_)))
  refine sat_ite (fun _ => sat_raise E1) fun _ => ?_
  refine sat_bind (sat_move rp (by locally) fun s fr => ?_)
  have hs := fr.here
  obtain ⟨ed,co,dv⟩ := later kn f0 sm rp fr
  rw [hr] at dv
  let d' : Device := {s.dev with floor := max s.dev.floor a.name}
  refine Gives.run (r := r) (s := s) (P := fun _ d => d = d') ?_ ?_
  · refine gives_next hs (gives_ask hs _) ?_
    rintro _ rfl
    refine gives_then (gives_setDev hs _) ?_
    rintro _ v1 s1 d1 h1 _
    exact gives_pure h1 (by rw [d1,fence_rule])
  rintro _ d rfl t ht
  have td := device_at ht
  subst td
  have step : Step C st (st.withDev st.bob d') := Step.fence (i := a.name) on dv (co.usable ha hl hc)
    (by rw [ed]; exact ⟨p1,p2⟩)
  refine ⟨_,moved_plain rp fr (Reach.one step) (by simp [State.withDev,hr]) rfl rfl rfl rfl rfl
    ⟨rfl,rfl⟩ rfl (.inl rfl),fun x af rq => sat_pure _ ⟨rfl,_,d',Reach.one step,rq,?_,?_,
      sm.out.trans af.out⟩⟩
  · simp [State.withDev]
  · exact Nat.le_max_right _ _

theorem core_settle (h : Rep w st) (on : st.off = false) (hr : r = st.alice)
    (kn : (w.handle r).identity ≠ 0) (a : Spot) {e : Device} (other : st.dev st.bob = some e)
    (passed : a.name ≤ e.floor) :
    Sat (Core.settle r a) w (fun _ v => Done C st w (.settled false) v) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.settle
  refine sat_bind (sat_stream _ (fun ro ha hl hc => ?_) E)
  dsimp only
  refine sat_bind (sat_bind (status_sat h fun i v s0 f0 sm rp re => sat_pure _ ?_))
  have E1 := Safe.self (C := C) rp
  refine sat_ite (fun _ => sat_raise E1) fun same => ?_
  refine sat_ite (fun _ => sat_raise E1) fun app => ?_
  have app : 12 ≤ a.name := by simpa using app
  refine sat_bind (sat_move rp (by locally) fun s fr => ?_)
  have hs := fr.here
  obtain ⟨ed,co,dv⟩ := later kn f0 sm rp fr
  rw [hr] at dv
  let d' : Device := {s.dev with outstanding := 0}
  refine Gives.run (r := r) (s := s) (P := fun _ d => d = d' ∧ s.dev.outstanding = a.name) ?_ ?_
  · refine gives_then (gives_guarded hs _ _) ?_
    rintro n v1 s1 (⟨rfl,k,d1⟩|⟨rfl,d1⟩) h1 _
    · exact gives_ite (fun _ => gives_raise) fun _ => gives_pure h1 ⟨d1,by simpa using k⟩
    · exact gives_ite (fun _ => gives_raise) fun c => absurd (by decide) c
  rintro _ d ⟨rfl,nm⟩ t ht
  have td := device_at ht
  subst td
  have al : r.role = .alice := by rw [hr]; rfl
  have none_ : s.dev.recovery = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have := (rp.own r s hs).saved al x hx
    omega
  let st' : State := {st.withDev st.alice d' with box := some (.settled false)}
  have step : Step C st st' := Step.settle on dv (co.usable ha hl hc) (by omega) other (by omega)
  refine ⟨st',moved_plain rp fr (Reach.one step) (by simp [st',State.withDev,hr]) rfl rfl rfl rfl rfl
    ⟨rfl,rfl⟩ rfl (.inr none_),fun x af rq => ?_⟩
  refine sat_bind (sat_setAttr _ _ (sat_pure _ ?_))
  refine ⟨st',Reach.one step,rq.pending r [] (fun _ _ hx => by cases hx),rfl,
    (sm.out.trans af.out).trans ⟨rfl,rfl,rfl,fun q => ?_⟩⟩
  by_cases k : q = r
  · subst k; simp
  · simp only [put_other _ _ _ _ k]

-- Local issue
theorem pieces_length (b : Bytes) : (pieces b).length = 32 := by simp [pieces]

theorem pieces_total (bs : List Bytes) : (bs.flatMap pieces).length = 32 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.flatMap_cons,List.length_append,ih,pieces_length,List.length_cons]; omega

theorem gives_takeChunk (hs : w.store r = some s) (i : Nat) (p : Purpose) :
    Gives (Endpoint.takeChunk r i p) w r s fun x d =>
      (p = .local → 12 ≤ i ∧ i < parentLimit) ∧ (p = .ticket → 8 ≤ i ∧ i ≤ 11) ∧
      x = Sql.value s.dev.chunks i ∧ (x ≠ none → d = {s.dev with chunks := Sql.without s.dev.chunks i}) ∧
      (x = none → d = s.dev) := by
  unfold Endpoint.takeChunk
  refine gives_ite (fun _ => gives_raise) fun c => ?_
  refine gives_next hs (gives_ask hs _) ?_
  rintro _ rfl
  have k : (p = .local → 12 ≤ i ∧ i < parentLimit) ∧ (p = .ticket → 8 ≤ i ∧ i ≤ 11) := by
    cases p <;> simpa using c
  cases hm : Sql.value s.dev.chunks i with
  | none => exact gives_pure hs ⟨k.1,k.2,rfl,fun c => absurd rfl c,fun _ => rfl⟩
  | some v =>
    refine gives_then (gives_setDev hs _) ?_
    rintro _ v1 s1 d1 h1 _
    exact gives_pure h1 ⟨k.1,k.2,rfl,fun _ => d1,fun c => by cases c⟩

theorem gives_blocks (ns : List Nat) : ∀ (w : World) (s : Store) (_ : w.store r = some s)
    (keys0 : List Bytes), Gives (each (fun keys name => do
      if (!(decide (12 ≤ name) && decide (name < parentLimit))) then do
        raise
      else do
        let chunk ← Endpoint.takeChunk r name .local
        match chunk with
        | none => do raise
        | some chunk => do
          if (decide (chunk.length ≠ (1024 + 16))) then do
            raise
          else do
            let keys := keys ++ pieces chunk
            pure keys) keys0 ns) w r s fun ks d =>
      ∃ blocks : List Bytes, ns.map (Sql.value s.dev.chunks) = blocks.map some ∧
        (∀ b ∈ blocks, b.length = 1040) ∧ ks = keys0 ++ blocks.flatMap pieces ∧
        d = {s.dev with chunks := s.dev.chunks.filter fun x => x.1 ∉ ns} := by
  induction ns with
  | nil => intro w s hs keys0; exact gives_pure hs ⟨[],rfl,by simp,by simp,by
      simp only [List.not_mem_nil,not_false_eq_true,decide_true]
      rw [List.filter_eq_self.mpr fun _ _ => rfl]⟩
  | cons n ns ih =>
    intro w s hs keys0
    unfold each
    refine gives_then (P := fun ks d => ∃ b, Sql.value s.dev.chunks n = some b ∧ b.length = 1040 ∧
      ks = keys0 ++ pieces b ∧ d = {s.dev with chunks := Sql.without s.dev.chunks n}) ?_ ?_
    · refine gives_ite (fun _ => gives_raise) fun _ => ?_
      refine gives_then (gives_takeChunk hs n _) ?_
      rintro x v1 s1 ⟨_,_,ex,d1,_⟩ h1 _
      cases x with
      | none => exact gives_raise
      | some b =>
        refine gives_ite (fun _ => gives_raise) fun len => ?_
        exact gives_pure h1 ⟨b,ex.symm,by simpa using len,rfl,d1 (by simp)⟩
    · rintro ks v1 s1 ⟨b,vb,lb,rfl,d1⟩ h1 _
      refine gives_weaken (ih v1 s1 h1 _) ?_
      rintro ks d ⟨blocks,vals,lens,rfl,rfl⟩
      have all : ∀ m ∈ ns, Sql.value s1.dev.chunks m = Sql.value s.dev.chunks m := by
        intro m hm
        have : ∃ c, Sql.value s1.dev.chunks m = some c := by
          have : Sql.value s1.dev.chunks m ∈ ns.map (Sql.value s1.dev.chunks) :=
            List.mem_map.mpr ⟨m,hm,rfl⟩
          rw [vals] at this
          obtain ⟨c,_,e⟩ := List.mem_map.mp this
          exact ⟨c,e.symm⟩
        obtain ⟨c,hc⟩ := this
        rw [hc]
        rw [d1] at hc
        exact (value_without hc).2.symm
      refine ⟨b::blocks,?_,?_,by simp,?_⟩
      · rw [List.map_cons,List.map_cons,vb,← vals]
        exact congrArg _ (List.map_congr_left fun m hm => (all m hm).symm)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact lb
        · exact lens x hx
      · rw [d1]
        dsimp only
        rw [filter_without]

theorem gives_localBatch (hs : w.store r = some s) (ns : List Nat) :
    Gives (localBatch r ns) w r s fun b d => ∃ keys, Spec.Keys s.dev ns keys ∧
      b = ⟨(w.handle r).label,(w.handle r).depth,ns,keyIds (w.handle r).label ns,keys⟩ ∧
      d = Spec.take s.dev ns := by
  unfold localBatch
  dsimp only
  refine gives_then (gives_blocks ns w s hs []) ?_
  rintro ks v1 s1 ⟨blocks,vals,lens,rfl,d1⟩ h1 q1
  refine gives_then (P := fun _ d => d = Spec.take s.dev ns) ?_ ?_
  · unfold Endpoint.released
    refine gives_then (gives_setDev h1 _) ?_
    rintro _ v2 s2 d2 h2 _
    refine gives_pure h2 ?_
    have n1 : blocks.length = ns.length := by
      have := congrArg List.length vals; simpa using this.symm
    have n2 : (([] : List Bytes) ++ blocks.flatMap pieces).length = 32 * ns.length := by
      rw [List.nil_append,pieces_total,n1]
    rw [d2,d1,n2]; rfl
  · rintro _ v2 s2 d2 h2 q2
    refine gives_next h2 (gives_attr h2 _ _) ?_
    rintro _ rfl
    refine gives_next h2 (gives_attr h2 _ _) ?_
    rintro _ rfl
    refine gives_next h2 (gives_attr h2 _ _) ?_
    rintro _ rfl
    refine gives_pure h2 ⟨_,⟨blocks,vals,lens,rfl⟩,?_,d2⟩
    rw [q2,q1]; simp

theorem issue_sat (h : Rep w st) (on : st.off = false) (hr : r = st.alice)
    (kn : (w.handle r).identity ≠ 0) (n : Nat) :
    Sat (Core.issueLocal r n) w (fun b v => ∃ st', Reach C st st' ∧ Rep v st' ∧
      st'.hold = some (b,false) ∧ b.identifiers = keyIds b.label b.names ∧ Out w v) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.issueLocal
  refine sat_bind (sat_ite (fun size => sat_pure _ ?_) fun _ => sat_raise E)
  refine sat_bind (sat_stream _ (fun ro ha hl hc => ?_) E)
  unfold Core.settled
  refine sat_bind (sat_bind (sat_bind (status_sat h fun i v s0 f0 sm rp re => sat_pure _ ?_)))
  have E1 := Safe.self (C := C) rp
  refine sat_ite (fun _ => sat_raise E1) fun idle => sat_pure _ ?_
  have idle : s0.dev.outstanding = 0 := by
    rw [re.outstanding,spotOf] at idle
    by_cases z : s0.dev.outstanding = 0
    · exact z
    · simp [z] at idle
  refine sat_move rp (by unfold localBatch Endpoint.released; locally) fun s fr => ?_
  have hs := fr.here
  obtain ⟨ed,co,dv⟩ := later kn f0 sm rp fr
  rw [hr] at dv
  have hh : (v.handle r).label = s.dev.label ∧ (v.handle r).depth = s.dev.depth := by
    rw [sm.handle r]; exact ⟨co.label,co.depth⟩
  refine Gives.run (r := r) (s := s) (P := fun b d => ∃ ns keys, ns = Sql.application s.dev n ∧
      ns.length = n ∧ Spec.Keys s.dev ns keys ∧ b = Spec.batch s.dev ns keys ∧
      d = Spec.take s.dev ns) ?_ ?_
  · refine gives_next hs (gives_ask hs _) ?_
    rintro _ rfl
    refine gives_ite (fun _ => gives_raise) fun len => ?_
    refine gives_weaken (gives_localBatch hs _) ?_
    rintro b d ⟨keys,k,eb,ed'⟩
    refine ⟨_,keys,rfl,by simpa using len,k,?_,ed'⟩
    rw [eb,hh.1,hh.2]; rfl
  rintro b _ ⟨ns,keys,en,len,k,rfl,rfl⟩ t ht
  have td := device_at ht
  subst td
  let st' : State := {st.withDev st.alice (Spec.take s.dev ns) with
    hold := some (Spec.batch s.dev ns keys,false)}
  have step : Step C st st' := Step.issue on dv (co.usable ha hl hc) (by rw [ed]; exact idle)
    (by rw [len]; exact en) (by omega) k
  exact ⟨st',moved_plain rp fr (Reach.one step) (by simp [st',State.withDev,hr]) rfl rfl rfl rfl rfl
    ⟨rfl,rfl⟩ rfl (.inl rfl),fun x af rq => ⟨st',Reach.one step,rq,rfl,rfl,sm.out.trans af.out⟩⟩

theorem fetch_sat (h : Rep w st) (on : st.off = false) (hr : r = st.bob)
    (kn : (w.handle r).identity ≠ 0) (a : Batch) (held : st.hold = some (a,false))
    (ids : a.identifiers = keyIds a.label a.names) :
    Sat (Core.fetchLocal r a) w (fun o v => ∃ st', Reach C st st' ∧ Rep v st' ∧ Out w v ∧
      (o = some a → st'.hold = some (a,true)) ∧
      ∀ b, o = some b → b.label = a.label ∧ b.generation = a.generation ∧ b.names = a.names ∧
        b.identifiers = a.identifiers) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.fetchLocal
  refine sat_bind (sat_stream _ (fun ro _ _ _ => ?_) E)
  refine sat_bind (sat_active h ro fun v s0 f0 sm rp op => ?_)
  have E1 := Safe.self (C := C) rp
  obtain ⟨ha,hc,hl,p2,p1,_,_⟩ := stateOf_open op
  refine sat_bind (sat_attr _ _ (sat_bind (sat_orAttr _ _ _ ?_)))
  refine sat_ite (fun _ => sat_raise E1) fun ok => ?_
  have ok : a.label = (v.handle r).label ∧ a.generation = (v.handle r).depth := by
    simp only [Bool.or_eq_true,not_or,decide_eq_true_eq,ne_eq,Decidable.not_not] at ok
    exact ⟨ok.1.1.1.1,ok.1.1.1.2⟩
  refine sat_move rp (by unfold localBatch Endpoint.released Sql.missing; locally) fun s fr => ?_
  have hs := fr.here
  obtain ⟨ed,co,dv⟩ := later kn f0 sm rp fr
  rw [hr] at dv
  have hh : (v.handle r).label = s.dev.label ∧ (v.handle r).depth = s.dev.depth := by
    rw [sm.handle r]; exact ⟨co.label,co.depth⟩
  refine Gives.run (r := r) (s := s) (P := fun o d => (o = none ∧ d = s.dev) ∨
    ∃ keys, Spec.Keys s.dev a.names keys ∧ o = some (Spec.batch s.dev a.names keys) ∧
      d = Spec.take s.dev a.names) ?_ ?_
  · unfold Sql.missing
    refine gives_next hs (gives_ask hs _) ?_
    rintro _ rfl
    refine gives_ite (fun _ => gives_pure hs (.inl ⟨rfl,rfl⟩)) fun _ => ?_
    refine gives_then (gives_localBatch hs _) ?_
    rintro b v1 s1 ⟨keys,k,eb,d1⟩ h1 _
    refine gives_pure h1 (.inr ⟨keys,k,?_,d1⟩)
    rw [eb,hh.1,hh.2]; rfl
  rintro o _ (⟨rfl,rfl⟩|⟨keys,k,rfl,rfl⟩) t ht
  · have td := device_at ht
    subst td
    exact ⟨st,moved_still C rp fr,fun x af rq => ⟨st,.refl,rq,sm.out.trans af.out,by simp,by simp⟩⟩
  · have td := device_at ht
    subst td
    have shape : Spec.batch s.dev a.names keys = {a with keys := keys} := by
      cases a
      simp only at ok ids
      simp only [Spec.batch,ids,ok.1,ok.2,hh.1,hh.2]
    have use := co.usable ha hl hc
    have facts : ∀ b, some (Spec.batch s.dev a.names keys) = some b → b.label = a.label ∧
        b.generation = a.generation ∧ b.names = a.names ∧ b.identifiers = a.identifiers := by
      rintro b e
      cases e
      rw [shape]; exact ⟨rfl,rfl,rfl,rfl⟩
    by_cases same : Spec.batch s.dev a.names keys = a
    · let st' : State := {st.withDev st.bob (Spec.take s.dev a.names) with hold := some (a,true)}
      have step : Step C st st' := by
        have := Step.fetch (C := C) (ns := a.names) (keys := keys) on dv use
          (by rw [ed]; exact ⟨p1,p2⟩) (by rw [same]; exact held) k
        rw [same] at this; exact this
      exact ⟨st',moved_plain rp fr (Reach.one step) (by simp [st',State.withDev,hr]) rfl rfl rfl rfl rfl
        ⟨rfl,rfl⟩ rfl (.inl rfl),fun x af rq => ⟨st',Reach.one step,rq,sm.out.trans af.out,
          fun _ => rfl,facts⟩⟩
    · let st' : State := {st.withDev st.bob (Spec.take s.dev a.names) with hold := none}
      have step : Step C st st' := Step.mismatch on dv use k
      exact ⟨st',moved_plain rp fr (Reach.one step) (by simp [st',State.withDev,hr]) rfl rfl rfl rfl rfl
        ⟨rfl,rfl⟩ rfl (.inl rfl),fun x af rq => ⟨st',Reach.one step,rq,sm.out.trans af.out,
          fun e => absurd (Option.some.inj e) same,facts⟩⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
