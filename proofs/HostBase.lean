import HostHistory

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! The base of the induction: what provisioning leaves behind in every outcome. -/

variable {C : Crypto} {w : World} {st : State}

/-- Nothing exists for this pair. -/
def World.empty : World where
  store := fun _ => none
  anchor := fun _ => none
  staged := fun _ => none
  stagedAnchor := fun _ => none
  handle := fun _ => .blank
  policy := none
  site := none
  ctl := ⟨0,0,0,0,0,false,⟨.alice,0⟩,⟨.bob,0⟩⟩

/-- Both devices of epoch 0 come from one seed. After an interrupted call one or
both can be missing. No later epoch exists. -/
structure Initial (label limit starts sessions : Nat) (st : State) : Prop where
  epoch : st.epoch = 0
  on : st.off = false
  ready : ∀ r, st.ready r = none
  sent : ∀ r, st.sent r = none
  hold : st.hold = none
  box : st.box = none
  site : ∀ x, st.site = some x → x.low = label ∧ x.high = label + sessions - 1 ∧ x.spent = [] ∧
    x.epoch = 0 ∧ x.serial = 0
  dev : ∃ seed : Bytes, seed.length = 2272 ∧ ∀ r, st.dev r = none ∨
    (r.index = 0 ∧ st.dev r = some (freshDevice seed label 0 limit limit starts sessions r.role none))

/-- Files written so far by provisioning. -/
structure Laid (label limit starts sessions : Nat) (seed : Bytes) (w : World) : Prop where
  stores : ∀ r s, w.store r = some s → r.index = 0 ∧ s.role = r.role ∧ s.intent = none ∧
    s.dev = freshDevice seed label 0 limit limit starts sessions r.role none
  staged : ∀ r, w.staged r = none
  handle : ∀ r, w.handle r = .blank
  policy : w.policy = none
  site : ∀ x, w.site = some x → x.low = label ∧ x.high = label + sessions - 1 ∧ x.spent = [] ∧
    x.epoch = 0 ∧ x.serial = 0

variable {label limit starts sessions : Nat} {seed : Bytes}

/-- Every outcome of provisioning, as a state of the specification. -/
def Created (C : Crypto) (label limit starts sessions : Nat) (w : World) : Prop :=
  ∃ st0 st, Initial label limit starts sessions st0 ∧ Reach C st0 st ∧ Rep w st

theorem Laid.created (h : Laid label limit starts sessions seed w) (len : seed.length = 2272) :
    ∃ st, Initial label limit starts sessions st ∧ Rep w st := by
  let st : State := ⟨fun r => (w.store r).map (·.dev),fun _ => none,w.site,0,false,fun _ => none,none,none⟩
  refine ⟨st,⟨rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,h.site,seed,len,fun r => ?_⟩,?_⟩
  · cases hs : w.store r with
    | none => left; simp [st,hs]
    | some s =>
      right
      obtain ⟨a,_,_,d⟩ := h.stores r s hs
      exact ⟨a,by simp [st,hs,d]⟩
  · have id0 : ∀ r, (w.handle r).identity = 0 := fun r => by rw [h.handle]; rfl
    exact {
      dev := fun _ => rfl
      own := fun r s hs => by
        obtain ⟨_,b,_,d⟩ := h.stores r s hs
        refine ⟨b,fun _ x hx => ?_,fun k hk => ?_,fun k _ hk => ?_⟩
        · rw [d] at hx; cases hx
        · rw [d] at hk; cases hk
        · rw [d] at hk; cases hk
      cached := fun r _ k => absurd (id0 r) k
      live := fun r _ _ k => absurd (id0 r) k
      site := rfl
      policy := fun p hp => by rw [h.policy] at hp; cases hp
      opened := fun r k => absurd (id0 r) k
      backed := fun r _ k => absurd (id0 r) k
      aim := fun r s p hs hp => by
        obtain ⟨_,_,c,_⟩ := h.stores r s hs
        rw [c] at hp; cases hp }

theorem Laid.safe (h : Laid label limit starts sessions seed w) (len : seed.length = 2272) :
    Created C label limit starts sessions w := by
  obtain ⟨st,a,b⟩ := h.created len
  exact ⟨st,st,a,.refl,b⟩

/-- One device of epoch 0 is written, or its file is removed again. -/
theorem create_sat (h : Laid label limit starts sessions seed w) (len : seed.length = 2272)
    (role : Role) :
    Sat (create ⟨role,0⟩ role seed label limit starts sessions) w
      (fun _ v => Laid label limit starts sessions seed v) (Created C label limit starts sessions) := by
  have E := h.safe (C := C) len
  unfold create
  refine sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind
    (sat_mayRefuse ?_ E)) E)) E)) E)
  have one : ∀ i, Laid label limit starts sessions seed (Slot.fill (.final ⟨role,0⟩) w
      (madeStore role seed label limit limit none 0 starts sessions i)) := fun i =>
    ⟨fun r x hx => by
      by_cases e : r = ⟨role,0⟩
      · subst e
        simp only [Slot.fill,put_same,Option.some.injEq] at hx
        subst hx
        exact ⟨rfl,rfl,rfl,rfl⟩
      · simp only [Slot.fill,put_other _ _ _ _ e] at hx
        exact h.stores r x hx,h.staged,h.handle,h.policy,h.site⟩
  have gone : ∀ v, Laid label limit starts sessions seed v →
      Laid label limit starts sessions seed (Slot.erased (.final ⟨role,0⟩) v) := fun v k =>
    ⟨fun r x hx => by
      by_cases e : r = ⟨role,0⟩
      · subst e; simp [Slot.erased] at hx
      · simp only [Slot.erased,put_other _ _ _ _ e] at hx
        exact k.stores r x hx,k.staged,k.handle,k.policy,k.site⟩
  have mark : ∀ v m, Laid label limit starts sessions seed v →
      Laid label limit starts sessions seed (Slot.marked (.final ⟨role,0⟩) v m) := fun v m k =>
    ⟨k.stores,k.staged,k.handle,k.policy,k.site⟩
  refine sat_bind (Sat.mono (P := fun _ v => Laid label limit starts sessions seed v)
    (F := Created C label limit starts sessions) ?_ (fun _ _ k => sat_pure _ k) fun _ k => k)
  refine provision_run _ _ _ _ _ _ _ _ _ _ E E ((gone _ h).safe len) (fun i => ?_)
    fun _ i => mark _ _ (mark _ _ (one _))
  have a := one (i+1)
  exact ⟨a.safe len,(gone _ a).safe len,
    fun m => ⟨(mark _ m a).safe len,(gone _ (mark _ m a)).safe len⟩,
    fun m n => ⟨(mark _ n (mark _ m a)).safe len,(gone _ (mark _ n (mark _ m a))).safe len⟩⟩

/-- provision_pair: in every outcome the files represent a state reached from one
shared seed in epoch 0 without any shown result. -/
theorem provision_sat (client purpose label limit starts sessions : Nat) :
    Sat (provisionPair client purpose label limit starts sessions) .empty
      (fun _ v => Created C label limit starts sessions v)
      (Created C label limit starts sessions) := by
  have zero : ∀ sd, Laid label limit starts sessions sd .empty := fun sd =>
    ⟨by simp [World.empty],fun _ => rfl,fun _ => rfl,rfl,by simp [World.empty]⟩
  have len0 : (List.replicate 2272 (0 : UInt8)).length = 2272 := List.length_replicate
  have E0 : Created C label limit starts sessions .empty := (zero _).safe len0
  unfold provisionPair
  refine sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind (sat_token (fun pair => ?_) E0))
    E0)) E0)
  refine sat_bind (sat_mayRefuse ?_ E0)
  -- The reservation.
  let x0 : SiteRow := ⟨pair+1,label,label+sessions-1,0,0,0,0,false,0,pair+1,[]⟩
  let w1 : World := {World.empty with site := some x0}
  have laid1 : ∀ sd, Laid label limit starts sessions sd w1 := fun sd =>
    ⟨by simp [w1,World.empty],fun _ => rfl,fun _ => rfl,rfl,fun x hx => by
      cases hx; exact ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  have E1 : Created C label limit starts sessions w1 := (laid1 _).safe len0
  unfold reserve connection
  refine sat_bind (sat_bind (sat_mayRefuse ?_ E0))
  dsimp only
  refine sat_ite (fun _ => sat_raise E0) fun _ => ?_
  refine sat_bind (sat_mayRefuse ?_ E0)
  refine sat_transaction _ _ ?_ E0
  have E0' : Created C label limit starts sessions ((Part.site).restore .empty .empty) := E0
  refine sat_bind (sat_mayRefuse (sat_bind (sat_access _ ?_ E0')) E0')
  rintro _ v e
  cases e
  refine sat_pure _ ⟨?_,E1,E0⟩
  show Sat _ w1 _ _
  refine sat_bind (sat_coin (fun seed => ?_) E1)
  by_cases len : seed.length = 2272
  case neg =>
    refine sat_bind ?_
    unfold each
    refine sat_bind (sat_bind ?_)
    unfold create provision
    refine sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse (sat_bind
      (sat_mayRefuse ?_ E1)) E1)) E1)) E1)
    refine sat_bind (sat_bind (sat_mayRefuse ?_ E1))
    dsimp only
    exact sat_ite (fun _ => sat_bind (sat_raise E1)) fun c => absurd (Decidable.not_not.mp c) len
  refine sat_bind ?_
  unfold each each each
  refine sat_bind (sat_bind ((create_sat (C := C) (laid1 seed) len .alice).mono ?_ fun _ h => h))
  intro _ w2 laid2
  refine sat_pure _ (sat_bind (sat_bind ((create_sat (C := C) laid2 len .bob).mono ?_ fun _ h => h)))
  intro _ w3 laid3
  refine sat_pure _ (sat_pure _ ?_)
  obtain ⟨st0,init,rep3⟩ := laid3.created len
  have up : ∀ v, Safe C st0 v → Created C label limit starts sessions v := fun v k =>
    k.elim fun s x => ⟨st0,s,init,x.1,x.2⟩
  -- Both handles are opened and closed again to read the pinned identities.
  refine sat_bind (Sat.mono (F := Safe C st0) (with_core rep3 _ (fun _ s => s = st0) fun v4 r4 _ =>
    with_core r4 _ (fun _ s => s = st0) fun v5 r5 _ => ?_) ?_ up)
  · refine sat_bind (sat_identities _ _ _ _ (fun _ _ _ _ _ _ => ?_) (Safe.self r5))
    unfold marksOf
    refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_pure _ (sat_pure _ ?_))))))
    exact ⟨st0,.refl,r5,rfl⟩
  rintro ⟨pins,marks⟩ v6 ⟨_,_,r6,rfl⟩
  have E6 := up v6 (Safe.self r6)
  dsimp only
  refine sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse ?_ E6)) E6)
  unfold Policy.create
  refine sat_bind (sat_transaction _ _ ?_ E6)
  have E6' : Created C label limit starts sessions ((Part.policy).restore v6 v6) := E6
  refine sat_bind (sat_token (fun t => ?_) E6')
  refine sat_bind (sat_access _ ?_ E6')
  intro _ v7 e
  split at e
  case isFalse => cases e
  cases e
  let w7 : World := {v6 with policy := some ⟨pair+1,client,purpose,0,0,false,label,pins.1,pins.2,
      marks.1,marks.2,pair+1,t+1⟩}
  have r7 : Rep w7 _ :=
    r6.outer rfl rfl rfl rfl rfl rfl rfl r6.site (by
      intro p hp; cases hp; exact ⟨init.epoch,init.on⟩)
  refine sat_pure _ ⟨?_,up _ (Safe.self r7),E6⟩
  refine sat_bind (witness_sat _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (up _ (Safe.self r7)) ?_)
  intro row next hs _ ap _ _
  have step := Step.site (C := C) _ (r7.site.trans hs) rfl ap
  have k : Created C label limit starts sessions {w7 with site := some next} :=
    up _ ⟨_,Reach.one step,r7.outer rfl rfl rfl rfl rfl rfl rfl rfl r7.policy⟩
  exact ⟨k,sat_pure _ k⟩

/-- The process that provisioned the pair has ended, however it ended. -/
def provisioned (client purpose label limit starts sessions : Nat) (e : Env) : Process :=
  ⟨(provisionPair client purpose label limit starts sessions e .empty).2.2.lost,false⟩

/-- The complete statement. For any samples, tokens, faults, caller behaviour and
restarts, what the registered controller shows is the shown part of one history
of the specification from a common fresh seed. -/
theorem every_history (C : Crypto) (client purpose label limit starts sessions : Nat) (e : Env)
    (cs : List (Command × Env)) :
    let run := (provisioned client purpose label limit starts sessions e).history C cs
    ∃ st0 st, Initial label limit starts sessions st0 ∧ History C st0 run.2 st ∧
      Represents run.1 st := by
  intro run
  have k := provision_sat (C := C) client purpose label limit starts sessions e
  have base : Created C label limit starts sessions
      (provisionPair client purpose label limit starts sessions e .empty).2.2 := by
    revert k
    rcases provisionPair client purpose label limit starts sessions e .empty with ⟨r,e',v⟩
    cases r <;> exact id
  obtain ⟨st0,st1,a,b,c⟩ := base
  obtain ⟨st2,x,y⟩ := history_exact (C := C) (provisioned client purpose label limit starts sessions e)
    (st := st1) ⟨c.lost,by simp [provisioned]⟩ cs
  exact ⟨st0,st2,a,(History.refl.reach b).trans x,y⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
