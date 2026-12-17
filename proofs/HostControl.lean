import HostSite

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Policy, authorization, publication and revocation of the controller. -/

variable {C : Crypto} {w : World} {st : State}

/-- The controller holds the two handles of one epoch. -/
structure Wired (w : World) : Prop where
  a : w.ctl.a = ⟨.alice,w.ctl.depth⟩
  b : w.ctl.b = ⟨.bob,w.ctl.depth⟩

/-- Policy, site and controller fields may change without the devices. -/
theorem Rep.outer (h : Rep w st) {v : World} {st' : State} (vs : v.store = w.store)
    (va : v.anchor = w.anchor) (vg : v.staged = w.staged) (vh : v.handle = w.handle)
    (sd : st'.dev = st.dev) (sr : st'.ready = st.ready) (ss : st'.sent = st.sent)
    (site : st'.site = v.site)
    (policy : ∀ p, v.policy = some p → st'.epoch = p.epoch ∧ st'.off = p.revoked) : Rep v st' where
  dev := fun r => by rw [sd,vs]; exact h.dev r
  own := fun r s hs => by
    have o := h.own r s (vs ▸ hs)
    exact ⟨o.role,fun a x hx => by rw [ss]; exact o.saved a x hx,o.place,
      fun k t hk hn ht => by rw [sr]; exact o.successor k t hk (vs ▸ hn) (vg ▸ ht)⟩
  cached := fun r s k f => by
    rw [vh] at k ⊢
    exact h.cached r s k ⟨vs ▸ f.here,vh ▸ f.generation,vh ▸ f.mark,by rw [← va,← vh]; exact f.anchor⟩
  live := fun r s a k f x hx => by
    rw [vh] at k hx
    rw [ss]
    exact h.live r s a k ⟨vs ▸ f.here,vh ▸ f.generation,vh ▸ f.mark,by rw [← va,← vh]; exact f.anchor⟩ x hx
  site := site
  policy := policy
  opened := fun r k => by rw [vh] at k; rw [vs]; exact h.opened r k
  backed := fun r s k hs g m => by
    rw [vh] at k g m; rw [va]; exact h.backed r s k (vs ▸ hs) g m
  aim := fun r s p hs => h.aim r s p (vs ▸ hs)

theorem sat_floor {Q : Nat × Nat → World → Prop} {E : World → Prop}
    (k : ∀ p, w.policy = some p → Q (p.sender,p.receiver) w) (x : E w) :
    Sat Controller.floor w Q E := by
  unfold Controller.floor Policy.read
  refine sat_bind (sat_mayRefuse (sat_bind (sat_bind (sat_find _ (fun p hp => sat_pure _ ?_) x))) x)
  exact sat_bind (sat_mayRefuse (sat_pure _ (k p hp)) x)

theorem sat_history {Q : List Nat → World → Prop} {E : World → Prop}
    (k : ∀ p, w.policy = some p → Q [p.prior,p.pending] w) (x : E w) :
    Sat Controller.history w Q E := by
  unfold Controller.history Policy.read
  refine sat_bind (sat_bind (sat_find _ (fun p hp => sat_pure _ ?_) x))
  exact sat_bind (sat_mayRefuse (sat_pure _ (k p hp)) x)

theorem sat_edit {Q : Unit → World → Prop} {E : World → Prop} (f : Policy → Policy)
    (k : ∀ p, w.policy = some p → Q () {w with policy := some (f p)}) (x : E w) :
    Sat (Policy.edit f) w Q E := by
  refine sat_access _ ?_ x
  intro a v e
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨p,hp,_,rfl⟩ := e
  exact k p hp

/-- A new stamp is staged together with the edits of the same transaction. -/
theorem sat_stage {Q : Nat → World → Prop} {E : World → Prop}
    (k : ∀ p t, w.policy = some p → w.ctl.disabled = false → (w.ctl.stamp = p.prior ∨ w.ctl.stamp = p.pending) →
      Q t {w with policy := some {p with prior := w.ctl.stamp, pending := t}}) (x : E w) :
    Sat Controller.stage w Q E := by
  unfold Controller.stage
  refine sat_bind (sat_self _ (sat_ite (fun _ => sat_raise x) fun on => ?_))
  refine sat_bind (sat_bind (sat_self _ (sat_bind (sat_history (fun p hp => sat_pure _ ?_) x))))
  refine sat_ite (fun _ => sat_raise x) fun mem => ?_
  refine sat_bind (sat_token (fun t => ?_) x)
  refine sat_bind (sat_self _ (sat_bind (sat_edit _ (fun p' hp' => sat_pure _ ?_) x)))
  cases hp.symm.trans hp'
  exact k p (t+1) hp (by simpa using on) (Decidable.or_iff_not_imp_left.mpr (by simpa using mem))

theorem publish_sat (h : Rep w st) (serial : Nat) (names : List Nat)
    (spend : names = [] ∨ ∃ b, st.hold = some (b,true) ∧ names = b.names ∧ names ≠ [] ∧
      b.label = w.ctl.label) :
    Sat (Controller.publish serial names) w (fun _ v => ∃ st', Reach C st st' ∧ Rep v st' ∧
      (names = [] → st'.box = st.box) ∧
      (names ≠ [] → ∀ b, st.hold = some (b,true) → st'.box = some (.batch b))) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Controller.publish marksOf
  refine sat_bind (sat_self _ (sat_bind (sat_self _ (sat_bind (sat_bind (sat_attr _ _ ?_))))))
  refine sat_bind (sat_attr _ _ (sat_pure _ ?_))
  generalize ((w.handle w.ctl.a).mark,(w.handle w.ctl.b).mark) = marks
  have keepPolicy : ∀ p p' : Policy, w.policy = some p → p'.epoch = p.epoch → p'.revoked = p.revoked →
      Rep {w with policy := some p'} st := by
    intro p p' hp e1 e2
    refine h.outer rfl rfl rfl rfl rfl rfl rfl h.site ?_
    intro q hq
    cases hq
    rw [e1,e2]; exact h.policy p hp
  have back : ∀ q, (Part.policy).restore w {w with policy := q} = w := fun _ => rfl
  refine sat_bind (sat_transaction _ _ ?_ E)
  have E' : Safe C st ((Part.policy).restore w w) := E
  refine sat_bind (sat_find _ (fun p hp => ?_) E')
  refine sat_bind (sat_self _ (sat_bind (sat_self _ (sat_bind (sat_floor (fun _ _ => ?_) E')))))
  refine sat_ite (fun _ => sat_bind (sat_raise E')) fun ok => ?_
  have ep : p.epoch = w.ctl.depth := by
    by_cases k : p.epoch = w.ctl.depth
    · exact k
    · exact absurd (.inr (.inl k)) ok
  refine sat_bind (sat_edit _ (fun p' hp' => ?_) E')
  cases hp.symm.trans hp'
  refine sat_stage (fun p1 t hp1 _ _ => ?_) E
  cases hp1
  have r1 := keepPolicy p {p with
    sender := marks.1, receiver := marks.2, prior := w.ctl.stamp, pending := t} hp rfl rfl
  refine ⟨?_,Safe.self r1,E⟩
  refine sat_bind (sat_self _ (sat_bind ?_))
  unfold Controller.commit
  refine sat_bind (sat_bind (sat_self _ (sat_bind (sat_self _ (sat_bind (sat_self _ (sat_bind
    (sat_self _ ?_))))))))
  refine witness_sat _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (Safe.self r1) ?_
  intro row next hs _ ap lab _
  have at_ : st.site = some row := h.site.trans hs
  let p2 : Policy := {p with
    sender := marks.1, receiver := marks.2, prior := w.ctl.stamp, pending := t}
  have final : ∀ (st' : State), Step C st st' → st'.dev = st.dev → st'.ready = st.ready →
      st'.sent = st.sent → st'.site = some next → st'.epoch = st.epoch → st'.off = st.off →
      ∀ c, Rep {w with policy := some p2, site := some next, ctl := c} st' := by
    intro st' _ e1 e2 e3 e4 e5 e6 c
    refine h.outer rfl rfl rfl rfl e1 e2 e3 e4 ?_
    intro q hq
    cases hq
    rw [e5,e6]; exact h.policy p hp
  rcases spend with rfl|⟨b,held,nb,ne,bl⟩
  · let st' : State := {st with site := some next}
    have step : Step C st st' := Step.site _ at_ rfl ap
    have f := final st' step rfl rfl rfl rfl rfl rfl
    refine ⟨⟨st',Reach.one step,f w.ctl⟩,?_⟩
    refine sat_bind (sat_setSelf _ (sat_pure _ (sat_pure _ ?_)))
    exact ⟨st',Reach.one step,f _,fun _ => rfl,fun c => absurd rfl c⟩
  · have l := lab rfl ne
    have empty : names.isEmpty = false := by cases names <;> simp_all
    simp only [empty,Bool.false_eq_true,ite_false,Option.some.injEq] at l
    have eep : w.ctl.depth = st.epoch := by rw [(h.policy p hp).1]; exact ep.symm
    let st' : State := {st with site := some next, hold := none, box := some (.batch b)}
    have on : st.off = false := by
      rw [(h.policy p hp).2]
      cases hr : p.revoked with
      | false => rfl
      | true => exact absurd (.inr (.inr (.inr (.inl hr)))) ok
    have step : Step C st st' := Step.spend _ on at_ rfl held nb eep (by rw [bl,l.1,eep])
      (by rw [bl,l.1]; exact l.2) ap
    have f := final st' step rfl rfl rfl rfl rfl rfl
    refine ⟨⟨st',Reach.one step,f w.ctl⟩,?_⟩
    refine sat_bind (sat_setSelf _ (sat_pure _ (sat_pure _ ?_)))
    refine ⟨st',Reach.one step,f _,fun c => absurd c ne,fun _ b' e => ?_⟩
    rw [held] at e; cases e; rfl

theorem sat_identities {Q : Nat × Nat → World → Prop} {E : World → Prop} (a b : Ref)
    (label depth : Nat)
    (k : (w.handle a).identity ≠ 0 → (w.handle b).identity ≠ 0 → (w.handle a).label = label →
      (w.handle b).label = label → (w.handle a).depth = depth → (w.handle b).depth = depth →
      Q ((w.handle a).identity,(w.handle b).identity) w)
    (x : E w) : Sat (identities a b label depth) w Q E := by
  have one : ∀ (dev : Ref) (role : Role), Sat (do
      let t1 ← attr dev Handle.role
      let t3 ← (if (decide (t1 ≠ role)) then pure true else do
        let t2 ← attr dev Handle.label
        pure (decide (t2 ≠ label)))
      let t5 ← (if t3 then pure true else do
        let t4 ← attr dev Handle.depth
        pure (decide (t4 ≠ depth)))
      let t7 ← (if t5 then pure true else do
        let i ← attr dev Handle.identity
        pure (decide (i = 0)))
      if t7 then raise else pure () : M Unit) w (fun _ v => v = w ∧ (w.handle dev).label = label ∧
        (w.handle dev).depth = depth ∧ (w.handle dev).identity ≠ 0) E := by
    intro dev role
    refine sat_bind (sat_attr _ _ (sat_bind (sat_orAttr _ _ _ (sat_bind (sat_orAttr _ _ _
      (sat_bind (sat_orAttr _ _ _ ?_)))))))
    refine sat_ite (fun _ => sat_raise x) fun c => sat_pure _ ?_
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,ne_eq,Decidable.not_not] at c
    exact ⟨rfl,c.1.1.2,c.1.2,c.2⟩
  unfold identities
  refine sat_bind ?_
  unfold each each each
  refine sat_bind ((one a .alice).mono ?_ fun _ h => h)
  rintro _ v ⟨ev,a1,a2,a3⟩
  subst ev
  refine sat_bind ((one b .bob).mono ?_ fun _ h => h)
  rintro _ v ⟨ev,b1,b2,b3⟩
  subst ev
  exact sat_pure _ (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_pure _ (k a3 b3 a1 b1 a2 b2))))))

theorem apply_kind0 {row next : SiteRow} {q : Commit.Request} (kind : q.kind = 0)
    (h : siteApply row q = some next) : next = row := by
  unfold siteApply at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨l,hl,rfl⟩ := h
  have : l = ledgerOf row := by
    unfold Commit.transaction at hl
    simp only [kind] at hl
    simp only [show ¬ (0 : Nat) = 3 by decide,show ¬ (0 : Nat) = 1 by decide,
      show ¬ (0 : Nat) = 2 by decide,ite_false,bind,Option.bind_eq_some_iff] at hl
    obtain ⟨_,_,_,_,_,_,e⟩ := hl
    exact (Option.some.inj e).symm
  rw [this]; rfl

/-- What an accepted request establishes for the rest of its command. -/
structure Granted (w v : World) (req : Loose Request) (st : State) : Prop where
  rep : Rep v st
  on : st.off = false
  epoch : st.epoch = w.ctl.depth
  ctl : v.ctl = w.ctl
  alive : w.ctl.disabled = false
  a : (v.handle w.ctl.a).identity ≠ 0
  b : (v.handle w.ctl.b).identity ≠ 0
  serial : ∃ p, v.policy = some p ∧ p.serial = serialOf req ∧ p.revoked = false
  label : ∃ p, v.policy = some p ∧ (v.handle w.ctl.a).label = p.label

theorem sat_orDo {c : Bool} {m : M Bool} {Q : Bool → World → Prop} {E : World → Prop}
    (a : c = true → Q true w) (b : c = false → Sat m w Q E) :
    Sat (if c = true then pure true else m) w Q E :=
  sat_ite (fun h => sat_pure _ (a h)) fun h => b (by simpa using h)

theorem authorize_sat (h : Rep w st) (req : Loose Request) {Q : Unit → World → Prop}
    (k : ∀ v, Granted w v req st → Q () v) : Sat (Controller.authorize req) w Q (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Controller.authorize
  refine sat_bind (sat_self _ (sat_ite (fun _ => sat_raise E) fun alive => ?_))
  refine sat_transaction _ _ ?_ E
  have E' : Safe C st ((Part.policy).restore w w) := E
  refine sat_bind (sat_find _ (fun p hp => ?_) E')
  dsimp only
  have back : ∀ v, Rep v st → v.policy = w.policy → Safe C st ((Part.policy).restore w v) := by
    intro v r e
    have : (Part.policy).restore w v = v := by unfold Part.restore; rw [← e]
    rw [this]; exact Safe.self r
  refine sat_bind (Sat.mono (P := fun b v => v = w ∧ (b = false → p.revoked = false))
    (F := fun v => Safe C st ((Part.policy).restore w v)) ?_ ?_ fun _ h => h)
  · exact sat_orDo (fun _ => ⟨rfl,by simp⟩) fun c => sat_bind (sat_self _ (sat_pure _ ⟨rfl,fun _ => c⟩))
  rintro t1 v ⟨ev,f1⟩
  have ev := ev.symm
  subst ev
  refine sat_bind (Sat.mono (P := fun b v => v = w ∧ (b = false → p.revoked = false ∧
    w.ctl.depth = p.epoch)) (F := fun v => Safe C st ((Part.policy).restore w v)) ?_ ?_ fun _ h => h)
  · refine sat_orDo (fun _ => ⟨rfl,by simp⟩) fun c => sat_bind (sat_self _ (sat_pure _ ⟨rfl,fun e => ?_⟩))
    exact ⟨f1 c,by simpa using e⟩
  rintro t2 v ⟨ev,f2⟩
  have ev := ev.symm
  subst ev
  refine sat_bind (Sat.mono (P := fun b v => v = w ∧ (b = false → p.revoked = false ∧
    w.ctl.depth = p.epoch ∧ (w.handle w.ctl.a).identity ≠ 0 ∧ (w.handle w.ctl.b).identity ≠ 0 ∧
    (w.handle w.ctl.a).label = p.label))
    (F := fun v => Safe C st ((Part.policy).restore w v)) ?_ ?_ fun _ h => h)
  · refine sat_orDo (fun _ => ⟨rfl,by simp⟩) fun c => ?_
    refine sat_bind (sat_self _ (sat_bind (sat_self _ (sat_bind (sat_identities _ _ _ _ ?_ E')))))
    intro a b l _ _ _
    refine sat_pure _ ⟨rfl,fun _ => ?_⟩
    simp only [Bool.or_eq_false_iff] at c
    obtain ⟨x,y⟩ := f2 c.1.1.1
    exact ⟨x,y,a,b,l⟩
  rintro t3 v ⟨ev,f3⟩
  have ev := ev.symm
  subst ev
  refine sat_ite (fun _ => sat_raise E') fun c => ?_
  obtain ⟨on,dep,ia,ib,lab⟩ := f3 (by simpa using c)
  have so := h.policy p hp
  have fr : ∀ v, Same w v → Rep v st → ∀ q, v.policy = some q → q = p := by
    intro v s _ q hq
    rw [s.policy,hp] at hq; exact (Option.some.inj hq).symm
  refine sat_bind (sat_bind (sat_floor (fun _ _ => ?_) E'))
  refine sat_bind (sat_self _ (sat_bind (sat_self _ ?_)))
  refine witness_sat _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) E' ?_
  intro row next hs _ ap _ _
  have nr : next = row := apply_kind0 rfl ap
  subst nr
  have same : ({w with site := some next} : World) = w := by rw [← hs]
  rw [same]
  refine ⟨E',?_⟩
  refine sat_bind (sat_self _ (sat_bind (status_satE h back ?_)))
  intro _ v1 _ _ s1 r1 _
  refine sat_bind (sat_self _ (sat_bind (status_satE r1 (fun v r e => back v r (e.trans s1.policy)) ?_)))
  intro _ v2 _ _ s2 r2 _
  have s12 := s1.trans s2
  refine sat_bind (sat_edit _ (fun p' hp' => sat_pure _ ?_) (back v2 r2 s12.policy))
  cases fr v2 s12 r2 p' hp'
  have r3 : Rep {v2 with policy := some {p with serial := serialOf req}} st := by
    refine r2.outer rfl rfl rfl rfl rfl rfl rfl r2.site ?_
    intro q hq
    cases hq
    exact so
  refine ⟨k _ ⟨r3,by rw [so.2]; exact on,by rw [so.1]; exact dep.symm,s12.ctl,by simpa using alive,?_,?_,
    ⟨_,rfl,rfl,on⟩,⟨_,rfl,?_⟩⟩,Safe.self r3,?_⟩
  · show (v2.handle w.ctl.a).identity ≠ 0
    rw [s12.out.identity]; exact ia
  · show (v2.handle w.ctl.b).identity ≠ 0
    rw [s12.out.identity]; exact ib
  · show (v2.handle w.ctl.a).label = p.label
    rw [same_attr s12 Handle.label (fun _ _ => rfl)]; exact lab
  · have : (Part.policy).restore w {v2 with policy := some {p with serial := serialOf req}} = v2 := by
      unfold Part.restore; rw [← s12.policy]
    rw [this]; exact Safe.self r2

/-- A command under the publication wrapper: its result is shown after the site commit. -/
theorem guard_sat {α : Type} (req : Loose Request) {op : M α} (x : α → Shown)
    (h : Sat op w (fun a v => ∃ st', Reach C st st' ∧ Rep v st' ∧ st'.box = some (x a)) (Safe C st)) :
    Sat (Controller.guard req op) w (fun a v => ∃ st', Reach C st st' ∧ Rep v st' ∧
      st'.box = some (x a)) (Safe C st) := by
  unfold Controller.guard
  refine sat_bind (h.mono ?_ fun _ h => h)
  rintro a v ⟨s1,r1,p1,b1⟩
  refine sat_bind ((publish_sat p1 _ [] (.inl rfl)).mono ?_ fun _ h => h.after r1)
  rintro _ u ⟨s2,r2,p2,b2,_⟩
  exact sat_pure _ ⟨s2,r1.trans r2,p2,(b2 rfl).trans b1⟩

/-- A command ended normally with result x, which may now be shown. -/
def Ends (C : Crypto) (st : State) (x : Shown) (v : World) : Prop :=
  ∃ st', Reach C st st' ∧ Rep v st' ∧ st'.box = some x

theorem Done.ends {x : Shown} {v : World} (h : Done C st w x v) : Ends C st x v :=
  h.elim fun s k => ⟨s,k.1,k.2.1,k.2.2.1⟩

theorem start_command (h : Rep w st) (wi : Wired w) (req : Loose Request) :
    Sat (Controller.start C req) w (fun fs v => Ends C st (.frames fs) v) (Safe C st) := by
  unfold Controller.start
  refine guard_sat req Shown.frames (sat_bind (authorize_sat h req fun v g => ?_))
  refine sat_bind (sat_self _ ?_)
  have e : v.ctl.a = st.alice := by rw [g.ctl,wi.a,State.alice,g.epoch]
  refine (core_start g.rep g.on e (by rw [g.ctl]; exact g.a)).mono (fun _ _ d => d.ends) fun _ h => h

theorem receive_command (h : Rep w st) (wi : Wired w) (req : Loose Request)
    (frames : Loose (List (Loose Bytes))) :
    Sat (Controller.receive C req frames) w (fun o v => Ends C st (.reply o) v) (Safe C st) := by
  unfold Controller.receive
  refine guard_sat req Shown.reply (sat_bind (authorize_sat h req fun v g => ?_))
  refine sat_bind (sat_self _ (sat_bind (sat_bind (status_sat g.rep fun i u _ _ s r _ => sat_pure _ ?_))))
  refine sat_ite (fun _ => sat_raise (Safe.self r)) fun _ => sat_bind (sat_self _ ?_)
  have e : u.ctl.b = st.bob := by rw [s.ctl,g.ctl,wi.b,State.bob,g.epoch]
  refine (core_receive r g.on e ?_ frames).mono (fun _ _ d => d.ends) fun _ h => h
  rw [s.out.identity,s.ctl,g.ctl]; exact g.b

theorem finish_command (h : Rep w st) (wi : Wired w) (req : Loose Request) (ack : Loose Bytes) :
    Sat (Controller.finish req ack) w (fun b v => Ends C st (.verdict b) v) (Safe C st) := by
  unfold Controller.finish
  refine guard_sat req Shown.verdict (sat_bind (authorize_sat h req fun v g => ?_))
  refine sat_bind (sat_self _ ?_)
  have e : v.ctl.a = st.alice := by rw [g.ctl,wi.a,State.alice,g.epoch]
  refine (core_finish g.rep g.on e (by rw [g.ctl]; exact g.a) ack).mono (fun _ _ d => d.ends) fun _ h => h

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
