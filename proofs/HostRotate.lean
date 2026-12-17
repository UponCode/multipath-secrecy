import HostSuccessor

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! The two rotation commands of the controller. -/

variable {C : Crypto} {w : World} {st : State}

theorem offer_command (h : Rep w st) (wi : Wired w) (req : Loose Request) :
    Sat (Controller.offer C req) w (fun d v => Ends C st (.document d) v) (Safe C st) := by
  unfold Controller.offer
  refine guard_sat req Shown.document (sat_bind (authorize_sat h req fun v g => ?_))
  refine sat_bind (sat_bind (sat_self _ (sat_bind (sat_self _ ?_))))
  have ea : v.ctl.a = st.alice := by rw [g.ctl,wi.a,State.alice,g.epoch]
  have en : (Ref.mk .alice (v.ctl.depth + 1)) = v.ctl.a.next := by
    rw [ea,g.ctl,← g.epoch]; rfl
  rw [en]
  refine offer_sat g.rep g.on ea (by rw [g.ctl]; exact g.a) ?_
  intro o u s1 r1 p1 e1 f1 _ l1 _
  have E : Safe C st u := ⟨s1,r1,p1⟩
  cases o with
  | none => exact sat_raise E
  | some a =>
    refine sat_ite (fun _ => sat_raise E) fun ok => sat_pure _ ?_
    obtain ⟨d,k,hd,hk,mine,doc⟩ := l1 a rfl (by simpa using ok)
    have ea1 : v.ctl.a = s1.alice := by rw [ea]; simp [State.alice,e1]
    let s2 : State := {s1 with box := some (.document a.document)}
    have step : Step C s1 s2 := by
      have := Step.offered (C := C) (by rw [f1]; exact g.on) (ea1 ▸ hd) hk mine
      rw [doc] at this; exact this
    exact ⟨s2,.step r1 step,p1.outer rfl rfl rfl rfl rfl rfl rfl p1.site p1.policy,rfl⟩

/-- What a status report `open` says about the store behind the handle. -/
theorem open_facts {r : Ref} {s : Store} (h : Rep w st) (kn : (w.handle r).identity ≠ 0)
    (fr : Fresh w r s) (op : stateOf (w.handle r) s.dev = .open) :
    st.dev r = some s.dev ∧ Usable s.dev ∧ Serving s.dev := by
  obtain ⟨a,b,c,d,e,_,_⟩ := stateOf_open op
  have co := h.cached r s kn fr
  exact ⟨by rw [h.dev,fr.here]; rfl,co.usable a c b,e,d⟩

/-- The site commit that follows a change of epoch. -/
theorem commit_empty (h : Rep w st) (epoch serial : Nat) (marks : Nat × Nat) (pending : Nat) :
    Sat (Controller.commit epoch serial marks pending []) w (fun _ v => ∃ st', Reach C st st' ∧
      Rep v st' ∧ st'.box = st.box) (Safe C st) := by
  unfold Controller.commit
  refine sat_bind (sat_bind (sat_self _ (sat_bind (sat_self _ (sat_bind (sat_self _ (sat_bind
    (sat_self _ ?_))))))))
  refine witness_sat _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (Safe.self h) ?_
  intro row next hs _ ap _ _
  let st' : State := {st with site := some next}
  have step : Step C st st' := Step.site _ (h.site.trans hs) rfl ap
  have r : ∀ c, Rep {w with site := some next, ctl := c} st' := fun c =>
    h.outer rfl rfl rfl rfl rfl rfl rfl rfl h.policy
  exact ⟨⟨st',Reach.one step,r w.ctl⟩,
    sat_bind (sat_setSelf _ (sat_pure _ ⟨st',Reach.one step,r _,rfl⟩))⟩

theorem rotate_command (h : Rep w st) (wi : Wired w) (req : Loose Request) (ticket : Loose Bytes) :
    Sat (Controller.rotate C req ticket) w (fun n v => Ends C st (.epoch n) v) (Safe C st) := by
  unfold Controller.rotate
  refine sat_bind (authorize_sat h req fun v g => ?_)
  refine sat_bind (sat_self _ (sat_bind (sat_self _ ?_)))
  dsimp only
  have ea : v.ctl.a = st.alice := by rw [g.ctl,wi.a,State.alice,g.epoch]
  have eb : v.ctl.b = st.bob := by rw [g.ctl,wi.b,State.bob,g.epoch]
  have ia : (v.handle st.alice).identity ≠ 0 := by rw [← ea,g.ctl]; exact g.a
  have ib : (v.handle st.bob).identity ≠ 0 := by rw [← eb,g.ctl]; exact g.b
  obtain ⟨p,hp,hserial,hon⟩ := g.serial
  have pe := g.rep.policy p hp
  rw [ea,eb]
  refine sat_bind (sat_query g.rep (by locally) (fun a d => a = d.record) ?_ ?_)
  · intro s fr; exact ask_at _ fr.here ⟨rfl,rfl⟩ trivial
  rintro record v1 s fr s1 r1 er
  have E1 := Safe.self (C := C) r1
  cases record with
  | none => exact sat_raise E1
  | some rec =>
  refine sat_ite (fun _ => sat_raise E1) fun ok => ?_
  have ok : rec.issuer = true ∧ ticket = .val rec.document := by
    simpa [Loose.is] using ok
  have da : st.dev st.alice = some s.dev := by rw [g.rep.dev,fr.here]; rfl
  refine sat_bind (sat_self _ ?_)
  have depth : v1.ctl.depth + 1 = st.epoch + 1 := by rw [s1.ctl,g.ctl,g.epoch]
  rw [depth]
  have na : (Ref.mk .alice (st.epoch+1)) = st.alice.next := rfl
  have nb : (Ref.mk .bob (st.epoch+1)) = st.bob.next := rfl
  rw [na,nb]
  refine sat_bind (sat_bind (offer_sat r1 g.on rfl (by rw [s1.out.identity]; exact ia) ?_))
  intro o v2 t2 a2 r2 e2 f2 o2 _ keep
  have E2 : Safe C st v2 := ⟨t2,a2,r2⟩
  refine sat_bind (sat_need _ (fun ans _ => sat_pure _ ?_) E2)
  refine sat_ite (fun _ => sat_raise E2) fun _ => ?_
  have d2 : t2.dev st.alice = some s.dev := keep s.dev da (by rw [← er]; simp)
  have b2 : st.bob = t2.bob := by simp [State.bob,e2]
  refine sat_bind (Sat.mono (F := Safe C t2) (status_sat r2 fun i v3 s3 f3 sm3 rp3 re3 => ?_)
    (fun _ _ h => h) fun _ h => h.after a2)
  -- Freeze Bob if he still serves requests.
  have frozen : ∀ (K : M Nat) (Q : Nat → World → Prop), (∀ v4 t4, Reach C t2 t4 → Rep v4 t4 →
      Out v2 v4 → t4.dev st.alice = some s.dev → Sat K v4 Q (Safe C st)) → Sat (do
        let () ← (if (decide (i.state = Word.open)) then do
            let _ ← Core.prepareRotation st.bob
            pure ()
          else do
            pure ())
        K) v3 Q (Safe C st) := by
    intro K Q k
    refine sat_bind (sat_ite (fun _ => ?_) fun _ => sat_pure _ (k v3 t2 .refl rp3 sm3.out d2))
    refine sat_bind (Sat.mono (F := Safe C t2) (prepare_sat rp3 (by rw [f2]; exact g.on) b2
      (by rw [sm3.out.identity,o2.identity,s1.out.identity]; exact ib)
      fun v4 t4 a4 r4 o4 k4 => sat_pure _ (k v4 t4 a4 r4 (sm3.out.trans o4) ?_))
      (fun _ _ h => h) fun _ h => h.after a2)
    rw [k4 _ (by intro c; cases c)]; exact d2
  refine frozen _ _ fun v4 t4 a4 r4 o4 d4 => ?_
  have a24 := a2.trans a4
  have E4 : Safe C st v4 := ⟨t4,a24,r4⟩
  have pol4 : v4.policy = some p := by rw [o4.policy,o2.policy,s1.policy]; exact hp
  have pe4 := r4.policy p pol4
  have e4 : t4.epoch = st.epoch := pe4.1.trans pe.1.symm
  have f4 : t4.off = false := pe4.2.trans hon
  have ib4 : (v4.handle st.bob).identity ≠ 0 := by
    rw [o4.identity,o2.identity,s1.out.identity]; exact ib
  have bb4 : st.bob = t4.bob := by simp [State.bob,e4]
  have aa4 : st.alice = t4.alice := by simp [State.alice,e4]
  rw [ok.2]
  refine sat_bind (sat_bind (sat_pure _ ?_))
  -- Bob takes exactly the recorded document.
  unfold Core.takeRotation Core.rotationAllowed Core.transition
  refine sat_bind (sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_pure _ ?_))))))
  refine sat_ite (fun _ => sat_raise E4) fun _ => sat_pure _ ?_
  refine sat_bind (sat_side _ (fun _ => ?_) E4)
  refine sat_bind (sat_bind (Sat.mono (F := Safe C t4) (status_sat r4 fun i5 v5 _ _ sm5 r5 _ => ?_)
    (fun _ _ h => h) fun _ h => h.after a24))
  refine sat_pure _ ?_
  refine sat_ite (fun _ => sat_raise ⟨t4,a24,r5⟩) fun _ => ?_
  have nb4 : st.bob.next = t4.bob.next := by rw [← bb4]
  refine Sat.mono (F := Safe C t4) (takeover_sat r5 f4 bb4 (by rw [sm5.out.identity]; exact ib4)
    rec.document (by rw [← aa4]; exact d4) er.symm ok.1 rfl
    fun taken v6 t6 a6 r6 e6 f6 o6 l6 => ?_) (fun _ _ h => h) fun _ h => h.after a24
  have a06 := a24.trans a6
  have E6 : Safe C st v6 := ⟨t6,a06,r6⟩
  have pol6 : v6.policy = some p := by rw [o6.policy,sm5.out.policy]; exact pol4
  have ctl6 : v6.ctl = w.ctl := by
    rw [o6.ctl,sm5.out.ctl,o4.ctl,o2.ctl,s1.out.ctl]; exact g.ctl
  have e06 : t6.epoch = st.epoch := e6.trans e4
  have f06 : t6.off = false := f6.trans f4
  refine sat_bind (sat_ite (fun _ => ?_) fun ok6 => sat_pure _ ?_)
  · exact sat_bind (Sat.mono (F := Safe C t6) (fail_sat r6) (fun _ _ h => h) fun _ h => h.after a06)
  have left6 := l6 (by simpa using ok6)
  unfold nextLabel
  refine sat_bind (sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise E6)))
  refine sat_bind (Sat.mono (F := Safe C t6) (with_core r6 _
    (fun _ s => s.box = some (.epoch (st.epoch+1))) fun v7 r7 o7 =>
    with_core r7 _ (fun _ s => s.box = some (.epoch (st.epoch+1))) fun v8 r8 o8 => ?_) ?_
    fun _ h => h.after a06)
  rotate_left
  · rintro _ u ⟨t9,a9,r9,b9⟩
    exact sat_pure _ ⟨t9,a06.trans a9,r9,b9⟩
  have E8 := Safe.self (C := C) r8
  have pol8 : v8.policy = some p := by rw [o8.policy,o7.policy]; exact pol6
  have ctl8 : v8.ctl = w.ctl := by rw [o8.ctl,o7.ctl]; exact ctl6
  have xa : st.alice.next = t6.alice.next := by simp [State.alice,e06]
  have yb : st.bob.next = t6.bob.next := by simp [State.bob,e06]
  have bb : st.bob = t6.bob := by simp [State.bob,e06]
  refine sat_bind (sat_identities _ _ _ _ (fun ix iy _ _ _ _ => ?_) E8)
  refine sat_bind (sat_bind (sat_attr _ _ ?_))
  refine activate_sat r8 f06 xa ix _ _ (bb ▸ left6) fun word v9 t9 a9 r9 e9 f9 o9 => ?_
  refine sat_bind (sat_ite (fun _ => ?_) fun _ => sat_pure _ ?_)
  · exact sat_bind (Sat.mono (F := Safe C t9) (fail_sat r9) (fun _ _ h => h) fun _ h => h.after a9)
  refine sat_bind (Sat.mono (F := Safe C t9) (status_sat r9 fun i10 v10 _ _ s10 r10 _ => ?_)
    (fun _ _ h => h) fun _ h => h.after a9)
  have iy9 : (v9.handle st.bob.next).identity ≠ 0 := by rw [o9.identity]; exact iy
  have ix9 : (v9.handle st.alice.next).identity ≠ 0 := by rw [o9.identity]; exact ix
  -- The receiver's successor is released if it waits.
  have released : ∀ (K : M Unit) (Q : Unit → World → Prop), (∀ v11 t11, Reach C t9 t11 →
      Rep v11 t11 → t11.epoch = t9.epoch → t11.off = t9.off → Out v9 v11 →
      Sat K v11 Q (Safe C t6)) → Sat (do
        let () ← (if (decide (i10.state = Word.waitingActivation)) then do
            let _ ← Core.resume st.bob.next ((v6.handle st.alice).label + 1) (st.epoch + 1)
            pure ()
          else do
            pure ())
        K) v10 Q (Safe C t6) := by
    intro K Q k
    refine sat_bind (sat_ite (fun _ => ?_) fun _ => sat_pure _ (k v10 t9 .refl r10 rfl rfl s10.out))
    refine sat_bind (Sat.mono (F := Safe C t9) (resume_sat r10 (f9.trans f06)
      (yb.trans (by simp [State.bob,e9])) (by rw [s10.out.identity]; exact iy9) _ _
      fun v11 t11 a11 r11 e11 f11 o11 => sat_pure _ (k v11 t11 a11 r11 e11 f11 (s10.out.trans o11)))
      (fun _ _ h => h) fun _ h => h.after a9)
  refine released _ _ fun v11 t11 a11 r11 e11 f11 o11 => ?_
  have a6b := a9.trans a11
  have ix11 : (v11.handle st.alice.next).identity ≠ 0 := by rw [o11.identity]; exact ix9
  have iy11 : (v11.handle st.bob.next).identity ≠ 0 := by rw [o11.identity]; exact iy9
  have ep11 : t11.epoch = st.epoch := (e11.trans e9).trans e06
  have on11 : t11.off = false := (f11.trans f9).trans f06
  refine sat_bind (Sat.mono (F := Safe C t11) (status_sat r11 fun i12 v12 s12 f12 sm12 r12 re12 => ?_)
    (fun _ _ h => h) fun _ h => h.after a6b)
  have pol12 : v12.policy = some p := by
    rw [sm12.policy,o11.policy,o9.policy]; exact pol8
  have ctl12 : v12.ctl = w.ctl := by rw [sm12.ctl,o11.ctl,o9.ctl]; exact ctl8
  refine sat_bind (Sat.mono (P := fun b v => v.policy = some p ∧ v.ctl = w.ctl ∧ Rep v t11 ∧
      (b = false → ∃ a b : Device, t11.dev st.alice.next = some a ∧ t11.dev st.bob.next = some b ∧
        Usable a ∧ Usable b ∧ Serving b))
    (F := Safe C t6) ?_ ?_ fun _ h => h)
  · refine sat_orDo (fun _ => ⟨pol12,ctl12,r12,by simp⟩) fun opx => ?_
    refine sat_bind (Sat.mono (F := Safe C t11) (status_sat r12 fun i13 v13 s13 f13 sm13 r13 re13 => ?_)
      (fun _ _ h => h) fun _ h => h.after a6b)
    refine sat_pure _ ⟨sm13.policy.trans pol12,sm13.ctl.trans ctl12,r13,fun opy => ?_⟩
    have fx := open_facts r11 ix11 f12 (by rw [← re12.state]; simpa using opx)
    have fy := open_facts r12 (by rw [sm12.out.identity]; exact iy11) f13
      (by rw [← re13.state]; simpa using opy)
    exact ⟨_,_,fx.1,fy.1,fx.2.1,fy.2.1,fy.2.2⟩
  rintro bad v14 ⟨pol14,ctl14,r14,facts⟩
  have E14 : Safe C t6 v14 := ⟨t11,a6b,r14⟩
  refine sat_bind (sat_ite (fun _ => ?_) fun good => sat_pure _ ?_)
  · exact sat_bind (Sat.mono (F := Safe C t11) (fail_sat r14) (fun _ _ h => h) fun _ h => h.after a6b)
  obtain ⟨da',db',hda,hdb,ua,ub,sv⟩ := facts (by simpa using good)
  -- The epoch changes in one policy transaction.
  let t12 : State := {t11 with epoch := t11.epoch + 1, hold := none, box := some (.epoch (t11.epoch + 1))}
  have xn : t11.alice.next = st.alice.next := by simp [State.alice,ep11]
  have yn : t11.bob.next = st.bob.next := by simp [State.bob,ep11]
  have step : Step C t11 t12 := Step.advance on11 (xn ▸ hda) (yn ▸ hdb) ua ub sv
  have newPolicy : ∀ q : Policy, q.epoch = st.epoch + 1 → q.revoked = false →
      Rep {v14 with policy := some q} t12 := by
    intro q e1 e2
    refine r14.outer rfl rfl rfl rfl rfl rfl rfl r14.site ?_
    intro q' hq'
    cases hq'
    exact ⟨by rw [e1]; simp [t12,ep11],by rw [e2]; exact on11⟩
  have E' : Safe C t6 ((Part.policy).restore v14 v14) := E14
  refine sat_bind (sat_transaction _ _ ?_ E14)
  refine sat_bind (sat_self _ (sat_bind (sat_access _ ?_ E')))
  intro n v15 e
  simp only [pol14,Option.map_some,Option.some.injEq] at e
  have dnow : v14.ctl.depth = st.epoch := by rw [ctl14]; exact g.epoch.symm
  split at e
  case isFalse =>
    cases e
    exact sat_ite (fun _ => sat_raise E') fun c => absurd (by decide) c
  cases e
  refine sat_ite (fun c => absurd c (by decide)) fun _ => ?_
  unfold marksOf
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_pure _ ?_)))))
  refine sat_bind (sat_edit _ (fun q hq => ?_) E14)
  cases hq
  refine sat_bind (sat_stage (fun q t hq _ _ => ?_) E14)
  cases hq
  refine sat_pure _ ⟨?_,⟨t12,.step a6b step,newPolicy _ rfl ?_⟩,E14⟩
  · refine sat_bind (Sat.mono (F := Safe C t12) (commit_empty (newPolicy _ rfl ?_) _ _ _ _) ?_
      fun _ h => h.after (.step a6b step))
    · exact hon
    · rintro _ u ⟨t13,a13,r13,b13⟩
      refine sat_pure _ ⟨t13,(Reach.step a6b step).trans a13,r13,b13.trans ?_⟩
      simp [t12,ep11]
  · exact hon

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
