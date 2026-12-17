import HostControl

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Revocation, settlement, recovery and the release of a batch. -/

variable {C : Crypto} {w : World} {st : State}

/-- A normal end means that the local stop is durable. Any other end leaves
some of the two records, never a result. -/
theorem revoke_sat (h : Rep w st) : Sat Controller.revoke w (fun _ v => ∃ st', Reach C st st' ∧
    Rep v st' ∧ st'.off = true) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Controller.revoke
  refine sat_bind (sat_setSelf _ ?_)
  have h1 : Rep {w with ctl := {w.ctl with disabled := true}} st :=
    h.outer rfl rfl rfl rfl rfl rfl rfl h.site h.policy
  generalize ({w with ctl := {w.ctl with disabled := true}} : World) = u at h1
  have E1 := Safe.self (C := C) h1
  refine sat_bind (sat_bind (sat_attempt _ ?_))
  refine (Sat.mono (P := fun _ v => ∃ st', Reach C st st' ∧ Rep v st' ∧ st'.off = true)
    (F := Safe C st) ?_ ?_ ?_)
  · refine sat_transaction _ _ ?_ E1
    have E' : Safe C st ((Part.policy).restore u u) := E1
    refine sat_bind (sat_self _ (sat_bind (sat_access _ ?_ E')))
    intro n v e
    cases hp : u.policy with
    | none => simp [hp] at e
    | some p =>
      simp only [hp,Option.map_some,Option.some.injEq] at e
      by_cases same : p.pair = u.ctl.pair
      · rw [decide_eq_true same] at e
        simp only [ite_true,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        refine sat_ite (fun c => absurd c (by decide)) fun _ => sat_pure _ ?_
        let st' : State := {st with off := true}
        have r : Rep {u with policy := some {p with revoked := true}} st' := by
          refine h1.outer rfl rfl rfl rfl rfl rfl rfl h1.site ?_
          intro q hq
          cases hq
          exact ⟨(h1.policy p hp).1,rfl⟩
        have step : Step C st st' := Step.stop
        exact ⟨⟨st',Reach.one step,r,rfl⟩,⟨st',Reach.one step,r⟩,E1⟩
      · simp only [same,decide_false,Bool.false_eq_true,ite_false,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact sat_ite (fun _ => sat_raise E') fun c => absurd (by decide) c
  · intro _ v ⟨s1,r1,p1,o1⟩
    refine sat_pure _ (sat_bind (sat_bind (sat_attempt _ ?_)))
    have E2 : Safe C st v := ⟨s1,r1,p1⟩
    have site (Q : Unit → World → Prop) (q : ∀ v s2, Reach C st s2 → Rep v s2 → s2.off = true → Q () v)
        (E : World → Prop) (e : ∀ v, Safe C st v → E v) : Sat (do
        let _ ← (do let p ← self? Control.pair; let d ← self? Control.depth
                    witness p d 0 (0,0) false true 0 false [] 0 [] none)
        pure ()) v Q E := by
      refine sat_bind (sat_bind (sat_self _ (sat_bind (sat_self _ ?_))))
      refine witness_sat _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) (e _ E2) ?_
      intro row next hs _ ap _ _
      let s2 : State := {s1 with site := some next}
      have step : Step C s1 s2 := Step.site _ (p1.site.trans hs) rfl ap
      have r : Rep {v with site := some next} s2 :=
        p1.outer rfl rfl rfl rfl rfl rfl rfl rfl p1.policy
      exact ⟨e _ ⟨s2,.step r1 step,r⟩,sat_pure _ (q _ s2 (.step r1 step) r o1)⟩
    refine (site (fun _ v => ∃ st', Reach C st st' ∧ Rep v st' ∧ st'.off = true)
      (fun v s2 a b c => ⟨s2,a,b,c⟩) (Safe C st) (fun _ h => h)).mono ?_ ?_
    · rintro _ v2 k
      refine sat_pure _ (sat_ite (fun c => by cases c) fun _ => ?_)
      exact sat_ite (fun c => by cases c) fun _ => sat_pure _ k
    · intro v2 k
      refine ⟨sat_pure _ (sat_ite (fun c => by cases c) fun _ => ?_),k⟩
      exact sat_ite (fun _ => sat_raise k) fun c => absurd rfl c
  · rintro v ⟨s1,r1,p1⟩
    have E2 : Safe C st v := ⟨s1,r1,p1⟩
    refine ⟨sat_pure _ (sat_bind (sat_bind (sat_attempt _ ?_))),E2⟩
    refine (Sat.mono (P := fun _ v => Safe C st v) (F := Safe C st) ?_ ?_ ?_)
    · refine sat_bind (sat_bind (sat_self _ (sat_bind (sat_self _ ?_))))
      refine witness_sat _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) E2 ?_
      intro row next hs _ ap _ _
      let s2 : State := {s1 with site := some next}
      have step : Step C s1 s2 := Step.site _ (p1.site.trans hs) rfl ap
      have r : Rep {v with site := some next} s2 :=
        p1.outer rfl rfl rfl rfl rfl rfl rfl rfl p1.policy
      have k : Safe C st {v with site := some next} := ⟨s2,.step r1 step,r⟩
      exact ⟨k,sat_pure _ k⟩
    · intro _ v2 k
      exact sat_pure _ (sat_ite (fun _ => sat_raise k) fun c => absurd rfl c)
    · intro v2 k
      exact ⟨sat_pure _ (sat_ite (fun _ => sat_raise k) fun c => absurd rfl c),k⟩

theorem fail_sat {α : Type} (h : Rep w st) {Q : α → World → Prop} :
    Sat (Controller.fail : M α) w Q (Safe C st) := by
  unfold Controller.fail
  refine sat_bind ((revoke_sat h).mono ?_ fun _ h => h)
  rintro _ v ⟨s,a,b,_⟩
  exact sat_raise ⟨s,a,b⟩

theorem settle_command (h : Rep w st) (wi : Wired w) (req : Loose Request) (position : Loose Position)
    (retire : Loose Bool) :
    Sat (Controller.settle req position retire) w (fun b v => Ends C st (.settled b) v)
      (Safe C st) := by
  unfold Controller.settle
  refine sat_bind (authorize_sat h req fun v g => ?_)
  refine sat_bind (sat_self _ (sat_bind (sat_bind (status_sat g.rep fun i u _ _ s r _ => sat_pure _ ?_))))
  have E := Safe.self (C := C) r
  refine sat_bind ?_
  unfold samePosition
  split
  case h_2 => exact sat_raise E
  refine sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise E
  refine sat_ite (fun _ => ?_) fun _ => ?_
  · refine sat_ite (fun _ => sat_raise E) fun _ => ?_
    refine sat_bind ((revoke_sat r).mono ?_ fun _ h => h)
    rintro _ x ⟨s1,r1,p1,o1⟩
    let s2 : State := {s1 with box := some (.settled true)}
    have step : Step C s1 s2 := Step.retired o1
    exact sat_pure _ ⟨s2,.step r1 step,p1.outer rfl rfl rfl rfl rfl rfl rfl p1.site p1.policy,rfl⟩
  · refine sat_ite (fun _ => sat_raise E) fun _ => ?_
    refine sat_bind (sat_self _ (sat_bind (sat_self _ ?_)))
    have ea : u.ctl.a = st.alice := by rw [s.ctl,g.ctl,wi.a,State.alice,g.epoch]
    have eb : u.ctl.b = st.bob := by rw [s.ctl,g.ctl,wi.b,State.bob,g.epoch]
    have ia : (u.handle u.ctl.a).identity ≠ 0 := by rw [s.out.identity,s.ctl,g.ctl]; exact g.a
    have ib : (u.handle u.ctl.b).identity ≠ 0 := by rw [s.out.identity,s.ctl,g.ctl]; exact g.b
    refine sat_bind ((core_fence r g.on eb ib _).mono ?_ fun _ h => h)
    rintro _ x ⟨rfl,s1,e,r1,p1,d1,f1,o1⟩
    have ep : s1.epoch = st.epoch ∧ s1.off = st.off := by
      obtain ⟨p,hp,_⟩ := g.serial
      have a := r.policy p (by rw [s.policy]; exact hp)
      have b := p1.policy p (by rw [o1.policy,s.policy]; exact hp)
      exact ⟨b.1.trans a.1.symm,b.2.trans a.2.symm⟩
    have ea1 : u.ctl.a = s1.alice := by rw [ea]; simp [State.alice,ep.1]
    have eb1 : st.bob = s1.bob := by simp [State.bob,ep.1]
    refine sat_bind ((core_settle p1 (by rw [ep.2]; exact g.on) ea1 ?_ _ (by rw [← eb1]; exact d1) f1).mono
      ?_ fun _ h => h.after r1)
    · rw [o1.identity]; exact ia
    rintro _ y ⟨s2,r2,p2,b2,_⟩
    refine sat_bind ((publish_sat p2 _ [] (.inl rfl)).mono ?_ fun _ h => h.after (r1.trans r2))
    rintro _ z ⟨s3,r3,p3,b3,_⟩
    exact sat_pure _ ⟨s3,(r1.trans r2).trans r3,p3,(b3 rfl).trans b2⟩

theorem recover_command (h : Rep w st) (wi : Wired w) (req : Loose Request) :
    Sat (Controller.recoverPrefix req) w (fun x v => Ends C st (.recovered x) v) (Safe C st) := by
  unfold Controller.recoverPrefix
  refine guard_sat req Shown.recovered (sat_bind (authorize_sat h req fun v g => ?_))
  refine sat_bind (sat_self _ (sat_bind (sat_bind (status_sat g.rep fun i u _ _ s r _ => sat_pure _ ?_))))
  have E := Safe.self (C := C) r
  have ea : u.ctl.a = st.alice := by rw [s.ctl,g.ctl,wi.a,State.alice,g.epoch]
  have eb : u.ctl.b = st.bob := by rw [s.ctl,g.ctl,wi.b,State.bob,g.epoch]
  cases i.outstanding with
  | none => exact sat_raise E
  | some pos =>
    refine sat_bind (Sat.mono (P := fun _ v => u = v) (F := Safe C st) ?_ ?_ fun _ h => h)
    · exact sat_orDo (fun _ => rfl) fun _ => sat_bind (sat_self _ (sat_bind (sat_attr _ _
        (sat_pure _ rfl))))
    rintro _ _ rfl
    refine sat_ite (fun _ => sat_raise E) fun _ => sat_bind (sat_self _ ?_)
    have rows : ∀ (d : Device) (n : Nat) (x : Bytes × Bytes), dictGet d.recovery n = some x →
        ∃ row ∈ d.recovery, row.2 = x := fun d n x h => ⟨(n,x),dictGet_mem h,rfl⟩
    refine sat_bind (sat_query r (by locally) (fun o d => ∀ a, o = .inl a →
      ∃ row ∈ d.recovery, a = .ack row.2.1) ?_ ?_)
    · intro s1 f1
      refine sat_bind (sat_self _ (sat_bind (ask_at _ f1.here ?_ trivial)))
      cases hd : dictGet s1.dev.recovery pos.name with
      | some x =>
        refine sat_pure _ ⟨rfl,fun a e => ?_⟩
        cases e
        obtain ⟨row,m,e⟩ := rows _ _ _ hd
        exact ⟨row,m,by rw [e]⟩
      | none =>
        refine sat_bind (sat_bind (sat_self _ (sat_bind (ask_at _ f1.here (sat_pure _ ?_) trivial))))
        exact sat_ite (fun _ => sat_raise trivial) fun _ => sat_pure _ ⟨rfl,by simp⟩
    intro o x s1 f1 sx rx ho
    have db : st.dev st.bob = some s1.dev := by rw [← eb,r.dev,f1.here]; rfl
    cases o with
    | inl a =>
      obtain ⟨row,m,e⟩ := ho a rfl
      subst e
      let s2 : State := {st with box := some (.recovered (.ack row.2.1))}
      have step : Step C st s2 := Step.recover g.on db m
      exact sat_pure _ ⟨s2,Reach.one step,rx.outer rfl rfl rfl rfl rfl rfl rfl rx.site rx.policy,rfl⟩
    | inr _ =>
      refine sat_bind (sat_self _ ?_)
      refine sat_query rx (by locally) (fun o d => ∃ row ∈ d.recovery, o = .frames row.2.1 row.2.2) ?_ ?_
      · intro s2 f2
        refine sat_bind (sat_self _ (sat_bind (ask_at _ f2.here ?_ trivial)))
        refine sat_bind (sat_need _ (fun y hy => sat_pure _ ⟨rfl,?_⟩) trivial)
        obtain ⟨row,m,e⟩ := rows _ _ _ hy
        exact ⟨row,m,by rw [e]⟩
      · rintro o y s2 f2 _ ry ⟨row,m,rfl⟩
        have ex : x.ctl.a = st.alice := by rw [sx.ctl]; exact ea
        have da : st.dev st.alice = some s2.dev := by rw [← ex,rx.dev,f2.here]; rfl
        let s3 : State := {st with box := some (.recovered (.frames row.2.1 row.2.2))}
        have step : Step C st s3 := Step.resend g.on da m
        exact ⟨s3,Reach.one step,ry.outer rfl rfl rfl rfl rfl rfl rfl ry.site ry.policy,rfl⟩

-- Release
theorem select_sat (h : Rep w st) (names : Loose (List (Loose Int))) {Q : List Nat → World → Prop}
    (k : ∀ ns v, Same w v → Rep v st → 1 ≤ ns.length → Q ns v) :
    Sat (Controller.select names) w Q (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Controller.select
  refine sat_bind ?_
  unfold blockNames
  split
  case h_2 => exact sat_raise E
  next xs =>
  refine sat_ite (fun size => sat_pure _ ?_) fun _ => sat_raise E
  refine sat_bind (sat_self _ (sat_bind (sat_bind (status_sat h fun i u _ _ s r _ => sat_pure _ ?_))))
  refine sat_ite (fun _ => sat_raise (Safe.self r)) fun _ => sat_bind (sat_self _ ?_)
  refine sat_bind (sat_query r (by locally) (fun _ _ => True) ?_ ?_)
  · intro s1 f1; exact ask_at _ f1.here ⟨rfl,trivial⟩ trivial
  intro _ x _ _ sx rx _
  refine sat_ite (fun _ => sat_raise (Safe.self rx)) fun _ => sat_pure _ ?_
  exact k _ x (s.trans sx) rx (by simpa using size.1)

theorem matches_sat (batch : Batch) (names : List Nat) {Q : Bool → World → Prop} {E : World → Prop}
    (k : ∀ b, (b = true → batch.label = w.ctl.label ∧ batch.generation = w.ctl.depth ∧
      batch.names = names ∧ batch.identifiers = keyIds w.ctl.label names ∧
      batch.keys.length = (keyIds w.ctl.label names).length ∧ ∀ x ∈ batch.keys, x.length = 32) → Q b w) :
    Sat (Controller.matches (some batch) names) w Q E := by
  unfold Controller.matches
  refine sat_bind (sat_bind (sat_self _ (sat_bind (sat_self _ (sat_pure _ ?_)))))
  refine sat_ite (fun _ => sat_pure _ (k _ (by simp))) fun c => ?_
  refine sat_bind (sat_bind (sat_self _ (sat_pure _ (sat_pure _ (k _ ?_)))))
  intro t
  simp only [Bool.not_eq_true,Bool.not_eq_false',decide_eq_true_eq] at c
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at t
  exact ⟨c.1,c.2.1,c.2.2,t.1.1,t.1.2,t.2⟩

theorem flatten_inj : ∀ (xs ys : List Bytes), xs.length = ys.length → (∀ x ∈ xs, x.length = 32) →
    (∀ y ∈ ys, y.length = 32) → xs.flatten = ys.flatten → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _::_, h, _, _, _ => by simp at h
  | _::_, [], h, _, _, _ => by simp at h
  | x::xs, y::ys, h, a, b, e => by
    simp only [List.flatten_cons] at e
    have lx := a x (by simp)
    have ly := b y (by simp)
    obtain ⟨e1,e2⟩ := List.append_inj e (lx.trans ly.symm)
    rw [e1,flatten_inj xs ys (by simpa using h) (fun z hz => a z (by simp [hz]))
      (fun z hz => b z (by simp [hz])) e2]

theorem batch_rule {a b c d : Nat} (h : ¬ rule Dispatch.batchDecision a b c d 0 = 0) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  unfold rule at h
  rw [Dispatch.compile_correct] at h
  simp only [Dispatch.batchDecision,Dispatch.run,Dispatch.Term.read] at h
  by_cases h1 : 0 < a <;> by_cases h2 : 0 < b <;> by_cases h3 : 0 < c <;> by_cases h4 : 0 < d <;>
    simp [h1,h2,h3,h4] at h ⊢

/-- The shown batch was taken from both devices with equal keys, and the site
committed exactly its names for this epoch. -/
theorem release_command (h : Rep w st) (wi : Wired w) (req : Loose Request)
    (names : Loose (List (Loose Int))) :
    Sat (Controller.release req names) w (fun b v => Ends C st (.batch b) v) (Safe C st) := by
  unfold Controller.release
  refine sat_bind (authorize_sat h req fun v g => ?_)
  refine sat_bind (select_sat g.rep names fun ns u s r many => ?_)
  refine sat_bind (sat_self _ ?_)
  have ea : u.ctl.a = st.alice := by rw [s.ctl,g.ctl,wi.a,State.alice,g.epoch]
  have eb : u.ctl.b = st.bob := by rw [s.ctl,g.ctl,wi.b,State.bob,g.epoch]
  have ia : (u.handle u.ctl.a).identity ≠ 0 := by rw [s.out.identity,s.ctl,g.ctl]; exact g.a
  have ib : (u.handle u.ctl.b).identity ≠ 0 := by rw [s.out.identity,s.ctl,g.ctl]; exact g.b
  refine sat_bind ((issue_sat r g.on ea ia _).mono ?_ fun _ h => h)
  rintro issued x ⟨s1,r1,p1,h1,d1,o1⟩
  have stop : ∀ {α : Type} (m : M α) (s1 : State) (v : World) (Q : α → World → Prop),
      Reach C st s1 → Rep v s1 → Sat (do
        let _ ← (do let _ ← (Controller.fail : M Unit); pure () : M Unit)
        m) v Q (Safe C st) := fun m s1 v Q a b =>
    sat_bind (sat_bind ((fail_sat b).mono (fun _ _ h => h) fun _ h => h.after a))
  refine sat_bind (matches_sat issued ns fun b1 f1 => ?_)
  cases b1 with
  | false => exact sat_bind (sat_ite (fun _ => sat_bind ((fail_sat p1).mono (fun _ _ h => h)
      fun _ h => h.after r1)) fun c => absurd rfl c)
  | true =>
  obtain ⟨l1,g1,n1,i1,c1,k1⟩ := f1 rfl
  refine sat_bind (sat_ite (fun c => by cases c) fun _ => sat_pure _ (sat_bind (sat_self _ ?_)))
  have ep : s1.epoch = st.epoch ∧ s1.off = st.off := by
    obtain ⟨p,hp,_⟩ := g.serial
    have a := r.policy p (by rw [s.policy]; exact hp)
    have b := p1.policy p (by rw [o1.policy,s.policy]; exact hp)
    exact ⟨b.1.trans a.1.symm,b.2.trans a.2.symm⟩
  have eb1 : x.ctl.b = s1.bob := by rw [o1.ctl,eb]; simp [State.bob,ep.1]
  refine sat_bind ((fetch_sat p1 (by rw [ep.2]; exact g.on) eb1 (by rw [o1.identity,o1.ctl]; exact ib)
    issued h1 d1).mono ?_ fun _ h => h.after r1)
  rintro fetched y ⟨s2,r2,p2,o2,eq2,same2⟩
  have r12 := r1.trans r2
  have E2 : Safe C st y := ⟨s2,r12,p2⟩
  cases fetched with
  | none =>
    refine sat_bind (sat_pure _ (sat_bind (sat_ite (fun _ => ?_) fun c => absurd rfl c)))
    exact sat_bind ((fail_sat p2).mono (fun _ _ h => h) fun _ h => h.after r12)
  | some f =>
    refine sat_bind (matches_sat f ns fun b2 f2 => ?_)
    cases b2 with
    | false => exact sat_bind (sat_ite (fun _ => sat_bind ((fail_sat p2).mono (fun _ _ h => h)
        fun _ h => h.after r12)) fun c => absurd rfl c)
    | true =>
    obtain ⟨_,_,_,_,c2,k2⟩ := f2 rfl
    refine sat_bind (sat_ite (fun c => by cases c) fun _ => sat_pure _ ?_)
    refine sat_bind (sat_bind (sat_need _ (fun f' e => ?_) E2))
    cases e
    unfold Controller.agree
    refine sat_bind (sat_pure _ (sat_pure _ (sat_bind (sat_ite (fun _ => ?_) fun ag => sat_pure _ ?_))))
    · exact sat_bind ((fail_sat p2).mono (fun _ _ h => h) fun _ h => h.after r12)
    have ag := batch_rule (by simpa using ag)
    have keys : f.keys = issued.keys :=
      flatten_inj _ _ (by simpa using toNat_pos ag.2.1) k2 k1 (by simpa using toNat_pos ag.2.2.2)
    have whole : f = issued := by
      obtain ⟨a,b,c,d⟩ := same2 f rfl
      cases f; cases issued
      simp only at a b c d keys
      subst a b c d keys
      rfl
    have held := eq2 (by rw [whole])
    have nn : ns ≠ [] := by intro e; rw [e] at many; simp at many
    refine sat_bind ((publish_sat p2 _ ns (.inr ⟨issued,held,n1.symm,nn,?_⟩)).mono ?_
      fun _ h => h.after r12)
    · rw [l1,o2.ctl]
    rintro _ z ⟨s3,r3,p3,_,b3⟩
    exact sat_pure _ ⟨s3,r12.trans r3,p3,b3 nn issued held⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
