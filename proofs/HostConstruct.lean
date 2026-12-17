import HostSteady

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Construction of the controller on an existing pair. -/

variable {C : Crypto} {w : World} {st : State}

theorem ctl_only (h : Rep w st) (c : Control) : Rep {w with ctl := c} st :=
  h.outer rfl rfl rfl rfl rfl rfl rfl h.site h.policy

theorem close_sat (h : Rep w st) : Sat (Controller.close) w (fun _ v => Rep v st) (Safe C st) := by
  unfold Controller.close clearControl
  refine sat_bind (sat_bind (sat_self _ (sat_bind (closeHandle_sat h fun h1 => ?_))))
  refine sat_bind (sat_self _ (closeHandle_sat h1 fun h2 => sat_pure _ h2))

/-- A successful construction gives a controller wired to the current epoch. A
pair with a local stop only repeats the notice to the site and is refused. -/
theorem open_command (h : Rep w st) (pair : Loose Nat) :
    Sat (Controller.open pair) w (fun _ v => Safe C st v ∧ Wired v) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Controller.open
  refine sat_bind (sat_mayRefuse ?_ E)
  have hand : ∀ x, Safe C st x → Safe C st x ∧ Sat (do let _ ← Controller.close; pure ()) x
      (fun _ => Safe C st) (Safe C st) := by
    rintro x ⟨s1,a,b⟩
    exact ⟨⟨s1,a,b⟩,sat_bind ((close_sat (C := C) b).mono (fun _ _ k => sat_pure _ ⟨s1,a,k⟩)
      fun _ k => k.after a)⟩
  refine sat_cleanup _ _ (Sat.mono (F := Safe C st) ?_ (fun _ _ h => h) hand)
  refine sat_bind (sat_mayRefuse ?_ E)
  refine sat_bind (sat_find _ (fun p hp => ?_) E)
  dsimp only
  refine sat_bind ?_
  cases pair with
  | other => exact sat_raise E
  | val q =>
  refine sat_pure _ ?_
  refine sat_ite (fun _ => sat_bind (sat_raise E)) fun _ => ?_
  refine sat_bind (sat_mayRefuse (sat_bind (sat_mayRefuse ?_ E)) E)
  refine sat_bind (sat_floor (fun _ _ => ?_) E)
  refine sat_ite (fun _ => ?_) fun on => ?_
  · refine sat_bind (witness_sat _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) E ?_)
    intro row next hs _ ap _ _
    let s2 : State := {st with site := some next}
    have step : Step C st s2 := Step.site _ (h.site.trans hs) rfl ap
    have k : Safe C st {w with site := some next} :=
      ⟨s2,Reach.one step,h.outer rfl rfl rfl rfl rfl rfl rfl rfl h.policy⟩
    exact ⟨k,sat_raise k⟩
  refine sat_bind (sat_setSelf _ (sat_bind (sat_token (fun t => ?_) (Safe.self (ctl_only h _)))))
  refine sat_bind (sat_setSelf _ (sat_bind (sat_setSelf _ ?_)))
  have h1 := ctl_only h {w.ctl with label := p.label, owner := t + 1, disabled := false}
  generalize hv : ({w with ctl := {w.ctl with
    label := p.label, owner := t + 1, disabled := false}} : World) = v at h1
  have pv : v.policy = w.policy := by rw [← hv]
  show Sat _ v _ _
  have E1 := Safe.self (C := C) h1
  refine sat_bind (sat_bind (sat_self _ (sat_bind (sat_history (fun _ _ => ?_) E1))))
  refine sat_bind (witness_sat _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) E1 ?_)
  intro row next hs _ ap _ _
  let s2 : State := {st with site := some next}
  have step : Step C st s2 := Step.site _ (h1.site.trans hs) rfl ap
  have one := Reach.one step
  have h2 : ∀ c, Rep {v with site := some next, ctl := c} s2 := fun c =>
    h1.outer rfl rfl rfl rfl rfl rfl rfl rfl h1.policy
  have E2 : ∀ c, Safe C st {v with site := some next, ctl := c} := fun c => ⟨s2,one,h2 c⟩
  refine ⟨E2 v.ctl,?_⟩
  refine sat_need _ (fun stamp _ => ?_) (E2 v.ctl)
  refine sat_bind (sat_setSelf _ ?_)
  refine sat_bind (sat_bind (Sat.mono (F := Safe C s2) (core_open (h2 _) _ fun v3 r3 o3 => sat_pure _ ?_)
    (fun _ _ h => h) fun _ h => h.after one))
  refine sat_bind (sat_setSelf _ ?_)
  have h4 := ctl_only r3 {v3.ctl with a := ⟨.alice,p.epoch⟩}
  refine sat_bind (sat_bind (Sat.mono (F := Safe C s2) (core_open h4 _ fun v5 r5 o5 => sat_pure _ ?_)
    (fun _ _ h => h) fun _ h => h.after one))
  refine sat_bind (sat_setSelf _ (sat_bind (sat_self _ (sat_bind (sat_self _ ?_)))))
  have h6 := ctl_only r5 {v5.ctl with b := ⟨.bob,p.epoch⟩}
  have E6 : Safe C st _ := ⟨s2,one,h6⟩
  refine sat_bind (sat_identities _ _ _ _ (fun _ _ _ _ _ _ => ?_) E6)
  refine sat_ite (fun _ => sat_raise E6) fun _ => ?_
  refine sat_bind (sat_setSelf _ ?_)
  have h7 := ctl_only h6 {({v5 with ctl := {v5.ctl with b := ⟨.bob,p.epoch⟩}} : World).ctl with
    pair := q, depth := p.epoch}
  have wires : (⟨⟨.alice,p.epoch⟩,⟨.bob,p.epoch⟩,p.epoch⟩ : Ref × Ref × Nat) =
      ({v5.ctl with b := ⟨.bob,p.epoch⟩, pair := q, depth := p.epoch} : Control).wires := by
    simp only [Control.wires]
    rw [o5.ctl]
  refine sat_bind ((Sat.both ((Wires.publish _ _).at_ _) (publish_sat h7 _ [] (.inl rfl))).mono ?_
    fun _ k => k.2.after one)
  rintro _ z ⟨e,s3,a,b,_,_⟩
  refine sat_pure _ ⟨⟨s3,one.trans a,b⟩,?_⟩
  have e := e.trans wires.symm
  simp only [Control.wires,Prod.mk.injEq] at e
  exact ⟨by rw [e.1,e.2.2],by rw [e.2.1,e.2.2]⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
