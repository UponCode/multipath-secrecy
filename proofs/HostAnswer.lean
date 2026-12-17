import HostRounds

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! The sender's single comparison. Its transaction also clears process memory,
which a rollback of the database does not restore. -/

variable {C : Crypto} {w : World} {st : State} {r : Ref} {s : Store}

/-- w with other contents of the store r and other process memory. -/
def shaped (w : World) (r : Ref) (s : Store) (d : Device) (p : Ref → Handle) : World :=
  {w.device r s d with handle := p}

def popped (w : World) (r : Ref) (i : Nat) : Ref → Handle :=
  put w.handle r {w.handle r with pending := dictPop (w.handle r).pending i}

/-- A local body followed by its functional description. -/
theorem local_gives {α : Type} {m : M α} {P : α → Device → Prop} {Q : α → World → Prop}
    {E : World → Prop} (loc : Local r m) (g : Gives m w r s P)
    (k : ∀ a d, P a d → Q a (w.device r s d)) (e : ∀ v, Only r w v → E v) : Sat m w Q E := by
  refine (Sat.both (loc.at w) g).mono ?_ fun v h => e v h.1
  rintro a v ⟨_,d,rfl,p⟩
  exact k a d p

theorem answer_body (hs : w.store r = some s) (i : Nat) (echo : Bytes) :
    let live := dictGet (w.handle r).pending i
    let out := Spec.finish s.dev live i echo
    let p := if live.isSome then popped w r i else w.handle
    Sat (Endpoint.streamAnswer r i echo) w
      (fun a v => s.dev.answers < s.dev.answerCap ∧ a = out.1 ∧ v = shaped w r s out.2 p ∧
        (a = true → s.dev.outstanding = i ∧ 8 ≤ i ∧ i < parentLimit ∧ Spec.New s.dev i))
      (fun v => Only r w v ∨ (live.isSome = true ∧ Only r (w.hands (popped w r i)) v)) := by
  intro live out p
  have E0 : Only r w w := Only.refl _ _
  unfold Endpoint.streamAnswer
  refine sat_bind (ask_at _ hs ?_ (.inl E0))
  have first := answer_rule (s.dev.answerCap - s.dev.answers) false false
  simp only [Bool.toNat_false,Bool.false_eq_true,ite_false] at first
  rw [first]
  by_cases z : s.dev.answerCap - s.dev.answers = 0
  · simp only [z,ite_true,decide_true]
    exact sat_raise (.inl E0)
  have budget : s.dev.answers < s.dev.answerCap := by omega
  simp only [z,ite_false]
  refine sat_ite (fun c => absurd c (by decide)) fun _ => ?_
  refine sat_bind (sat_setDev _ _ (fun t ht => ?_) (.inl E0))
  cases hs.symm.trans ht
  let d1 : Device := {s.dev with answers := s.dev.answers + 1}
  show Sat _ (w.device r s d1) _ _
  refine sat_bind (sat_attr _ _ ?_)
  rw [device_handle,answer_rule]
  simp only [z,ite_false]
  cases hl : dictGet (w.handle r).pending i with
  | none =>
    have hlive : live = none := hl
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
    refine sat_bind (sat_ite (fun c => absurd c (by decide)) fun _ => sat_pure _ ?_)
    refine sat_ite (fun _ => sat_pure _ ⟨budget,?_,?_,?_⟩) fun c => absurd (by decide) c
    · simp [out,Spec.finish,hlive]
    · simp [out,p,Spec.finish,hlive,shaped,d1,World.device]
    · simp
  | some m =>
    have hlive : live = some m := hl
    have isS : live.isSome = true := by rw [hlive]; rfl
    have pe : p = popped w r i := by simp [p,isS]
    simp only [Option.isSome_some,ite_true,Option.any_some]
    have E1 : ∀ d v, Only r (shaped w r s d (popped w r i)) v →
        (Only r w v ∨ (live.isSome = true ∧ Only r (w.hands (popped w r i)) v)) := by
      intro d v o
      refine .inr ⟨isS,?_⟩
      unfold Only at o ⊢
      rw [o]; simp [shaped,World.device,World.hands]
    let d2 : Device := {d1 with recovery := if i < 12 then dictPop s.dev.recovery i else s.dev.recovery}
    have drop (f : Unit → M Bool) (g : Sat (f ()) (shaped w r s d2 (popped w r i))
        (fun a v => s.dev.answers < s.dev.answerCap ∧ a = out.1 ∧ v = shaped w r s out.2 p ∧
          (a = true → s.dev.outstanding = i ∧ 8 ≤ i ∧ i < parentLimit ∧ Spec.New s.dev i))
        (fun v => Only r w v ∨ (live.isSome = true ∧ Only r (w.hands (popped w r i)) v)))
        (n : Nat) (hn : 2 ≤ n) : Sat (do
        let () ← (if decide (n ≥ 2) = true then do
            let _ ← setAttr r fun h => {h with pending := dictPop h.pending i}
            let () ← (if decide (i < 12) = true then do
                let _ ← Sql.dropRecovery r i
                pure ()
              else do pure ())
            pure ()
          else do pure ())
        f ()) (w.device r s d1) (fun a v => s.dev.answers < s.dev.answerCap ∧ a = out.1 ∧
          v = shaped w r s out.2 p ∧
          (a = true → s.dev.outstanding = i ∧ 8 ≤ i ∧ i < parentLimit ∧ Spec.New s.dev i))
        (fun v => Only r w v ∨ (live.isSome = true ∧ Only r (w.hands (popped w r i)) v)) := by
      refine sat_bind (sat_ite (fun _ => ?_) fun c => absurd (by simpa using hn) c)
      refine sat_bind (sat_setAttr _ _ ?_)
      show Sat _ (shaped w r s d1 (popped w r i)) _ _
      refine sat_bind (sat_ite (fun low => ?_) fun high => ?_)
      · refine sat_bind (sat_setDev _ _ (fun t ht => ?_) (E1 _ _ (Only.refl _ _)))
        have : t = {s with dev := d1} := by
          have : (w.device r s d1).store r = some t := ht
          simpa using this.symm
        subst this
        refine sat_pure _ (sat_pure _ ?_)
        let u := shaped w r s d1 (popped w r i)
        let e1 : Device := {d1 with recovery := dictPop d1.recovery i}
        have : ({u with store := put u.store r (some {s with dev := e1})} : World) =
            shaped w r s d2 (popped w r i) := by
          simp [u,e1,shaped,World.device,d2,d1,show i < 12 by simpa using low]
        show Sat _ ({u with store := put u.store r (some {s with dev := e1})} : World) _ _
        rw [this]; exact g
      · refine sat_pure _ (sat_pure _ ?_)
        have : shaped w r s d1 (popped w r i) = shaped w r s d2 (popped w r i) := by
          simp [d2,d1,show ¬ i < 12 by simpa using high]
        rw [this]; exact g
    by_cases ok : echo = m.ack
    · simp only [ok,decide_true,ite_true]
      refine drop (fun _ => _) ?_ 3 (by decide)
      have h2 : (shaped w r s d2 (popped w r i)).store r = some {s with dev := d2} := by
        simp [shaped]
      refine local_gives (s := {s with dev := d2}) (P := fun a d => a = true ∧ s.dev.outstanding = i ∧
          8 ≤ i ∧ i < parentLimit ∧ Spec.New s.dev i ∧ d = out.2) (by locally) ?_ ?_
        (E1 d2)
      · refine gives_ite (fun c => absurd c (by decide)) fun _ => ?_
        refine gives_then (gives_guarded h2 _ _) ?_
        rintro n v3 s3 (⟨rfl,idle,d3⟩|⟨rfl,d3⟩) h3 q3
        · refine gives_ite (fun _ => gives_raise) fun _ => ?_
          refine gives_then (P := fun _ d => 8 ≤ i ∧ i < parentLimit ∧ Spec.New s.dev i ∧ d = out.2) ?_ ?_
          · refine gives_next h3 (gives_need h3 _) ?_
            rintro _ e
            cases e
            refine gives_weaken (gives_grant h3 i m) ?_
            rintro _ d ⟨lo,hi,new,rfl⟩
            refine ⟨lo,hi,?_,?_⟩
            · rw [d3] at new; exact new
            · rw [d3]; simp [out,Spec.finish,hlive,ok,Spec.grant,d2,d1]
          · rintro _ v4 s4 ⟨lo,hi,new,d4⟩ h4 _
            exact gives_pure h4 ⟨rfl,by simpa [d2,d1] using idle,lo,hi,new,d4⟩
        · exact gives_ite (fun _ => gives_raise) fun c => absurd (by decide) c
      · rintro a d ⟨rfl,idle,lo,hi,new,rfl⟩
        refine ⟨budget,?_,?_,fun _ => ⟨idle,lo,hi,new⟩⟩
        · simp [out,Spec.finish,hlive,ok]
        · rw [pe]; simp [shaped,World.device]
    · simp only [ok,decide_false,Bool.false_eq_true,ite_false]
      refine drop (fun _ => _) ?_ 2 (by decide)
      refine sat_ite (fun _ => sat_pure _ ⟨budget,?_,?_,by simp⟩) fun c => absurd (by decide) c
      · simp [out,Spec.finish,hlive,ok]
      · rw [pe]; simp [out,Spec.finish,hlive,ok,d2,d1]

theorem dictGet_mem {β : Type} {d : List (Nat × β)} {i : Nat} {x : β} (h : dictGet d i = some x) :
    (i,x) ∈ d := by
  unfold dictGet at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨a,b⟩,hf,rfl⟩ := h
  have := List.find?_some hf
  simp only [decide_eq_true_eq] at this
  subst this
  exact List.mem_of_find?_eq_some hf

theorem mem_dictPop {β : Type} {d : List (Nat × β)} {i : Nat} {x : Nat × β} :
    x ∈ dictPop d i ↔ x ∈ d ∧ x.1 ≠ i := by simp [dictPop]

theorem dictPop_empty {β : Type} {d : List (Nat × β)} {i : Nat} (h : ∀ x ∈ d, x.1 = i) :
    dictPop d i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨a,b⟩ := mem_dictPop.mp hx
  exact b (h x a)

theorem confirm_sat (h : Rep w st) (on : st.off = false) (hr : r = st.alice)
    (kn : (w.handle r).identity ≠ 0) (frame : Bytes) :
    Sat (Endpoint.confirm r frame) w (fun b v => Done C st w (.verdict b) v) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Endpoint.confirm
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise E) fun ro => ?_))
  refine sat_bind (sat_live (fun ha hl hc => ?_) E)
  refine sat_bind (sat_parse (fun _ => ?_) E)
  dsimp only
  generalize number (slice frame 0 4) = i
  generalize List.drop 4 frame = echo
  have al : r.role = .alice := by rw [hr]; rfl
  refine sat_endpointH E fun s fr => ?_
  have hs := fr.here
  have co := h.cached r s kn fr
  have lv := h.live r s al kn fr
  have own0 := h.own r s hs
  have dv : st.dev st.alice = some s.dev := by rw [← hr,h.dev,hs]; rfl
  have popRep : Rep (w.hands (popped w r i)) st :=
    h.pending r _ fun _ x hx => lv x (mem_dictPop.mp hx).1
  have pid : ∀ q, (popped w r i q).identity = (w.handle q).identity := by
    intro q
    by_cases k : q = r
    · subst k; simp [popped]
    · simp [popped,put_other _ _ _ _ k]
  refine (answer_body hs i echo).mono ?_ ?_
  · rintro a v ⟨budget,ea,ev,good⟩
    generalize hlive : dictGet (w.handle r).pending i = live at ea ev
    let out := Spec.finish s.dev live i echo
    let p := if live.isSome then popped w r i else w.handle
    have hv : v.handle = p := by rw [ev]; rfl
    have hu : Rep (w.hands p) st := by
      by_cases k : live.isSome = true
      · simp only [p,k,ite_true]; exact popRep
      · simp only [p,k,Bool.false_eq_true,ite_false]; exact h
    have pi : ∀ q, (p q).identity = (w.handle q).identity := by
      intro q; by_cases k : live.isSome = true
      · simp only [p,k,ite_true]; exact pid q
      · simp [p,k]
    have same : p r = {w.handle r with pending := (p r).pending} := by
      by_cases k : live.isSome = true
      · simp [p,k,popped]
      · simp [p,k]
    have fu : Fresh (w.hands p) r s := by
      refine ⟨hs,?_,?_,?_⟩
      · show s.generation = (p r).generation; rw [same]; exact fr.generation
      · show s.mark = (p r).mark; rw [same]; exact fr.mark
      · show w.anchor r = some ((p r).identity,(p r).mark); rw [same]; exact fr.anchor
    rw [hv]
    refine ⟨?_,Safe.self hu,fun t ht => ?_⟩
    · unfold OnlyH
      rw [hv,ev]; simp [shaped,World.hands,World.device,p]
    have td : t = {s with dev := out.2} := by
      rw [ev] at ht
      have : (w.device r s out.2).store r = some t := ht
      exact device_at this
    subst td
    have known : ∀ m, live = some m → st.sent st.alice = some (i,m) := by
      rintro m rfl
      rw [← hr]; exact lv _ (dictGet_mem hlive)
    let st' : State := {st.withDev st.alice out.2 with
      sent := if live.isSome then put st.sent st.alice none else st.sent, box := some (.verdict out.1)}
    have step : Step C st st' := Step.finish (C := C) (echo := echo) live on dv (co.usable ha hl hc) budget known
      (by rw [← ea]; exact good)
    have keeps : out.2.record = s.dev.record ∧ Coherent (w.handle r) s.role out.2 := by
      simp only [out,Spec.finish]
      cases live with
      | none => exact ⟨rfl,⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,
          co.sessionCap,co.closed,co.locked,co.abandoned⟩⟩
      | some m => dsimp only; split <;> exact ⟨rfl,⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,
          co.startCap,co.sessionCap,co.closed,co.locked,co.abandoned⟩⟩
    have co' : Coherent (p r) s.role out.2 := by
      have k := keeps.2
      rw [same]
      exact ⟨k.role,k.label,k.depth,k.roundKey,k.dataKey,k.startCap,k.sessionCap,k.closed,k.locked,
        k.abandoned⟩
    have moved : Moved C (w.hands p) st r {s with dev := out.2} st' := by
      refine ⟨Reach.one step,by simp [st',State.withDev,hr],rfl,rfl,rfl,rfl,?_,?_,fun _ => co',?_,fun p => h.aim r s p hs⟩
      · intro q ne
        dsimp only [st']
        split
        · exact put_other _ _ _ _ (hr ▸ ne)
        · rfl
      · refine ⟨own0.role,fun _ x hx => ?_,fun k hk => own0.place k (keeps.1 ▸ hk),
          fun k t hk => own0.successor k t (keeps.1 ▸ hk)⟩
        cases live with
        | none =>
          simp only [out,Spec.finish] at hx ⊢
          simp only [st',Option.isSome_none,Bool.false_eq_true,ite_false]
          exact own0.saved al x hx
        | some m =>
          exfalso
          have sn := known m rfl
          rw [← hr] at sn
          have rows : ∀ y ∈ s.dev.recovery, y.1 = i ∧ y.1 < 12 := by
            intro y hy
            obtain ⟨e,_,lt,_⟩ := own0.saved al y hy
            rw [sn] at e
            exact ⟨(congrArg Prod.fst (Option.some.inj e)).symm,lt⟩
          have none_ : (if i < 12 then dictPop s.dev.recovery i else s.dev.recovery) = [] := by
            split
            · exact dictPop_empty fun y hy => (rows y hy).1
            next hi =>
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro y hy
              have := rows y hy
              omega
          have : out.2.recovery = [] := by
            simp only [out,Spec.finish]; split <;> exact none_
          rw [this] at hx; cases hx
      · intro _ _ x hx
        cases live with
        | none =>
          simp only [st',Option.isSome_none,Bool.false_eq_true,ite_false]
          exact lv x hx
        | some m =>
          exfalso
          have sn := known m rfl
          rw [← hr] at sn
          have : x ∈ dictPop (w.handle r).pending i := by
            simpa [p,popped,World.hands] using hx
          obtain ⟨a1,a2⟩ := mem_dictPop.mp this
          have := lv x a1
          rw [sn] at this
          exact a2 (congrArg Prod.fst (Option.some.inj this)).symm
    obtain ⟨r1,r2,r3⟩ := moved.rep hu fu
    have o1 : Out w (w.hands p) := ⟨rfl,rfl,rfl,pi⟩
    refine ⟨fun e => ?_,⟨st',moved.reach,r1⟩,⟨st',moved.reach,r2⟩,⟨st',moved.reach,r3.lost⟩,?_⟩
    · refine ⟨st',moved.reach,?_,by rw [ea],o1⟩
      have m' := moved
      rw [e] at m'
      exact m'.still hu fu
    · refine ⟨st',moved.reach,r3,by rw [ea],o1.trans ⟨rfl,rfl,rfl,fun q => ?_⟩⟩
      by_cases k : q = r
      · subst k; simp [commit3,commit2]
      · simp [commit3,commit2,commit1,put_other _ _ _ _ k]
  · rintro v (o|⟨_,o⟩)
    · have hv : v.handle = w.handle := by rw [o]
      rw [hv]
      exact ⟨by unfold OnlyH; rw [hv]; exact o,E⟩
    · have hv : v.handle = popped w r i := by rw [o]; rfl
      rw [hv]
      exact ⟨by unfold OnlyH; rw [hv]; exact o,Safe.self popRep⟩

theorem core_finish (h : Rep w st) (on : st.off = false) (hr : r = st.alice)
    (kn : (w.handle r).identity ≠ 0) (ack : Loose Bytes) :
    Sat (Core.finish r ack) w (fun b v => Done C st w (.verdict b) v) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.finish
  refine sat_bind (sat_side _ (fun _ => ?_) E)
  cases ack with
  | other => exact sat_bind (sat_raise E)
  | val a => exact sat_bind (sat_pure _ (confirm_sat h on hr kn a))

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
