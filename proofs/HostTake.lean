import HostHandoff

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! The receiver side of a handoff and the first steps of the successors. -/

variable {C : Crypto} {w : World} {st : State} {r : Ref} {s : Store}

/-- The checking transaction, as it stands in the translated method. -/
def takeoverBody (C : Crypto) (r : Ref) (other : Role) (ticket : Bytes) (count carrier : Nat) (payload : Bytes) :
    M (Answer ⊕ Unit) := do
  if (decide (carrier ≠ 11)) then do
    let t16 ← (do Sql.setIntent r none; pure (Answer.mk .refused []))
    pure (Sum.inl t16)
  else do
    if (decide (carrier ≤ 10)) then do
      let t17 ← (do Sql.setIntent r none; pure (Answer.mk .refused []))
      pure (Sum.inl t17)
    else do
      let chunk ← Endpoint.takeChunk r carrier .ticket
      match chunk with
      | none => do
        let t19 ← (do Sql.setIntent r none; pure (Answer.mk .refused []))
        pure (Sum.inl t19)
      | some chunk => do
        let after ← Endpoint.successor r
        let k ← attr r Handle.dataKey
        let old ← attr r Handle.label
        let expected := C.ticket .alice k old after [8,9,10] 11 chunk
        if (!(decide (expected = ticket))) then do
          let t20 ← (do Sql.setIntent r none; pure (Answer.mk .refused []))
          pure (Sum.inl t20)
        else do
          let text := xorBytes (payload.take 1024) (chunk.take 1024)
          let names := (List.range count).map fun i => number (slice text (27+4*i) (31+4*i))
          let label ← Endpoint.successor r
          let t21 ← (do let old ← attr r Handle.label; let me ← attr r Handle.role; ticketTest me other old label count names text)
          if t21 then do
            let t22 ← (do Sql.setIntent r none; pure (Answer.mk .refused []))
            pure (Sum.inl t22)
          else do
            if (decide (names ≠ [8, 9, 10])) then do
              let t23 ← (do Sql.setIntent r none; pure (Answer.mk .refused []))
              pure (Sum.inl t23)
            else do
              let chunks ← mapEach (Sql.chunk r) names
              if (chunks.any Option.isNone) then do
                let t24 ← (do Sql.setIntent r none; pure (Answer.mk .refused []))
                pure (Sum.inl t24)
              else do
                let pads := (chunks.map fun x => (x.getD []).take 1024).flatten
                let seed := C.secret pads
                let key := C.receiptKey pads
                let masks := C.receiptMasks pads
                let receipt := C.receipt .alice key masks old label seed
                let _ ← Endpoint.newStore r r.next seed label none
                let _ ← each (fun (_ : Unit) name => do
                    let _ ← Endpoint.takeChunk r name .ticket
                    pure ()
                  ) () names
                let _ ← Endpoint.remember r false label receipt r.next
                pure (Sum.inr ())

def Takes (C : Crypto) (r : Ref) (s : Store) (ticket : Bytes) (a : Answer ⊕ Unit) (t : Store)
    (files : Option (Option Store)) : Prop :=
  (a = .inl ⟨.refused,[]⟩ ∧ t.intent = none ∧ t.role = s.role ∧
    (t.dev = s.dev ∨ t.dev = {s.dev with chunks := Sql.without s.dev.chunks 11})) ∨
  ∃ x y z c u, a = .inr () ∧ Sql.value s.dev.chunks 8 = some x ∧ Sql.value s.dev.chunks 9 = some y ∧
    Sql.value s.dev.chunks 10 = some z ∧ Sql.value s.dev.chunks 11 = some c ∧
    ticket = Spec.ticket C s.dev c ∧
    (C.secret (Spec.pads x y z)).length = 2272 ∧ s.dev.depth + 1 < s.dev.sessionCap ∧
    t = {s with intent := none, dev := Spec.closing s.dev false (Spec.receipt C s.dev x y z) r.next} ∧
    files = some (some u) ∧ u.dev = Spec.heir C s.dev x y z .bob ∧ u.role = r.role ∧ u.intent = none

theorem takeover_near (C : Crypto) (r : Ref) (other : Role) (ticket payload : Bytes) (carrier : Nat) :
    Near r r.next (takeoverBody C r other ticket 3 carrier payload) := by
  unfold takeoverBody
  have no : Near r r.next (do
      let t ← (do Sql.setIntent r none; pure (Answer.mk .refused []))
      pure (Sum.inl t) : M (Answer ⊕ Unit)) := Near.local (by locally)
  refine Near.ite no (Near.ite no ?_)
  refine Near.bind (Near.local (by locally)) fun chunk => ?_
  cases chunk with
  | none => exact no
  | some chunk =>
    refine Near.bind (Near.local (by unfold Endpoint.successor nextLabel; locally)) fun after => ?_
    refine Near.bind (Near.local (Local.attr _ _ _)) fun k => ?_
    refine Near.bind (Near.local (Local.attr _ _ _)) fun old => ?_
    dsimp only
    refine Near.ite no ?_
    refine Near.bind (Near.local (by unfold Endpoint.successor nextLabel; locally)) fun label => ?_
    refine Near.bind (Near.local (Local.bind (Local.attr _ _ _) fun _ => Local.bind (Local.attr _ _ _) fun _ =>
      Local.ticketTest _ _ _ _ _ _ _ _)) fun b => ?_
    refine Near.ite no (Near.ite no ?_)
    refine Near.bind (Near.local (by locally)) fun chunks => ?_
    refine Near.ite no ?_
    refine Near.bind (newStore_near _ _ _ _ _) fun _ => ?_
    exact Near.local (by unfold Endpoint.remember Sql.addRecord Sql.setIntent; locally)

theorem takeover_body (hs : w.store r = some s) (bo : r.role = .bob) (other : Role) (ticket payload : Bytes) (carrier : Nat)
    (co : Coherent (w.handle r) s.role s.dev) (ro : (w.handle r).role = .bob) :
    Sat (takeoverBody C r other ticket 3 carrier payload) w
      (fun a v => ∃ t, v.store r = some t ∧ v.handle = w.handle ∧ Takes C r s ticket a t (v.staged r.next))
      Any := by
  unfold takeoverBody
  have no : ∀ (v : World) (t : Store), v.store r = some t → v.handle = w.handle → t.role = s.role →
      (t.dev = s.dev ∨ t.dev = {s.dev with chunks := Sql.without s.dev.chunks 11}) → Sat (do
        let t ← (do Sql.setIntent r none; pure (Answer.mk .refused []))
        pure (Sum.inl t) : M (Answer ⊕ Unit)) v (fun a v => ∃ t, v.store r = some t ∧
          v.handle = w.handle ∧ Takes C r s ticket a t (v.staged r.next)) Any := by
    intro v t ht hh hr hd
    refine sat_bind (sat_bind (sat_exec _ _ (fun s' _ t' hs' e => ?_) trivial))
    cases ht.symm.trans hs'
    cases e
    exact sat_pure _ (sat_pure _ ⟨_,put_same _ _ _,hh,.inl ⟨rfl,rfl,hr,hd⟩⟩)
  refine sat_ite (fun _ => no w s hs rfl rfl (.inl rfl)) fun c11 => ?_
  have c11 : carrier = 11 := by simpa using c11
  subst c11
  refine sat_ite (fun _ => no w s hs rfl rfl (.inl rfl)) fun _ => ?_
  refine sat_bind ((gives_takeChunk hs 11 .ticket).mono ?_ fun _ h => h)
  rintro chunk v1 ⟨d,ev1,_,_,ex,d1,d2⟩
  have h1 : v1.store r = some {s with dev := d} := by rw [ev1]; simp
  have hh1 : v1.handle = w.handle := by rw [ev1]; rfl
  cases chunk with
  | none => exact no v1 _ h1 hh1 rfl (.inl (d2 rfl))
  | some c =>
  have v11 := ex.symm
  have d1 := d1 (by simp)
  unfold Endpoint.successor nextLabel
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))
  refine sat_ite (fun _ => sat_raise trivial) fun more => ?_
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise trivial))
  refine sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_)))
  dsimp only
  refine sat_ite (fun _ => no v1 _ h1 hh1 rfl (.inr d1)) fun same => ?_
  have same : C.ticket .alice (v1.handle r).dataKey (v1.handle r).label ((v1.handle r).label + 1)
      [8,9,10] 11 c = ticket := by simpa using same
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))
  refine sat_ite (fun _ => sat_raise trivial) fun _ => ?_
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise trivial))
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _
    (sat_ticketTest _ _ _ _ _ _ _ (fun b => ?_) trivial)))))
  refine sat_ite (fun _ => no v1 _ h1 hh1 rfl (.inr d1)) fun _ => ?_
  refine sat_ite (fun _ => no v1 _ h1 hh1 rfl (.inr d1)) fun names => ?_
  have names : (List.map (fun i => number (slice (xorBytes (List.take 1024 payload) (List.take 1024 c))
      (27 + 4 * i) (31 + 4 * i))) (List.range 3)) = [8,9,10] := by simpa using names
  rw [names]
  refine sat_bind ?_
  unfold mapEach mapEach mapEach mapEach
  have chunkAt : ∀ i, Sat (Sql.chunk r i) v1 (fun x v => v = v1 ∧ x = Sql.value d.chunks i) Any :=
    fun i => ask_at _ h1 ⟨rfl,rfl⟩ trivial
  refine sat_bind ((chunkAt 8).mono ?_ fun _ h => h)
  rintro x8 _ ⟨rfl,e8⟩
  refine sat_bind (sat_bind ((chunkAt 9).mono ?_ fun _ h => h))
  rintro x9 v ⟨ev,e9⟩
  subst ev
  refine sat_bind (sat_bind ((chunkAt 10).mono ?_ fun _ h => h))
  rintro x10 v' ⟨ev,e10⟩
  subst ev
  refine sat_bind (sat_pure _ (sat_pure _ (sat_pure _ (sat_pure _ ?_))))
  refine sat_ite (fun _ => no v' _ h1 hh1 rfl (.inr d1)) fun full => ?_
  have dc : d.chunks = Sql.without s.dev.chunks 11 := by rw [d1]
  rw [dc] at e8 e9 e10
  simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,not_or,
    Option.isNone_iff_eq_none] at full
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp full.1
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp full.2.1
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp full.2.2
  subst hx hy hz
  have o8 := (value_without e8.symm).2
  have o9 := (value_without e9.symm).2
  have o10 := (value_without e10.symm).2
  have pe : (([some x,some y,some z] : List (Option Bytes)).map fun x =>
      (x.getD []).take 1024).flatten = Spec.pads x y z := by simp [Spec.pads]
  rw [pe]
  unfold Endpoint.newStore
  refine sat_bind (sat_bind (ask_at _ h1 ?_ trivial))
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _
    (sat_bind (sat_attr _ _ ?_))))))))
  refine provision_made _ _ _ _ _ _ _ _ _ _ fun v1 u hu ud ur ui vs vh len => ?_
  refine sat_pure _ ?_
  have h2 : v1.store r = some {s with dev := d} := by rw [vs]; exact h1
  refine sat_bind ((Sat.both ((by locally : Local r (each (fun (_ : Unit) name => do
      let _ ← Endpoint.takeChunk r name .ticket; pure ()) () [8,9,10])).at v1)
      (gives_drop [8,9,10] v1 _ h2)).mono ?_ fun _ _ => trivial)
  rintro _ v2 ⟨on2,d',ev2,rfl⟩
  have dc' : (Sql.without s.dev.chunks 11).filter (fun x => x.1 ∉ [8,9,10]) =
      s.dev.chunks.filter fun x => x.1 ∉ [8,9,10,11] := by
    rw [filter_without]
    congr 1
    funext x
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    congr 1
    apply propext
    constructor <;> intro h k <;> apply h <;> omega
  have h3 : v2.store r = some
      {s with dev := {s.dev with chunks := s.dev.chunks.filter fun x => x.1 ∉ [8,9,10,11]}} := by
    rw [ev2]
    simp only [device_store]
    rw [dc,dc',d1]
  refine sat_bind (remember_sat h3 _ _ _ _ fun nr => ?_)
  refine sat_pure _ ⟨_,put_same _ _ _,?_,.inr ⟨x,y,z,c,u,rfl,o8,o9,o10,v11,?_,len,?_,?_,?_,?_,
    ur.trans ((congrArg Handle.role (congrFun hh1 r)).trans (ro.trans bo.symm)),ui⟩⟩
  · show v2.handle = w.handle; rw [ev2]; exact vh.trans hh1
  · rw [← same,hh1]; simp only [Spec.ticket]; rw [co.dataKey,co.label]
  · rw [← co.depth,← co.sessionCap,← hh1]; simpa using more
  · simp only [Spec.closing,Spec.receipt]
    rw [hh1,co.label]
  · show v2.staged r.next = _; rw [ev2]; exact hu
  · rw [ud]
    simp only [Spec.heir]
    rw [hh1,co.label,co.depth,co.startCap,co.sessionCap,ro,d1]
    rfl

theorem takeover_sat (h : Rep w st) (on : st.off = false) (hr : r = st.bob)
    (kn : (w.handle r).identity ≠ 0) (ticket : Bytes) {a : Device} {hd : Handover}
    (offer : st.dev st.alice = some a) (has : a.record = some hd) (mine : hd.issuer = true)
    (doc : hd.document = ticket) {Q : Answer → World → Prop}
    (k : ∀ o v st', Reach C st st' → Rep v st' → st'.epoch = st.epoch → st'.off = st.off → Out w v →
      (o.state = .taken → Left st' r false o.document) → Q o v) :
    Sat (Endpoint.takeOver C r ticket r.next) w Q (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Endpoint.takeOver
  refine sat_bind (sat_query h (by locally) (fun a d => a = d.record) ?_ ?_)
  · intro s fr; exact ask_at _ fr.here ⟨rfl,rfl⟩ trivial
  rintro record v s fr sm rv ev
  have Ev := Safe.self (C := C) rv
  refine sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise Ev) fun _ => ?_))))
  refine sat_bind (sat_query rv (by locally) (fun _ d => d.phase = 1) ?_ ?_)
  · intro s' fr'
    refine sat_bind (ask_at _ fr'.here ?_ trivial)
    exact sat_ite (fun _ => sat_raise trivial) fun c => sat_pure _ ⟨rfl,by simpa using c⟩
  rintro _ v2 s2 fr2 sm2 rv2 ph
  have E2 := Safe.self (C := C) rv2
  have sw := sm.trans sm2
  obtain ⟨t2,ht2,ed2,_⟩ := sw.dev fr.here
  have ph : s.dev.phase = 1 := by
    obtain ⟨t,ht,ed,_⟩ := sm.dev fr.here
    cases fr2.here.symm.trans ht
    rw [← ed]; exact ph
  cases record with
  | some rec =>
    have hk : t2.dev.record = some rec := by rw [ed2]; exact ev.symm
    dsimp only
    refine sat_ite (fun _ => sat_bind (sat_raise E2)) fun iss => ?_
    have iss : rec.issuer = false := by simpa using iss
    unfold Endpoint.samePlace
    refine sat_bind (sat_ite (fun _ => sat_bind (sat_raise E2)) fun _ => sat_pure _ ?_)
    refine sat_bind ((finish_files rv2 on ht2 hk (.inr hr)).mono ?_ fun _ h => h)
    rintro x u ⟨_,_,st',b⟩
    refine sat_pure _ (k _ u st' b.reach b.rep b.epoch b.off (sw.out.trans b.out) fun _ => ?_)
    refine ⟨t2.dev,rec,?_,hk,iss,rfl⟩
    rw [b.dev r (Ref.next_ne r).symm,rv2.dev,ht2]; rfl
  | none =>
    refine sat_bind (sat_live (fun ha hl hc => ?_) E2)
    refine sat_bind (sat_bind (sat_attr _ _ (sat_ite (fun ro => sat_pure _ ?_) fun _ => sat_raise E2)))
    dsimp only
    refine sat_bind (sat_parse (fun _ => ?_) E2)
    refine sat_bind (sat_mayRefuse ?_ E2)
    dsimp only
    generalize number (slice ticket 0 4) = carrier
    generalize List.drop 4 ticket = payload
    refine sat_bind (paths_sat rv2 fun v4 rv4 sm4 => ?_)
    have s4 := sw.trans sm4
    have kn4 : (v4.handle r).identity ≠ 0 := by rw [s4.out.identity]; exact kn
    have flags : (v4.handle r).role = .bob ∧ (v4.handle r).abandoned = false ∧
        (v4.handle r).locked = false ∧ (v4.handle r).closed = false := by
      rw [same_attr sm4 Handle.role (fun _ _ => rfl),same_attr sm4 Handle.abandoned (fun _ _ => rfl),
        same_attr sm4 Handle.locked (fun _ _ => rfl),same_attr sm4 Handle.closed (fun _ _ => rfl)]
      exact ⟨ro,ha,hl,hc⟩
    have E4 := Safe.self (C := C) rv4
    refine sat_bind (sat_bind (sat_attr _ _ (sat_pure _ ?_)))
    refine sat_bind (sat_cleanup _ _ ?_)
    have fin : ∀ x, Safe C st x → Safe C st x ∧ Sat (do let _ ← Endpoint.sweep r; pure ()) x
        (fun _ => Safe C st) (Safe C st) := by
      rintro x ⟨s',a,b⟩
      refine ⟨⟨s',a,b⟩,sat_bind ((sweep_sat (C := C) b (Q := fun _ v => Safe C s' v)
        fun v c _ => Safe.self c).mono (fun _ _ k => sat_pure _ (k.after a)) fun _ k => k.after a)⟩
    refine Sat.mono (F := Safe C st) ?_ (fun _ _ h => h) fin
    refine sat_endpointG E4 fun s5 fr5 => ?_
    have co5 := rv4.cached r s5 kn4 fr5
    have same5 : s5.dev = s.dev := by
      obtain ⟨t,ht,ed,_⟩ := s4.dev fr.here
      cases fr5.here.symm.trans ht
      exact ed
    have nr : s5.dev.record = none := by rw [same5]; exact ev.symm
    have ph5 : s5.dev.phase = 1 := by rw [same5]; exact ph
    have bo : r.role = .bob := by rw [hr]; rfl
    have bd : ∀ v, Beyond r r.next v4 v → Safe C st ((Part.store r).restore v4 v) := fun v b =>
      Safe.self (restored rv4 fr5 nr b).1
    refine (Sat.both ((takeover_near C r _ ticket payload carrier).at v4)
      (takeover_body fr5.here bo _ ticket payload carrier co5 flags.1)).mono ?_ fun v h => bd v h.1
    rintro a' v ⟨b,t,ht,_,cl⟩
    obtain ⟨hu,fu,ou,hh⟩ := restored rv4 fr5 nr b
    refine ⟨Safe.self hu,fun t' ht' => ?_⟩
    cases ht.symm.trans ht'
    have sg : ((Part.store r).restore v4 v).staged = v.staged := rfl
    generalize hug : (Part.store r).restore v4 v = u at hu fu ou hh sg
    dsimp only
    have own5 := hu.own r s5 fu.here
    have use := co5.usable flags.2.1 flags.2.2.1 flags.2.2.2
    have dv : st.dev st.bob = some s5.dev := by rw [← hr,rv4.dev,fr5.here]; rfl
    have o3 : ∀ t, Out u (commit3 u r t) := by
      intro t
      refine ⟨rfl,rfl,rfl,fun q => ?_⟩
      by_cases e : q = r
      · subst e; simp [commit3,commit2]
      · simp [commit3,commit2,commit1,put_other _ _ _ _ e]
    have m := moved_still C hu fu
    rcases cl with ⟨rfl,ti,tr,td⟩|⟨x,y,z,c,hx,rfl,v8,v9,v10,v11,same,len,more,rfl,hg,hdv,hro,hin⟩
    · have moved : ∃ st', Moved C u st r t st' ∧ st'.epoch = st.epoch ∧ st'.off = st.off := by
        rcases td with td|td
        · exact ⟨st,⟨m.reach,by rw [td]; exact m.dev,m.ready,m.site,m.epoch,m.off,m.sent,
            by rw [tr,td]; exact m.own,by rw [tr,td]; exact m.coherent,m.live,by rw [ti]; simp⟩,rfl,rfl⟩
        · let d1 : Device := {s5.dev with chunks := Sql.without s5.dev.chunks 11}
          have step : Step C st (st.withDev st.bob d1) := Step.refuse on dv use ph5
          have p := moved_plain (d := d1) hu fu (Reach.one step) (by simp [State.withDev,hr]) rfl rfl rfl
            rfl rfl ⟨rfl,rfl⟩ rfl (.inl rfl)
          exact ⟨_,⟨p.reach,by rw [td]; exact p.dev,p.ready,p.site,p.epoch,p.off,p.sent,
            by rw [tr,td]; exact p.own,by rw [tr,td]; exact p.coherent,p.live,by rw [ti]; simp⟩,rfl,rfl⟩
      obtain ⟨st',mv,e1,e2⟩ := moved
      obtain ⟨r1,r2,r3⟩ := mv.rep hu fu
      refine ⟨fun e => sat_pure _ ?_,⟨st',mv.reach,r1⟩,⟨st',mv.reach,r2⟩,⟨st',mv.reach,r3.lost⟩,
        sat_pure _ ?_⟩
      · subst e
        exact k _ _ st' mv.reach (mv.still hu fu) e1 e2 (s4.out.trans ou) (by simp)
      · exact k _ _ st' mv.reach r3 e1 e2 ((s4.out.trans ou).trans (o3 _)) (by simp)
    · let d1 := Spec.closing s5.dev false (Spec.receipt C s5.dev x y z) r.next
      let st1 : State := {st.withDev st.bob d1 with
        ready := put st.ready st.bob.next (some (Spec.heir C s5.dev x y z .bob))}
      have step : Step C st st1 := by
        have := Step.takeOver (C := C) on offer has mine dv use ph5 nr more v8 v9 v10 v11
          (doc.trans same) len
        simp only [st1,d1,hr]; exact this
      have own1 : Own st1 u r s5.role d1 := by
        refine ⟨own5.role,fun _ x hx => ?_,fun k hk => ?_,fun k t _ _ ht => ?_⟩
        · cases hx
        · cases hk; rfl
        · rw [sg,hg] at ht
          cases ht
          refine ⟨?_,hro,?_,?_,hin⟩
          · rw [hdv]; simp [st1,hr]
          · rw [hdv]; rfl
          · rw [hdv]; rfl
      have d1e : st1.dev = put st.dev r (some d1) := by simp [st1,State.withDev,hr]
      obtain ⟨r1,r2,r3,r4⟩ := rep_commits hu fu (t := {s5 with intent := none, dev := d1}) (st' := st1)
        d1e (fun q e => by simp only [st1]; exact put_other _ _ _ _ (hr ▸ e)) rfl rfl rfl rfl own1 (by simp)
      have one := Reach.one step
      refine ⟨fun e => ?_,⟨st1,one,r1⟩,⟨st1,one,r2⟩,⟨st1,one,r3⟩,?_⟩
      · have := congrArg (fun s => s.dev.record) e
        rw [nr] at this; cases this
      refine sat_bind (sat_setAttr _ _ ?_)
      have h3 : (commit3 u r {s5 with intent := none, dev := d1}).handle r =
          {u.handle r with mark := (u.handle r).mark + 1} := by simp [commit3,commit2]
      have r5 : Rep {commit3 u r {s5 with intent := none, dev := d1} with
          handle := put (commit3 u r {s5 with intent := none, dev := d1}).handle r
            {(commit3 u r {s5 with intent := none, dev := d1}).handle r with closed := true}} st1 :=
        r4 _ (by
          rw [h3,hh]
          exact ⟨co5.role,co5.label,co5.depth,co5.roundKey,co5.dataKey,co5.startCap,co5.sessionCap,rfl,
            co5.locked,co5.abandoned⟩) (fun al => by rw [bo] at al; cases al)
      refine (tail_sat r5 on (.inr hr) (fun x d => Answer.mk x d) ?_).mono (fun _ _ h => h)
        fun _ h => h.after one
      intro x' d' v' st' i' a1 a2 a3 a4 a5 a6 _ a8
      have o4 : Out u _ := Out.trans (closed_out u r _ _ (by rw [h3])) a5
      refine k _ v' st' (one.trans a1) a2 (a3.trans rfl) (a4.trans rfl)
        ((s4.out.trans ou).trans o4) fun hst => ?_
      have := a8 hst
      subst this
      exact a6

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
