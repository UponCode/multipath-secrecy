import HostFiles
import HostProvision

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! The two sides of a handoff: one transaction closes the store, spends blocks
8 to 11 and records the successor, whose file was written just before. -/

variable {C : Crypto} {w : World} {st : State} {r : Ref} {s : Store}

/-- The store r and the staging files of p may differ. -/
def Beyond (r p : Ref) (w v : World) : Prop :=
  v = {w with store := put w.store r (v.store r), staged := put w.staged p (v.staged p), stagedAnchor := put w.stagedAnchor p (v.stagedAnchor p)}

theorem Beyond.refl (r p : Ref) (w : World) : Beyond r p w w := by simp [Beyond]

theorem Beyond.trans {p : Ref} {u v w : World} (a : Beyond r p u v) (b : Beyond r p v w) :
    Beyond r p u w := by
  unfold Beyond at *
  rw [b,a]
  simp

theorem Only.beyond {p : Ref} {v : World} (a : Only r w v) : Beyond r p w v := by
  unfold Beyond
  unfold Only at a
  rw [a]
  simp

/-- A body writes the store r and the staging files of p only. -/
def Near {α : Type} (r p : Ref) (m : M α) : Prop :=
  ∀ w, Sat m w (fun _ v => Beyond r p w v) (Beyond r p w)

theorem Near.local {α : Type} {p : Ref} {m : M α} (h : Local r m) : Near r p m := fun w =>
  (h.at w).mono (fun _ _ k => k.beyond) fun _ k => k.beyond

theorem Near.bind {α β : Type} {p : Ref} {m : M α} {f : α → M β} (h : Near r p m)
    (k : ∀ a, Near r p (f a)) : Near r p (m >>= f) := fun w =>
  sat_bind ((h w).mono (fun a v x => (k a v).mono (fun _ _ y => x.trans y) fun _ y => x.trans y)
    fun _ x => x)

theorem Near.ite {α : Type} {p : Ref} {c : Prop} [Decidable c] {m n : M α} (h : Near r p m)
    (k : Near r p n) : Near r p (if c then m else n) := fun w => sat_ite (fun _ => h w) fun _ => k w

theorem Near.durable {p : Ref} (f : World → World) (h : ∀ w, Beyond r p w (f w)) :
    Near r p (durable f) := fun w => sat_durable _ (h w) (Beyond.refl _ _ _) (h w)

theorem Near.cleanup {α : Type} {p : Ref} {m : M α} {n : M Unit} (h : Near r p m) (k : Near r p n) :
    Near r p (cleanup m n) := fun w => sat_cleanup _ _ ((h w).mono (fun _ _ x => x) fun v x =>
      ⟨x,(k v).mono (fun _ _ y => x.trans y) fun _ y => x.trans y⟩)

/-- provision under a staging name leaves a complete file pair or raises. -/
theorem provision_near (p : Ref) (role : Role) (seed : Bytes) (a b c : Nat) (o : Option Opening)
    (d e f : Nat) : Near r p (provision (.staged p) role seed a b c o d e f) := fun w => by
  refine provision_run (.staged p) role seed a b c o d e f (Beyond.refl _ _ _) ?_ ?_ (fun i => ?_)
    fun _ i => ?_
  · simp [Beyond,Slot.begun]
  · simp [Beyond,Slot.begun,Slot.erased]
  · refine ⟨?_,?_,fun m => ⟨?_,?_⟩,fun m n => ⟨?_,?_⟩⟩ <;>
      simp [Beyond,Slot.begun,Slot.erased,Slot.fill,Slot.marked]
  · simp [Beyond,Slot.begun,Slot.fill,Slot.marked]

theorem provision_made (p : Ref) (role : Role) (seed : Bytes) (a b c : Nat) (o : Option Opening)
    (d e f : Nat) {Q : Unit → World → Prop}
    (k : ∀ v t, v.staged p = some (some t) → t.dev = freshDevice seed a d b c e f role o →
      t.role = role → t.intent = none → v.store = w.store → v.handle = w.handle →
      seed.length = 2272 → Q () v) :
    Sat (provision (.staged p) role seed a b c o d e f) w Q Any := by
  refine provision_run (.staged p) role seed a b c o d e f trivial trivial trivial
    (fun _ => ⟨trivial,trivial,fun _ => ⟨trivial,trivial⟩,fun _ _ => ⟨trivial,trivial⟩⟩) fun len i => ?_
  exact k _ (madeStore role seed a b c o d e f (i+1)) (by simp [Slot.begun,Slot.fill,Slot.marked]) rfl rfl
    rfl rfl rfl len

/-- Recording the handoff and closing the store, in the caller's transaction. -/
theorem remember_sat (hs : w.store r = some s) (b : Bool) (n : Nat) (doc : Bytes) (p : Ref)
    {Q : Unit → World → Prop} (k : s.dev.record = none → Q () {w with store := put w.store r (some
      {s with intent := none, dev := {s.dev with
        recovery := [], record := some ⟨b,n,doc,p⟩, closed := true}})}) :
    Sat (Endpoint.remember r b n doc p) w Q Any := by
  unfold Endpoint.remember Sql.addRecord Sql.setIntent
  refine sat_bind (sat_setDev _ _ (fun t ht => ?_) trivial)
  cases hs.symm.trans ht
  refine sat_bind (sat_dev _ _ (fun t _ d ht e => ?_) trivial)
  simp only [put_same,Option.some.injEq] at ht
  subst ht
  split at e
  case isFalse => cases e
  case isTrue nr =>
  cases e
  refine sat_bind (sat_exec _ _ (fun t _ t' ht e => ?_) trivial)
  simp only [put_same,Option.some.injEq] at ht
  subst ht
  cases e
  refine sat_bind (sat_setDev _ _ (fun t ht => ?_) trivial)
  simp only [put_same,Option.some.injEq] at ht
  subst ht
  refine sat_pure _ ?_
  have := k nr
  simpa only [put_put] using this

theorem Near.at {α : Type} {p : Ref} {m : M α} (h : Near r p m) (w : World) :
    Sat m w (fun _ v => Beyond r p w v) (Beyond r p w) := h w

attribute [irreducible] Near

theorem newStore_near (r p : Ref) (seed : Bytes) (label : Nat) (o : Option Opening) :
    Near r p (Endpoint.newStore r p seed label o) := by
  unfold Endpoint.newStore
  refine Near.bind (Near.local (by locally)) fun _ => Near.bind ?_ fun _ => Near.local (Local.pure _ _)
  refine Near.bind (Near.local (Local.attr _ _ _)) fun _ => ?_
  refine Near.bind (Near.local (Local.attr _ _ _)) fun _ => ?_
  refine Near.bind (Near.local (Local.attr _ _ _)) fun _ => ?_
  refine Near.bind (Near.local (Local.attr _ _ _)) fun _ => ?_
  exact provision_near _ _ _ _ _ _ _ _ _ _

theorem without_absent {t : Table} {i : Nat} (h : Sql.value t i = none) : Sql.without t i = t := by
  unfold Sql.value dictGet at h
  unfold Sql.without dictPop
  rw [List.filter_eq_self]
  intro x hx
  simp only [Option.map_eq_none_iff,List.find?_eq_none] at h
  simpa using h x hx

theorem gives_drop (ns : List Nat) : ∀ (w : World) (s : Store) (_ : w.store r = some s),
    Gives (each (fun (_ : Unit) name => do let _ ← Endpoint.takeChunk r name .ticket; pure ()) () ns)
      w r s fun _ d => d = {s.dev with chunks := s.dev.chunks.filter fun x => x.1 ∉ ns} := by
  induction ns with
  | nil => intro w s hs; exact gives_pure hs (by
      simp only [List.not_mem_nil,not_false_eq_true,decide_true]
      rw [List.filter_eq_self.mpr fun _ _ => rfl])
  | cons n ns ih =>
    intro w s hs
    unfold each
    refine gives_then (P := fun _ d => d = {s.dev with chunks := Sql.without s.dev.chunks n}) ?_ ?_
    · refine gives_then (gives_takeChunk hs n _) ?_
      rintro x v1 s1 ⟨_,_,ex,d1,d2⟩ h1 _
      refine gives_pure h1 ?_
      cases x with
      | none => rw [d2 rfl,without_absent ex.symm]
      | some b => exact d1 (by simp)
    · rintro _ v1 s1 d1 h1 _
      refine gives_weaken (ih v1 s1 h1) ?_
      rintro _ d rfl
      rw [d1]
      dsimp only
      rw [filter_without]

theorem first_four (rows : List (Nat × Bytes)) {c : Bytes} (names : (rows.take 3).map (·.1) = [8,9,10])
    (last : rows[3]? = some (11,c)) :
    ∃ x y z, rows.take 4 = [(8,x),(9,y),(10,z),(11,c)] := by
  match rows with
  | [] => simp at names
  | [_] => simp at names
  | [_,_] => simp at names
  | [_,_,_] => simp at last
  | (a1,x)::(a2,y)::(a3,z)::b::rest =>
    simp only [List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
      and_true] at names
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at last
    obtain ⟨rfl,rfl,rfl⟩ := names
    subst last
    exact ⟨x,y,z,rfl⟩

/-- The transaction that closes the sender. -/
def Closes (C : Crypto) (r : Ref) (s : Store) (a : Option Answer ⊕ Unit) (t : Store)
    (files : Option (Option Store)) : Prop :=
  (a = .inl none ∧ t = {s with intent := none}) ∨
  ∃ x y z c u, a = .inr () ∧ (Sql.whole s.dev).take 4 = [(8,x),(9,y),(10,z),(11,c)] ∧
    (C.secret (Spec.pads x y z)).length = 2272 ∧ s.dev.depth + 1 < s.dev.sessionCap ∧
    t = {s with intent := none, dev := Spec.closing s.dev true (Spec.ticket C s.dev c) r.next} ∧
    files = some (some u) ∧ u.dev = Spec.heir C s.dev x y z .alice ∧ u.role = r.role ∧ u.intent = none

/-- The closing transaction, as it stands in the translated method. -/
def handoverBody (C : Crypto) (r : Ref) : M (Option Answer ⊕ Unit) := do
  let rows ← Sql.ask r Sql.whole
  if (decide (rows.length < (3 + 1))) then do
    let _ ← Sql.setIntent r none
    pure (Sum.inl none)
  else do
    let names := ((rows.take 3).map (·.1))
    if (decide (names ≠ [8, 9, 10])) then do
      raise
    else do
      let pads := ((rows.take 3).map fun x => x.2.take 1024).flatten
      let seed := C.secret pads
      let key := C.receiptKey pads
      let masks := C.receiptMasks pads
      let (carrier,carrier_key) ← need rows[3]?
      if (decide (carrier ≠ 11)) then do
        raise
      else do
        let label ← Endpoint.successor r
        let ticket ← (do
          let q ← attr r Handle.role; let k ← attr r Handle.dataKey; let old ← attr r Handle.label
          pure (C.ticket q k old label names carrier carrier_key))
        let _ ← (do
          let old ← attr r Handle.label
          Endpoint.newStore r r.next seed label (some ⟨key,masks,old,8⟩))
        let () ← each (fun (_ : Unit) name => do
          let _ ← Endpoint.takeChunk r name .ticket; pure ()) () ((rows.take (3+1)).map (·.1))
        let _ ← Endpoint.remember r true label ticket r.next
        pure (Sum.inr ())

theorem handover_near (C : Crypto) (r : Ref) : Near r r.next (handoverBody C r) := by
  unfold handoverBody
  refine Near.bind (Near.local (by locally)) fun rows => ?_
  refine Near.ite (Near.local (by locally)) ?_
  dsimp only
  refine Near.ite (Near.local (Local.raise _)) ?_
  refine Near.bind (Near.local (Local.need _ _)) fun last => ?_
  obtain ⟨carrier,c⟩ := last
  dsimp only
  refine Near.ite (Near.local (Local.raise _)) ?_
  refine Near.bind (Near.local (by unfold Endpoint.successor nextLabel; locally)) fun label => ?_
  refine Near.bind (Near.local (by locally)) fun _ => ?_
  refine Near.bind (Near.bind (Near.local (Local.attr _ _ _)) fun _ => newStore_near _ _ _ _ _) fun _ => ?_
  exact Near.local (by unfold Endpoint.remember Sql.addRecord Sql.setIntent; locally)

theorem handover_body (hs : w.store r = some s) (al : r.role = .alice)
    (co : Coherent (w.handle r) s.role s.dev) (ro : (w.handle r).role = .alice) :
    Sat (handoverBody C r) w
      (fun a v => ∃ t, v.store r = some t ∧ v.handle = w.handle ∧ Closes C r s a t (v.staged r.next))
      Any := by
  unfold handoverBody
  refine sat_bind (ask_at _ hs ?_ trivial)
  refine sat_ite (fun _ => ?_) fun _ => ?_
  · refine sat_bind (sat_exec _ _ (fun s' _ t hs' e => ?_) trivial)
    cases hs.symm.trans hs'
    cases e
    exact sat_pure _ ⟨_,by simp,rfl,.inl ⟨rfl,rfl⟩⟩
  dsimp only
  refine sat_ite (fun _ => sat_raise trivial) fun names => ?_
  have names : ((Sql.whole s.dev).take 3).map (·.1) = [8,9,10] := by simpa using names
  refine sat_bind (sat_need _ (fun last hl => ?_) trivial)
  obtain ⟨carrier,c⟩ := last
  dsimp only
  refine sat_ite (fun _ => sat_raise trivial) fun ce => ?_
  have ce : carrier = 11 := by simpa using ce
  subst ce
  obtain ⟨x,y,z,four⟩ := first_four _ names hl
  have three : (Sql.whole s.dev).take 3 = [(8,x),(9,y),(10,z)] := by
    have : (Sql.whole s.dev).take 3 = ((Sql.whole s.dev).take 4).take 3 := by
      rw [List.take_take]; rfl
    rw [this,four]; rfl
  have pe : (((Sql.whole s.dev).take 3).map fun x => x.2.take 1024).flatten = Spec.pads x y z := by
    rw [three]; simp [Spec.pads]
  rw [pe,names]
  unfold Endpoint.successor nextLabel
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))
  refine sat_ite (fun _ => sat_raise trivial) fun more => ?_
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise trivial))
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _
    (sat_pure _ ?_)))))))
  refine sat_bind (sat_bind (sat_attr _ _ ?_))
  unfold Endpoint.newStore
  refine sat_bind (ask_at _ hs ?_ trivial)
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _
    (sat_bind (sat_attr _ _ ?_))))))))
  refine provision_made _ _ _ _ _ _ _ _ _ _ fun v1 u hu ud ur ui vs vh len => ?_
  refine sat_pure _ ?_
  have h1 : v1.store r = some s := by rw [vs]; exact hs
  have four' : ((Sql.whole s.dev).take (3+1)).map (·.1) = [8,9,10,11] := by
    show ((Sql.whole s.dev).take 4).map (·.1) = _; rw [four]; rfl
  rw [four']
  refine sat_bind ((Sat.both ((by locally : Local r (each (fun (_ : Unit) name => do
      let _ ← Endpoint.takeChunk r name .ticket; pure ()) () [8,9,10,11])).at v1)
      (gives_drop [8,9,10,11] v1 s h1)).mono ?_ fun _ _ => trivial)
  rintro _ v2 ⟨on2,d,ev2,rfl⟩
  have h2 : v2.store r = some
      {s with dev := {s.dev with chunks := s.dev.chunks.filter fun x => x.1 ∉ [8,9,10,11]}} := by
    rw [ev2]; simp
  refine sat_bind (remember_sat h2 _ _ _ _ fun nr => ?_)
  refine sat_pure _ ⟨_,put_same _ _ _,?_,.inr ⟨x,y,z,c,u,rfl,four,len,?_,?_,?_,?_,
    ur.trans (ro.trans al.symm),ui⟩⟩
  · show v2.handle = w.handle; rw [ev2]; exact vh
  · rw [← co.depth,← co.sessionCap]; simpa using more
  · simp only [Spec.closing,Spec.ticket]
    rw [ro,co.dataKey,co.label]
  · show v2.staged r.next = _; rw [ev2]; exact hu
  · rw [ud]
    simp only [Spec.heir,ite_true]
    rw [co.label,co.depth,co.startCap,co.sessionCap,ro]

/-- The worlds after a transaction that closes r and records a successor. -/
theorem rep_commits {u : World} (hu : Rep u st) (fu : Fresh u r s) {t : Store} {st' : State}
    (hd : st'.dev = put st.dev r (some t.dev)) (hr : ∀ q, q ≠ r.next → st'.ready q = st.ready q)
    (hsite : st'.site = st.site) (he : st'.epoch = st.epoch) (ho : st'.off = st.off)
    (hsent : st'.sent = st.sent) (own : Own st' u r t.role t.dev)
    (aim : ∀ p, t.intent = some p → p = r.next) :
    Rep (commit1 u r t) st' ∧ Rep (commit2 u r t) st' ∧ Rep (commit3 u r t).lost st' ∧
    ∀ k : Handle, Coherent k t.role t.dev → (r.role = .alice → ∀ x ∈ k.pending, st'.sent r = some x) →
      Rep {commit3 u r t with handle := put (commit3 u r t).handle r k} st' := by
  have nx : ∀ x, put u.store r x r.next = u.store r.next := fun x => put_other _ _ _ _ (Ref.next_ne r)
  have other : ∀ (β : Type) (f : Ref → β) (x : β) q, q ≠ r → put f r x q = f q :=
    fun _ f x q e => put_other f r q x e
  have last : ∀ k : Handle, (k.identity ≠ 0 → Coherent k t.role t.dev ∧ (r.role = .alice → ∀ x ∈ k.pending, st'.sent r = some x)) →
      Rep {commit3 u r t with handle := put (commit3 u r t).handle r k} st' := by
    intro k ck
    refine hu.move fu.here hd hr hsite he ho (fun _ _ => by rw [hsent])
      (t := {t with mark := (u.handle r).mark + 1}) rfl rfl rfl (fun _ _ => rfl) rfl rfl
      (fun q e => ⟨?_,other _ _ _ q e⟩) (own_world own (nx _) rfl) (by simp [commit3]) aim ?_
    · simp [commit3,commit2,put_other _ _ _ _ e]
    · intro i _
      simp only [put_same] at i ⊢
      exact ck i
  refine ⟨?_,?_,?_,fun k c e => last k fun _ => ⟨c,e⟩⟩
  · refine hu.move fu.here hd hr hsite he ho (fun _ _ => by rw [hsent])
      (t := {t with mark := (u.handle r).mark + 1}) rfl rfl rfl (fun _ _ => rfl) rfl rfl
      (fun _ _ => ⟨rfl,rfl⟩) (own_world own (nx _) rfl) (by simp [commit1,fu.anchor]) aim ?_
    intro _ f
    have := f.mark
    simp [commit1] at this
  · refine hu.move fu.here hd hr hsite he ho (fun _ _ => by rw [hsent])
      (t := {t with mark := (u.handle r).mark + 1}) rfl rfl rfl (fun _ _ => rfl) rfl rfl
      (fun q e => ⟨other _ _ _ q e,rfl⟩) (own_world own (nx _) rfl)
      (by simp [commit2,commit1,fu.anchor]) aim ?_
    intro _ f
    have := f.anchor
    simp [commit2,commit1,fu.anchor] at this
  · exact (last .blank fun i => absurd rfl i).lost

/-- A body that wrote only staging files for a store without a record is harmless. -/
theorem restored (h : Rep w st) (fr : Fresh w r s) (nr : s.dev.record = none) {v : World}
    (b : Beyond r r.next w v) : Rep ((Part.store r).restore w v) st ∧
    Fresh ((Part.store r).restore w v) r s ∧ Out w ((Part.store r).restore w v) ∧
    ((Part.store r).restore w v).handle = w.handle := by
  have e1 : ((Part.store r).restore w v).store = w.store := by
    unfold Beyond at b; rw [b]; simp [Part.restore]
  have e2 : ((Part.store r).restore w v).handle = w.handle := by
    unfold Beyond at b; rw [b]; rfl
  have e3 : ((Part.store r).restore w v).anchor = w.anchor := by
    unfold Beyond at b; rw [b]; rfl
  have e4 : ∀ q, q ≠ r.next → ((Part.store r).restore w v).staged q = w.staged q := by
    intro q k; unfold Beyond at b; rw [b]; simp [Part.restore,put_other _ _ _ _ k]
  have e5 : ((Part.store r).restore w v).policy = w.policy := by
    unfold Beyond at b; rw [b]; rfl
  have e6 : ((Part.store r).restore w v).site = w.site := by
    unfold Beyond at b; rw [b]; rfl
  have e7 : ((Part.store r).restore w v).ctl = w.ctl := by
    unfold Beyond at b; rw [b]; rfl
  refine ⟨h.files e1 e2 e5 e6 (fun _ _ => by rw [e3]) fun q a k ha hk _ => ?_,
    ⟨by rw [e1]; exact fr.here,by rw [e2]; exact fr.generation,by rw [e2]; exact fr.mark,
      by rw [e2,e3]; exact fr.anchor⟩,⟨e5,e6,e7,fun _ => by rw [e2]⟩,e2⟩
  refine e4 _ fun c => ?_
  have := Ref.next_inj c
  subst this
  cases fr.here.symm.trans ha
  rw [nr] at hk; cases hk

/-- The store is closed with a record of its successor. -/
def Left (st : State) (r : Ref) (issuer : Bool) (doc : Bytes) : Prop :=
  ∃ d k, st.dev r = some d ∧ d.record = some k ∧ k.issuer = issuer ∧ k.document = doc

/-- The end of both methods: read the record and put the files in place. -/
theorem tail_sat {α : Type} (h : Rep w st) (on : st.off = false) (cur : r = st.alice ∨ r = st.bob)
    (f : Word → Bytes → α)
    {Q : α → World → Prop} (k : ∀ x d v st' i, Reach C st st' → Rep v st' → st'.epoch = st.epoch →
      st'.off = st.off → Out w v → Left st' r i d →
      (x = .handedOut → i = true) → (x = .taken → i = false) → Q (f x d) v) :
    Sat (do
      let record ← Endpoint.step r (Sql.ask r Device.record)
      let record ← need record
      let state ← Endpoint.finish r record
      pure (f state record.document)) w Q (Safe C st) := by
  refine sat_bind (sat_query h (by locally) (fun a d => a = d.record) ?_ ?_)
  · intro s fr; exact ask_at _ fr.here ⟨rfl,rfl⟩ trivial
  rintro a v s fr sm rv rfl
  refine sat_bind (sat_need _ (fun rec hr => ?_) (Safe.self rv))
  obtain ⟨t,ht,ed,_⟩ := sm.dev fr.here
  have hk : t.dev.record = some rec := by rw [ed]; exact hr
  refine sat_bind ((finish_files rv on ht hk cur).mono ?_ fun _ h => h)
  rintro x u ⟨a1,a2,st',b⟩
  refine sat_pure _ (k x _ u st' rec.issuer b.reach b.rep b.epoch b.off (sm.out.trans b.out) ?_ a1 a2)
  refine ⟨t.dev,rec,?_,hk,rfl,rfl⟩
  rw [b.dev r (Ref.next_ne r).symm,rv.dev,ht]; rfl

theorem closing_facts (d : Device) (b : Bool) (doc : Bytes) (p : Ref) :
    (Spec.closing d b doc p).recovery = [] ∧ (Spec.closing d b doc p).closed = true :=
  ⟨rfl,rfl⟩

theorem heir_facts (C : Crypto) (d : Device) (x y z : Bytes) (role : Role) :
    (Spec.heir C d x y z role).recovery = [] ∧ (Spec.heir C d x y z role).record = none := ⟨rfl,rfl⟩

theorem closed_out (u : World) (r : Ref) (t : Store) (k : Handle)
    (e : k.identity = (u.handle r).identity) :
    Out u {commit3 u r t with handle := put (commit3 u r t).handle r k} := by
  refine ⟨rfl,rfl,rfl,fun q => ?_⟩
  by_cases c : q = r
  · subst c; simpa using e
  · simp [commit3,commit2,commit1,put_other _ _ _ _ c]

theorem handover_sat (h : Rep w st) (on : st.off = false) (hr : r = st.alice)
    (kn : (w.handle r).identity ≠ 0) (none_ : (w.handle r).pending = [])
    (idle : ∀ s, w.store r = some s → s.dev.outstanding = 0) {Q : Option Answer → World → Prop}
    (k : ∀ o v st', Reach C st st' → Rep v st' → st'.epoch = st.epoch → st'.off = st.off → Out w v →
      (∀ a, o = some a → a.state = .handedOut → Left st' r true a.document) →
      (∀ d, st.dev r = some d → d.record ≠ none → st'.dev r = some d) → Q o v) :
    Sat (Endpoint.handOver C r r.next) w Q (Safe C st) := by
  have al : r.role = .alice := by rw [hr]; rfl
  have E := Safe.self (C := C) h
  unfold Endpoint.handOver
  refine sat_bind (sat_query h (by locally) (fun a d => a = d.record) ?_ ?_)
  · intro s fr; exact ask_at _ fr.here ⟨rfl,rfl⟩ trivial
  rintro record v s fr sm rv ev
  have Ev := Safe.self (C := C) rv
  refine sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise Ev) fun _ => ?_))))
  refine sat_bind (sat_query rv (by locally) (fun _ _ => True) ?_ ?_)
  · intro s' fr'
    refine sat_bind (ask_at _ fr'.here ?_ trivial)
    exact sat_ite (fun _ => sat_raise trivial) fun _ => sat_pure _ ⟨rfl,trivial⟩
  rintro _ v2 s2 fr2 sm2 rv2 -
  have E2 := Safe.self (C := C) rv2
  have sw := sm.trans sm2
  obtain ⟨t2,ht2,ed2,_⟩ := sw.dev fr.here
  cases record with
  | some rec =>
    have hk : t2.dev.record = some rec := by rw [ed2]; exact ev.symm
    dsimp only
    refine sat_ite (fun _ => sat_bind (sat_raise E2)) fun iss => ?_
    have iss : rec.issuer = true := by cases h : rec.issuer <;> simp_all
    unfold Endpoint.samePlace
    refine sat_bind (sat_ite (fun _ => sat_bind (sat_raise E2)) fun _ => sat_pure _ ?_)
    refine sat_bind ((finish_files rv2 on ht2 hk (.inl hr)).mono ?_ fun _ h => h)
    rintro x u ⟨_,_,st',b⟩
    refine sat_pure _ (k _ u st' b.reach b.rep b.epoch b.off (sw.out.trans b.out) ?_
      fun d hd _ => by rw [b.dev r (Ref.next_ne r).symm]; exact hd)
    rintro a e _
    cases e
    refine ⟨t2.dev,rec,?_,hk,iss,rfl⟩
    rw [b.dev r (Ref.next_ne r).symm,rv2.dev,ht2]; rfl
  | none =>
    have never : ∀ (st' : State) (d : Device), st.dev r = some d → d.record ≠ none → st'.dev r = some d := by
      intro st' d hd ne
      rw [rv2.dev,ht2] at hd
      cases hd
      exact absurd (show t2.dev.record = none by rw [ed2]; exact ev.symm) ne
    refine sat_bind (sat_mayRefuse (sat_bind (sat_live (fun ha hl hc => ?_) E2)) E2)
    refine sat_bind (sat_bind (sat_attr _ _ (sat_ite (fun ro => sat_pure _ ?_) fun _ => sat_raise E2)))
    refine sat_bind (sat_query rv2 (by locally) (fun _ _ => True) ?_ ?_)
    · intro s' fr'; exact ask_at _ fr'.here ⟨rfl,trivial⟩ trivial
    rintro rows v3 s3 fr3 sm3 rv3 -
    refine sat_ite (fun _ => sat_pure _ ?_) fun _ => ?_
    · exact k _ v3 st .refl rv3 rfl rfl (sw.trans sm3).out (by simp) (never st)
    refine sat_bind (paths_sat rv3 fun v4 rv4 sm4 => ?_)
    have s4 := (sw.trans sm3).trans sm4
    have kn4 : (v4.handle r).identity ≠ 0 := by rw [s4.out.identity]; exact kn
    have pe4 : (v4.handle r).pending = [] := by rw [same_attr s4 Handle.pending (fun _ _ => rfl)]; exact none_
    have flags : (v4.handle r).role = .alice ∧ (v4.handle r).abandoned = false ∧
        (v4.handle r).locked = false ∧ (v4.handle r).closed = false := by
      have s34 := sm3.trans sm4
      rw [same_attr s34 Handle.role (fun _ _ => rfl),same_attr s34 Handle.abandoned (fun _ _ => rfl),
        same_attr s34 Handle.locked (fun _ _ => rfl),same_attr s34 Handle.closed (fun _ _ => rfl)]
      exact ⟨ro,ha,hl,hc⟩
    have E4 := Safe.self (C := C) rv4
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
    have bd : ∀ v, Beyond r r.next v4 v → Safe C st ((Part.store r).restore v4 v) := fun v b =>
      Safe.self (restored rv4 fr5 nr b).1
    refine (Sat.both ((handover_near C r).at v4)
      (handover_body fr5.here al co5 flags.1)).mono ?_ fun v h => bd v h.1
    rintro a v ⟨b,t,ht,_,cl⟩
    obtain ⟨hu,fu,ou,hh⟩ := restored rv4 fr5 nr b
    refine ⟨Safe.self hu,fun t' ht' => ?_⟩
    cases ht.symm.trans ht'
    have sg : ((Part.store r).restore v4 v).staged = v.staged := rfl
    generalize hug : (Part.store r).restore v4 v = u at hu fu ou hh sg
    dsimp only
    have own5 := hu.own r s5 fu.here
    rcases cl with ⟨rfl,rfl⟩|⟨x,y,z,c,hx,rfl,four,len,more,rfl,hg,hd,hro,hin⟩
    · have m := moved_still C hu fu
      have m' : Moved C u st r {s5 with intent := none} st :=
        ⟨m.reach,m.dev,m.ready,m.site,m.epoch,m.off,m.sent,m.own,m.coherent,m.live,by simp⟩
      obtain ⟨r1,r2,r3⟩ := m'.rep hu fu
      refine ⟨fun _ => sat_pure _ ?_,Safe.self r1,Safe.self r2,Safe.self r3.lost,sat_pure _ ?_⟩
      · exact k _ _ st .refl hu rfl rfl (s4.out.trans ou) (by simp) (never st)
      · refine k _ _ st .refl r3 rfl rfl ((s4.out.trans ou).trans ⟨rfl,rfl,rfl,fun q => ?_⟩) (by simp)
          (never st)
        by_cases e : q = r
        · subst e; simp [commit3,commit2]
        · simp [commit3,commit2,commit1,put_other _ _ _ _ e]
    · have use := co5.usable flags.2.1 flags.2.2.1 flags.2.2.2
      have dv : st.dev st.alice = some s5.dev := by rw [← hr,rv4.dev,fr5.here]; rfl
      let d1 := Spec.closing s5.dev true (Spec.ticket C s5.dev c) r.next
      let st1 : State := {st.withDev st.alice d1 with
        ready := put st.ready st.alice.next (some (Spec.heir C s5.dev x y z .alice))}
      have step : Step C st st1 := by
        have := Step.handOver (C := C) on dv use (by rw [same5]; exact idle s fr.here) nr more four len
        simp only [st1,d1,hr]; exact this
      have own1 : Own st1 u r s5.role d1 := by
        refine ⟨own5.role,fun _ x hx => ?_,fun k hk => ?_,fun k t _ _ ht => ?_⟩
        · cases hx
        · cases hk; rfl
        · rw [sg,hg] at ht
          cases ht
          refine ⟨?_,hro,?_,?_,hin⟩
          · rw [hd]; simp [st1,hr]
          · rw [hd]; rfl
          · rw [hd]; rfl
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
      have r5 := r4 {(commit3 u r {s5 with intent := none, dev := d1}).handle r with closed := true} (by
          rw [h3,hh]
          exact ⟨co5.role,co5.label,co5.depth,co5.roundKey,co5.dataKey,co5.startCap,co5.sessionCap,rfl,
            co5.locked,co5.abandoned⟩) (fun _ x hx => by
          have : x ∈ (v4.handle r).pending := by rw [h3,hh] at hx; exact hx
          rw [pe4] at this; cases this)
      refine (tail_sat r5 on (.inl hr) (fun x d => some (Answer.mk x d)) ?_).mono (fun _ _ h => h)
        fun _ h => h.after one
      intro x' d' v' st' i' a1 a2 a3 a4 a5 a6 a7 _
      have o3 : Out u _ := Out.trans (closed_out u r _ _ (by rw [h3])) a5
      refine k _ v' st' (one.trans a1) a2 (a3.trans rfl) (a4.trans rfl)
        ((s4.out.trans ou).trans o3) ?_ (never st')
      · rintro a e hst
        cases e
        have := a7 hst
        subst this
        exact a6

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
