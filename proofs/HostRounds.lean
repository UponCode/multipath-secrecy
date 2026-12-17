import HostRelation

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Every device method used inside one epoch, matched with the specification. -/

variable {C : Crypto} {w : World} {st : State} {r : Ref}

def stateOf (h : Handle) (d : Device) : Word :=
  if h.abandoned then .retired else if h.closed then .closed else if h.locked then .waitingReceipt
  else if d.phase = 2 then .waitingActivation else if d.phase = 1 then .frozen
  else if !h.pending.isEmpty || decide (d.outstanding ≠ 0) then .pending else .open

def spotOf (h : Handle) (d : Device) : Option Spot :=
  if d.outstanding = 0 then none else some ⟨h.label,h.depth,d.outstanding⟩

structure Reports (h : Handle) (d : Device) (i : Status) : Prop where
  state : i.state = stateOf h d
  outstanding : i.outstanding = spotOf h d
  starts : h.role = .alice → i.startsLeft = h.startCap - d.starts
  answers : i.answersLeft = d.answerCap - d.answers
  kept : h.role = .alice → i.prefixFailed = false → h.pending = [] → d.outstanding = 0 →
    h.closed = false → min 4 d.starts ≤ Spec.reserved d

-- Statements on a store that is already known
section Known
variable {s : Store}
theorem ask_at {β : Type} {Q : β → World → Prop} {E : World → Prop} (f : Device → β)
    (hs : w.store r = some s) (h : Q (f s.dev) w) (x : E w) : Sat (Sql.ask r f) w Q E :=
  sat_ask _ _ (fun t ht => by cases hs.symm.trans ht; exact h) x
theorem row_at {Q : Store → World → Prop} {E : World → Prop}
    (hs : w.store r = some s) (h : Q s w) (x : E w) : Sat (Sql.row r) w Q E :=
  sat_row _ (fun t ht => by cases hs.symm.trans ht; exact h) x
end Known

/-- Symbolic execution of statements that only read. -/
macro "read_one" : tactic => `(tactic| first
  | exact sat_raise trivial
  | refine sat_attr _ _ ?_
  | refine sat_self _ ?_
  | refine ask_at _ (by first | assumption | exact Fresh.here (by assumption)) ?_ trivial
  | refine sat_mayRefuse ?_ trivial
  | refine sat_bind ?_
  | refine sat_pure _ ?_)
macro "read_step" : tactic => `(tactic| first
  | read_one
  | (refine sat_ite ?_ ?_ <;> intro _))

theorem same_attr {v : World} (s : Same w v) {β : Type} (f : Handle → β)
    (blind : ∀ h m, f {h with mark := m} = f h) (q : Ref) : f (v.handle q) = f (w.handle q) := by
  rw [s.handle q]; exact blind _ _

theorem status_satE {E : World → Prop} (h : Rep w st) {Q : Status → World → Prop}
    (e : ∀ v, Rep v st → v.policy = w.policy → E v)
    (k : ∀ i v s, Fresh w r s → Same w v → Rep v st → Reports (w.handle r) s.dev i → Q i v) :
    Sat (Core.status r) w Q E := by
  unfold Core.status
  dsimp only
  refine sat_bind (sat_queryE (C := ⟨fun _ _ _ => [],fun _ _ _ _ _ _ _ => [],fun _ => [],fun _ => [],
    fun _ => [],fun _ _ _ _ _ _ => []⟩) h (by locally) (fun a d =>
    a.1 = spotOf (w.handle r) d ∧ a.2.1 = d.phase ∧
    ((w.handle r).role = .alice → a.2.2.1 = (w.handle r).startCap - d.starts) ∧
    a.2.2.2.2 = d.answerCap - d.answers ∧
    ((w.handle r).role = .alice → a.2.2.2.1 = false → (w.handle r).pending = [] → d.outstanding = 0 →
      (w.handle r).closed = false → min 4 d.starts ≤ Spec.reserved d)) e ?_ ?_)
  · intro s fr
    have hs := fr.here
    repeat read_one
    refine sat_ite ?_ ?_
    all_goals intro al
    · repeat' read_step
      all_goals
        refine ⟨rfl,rfl,rfl,fun _ => rfl,rfl,fun _ e p z c => ?_⟩
        simp_all [Spec.reserved]
    · repeat read_step
      exact ⟨rfl,rfl,rfl,fun c => absurd c (by simpa using al),rfl,fun c => absurd c (by simpa using al)⟩
  · rintro ⟨a1,a2,a3,a4,a5⟩ v s fr sm rp ⟨h1,h2,h3,h4,h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    have done : ∀ x, x = stateOf (w.handle r) s.dev →
        Q ⟨x,a1,a3,a5,a4⟩ v := fun x e => k _ v s fr sm rp ⟨e,h1,h3,h4,h5⟩
    have b1 := same_attr sm Handle.abandoned (fun _ _ => rfl) r
    have b2 := same_attr sm Handle.closed (fun _ _ => rfl) r
    have b3 := same_attr sm Handle.locked (fun _ _ => rfl) r
    have b4 := same_attr sm (fun h => !h.pending.isEmpty) (fun _ _ => rfl) r
    have sp : a1.isSome = decide (s.dev.outstanding ≠ 0) := by
      rw [h1,spotOf]; by_cases z : s.dev.outstanding = 0 <;> simp [z]
    refine sat_bind (sat_attr _ _ ?_)
    rw [b1]
    refine sat_bind (sat_ite ?_ ?_) <;> intro c1
    · repeat refine sat_pure _ ?_
      exact done _ (by simp [stateOf,c1])
    refine sat_bind (sat_attr _ _ ?_)
    rw [b2]
    refine sat_ite ?_ ?_ <;> intro c2
    · repeat refine sat_pure _ ?_
      exact done _ (by simp [stateOf,c1,c2])
    refine sat_bind (sat_attr _ _ ?_)
    rw [b3]
    refine sat_ite ?_ ?_ <;> intro c3
    · repeat refine sat_pure _ ?_
      exact done _ (by simp [stateOf,c1,c2,c3])
    rw [h2]
    refine sat_ite ?_ ?_ <;> intro c4
    · repeat refine sat_pure _ ?_
      exact done _ (by simp [stateOf,c1,c2,c3,show s.dev.phase = 2 by simpa using c4])
    refine sat_ite ?_ ?_ <;> intro c5
    · repeat refine sat_pure _ ?_
      exact done _ (by simp [stateOf,c1,c2,c3,show s.dev.phase = 1 by simpa using c5])
    refine sat_bind (sat_attr _ _ ?_)
    rw [b4,sp]
    repeat refine sat_pure _ ?_
    exact done _ (by
      simp [stateOf,c1,c2,c3,show ¬ s.dev.phase = 2 by simpa using c4,
        show ¬ s.dev.phase = 1 by simpa using c5])

theorem status_sat (h : Rep w st) {Q : Status → World → Prop}
    (k : ∀ i v s, Fresh w r s → Same w v → Rep v st → Reports (w.handle r) s.dev i → Q i v) :
    Sat (Core.status r) w Q (Safe C st) := status_satE h (fun _ a _ => Safe.self a) k

-- Facts that a whole command keeps
/-- Everything outside the devices, and the identity of every handle. -/
structure Out (w v : World) : Prop where
  policy : v.policy = w.policy
  site : v.site = w.site
  ctl : v.ctl = w.ctl
  identity : ∀ q, (v.handle q).identity = (w.handle q).identity

theorem Out.refl (w : World) : Out w w := ⟨rfl,rfl,rfl,fun _ => rfl⟩
theorem Out.trans {u v w : World} (a : Out u v) (b : Out v w) : Out u w :=
  ⟨b.policy.trans a.policy,b.site.trans a.site,b.ctl.trans a.ctl,
    fun q => (b.identity q).trans (a.identity q)⟩
theorem Same.out {v : World} (s : Same w v) : Out w v :=
  ⟨s.policy,s.site,s.ctl,fun q => same_attr s Handle.identity (fun _ _ => rfl) q⟩
theorem After.out {v : World} {t : Store} (a : After w v r t) : Out w v := by
  refine ⟨a.policy,a.site,a.ctl,fun q => ?_⟩
  obtain ⟨m,e⟩ := a.handle
  rw [e]
  by_cases k : q = r
  · subst k; simp
  · rw [put_other _ _ _ _ k]

/-- A command step ended with the prepared result x. -/
def Done (C : Crypto) (st : State) (w : World) (x : Shown) (v : World) : Prop :=
  ∃ st', Reach C st st' ∧ Rep v st' ∧ st'.box = some x ∧ Out w v

theorem sat_side (role : Role) {Q : Ref → World → Prop} {E : World → Prop}
    (h : (w.handle r).role = role → Q r w) (x : E w) : Sat (Core.side r role) w Q E := by
  unfold Core.side
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise x) fun k => sat_pure _ (h ?_)))
  simpa using k

theorem sat_kept {Q : Unit → World → Prop} {E : World → Prop}
    (h : (w.handle r).abandoned = false → (w.handle r).locked = false → Q () w) (x : E w) :
    Sat (Endpoint.kept r) w Q E := by
  unfold Endpoint.kept
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise x) fun a => ?_))
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise x) fun b => ?_))
  exact sat_bind (sat_mayRefuse (sat_pure _ (h (by simpa using a) (by simpa using b))) x)

theorem sat_live {Q : Unit → World → Prop} {E : World → Prop}
    (h : (w.handle r).abandoned = false → (w.handle r).locked = false → (w.handle r).closed = false →
      Q () w) (x : E w) : Sat (Endpoint.live r) w Q E := by
  unfold Endpoint.live
  refine sat_bind (sat_kept (fun a b => ?_) x)
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise x) fun c => ?_))
  exact sat_pure _ (h a b (by simpa using c))

theorem sat_stream (role : Role) {Q : Ref → World → Prop} {E : World → Prop}
    (h : (w.handle r).role = role → (w.handle r).abandoned = false → (w.handle r).locked = false →
      (w.handle r).closed = false → Q r w) (x : E w) : Sat (Core.stream r role) w Q E := by
  unfold Core.stream
  exact sat_bind (sat_side role (fun a => sat_bind (sat_live (fun b c d => sat_pure _ (h a b c d)) x)) x)

theorem Coherent.usable {h : Handle} {role : Role} {d : Device} (c : Coherent h role d)
    (a : h.abandoned = false) (b : h.locked = false) (e : h.closed = false) : Usable d :=
  ⟨c.closed ▸ e,c.locked ▸ b,c.abandoned ▸ a⟩

-- Bodies
section Bodies
variable {s : Store} {α β : Type}

/-- A statement that leaves the store alone, with what it establishes. -/
theorem gives_next {m : M β} {f : β → M α} {P : β → Prop} {Q : α → Device → Prop}
    (hs : w.store r = some s) (h : Gives m w r s fun b d => P b ∧ d = s.dev)
    (k : ∀ b, P b → Gives (f b) w r s Q) : Gives (m >>= f) w r s Q := by
  refine gives_bind h ?_
  rintro b _ ⟨p,rfl⟩
  rw [device_self hs]
  exact k b p

/-- A statement that writes: the rest runs on the new contents. -/
theorem gives_then {m : M β} {f : β → M α} {P : β → Device → Prop} {Q : α → Device → Prop}
    (h : Gives m w r s P)
    (k : ∀ b v t, P b t.dev → v.store r = some t → v.handle = w.handle →
      Gives (f b) v r t Q) : Gives (m >>= f) w r s Q :=
  gives_bind h fun b d p => k b _ _ p (by simp) rfl

theorem gives_roundTag (hs : w.store r = some s) (pad value : Bytes) :
    Gives (Endpoint.roundTag C r pad value) w r s fun t d =>
      (t = C.roundTag (w.handle r).roundKey pad value) ∧ d = s.dev := by
  unfold Endpoint.roundTag
  refine gives_next hs (gives_attr hs _ _) ?_
  rintro _ rfl
  exact gives_ite (fun _ => gives_pure hs ⟨rfl,rfl⟩) fun _ => gives_raise

theorem gives_dev {β : Type} (hs : w.store r = some s) (f : Device → Option (β × Device)) :
    Gives (Sql.dev r f) w r s fun a d => f s.dev = some (a,d) := by
  refine sat_dev _ _ (fun t a d ht e => ?_) trivial
  cases hs.symm.trans ht
  exact ⟨d,rfl,e⟩

theorem gives_addRecovery (hs : w.store r = some s) (i : Nat) (x y : Bytes) :
    Gives (Sql.addRecovery r i x y) w r s fun _ d =>
      i ∉ s.dev.recovery.map (·.1) ∧ d = {s.dev with recovery := (i,x,y)::s.dev.recovery} := by
  refine (gives_dev hs _).mono ?_ fun _ h => h
  rintro a v ⟨d,e,k⟩
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at k
  obtain ⟨u,hu,_,rfl⟩ := k
  unfold Sql.insertRow at hu
  split at hu
  · cases hu
  · cases hu; exact ⟨_,e,by assumption,rfl⟩

theorem gives_spendStart (hs : w.store r = some s) : Gives (Endpoint.spendStart r) w r s fun _ d =>
    s.dev.starts < (w.handle r).startCap ∧ d = {s.dev with starts := s.dev.starts + 1} := by
  unfold Endpoint.spendStart
  refine gives_next hs (gives_attr hs _ _) ?_
  rintro _ rfl
  refine gives_then (gives_guarded hs _ _) ?_
  rintro n v t (⟨rfl,a,e⟩|⟨rfl,e⟩) hv _
  · exact gives_ite (fun _ => gives_raise) fun _ => gives_pure hv ⟨by simpa using a,e⟩
  · exact gives_ite (fun _ => gives_raise) fun c => absurd (by decide) c

theorem gives_weaken {m : M α} {P Q : α → Device → Prop} (h : Gives m w r s P)
    (k : ∀ a d, P a d → Q a d) : Gives m w r s Q :=
  h.mono (by rintro a v ⟨d,e,p⟩; exact ⟨d,e,k a d p⟩) fun _ h => h
end Bodies

-- Bytes of one attempt
theorem xor_length (x y : Bytes) (h : x.length = y.length) : (xorBytes x y).length = x.length := by
  simp [xorBytes,h]

theorem xor_cancel (x y : Bytes) (h : x.length = y.length) : xorBytes y (xorBytes x y) = x := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [xorBytes]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have := ih y (by simpa using h)
      simp only [xorBytes,List.zipWith_cons_cons] at this ⊢
      rw [this]
      congr 1
      rw [UInt8.xor_comm a b,← UInt8.xor_assoc,UInt8.xor_self,UInt8.zero_xor]

theorem slice_length (x : Bytes) (i j : Nat) (h : j ≤ x.length) : (slice x i j).length = j - i := by
  simp only [slice,List.length_take,List.length_drop]; omega

theorem slice_mid (a b c : Bytes) (n m : Nat) (ha : a.length = n) (hb : b.length = m - n) :
    slice (a ++ b ++ c) n m = b := by
  unfold slice
  rw [List.append_assoc,← ha,List.drop_left,← ha] at *
  rw [← hb,List.take_left]

/-- The two saved frames of an attempt determine its round value. -/
theorem frames_raw (C : Crypto) (key pad : Bytes) (i : Nat) (sample : Bytes) (h : sample.length = 2192) :
    xorBytes (slice (Spec.frames C key pad i sample).1 4 1092)
      (slice (Spec.frames C key pad i sample).2 4 1092) = slice sample 0 1088 := by
  have a : (slice sample 0 1088).length = 1088 := slice_length _ _ _ (by omega)
  have b : (slice sample 1088 2176).length = 1088 := slice_length _ _ _ (by omega)
  have w : (word i).length = 4 := by simp [word]
  unfold Spec.frames
  dsimp only
  rw [slice_mid _ _ _ 4 1092 w b,slice_mid _ _ _ 4 1092 w (by rw [xor_length _ _ (a.trans b.symm),a])]
  exact xor_cancel _ _ (a.trans b.symm)

/-- New contents of the process memory of one open handle. -/
theorem Rep.pending (h : Rep w st) (r : Ref) (p : List (Nat × Material))
    (live : r.role = .alice → ∀ x ∈ p, st.sent r = some x) :
    Rep {w with handle := put w.handle r {w.handle r with pending := p}} st where
  dev := h.dev
  own := fun q s hs => ⟨(h.own q s hs).role,(h.own q s hs).saved,(h.own q s hs).place,(h.own q s hs).successor⟩
  cached := by
    intro q s k f
    by_cases e : q = r
    · subst e
      have a := f.generation; have b := f.mark; have c := f.anchor
      simp only [put_same] at k a b c ⊢
      have co := h.cached q s k ⟨f.here,a,b,c⟩
      exact ⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,co.sessionCap,co.closed,
        co.locked,co.abandoned⟩
    · have a := f.generation; have b := f.mark; have c := f.anchor
      simp only [put_other _ _ _ _ e] at k a b c ⊢
      exact h.cached q s k ⟨f.here,a,b,c⟩
  live := by
    intro q s al k f x hx
    by_cases e : q = r
    · subst e
      simp only [put_same] at hx
      exact live al x hx
    · have a := f.generation; have b := f.mark; have c := f.anchor
      simp only [put_other _ _ _ _ e] at k hx a b c
      exact h.live q s al k ⟨f.here,a,b,c⟩ x hx
  site := h.site
  policy := h.policy
  opened := by
    intro q k
    by_cases e : q = r
    · subst e; simp only [put_same] at k; exact h.opened q k
    · simp only [put_other _ _ _ _ e] at k; exact h.opened q k
  backed := by
    intro q s k hs g m
    by_cases e : q = r
    · subst e; simp only [put_same] at k g m; exact h.backed q s k hs g m
    · simp only [put_other _ _ _ _ e] at k g m; exact h.backed q s k hs g m
  aim := h.aim

theorem device_at {s : Store} {d : Device} {t : Store} (h : (w.device r s d).store r = some t) :
    t = {s with dev := d} := by
  simp only [device_store,Option.some.injEq] at h; exact h.symm

/-- Sent rows of a sender with nothing outstanding. -/
theorem Rep.idle (h : Rep w st) {s : Store} (hs : w.store r = some s) (al : r.role = .alice)
    (z : s.dev.outstanding = 0) : s.dev.recovery = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have := (h.own r s hs).saved al x hx
  omega

theorem start_sat (h : Rep w st) (on : st.off = false) (hr : r = st.alice)
    (kn : (w.handle r).identity ≠ 0) (none_ : (w.handle r).pending = []) (i : Nat)
    (facts : ∀ s, w.store r = some s → Spec.first s.dev = some i ∧
      min 4 s.dev.starts ≤ Spec.reserved s.dev ∧ s.dev.answers < s.dev.answerCap) :
    Sat (Endpoint.start C r i) w (fun f v => Safe C st v ∧
      ∀ fs, f = some fs → Done C st w (.frames fs) v)
      (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Endpoint.start
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise E) fun al => ?_))
  have al : (w.handle r).role = .alice := by simpa using al
  refine sat_bind (sat_live (fun ha hl hc => ?_) E)
  unfold children
  refine sat_bind (sat_ite (fun _ => sat_raise E) fun ran => sat_pure _ ?_)
  have ran : 8 ≤ i ∧ i < parentLimit := by simpa using ran
  unfold wireId
  refine sat_bind (sat_ite (fun _ => sat_raise E) fun _ => sat_pure _ ?_)
  dsimp only
  refine sat_bind (sat_move h (by locally) fun s fr => ?_)
  have hs := fr.here
  have co := h.cached r s kn fr
  refine Gives.run (r := r) (s := s) (P := fun o d => (o = .inl none ∧ d = s.dev) ∨
    ∃ pad sample, Sql.value s.dev.masks i = some pad ∧ s.dev.starts < s.dev.startCap ∧
      s.dev.outstanding = 0 ∧ sample.length = 2192 ∧
      o = .inr ([(Spec.frames C s.dev.roundKey pad i sample).1,
        (Spec.frames C s.dev.roundKey pad i sample).2],Spec.cut (slice sample 0 1088)) ∧
      d = Spec.start C s.dev i pad sample) ?_ ?_
  · refine gives_then (gives_takeMask hs i) ?_
    rintro _ v1 s1 ⟨rfl,d1⟩ h1 q1
    cases hm : Sql.value s.dev.masks i with
    | none =>
      simp only [hm] at d1 ⊢
      exact gives_pure h1 (.inl ⟨rfl,d1⟩)
    | some pad =>
      simp only [hm] at d1 ⊢
      refine gives_then (gives_spendStart h1) ?_
      rintro _ v2 s2 ⟨cap,d2⟩ h2 q2
      rw [q1,co.startCap,d1] at cap
      refine gives_then (gives_guarded h2 _ _) ?_
      rintro n v3 s3 (⟨rfl,idle,d3⟩|⟨rfl,d3⟩) h3 q3
      · refine gives_ite (fun _ => gives_raise) fun _ => ?_
        refine gives_next h3 (P := fun _ => True) ((gives_coin h3).mono ?_ fun _ h => h) ?_
        · rintro a u ⟨d,e,k⟩; exact ⟨d,e,trivial,k⟩
        rintro sample -
        refine gives_ite (fun _ => gives_raise) fun size => ?_
        have size : sample.length = 2192 := by simpa using size
        have idle : s.dev.outstanding = 0 := by simpa [d2,d1] using idle
        have e1 : List.map (fun index => slice sample (index * 1088) ((index + 1) * 1088))
            (List.range' 1 (2 - 1)) = [slice sample 1088 2176] := rfl
        have e2 : List.map (fun index => slice sample (2 * 1088 + index * 16) (2 * 1088 + (index + 1) * 16))
            (List.range (2 - 1)) = [slice sample 2176 2192] := rfl
        rw [e1,e2]
        refine gives_next h3 (P := fun x => x = xorBytes (slice sample 0 1088) (slice sample 1088 2176)) ?_ ?_
        · refine gives_next h3 (P := fun x => x = xorBytes (slice sample 0 1088) (slice sample 1088 2176))
            ((gives_xor h3 _ _).mono ?_ fun _ h => h) ?_
          · rintro a u ⟨d,e,k⟩; exact ⟨d,e,k.2⟩
          · rintro _ rfl; exact gives_pure h3 ⟨rfl,rfl⟩
        rintro _ rfl
        refine gives_next h3 (gives_roundTag h3 _ _) ?_
        rintro _ rfl
        refine gives_next h3 (P := fun x => x = xorBytes (C.roundTag (v3.handle r).roundKey pad
          (slice sample 0 1088)) (slice sample 2176 2192)) ?_ ?_
        · refine gives_next h3 (P := fun x => x = xorBytes (C.roundTag (v3.handle r).roundKey pad
            (slice sample 0 1088)) (slice sample 2176 2192)) ((gives_xor h3 _ _).mono ?_ fun _ h => h) ?_
          · rintro a u ⟨d,e,k⟩; exact ⟨d,e,k.2⟩
          · rintro _ rfl; exact gives_pure h3 ⟨rfl,rfl⟩
        rintro _ rfl
        refine gives_next h3 (P := fun m => m = Spec.cut (slice sample 0 1088))
          ((gives_fromRaw h3 _).mono ?_ fun _ h => h) ?_
        · rintro a u ⟨d,e,k⟩; exact ⟨d,e,k.2⟩
        rintro _ rfl
        have key : (v3.handle r).roundKey = s.dev.roundKey := by rw [q3,q2,q1,co.roundKey]
        rw [key]
        refine gives_then (P := fun _ d => d = Spec.start C s.dev i pad sample) ?_ ?_
        · refine gives_ite (fun low => ?_) fun high => ?_
          · have low : i < 12 := by simpa using low
            refine gives_then (gives_addRecovery h3 i _ _) ?_
            rintro _ v4 s4 ⟨_,d4⟩ h4 _
            refine gives_pure h4 ?_
            rw [d4,d3,d2,d1]
            simp only [Spec.start,low,ite_true]
            rfl
          · have high : ¬ i < 12 := by simpa using high
            refine gives_pure h3 ?_
            rw [d3,d2,d1]
            simp only [Spec.start,high,ite_false]
        · rintro _ v4 s4 d4 h4 _
          exact gives_pure h4 (.inr ⟨pad,sample,rfl,cap,idle,size,rfl,d4⟩)
      · exact gives_ite (fun _ => gives_raise) fun c => absurd (by decide) c
  · rintro o d p t ht
    have td := device_at ht
    subst td
    rcases p with ⟨rfl,rfl⟩|⟨pad,sample,hm,cap,idle,size,rfl,rfl⟩
    · refine ⟨st,moved_still C h fr,fun v _ rp => sat_pure _ ⟨Safe.self rp,fun fs e => by cases e⟩⟩
    · have al' : r.role = .alice := by rw [hr]; rfl
      have dv : st.dev st.alice = some s.dev := by rw [← hr,h.dev,hs]; rfl
      have empty := h.idle hs al' idle
      have own0 := h.own r s hs
      let f := Spec.frames C s.dev.roundKey pad i sample
      let st' : State := {st.withDev st.alice (Spec.start C s.dev i pad sample) with
        sent := put st.sent st.alice (some (i,Spec.cut (slice sample 0 1088))),
        box := some (.frames [f.1,f.2])}
      have sent_ : st'.sent r = some (i,Spec.cut (slice sample 0 1088)) := by
        simp [st',hr]
      refine ⟨st',⟨Reach.one (.start on dv (co.usable ha hl hc) ran.1 ran.2 hm cap idle size
        (facts s hs).1 (facts s hs).2.1 (facts s hs).2.2),
        by simp [st',State.withDev,hr],rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩,?_⟩
      · intro q ne
        simp only [st']
        exact put_other _ _ _ _ (hr ▸ ne)
      · refine ⟨own0.role,fun _ x hx => ?_,own0.place,own0.successor⟩
        simp only [Spec.start,empty] at hx
        by_cases low : i < 12
        · simp only [low,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hx
          subst hx
          refine ⟨?_,ran.1,low,rfl⟩
          rw [sent_]
          exact congrArg (fun m => some (i,Spec.cut m)) (frames_raw C _ pad i sample size).symm
        · simp [low] at hx
      · intro _
        exact ⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,co.sessionCap,co.closed,
          co.locked,co.abandoned⟩
      · intro _ _ x hx
        rw [none_] at hx; cases hx
      · exact fun p => h.aim r s p hs
      · intro v af rp
        refine sat_bind (sat_setAttr _ _ (sat_pure _ ?_))
        suffices d : Done C st w (.frames [f.1,f.2]) _ from
          ⟨d.elim fun x k => ⟨x,k.1,k.2.1⟩,fun fs e => by cases e; exact d⟩
        have pe : (v.handle r).pending = [] := by
          obtain ⟨m,e⟩ := af.handle; rw [e]; simpa using none_
        refine ⟨st',Reach.one (.start on dv (co.usable ha hl hc) ran.1 ran.2 hm cap idle size
        (facts s hs).1 (facts s hs).2.1 (facts s hs).2.2),?_,rfl,
          af.out.trans ⟨rfl,rfl,rfl,fun q => ?_⟩⟩
        · refine rp.pending r _ fun _ x hx => ?_
          rw [pe] at hx
          simp only [dictSet,List.filter_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
          rw [hx]; exact sent_
        · by_cases k : q = r
          · subst k; simp
          · simp only [put_other _ _ _ _ k]

theorem sat_raised {α : Type} {Q : α → World → Prop} {E : World → Prop} (h : E w) :
    Sat (raise : M α) w Q E := sat_raise h

/-- Same contents give the same device facts. -/
theorem Same.contents {v : World} (h : Same w v) {t : Store} (ht : v.store r = some t) :
    ∃ s, w.store r = some s ∧ t.dev = s.dev := by
  have := h.store r
  rw [ht] at this
  cases hv : w.store r with
  | none => simp [hv] at this
  | some s =>
    simp only [hv,Option.map_some,Option.some.injEq,Prod.mk.injEq] at this
    exact ⟨s,rfl,this.2⟩

theorem core_start (h : Rep w st) (on : st.off = false) (hr : r = st.alice)
    (kn : (w.handle r).identity ≠ 0) :
    Sat (Core.start C r) w (fun fs v => Done C st w (.frames fs) v) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.start
  refine sat_bind (sat_side _ (fun ro => ?_) E)
  refine sat_bind (sat_live (fun _ _ hc => ?_) E)
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise E) fun pe => ?_))
  have pe : (w.handle r).pending = [] := by simpa using pe
  refine sat_bind (status_sat h fun i v s fr sm rp re => ?_)
  have E1 := Safe.self (C := C) rp
  refine sat_ite (fun _ => sat_raise E1) fun c1 => sat_ite (fun _ => sat_raise E1) fun c2 => ?_
  refine sat_ite (fun _ => sat_raise E1) fun _ => sat_ite (fun _ => sat_raise E1) fun c3 => ?_
  have idle : s.dev.outstanding = 0 := by
    rw [re.outstanding,spotOf] at c1
    by_cases z : s.dev.outstanding = 0
    · exact z
    · simp [z] at c1
  have kept := re.kept ro (by simpa using c2) pe idle hc
  have budget : s.dev.answers < s.dev.answerCap := by
    rw [re.answers] at c3; simp at c3; omega
  unfold Endpoint.nextParent
  refine sat_bind (sat_query rp (by locally) (fun a d => a = Spec.first d) ?_ ?_)
  · intro t ft
    exact ask_at _ ft.here ⟨rfl,rfl⟩ trivial
  intro a u t ft su ru ha
  have E2 := Safe.self (C := C) ru
  cases a with
  | none => exact sat_raise E2
  | some i =>
    have sw := sm.trans su
    have kn' : (u.handle r).identity ≠ 0 := by rw [(sw.out).identity]; exact kn
    have pe' : (u.handle r).pending = [] := by
      rw [same_attr sw Handle.pending (fun _ _ => rfl)]; exact pe
    refine sat_bind ((start_sat ru on hr kn' pe' i ?_).mono ?_ fun _ h => h)
    · intro x hx
      obtain ⟨y,hy,ey⟩ := su.contents hx
      cases ft.here.symm.trans hy
      obtain ⟨z,hz,ez⟩ := sm.contents ft.here
      cases fr.here.symm.trans hz
      rw [ey]
      refine ⟨ha.symm,?_,?_⟩ <;> rw [ez] <;> assumption
    · intro f x k
      refine sat_need _ ?_ ?_
      · intro fs e
        obtain ⟨s',a,b,c,d⟩ := k.2 fs e
        exact ⟨s',a,b,c,sw.out.trans d⟩
      · exact k.1

-- Bob
theorem gives_verify {s : Store} (hs : w.store r = some s) (row : Option Bytes) (raw claimed : Bytes) :
    Gives (Endpoint.verify C r row raw claimed) w r s fun b d =>
      (b = match row with
        | none => false
        | some pad => decide (C.roundTag (w.handle r).roundKey pad raw = claimed)) ∧ d = s.dev := by
  unfold Endpoint.verify
  cases row with
  | none => exact gives_pure hs ⟨rfl,rfl⟩
  | some pad =>
    refine gives_next hs (gives_roundTag hs _ _) ?_
    rintro _ rfl
    exact gives_pure hs ⟨rfl,rfl⟩

theorem Local.verify (C : Crypto) (r : Ref) (row : Option Bytes) (raw claimed : Bytes) :
    Local r (Endpoint.verify C r row raw claimed) := by
  unfold Endpoint.verify
  cases row
  · exact Local.pure _ _
  · exact Local.bind (Local.bind (Local.attr _ _ _) fun _ => Local.ite (Local.pure _ _) (Local.raise _))
      fun _ => Local.pure _ _

/-- The whole decision about a set inside Bob's transaction. -/
theorem gives_receive {s : Store} (hs : w.store r = some s) (i : Nat)
    (key : (w.handle r).roundKey = s.dev.roundKey) (x y claimed : Bytes) (n m : Nat) :
    Gives (Endpoint.streamReceive C r i [(n,x),(m,y)] claimed) w r s fun o d =>
      s.dev.checks < s.dev.checkCap ∧
      o = (Spec.receive C s.dev i (xorBytes x y) claimed).1 ∧
      d = (Spec.receive C s.dev i (xorBytes x y) claimed).2 ∧
      (o ≠ none → Spec.New {s.dev with masks := Sql.without s.dev.masks i} i) := by
  unfold Endpoint.streamReceive
  refine gives_next hs (gives_ask hs _) ?_
  rintro _ rfl
  refine gives_next hs (gives_ask hs _) ?_
  rintro _ rfl
  dsimp only
  have first := receive_rule s.dev.floor (s.dev.checkCap - s.dev.checks) i true true
  simp only [Bool.toNat_true,ite_true] at first
  rw [first]
  by_cases z : s.dev.checkCap - s.dev.checks = 0
  · simp only [z,ite_true,ne_eq,decide_true]
    exact gives_raise
  have budget : s.dev.checks < s.dev.checkCap := by omega
  simp only [z,ite_false]
  refine gives_ite (fun c => absurd c (by split <;> simp)) fun _ => ?_
  refine gives_then (gives_setDev hs _) ?_
  rintro _ v1 s1 d1 h1 q1
  by_cases old : i ≤ s.dev.floor
  · simp only [old,true_or,ite_true,decide_true]
    refine gives_pure h1 ⟨budget,?_,?_,by simp⟩ <;> simp [Spec.receive,old,d1]
  simp only [old,false_or,Bool.true_eq_false,ite_false]
  refine gives_ite (fun c => absurd c (by decide)) fun _ => ?_
  refine gives_next h1 (gives_ask h1 _) ?_
  rintro _ rfl
  refine gives_next h1 (P := fun a => a = xorBytes x y) ((gives_xor h1 _ _).mono ?_ fun _ h => h) ?_
  · rintro a u ⟨d,e,k⟩; exact ⟨d,e,k.2⟩
  rintro _ rfl
  refine gives_next h1 (gives_verify h1 _ _ _) ?_
  rintro valid hv
  have key1 : (v1.handle r).roundKey = s.dev.roundKey := by rw [q1,key]
  have m1 : s1.dev.masks = s.dev.masks := by rw [d1]
  rw [key1,m1] at hv
  rw [m1,receive_rule]
  simp only [z,ite_false,old,false_or]
  cases hm : Sql.value s.dev.masks i with
  | none =>
    simp only [hm] at hv
    subst hv
    simp only [Option.isSome_none,ite_true]
    refine gives_next h1 (P := fun _ => True) (gives_ite (fun c => absurd c (by decide)) fun _ =>
      gives_pure h1 ⟨trivial,rfl⟩) ?_
    rintro _ -
    refine gives_ite (fun _ => gives_pure h1 ⟨budget,?_,?_,by simp⟩) fun c => absurd (by decide) c
    all_goals simp [Spec.receive,old,hm,d1]
  | some pad =>
    simp only [hm] at hv
    simp only [Option.isSome_some,Bool.true_eq_false,ite_false]
    have spent : Gives (do let _ ← Endpoint.takeMask r i; pure ()) v1 r s1 fun _ d =>
        d = {s1.dev with masks := Sql.without s.dev.masks i} := by
      refine gives_then (gives_takeMask h1 i) ?_
      rintro _ v t ⟨_,e⟩ ht _
      rw [m1,hm] at e
      exact gives_pure ht e
    by_cases ok : C.roundTag s.dev.roundKey pad (xorBytes x y) = claimed
    · have : valid = true := by rw [hv]; simpa using ok
      subst this
      simp only [ite_true]
      refine gives_then (gives_ite (fun _ => spent) fun c => absurd (by decide) c) ?_
      rintro _ v2 s2 d2 h2 q2
      refine gives_ite (fun c => absurd c (by decide)) fun _ => ?_
      refine gives_next h2 (P := fun a => a = Spec.cut (xorBytes x y))
        ((gives_fromRaw h2 _).mono ?_ fun _ h => h) ?_
      · rintro a u ⟨d,e,k⟩; exact ⟨d,e,k.2⟩
      rintro _ rfl
      refine gives_then (gives_grant h2 i _) ?_
      rintro _ v3 s3 ⟨lo,hi,new,d3⟩ h3 q3
      refine gives_then (gives_setDev h3 _) ?_
      rintro _ v4 s4 d4 h4 q4
      refine gives_next h4 (P := fun a => a = word i ++ (Spec.cut (xorBytes x y)).ack) ?_ ?_
      · refine gives_next h4 (gives_wireId h4 i) ?_
        rintro _ rfl
        exact gives_pure h4 ⟨rfl,rfl⟩
      rintro _ rfl
      have new' : Spec.New {s.dev with masks := Sql.without s.dev.masks i} i := by
        rw [d2,d1] at new; exact new
      refine gives_then (P := fun _ d => d = (Spec.receive C s.dev i (xorBytes x y) claimed).2) ?_ ?_
      · refine gives_ite (fun low => ?_) fun high => ?_
        · have low : i < 12 := by simpa using low
          refine gives_then (gives_addRecovery h4 i _ _) ?_
          rintro _ v5 s5 ⟨_,d5⟩ h5 _
          refine gives_pure h5 ?_
          rw [d5,d4,d3,d2,d1]
          simp [Spec.receive,old,hm,ok,low,Spec.grant]
        · have high : ¬ i < 12 := by simpa using high
          refine gives_pure h4 ?_
          rw [d4,d3,d2,d1]
          simp [Spec.receive,old,hm,ok,high,Spec.grant]
      · rintro _ v5 s5 d5 h5 _
        refine gives_pure h5 ⟨budget,?_,d5,fun _ => new'⟩
        simp [Spec.receive,old,hm,ok]
    · have : valid = false := by rw [hv]; simpa using ok
      subst this
      simp only [Bool.false_eq_true,ite_false]
      refine gives_then (gives_ite (fun _ => spent) fun c => absurd (by decide) c) ?_
      rintro _ v2 s2 d2 h2 q2
      refine gives_ite (fun _ => gives_pure h2 ⟨budget,?_,?_,by simp⟩) fun c => absurd (by decide) c
      · simp [Spec.receive,old,hm,ok]
      · rw [d2,d1]; simp [Spec.receive,old,hm,ok]

theorem stateOf_open {h : Handle} {d : Device} (k : stateOf h d = .open) :
    h.abandoned = false ∧ h.closed = false ∧ h.locked = false ∧ d.phase ≠ 2 ∧ d.phase ≠ 1 ∧
      h.pending = [] ∧ d.outstanding = 0 := by
  unfold stateOf at k
  repeat' split at k
  all_goals simp_all

theorem sat_active (h : Rep w st) (bob : (w.handle r).role = .bob) {Q : Unit → World → Prop}
    (k : ∀ v s, Fresh w r s → Same w v → Rep v st → stateOf (w.handle r) s.dev = .open → Q () v) :
    Sat (Core.active r) w Q (Safe C st) := by
  unfold Core.active
  refine sat_bind (sat_attr _ _ ?_)
  refine sat_bind (sat_ite (fun _ => ?_) fun c => absurd (by simp [bob]) c)
  refine sat_bind (status_sat h fun i v s fr sm rp re => ?_)
  refine sat_pure _ (sat_ite (fun _ => sat_raise (Safe.self rp)) fun c => sat_pure _ ?_)
  exact k v s fr sm rp (by rw [← re.state]; simpa using c)

theorem xor_zero (x : Bytes) (n : Nat) (h : x.length = n) :
    xorBytes (List.replicate n (0 : UInt8)) x = x := by
  subst h
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.length_cons,List.replicate_succ,xorBytes,List.zipWith_cons_cons,UInt8.zero_xor]
    exact congrArg _ ih

theorem sat_parse {x : Bytes} {n : Nat} {Q : Nat × Bytes → World → Prop} {E : World → Prop}
    (k : x.length = 4 + n → Q (number (slice x 0 4),x.drop 4) w) (e : E w) :
    Sat (parseFrame x n) w Q E := by
  unfold parseFrame
  refine sat_ite (fun _ => sat_raise e) fun c => ?_
  exact sat_ite (fun _ => sat_raise e) fun _ => sat_pure _ (k (by simpa using c))

theorem round_sat (h : Rep w st) (on : st.off = false) (hr : r = st.bob)
    (kn : (w.handle r).identity ≠ 0) (x y : Bytes) :
    Sat (Endpoint.receiveRound C r [x,y]) w (fun o v => Done C st w (.reply o) v) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Endpoint.receiveRound
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise E) fun ro => ?_))
  refine sat_bind (sat_live (fun ha hl hc => ?_) E)
  refine sat_ite (fun _ => sat_raise E) fun _ => ?_
  dsimp only
  refine sat_bind (sat_mayRefuse ?_ E)
  unfold mapEach mapEach mapEach
  refine sat_bind (sat_bind (sat_parse (fun lx => ?_) E))
  refine sat_bind (sat_bind (sat_parse (fun ly => ?_) E))
  refine sat_bind (sat_pure _ (sat_pure _ (sat_pure _ ?_)))
  have tx : (List.drop 1088 (List.drop 4 x)).length = 16 := by simp [lx]
  have ty : (List.drop 1088 (List.drop 4 y)).length = 16 := by simp [ly]
  refine sat_bind (Sat.mono (P := fun c v => c = xorBytes (x.drop 1092) (y.drop 1092) ∧ v = w)
    (F := Safe C st) ?_ ?_ fun _ h => h)
  · unfold each each each
    refine sat_bind (sat_xorB _ _ (fun _ => ?_) E)
    refine sat_bind (sat_xorB _ _ (fun _ => ?_) E)
    refine sat_pure _ ⟨?_,rfl⟩
    rw [xor_zero _ _ tx,List.drop_drop,List.drop_drop]
  rintro claimed v ⟨rfl,ev⟩
  have ev := ev.symm
  subst ev
  unfold children
  refine sat_bind (sat_ite (fun _ => sat_raise E) fun ran => sat_pure _ ?_)
  refine sat_ite (fun _ => sat_raise E) fun same => ?_
  simp only [List.map_cons,List.map_nil,List.getD_cons_zero] at ran same ⊢
  have ran : 8 ≤ number (slice x 0 4) ∧ number (slice x 0 4) < parentLimit := by simpa using ran
  have nm : number (slice y 0 4) = number (slice x 0 4) := by simpa using same
  have cutx (z : Bytes) : slice (List.drop 4 z) 0 1088 = slice z 4 1092 := rfl
  rw [cutx,cutx]
  have lv := fun a b c => Local.verify C r a b c
  refine sat_move h (by locally; exact lv _ _ _) fun s fr => ?_
  have hs := fr.here
  have co := h.cached r s kn fr
  refine Gives.run (r := r) (s := s) (P := fun o d => s.dev.phase = 0 ∧
      s.dev.checks < s.dev.checkCap ∧
      o = (Spec.receive C s.dev (number (slice x 0 4)) (xorBytes (slice x 4 1092) (slice y 4 1092))
        (xorBytes (x.drop 1092) (y.drop 1092))).1 ∧
      d = (Spec.receive C s.dev (number (slice x 0 4)) (xorBytes (slice x 4 1092) (slice y 4 1092))
        (xorBytes (x.drop 1092) (y.drop 1092))).2 ∧
      (o ≠ none → Spec.New {s.dev with masks := Sql.without s.dev.masks (number (slice x 0 4))}
        (number (slice x 0 4)))) ?_ ?_
  · refine gives_next hs (gives_ask hs _) ?_
    rintro _ rfl
    refine gives_ite (fun _ => gives_raise) fun ph => ?_
    refine gives_weaken (gives_receive hs _ co.roundKey _ _ _ _ _) ?_
    rintro a d ⟨k1,k2,k3,k4⟩
    exact ⟨by simpa using ph,k1,k2,k3,k4⟩
  rintro o d ⟨ph,budget,eo,ed,new⟩ t ht
  have td := device_at ht
  subst td
  have bo : r.role = .bob := by rw [hr]; rfl
  have dv : st.dev st.bob = some s.dev := by rw [← hr,h.dev,hs]; rfl
  have own0 := h.own r s hs
  have jo : Spec.join x y = some (number (slice x 0 4),xorBytes (slice x 4 1092) (slice y 4 1092),
      xorBytes (x.drop 1092) (y.drop 1092)) := by
    simp [Spec.join,lx,ly,nm]
  rw [eo] at new
  have step := Step.receive (C := C) jo on dv (co.usable ha hl hc) ph ran.1 ran.2 budget new
  have keeps : d.record = s.dev.record ∧ Coherent (w.handle r) s.role d := by
    rw [ed]
    unfold Spec.receive
    dsimp only
    split
    · exact ⟨rfl,⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,co.sessionCap,co.closed,
        co.locked,co.abandoned⟩⟩
    · split
      · exact ⟨rfl,⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,co.sessionCap,
          co.closed,co.locked,co.abandoned⟩⟩
      · split <;> exact ⟨rfl,⟨co.role,co.label,co.depth,co.roundKey,co.dataKey,co.startCap,
          co.sessionCap,co.closed,co.locked,co.abandoned⟩⟩
  refine ⟨_,⟨Reach.one step,?_,rfl,rfl,rfl,rfl,fun _ _ => rfl,?_,fun _ => keeps.2,?_,
    fun p => h.aim r s p hs⟩,?_⟩
  · rw [ed]; simp [State.withDev,hr]
  · refine ⟨own0.role,fun al => ?_,fun k hk => own0.place k (keeps.1 ▸ hk),
      fun k t hk => own0.successor k t (keeps.1 ▸ hk)⟩
    rw [bo] at al; cases al
  · intro al; rw [bo] at al; cases al
  · intro v af rp
    exact ⟨_,Reach.one step,rp,by rw [eo],af.out⟩

theorem core_receive (h : Rep w st) (on : st.off = false) (hr : r = st.bob)
    (kn : (w.handle r).identity ≠ 0) (routes : Loose (List (Loose Bytes))) :
    Sat (Core.receive C r routes) w (fun o v => Done C st w (.reply o) v) (Safe C st) := by
  have E := Safe.self (C := C) h
  unfold Core.receive
  refine sat_bind (sat_side _ (fun ro => ?_) E)
  refine sat_bind ?_
  unfold twoFrames
  split
  · refine sat_pure _ (sat_bind (sat_active h ro fun v s fr sm rp op => ?_))
    have kn' : (v.handle r).identity ≠ 0 := by rw [sm.out.identity]; exact kn
    refine (round_sat rp on hr kn' _ _).mono ?_ fun _ h => h
    rintro o u ⟨s',a,b,c,d⟩
    exact ⟨s',a,b,c,sm.out.trans d⟩
  · exact sat_raise E

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
