import HostLogic

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Pure functions for the device operations, with actual bytes, and equality of
the translated transaction bodies with them. The functions are total on the
admissible inputs written as hypotheses. Nothing is said about probabilities.
-/

namespace Spec

/-- The round value cut into block, answer and two child masks. -/
def cut (raw : Bytes) : Material :=
  ⟨slice raw 0 1040,slice raw 1040 1056,slice raw 1056 1072,raw.drop 1072⟩

/-- The three rows of a confirmed round are new. -/
def New (d : Device) (i : Nat) : Prop :=
  2*i ∉ Sql.names d.masks ∧ 2*i+1 ∉ Sql.names d.masks ∧ i ∉ Sql.names d.chunks

def grant (d : Device) (i : Nat) (m : Material) : Device :=
  {d with masks := (2*i,m.first)::(2*i+1,m.second)::d.masks, chunks := (i,m.chunk)::d.chunks}

/-- Two frames of one attempt: the round value and its tag are split by fresh shares. -/
def frames (C : Crypto) (key pad : Bytes) (i : Nat) (sample : Bytes) : Bytes × Bytes :=
  let raw := slice sample 0 1088
  let share := slice sample 1088 2176
  let part := slice sample 2176 2192
  (word i ++ share ++ part, word i ++ xorBytes raw share ++ xorBytes (C.roundTag key pad raw) part)

/-- Alice spends the mask i and one start, whatever happens to the frames later. -/
def start (C : Crypto) (d : Device) (i : Nat) (pad sample : Bytes) : Device :=
  let f := frames C d.roundKey pad i sample
  {d with masks := Sql.without d.masks i, starts := d.starts + 1, outstanding := i,
          recovery := if i < 12 then (i,f.1,f.2)::d.recovery else d.recovery}

/-- Bob's decision about one complete set: a spent or fenced name and a missing
mask cost a check, a wrong tag costs the mask too, a right one grants. -/
def receive (C : Crypto) (d : Device) (i : Nat) (raw claimed : Bytes) : Option Bytes × Device :=
  let charged := {d with checks := d.checks + 1}
  if i ≤ d.floor then (none,charged) else
  match Sql.value d.masks i with
  | none => (none,charged)
  | some pad =>
    let spent := {charged with masks := Sql.without d.masks i}
    if C.roundTag d.roundKey pad raw = claimed then
      let ack := word i ++ (cut raw).ack
      (some ack,{grant spent i (cut raw) with
        floor := i, recovery := if i < 12 then (i,ack,[])::d.recovery else d.recovery})
    else (none,spent)

/-- Alice's single comparison for a live send. Without one the answer only costs budget. -/
def finish (d : Device) (live : Option Material) (i : Nat) (echo : Bytes) : Bool × Device :=
  let charged := {d with answers := d.answers + 1}
  match live with
  | none => (false,charged)
  | some m =>
    let used := {charged with recovery := if i < 12 then dictPop d.recovery i else d.recovery}
    if echo = m.ack then (true,{grant used i m with outstanding := 0}) else (false,used)

/-- The blocks leave the store in the transaction that hands them out. -/
def take (d : Device) (ns : List Nat) : Device :=
  {d with chunks := d.chunks.filter fun x => x.1 ∉ ns, released := d.released + 32*ns.length}

/-- The keys of the named blocks. Every block is present with 1040 bytes. -/
def Keys (d : Device) (ns : List Nat) (keys : List Bytes) : Prop :=
  ∃ blocks : List Bytes, ns.map (Sql.value d.chunks) = blocks.map some ∧
    (∀ b ∈ blocks, b.length = 1040) ∧ keys = blocks.flatMap pieces

end Spec

-- Tables
theorem value_without {t : Table} {a b : Nat} {v : Bytes} (h : Sql.value (Sql.without t a) b = some v) :
    b ≠ a ∧ Sql.value t b = some v := by
  unfold Sql.value Sql.without dictGet dictPop at *
  induction t with
  | nil => simp at h
  | cons x t ih =>
    by_cases e : x.1 = a
    · simp only [e,List.filter_cons,ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false] at h
      obtain ⟨n,k⟩ := ih h
      exact ⟨n,by simp [e,Ne.symm n,k]⟩
    · simp only [List.filter_cons,ne_eq,e,not_false_eq_true,decide_true,ite_true] at h
      by_cases f : x.1 = b
      · simp only [f,List.find?_cons,decide_true,Option.map_some,Option.some.injEq] at h ⊢
        exact ⟨fun k => e (f.trans k),h⟩
      · simp only [List.find?_cons,f,decide_false] at h ⊢
        exact ih h

theorem filter_without (t : Table) (a : Nat) (ns : List Nat) :
    (Sql.without t a).filter (fun x => x.1 ∉ ns) = t.filter fun x => x.1 ∉ a :: ns := by
  unfold Sql.without dictPop
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases h : x.1 = a <;> simp [h]

theorem not_names {t : Table} {i : Nat} {x : Bytes} {u : Table}
    (h : Sql.insertRow t i x = some u) : i ∉ Sql.names t ∧ u = (i,x)::t := by
  unfold Sql.insertRow at h
  split at h
  · cases h
  · exact ⟨by assumption,(Option.some.inj h).symm⟩

-- Decisions
theorem receive_rule (floor left i : Nat) (m t : Bool) :
    rule Dispatch.receiveDecisionTree floor left i m.toNat t.toNat =
      if left = 0 then 0 else if i ≤ floor ∨ m = false then 1 else if t then 3 else 2 :=
  Dispatch.action_cases ⟨floor,left⟩ i m t

theorem answer_rule (left : Nat) (live ok : Bool) :
    rule Dispatch.answerDecisionTree left live.toNat ok.toNat 0 0 =
      if left = 0 then 0 else if live then (if ok then 3 else 2) else 1 := by
  unfold rule
  rw [Dispatch.compile_correct]
  by_cases h : left = 0
  · simp [h,Dispatch.answerDecisionTree,Dispatch.run,Dispatch.Term.read]
  · cases live <;> cases ok <;>
      simp [h,Nat.pos_of_ne_zero h,Dispatch.answerDecisionTree,Dispatch.run,Dispatch.Term.read]

theorem fence_rule (a b : Nat) : rule Dispatch.fenceDecisionTree a b 0 0 0 = max a b :=
  Dispatch.fence_max a b

variable {w : World} {r : Ref} {s : Store}

/-- The world after a statement on the open store r. -/
def World.device (w : World) (r : Ref) (s : Store) (d : Device) : World :=
  {w with store := put w.store r (some {s with dev := d})}

@[simp] theorem device_store (d : Device) : (w.device r s d).store r = some {s with dev := d} := by
  simp [World.device]
@[simp] theorem device_handle (d : Device) : (w.device r s d).handle = w.handle := rfl
@[simp] theorem device_again (d e : Device) (s' : Store) (h : s' = {s with dev := d}) :
    (w.device r s d).device r s' e = w.device r s e := by
  subst h; simp [World.device]
theorem device_self (h : w.store r = some s) : w.device r s s.dev = w := by
  simp [World.device,← h]

/-- A statement body run on the store s gives one of the listed devices. -/
def Gives {α : Type} (m : M α) (w : World) (r : Ref) (s : Store) (P : α → Device → Prop) : Prop :=
  Sat m w (fun a v => ∃ d, v = w.device r s d ∧ P a d) Any

variable {α β : Type}

theorem Gives.run {m : M α} {P : α → Device → Prop} {Q : α → World → Prop} (h : Gives m w r s P)
    (k : ∀ a d, P a d → Q a (w.device r s d)) : Sat m w Q Any :=
  h.mono (by rintro a v ⟨d,rfl,p⟩; exact k a d p) fun _ _ => trivial

theorem gives_bind {m : M β} {f : β → M α} {P : β → Device → Prop} {Q : α → Device → Prop}
    (h : Gives m w r s P)
    (k : ∀ b d, P b d → Gives (f b) (w.device r s d) r {s with dev := d} Q) :
    Gives (m >>= f) w r s Q := by
  refine sat_bind (h.run fun b d p => (k b d p).mono ?_ fun _ h => h)
  rintro a v ⟨e,rfl,q⟩
  exact ⟨e,by simp,q⟩

theorem gives_pure {a : α} {P : α → Device → Prop} (h : w.store r = some s) (p : P a s.dev) :
    Gives (pure a) w r s P := sat_pure _ ⟨s.dev,(device_self h).symm,p⟩
theorem gives_raise {P : α → Device → Prop} : Gives (raise : M α) w r s P := sat_raise trivial

theorem gives_ite {c : Prop} [Decidable c] {m n : M α} {P : α → Device → Prop}
    (t : c → Gives m w r s P) (f : ¬c → Gives n w r s P) : Gives (if c then m else n) w r s P :=
  sat_ite t f

/-- Operations that leave the files alone. -/
theorem gives_read {m : M α} {P : α → Device → Prop} (h : w.store r = some s)
    (k : Sat m w (fun a v => v = w ∧ P a s.dev) Any) : Gives m w r s P :=
  k.mono (by rintro a v ⟨rfl,p⟩; exact ⟨s.dev,(device_self h).symm,p⟩) fun _ h => h

theorem gives_ask {β : Type} (h : w.store r = some s) (f : Device → β) :
    Gives (Sql.ask r f) w r s fun b d => b = f s.dev ∧ d = s.dev := by
  refine gives_read h (sat_ask _ _ (fun t ht => ⟨rfl,?_,rfl⟩) trivial)
  cases h.symm.trans ht; rfl

theorem gives_attr {β : Type} (h : w.store r = some s) (q : Ref) (f : Handle → β) :
    Gives (attr q f) w r s fun b d => b = f (w.handle q) ∧ d = s.dev :=
  gives_read h (sat_attr _ _ ⟨rfl,rfl,rfl⟩)

theorem gives_setDev (h : w.store r = some s) (f : Device → Device) :
    Gives (Sql.setDev r f) w r s fun _ d => d = f s.dev := by
  refine sat_setDev _ _ (fun t ht => ?_) trivial
  cases h.symm.trans ht
  exact ⟨_,rfl,rfl⟩

theorem gives_guarded (h : w.store r = some s) (p : Device → Bool) (f : Device → Device) :
    Gives (Sql.guarded r p f) w r s fun n d =>
      (n = 1 ∧ p s.dev = true ∧ d = f s.dev) ∨ (n = 0 ∧ d = s.dev) := by
  refine sat_guarded _ _ _ (fun t ht hp => ?_) (fun t ht hp => ?_) trivial
  all_goals cases h.symm.trans ht
  · exact ⟨_,rfl,.inl ⟨rfl,hp,rfl⟩⟩
  · exact ⟨s.dev,rfl,.inr ⟨rfl,rfl⟩⟩

theorem gives_coin (h : w.store r = some s) : Gives coin w r s fun _ d => d = s.dev :=
  gives_read h (sat_coin (fun _ => ⟨rfl,rfl⟩) trivial)

theorem gives_xor (h : w.store r = some s) (x y : Bytes) :
    Gives (xorB x y) w r s fun z d => x.length = y.length ∧ z = xorBytes x y ∧ d = s.dev :=
  gives_read h (sat_xorB _ _ (fun k => ⟨rfl,k,rfl,rfl⟩) trivial)

theorem gives_need (h : w.store r = some s) (x : Option β) :
    Gives (need x) w r s fun b d => x = some b ∧ d = s.dev :=
  gives_read h (sat_need _ (fun _ k => ⟨rfl,k,rfl⟩) trivial)

theorem gives_fromRaw (h : w.store r = some s) (raw : Bytes) :
    Gives (fromRaw raw 1024 16) w r s fun m d => raw.length = 1088 ∧ m = Spec.cut raw ∧ d = s.dev := by
  unfold fromRaw
  refine gives_ite (fun _ => gives_raise) fun k => gives_pure h ⟨?_,rfl,rfl⟩
  simpa using k

theorem gives_wireId (h : w.store r = some s) (i : Nat) :
    Gives (wireId i) w r s fun x d => x = word i ∧ d = s.dev := by
  unfold wireId
  exact gives_ite (fun _ => gives_raise) fun _ => gives_pure h ⟨rfl,rfl⟩

theorem gives_children (h : w.store r = some s) (i : Nat) :
    Gives (children i) w r s fun x d => 8 ≤ i ∧ i < parentLimit ∧ x = (2*i,2*i+1) ∧ d = s.dev := by
  unfold children
  refine gives_ite (fun _ => gives_raise) fun k => gives_pure h ?_
  simp at k
  exact ⟨k.1,k.2,rfl,rfl⟩

theorem gives_takeMask (h : w.store r = some s) (i : Nat) :
    Gives (Endpoint.takeMask r i) w r s fun x d => x = Sql.value s.dev.masks i ∧
      d = match Sql.value s.dev.masks i with
        | some _ => {s.dev with masks := Sql.without s.dev.masks i}
        | none => s.dev := by
  unfold Endpoint.takeMask Sql.mask
  refine gives_bind (gives_ask h _) ?_
  rintro _ _ ⟨rfl,rfl⟩
  rw [device_self h]
  cases Sql.value s.dev.masks i with
  | none => exact gives_pure h ⟨rfl,rfl⟩
  | some v =>
    refine gives_bind (gives_setDev h _) ?_
    rintro _ _ rfl
    exact gives_pure (by simp) ⟨rfl,rfl⟩

theorem gives_grant (h : w.store r = some s) (i : Nat) (m : Material) :
    Gives (Endpoint.grant r i m) w r s fun _ d =>
      8 ≤ i ∧ i < parentLimit ∧ Spec.New s.dev i ∧ d = Spec.grant s.dev i m := by
  unfold Endpoint.grant
  refine gives_bind (gives_children h i) ?_
  rintro _ _ ⟨lo,hi,rfl,rfl⟩
  rw [device_self h]
  dsimp only
  refine gives_bind (P := fun _ d => 2*i ∉ Sql.names s.dev.masks ∧ 2*i+1 ∉ Sql.names s.dev.masks ∧
    d = {s.dev with masks := (2*i,m.first)::(2*i+1,m.second)::s.dev.masks}) ?_ ?_
  · unfold Sql.addMasks Sql.addMasks Sql.addMasks
    refine sat_bind (sat_bind (sat_pure _ (sat_dev _ _ ?_ trivial)))
    intro t _ d ht eq
    cases h.symm.trans ht
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at eq
    obtain ⟨u,hu,_,rfl⟩ := eq
    obtain ⟨n1,rfl⟩ := not_names hu
    refine sat_dev _ _ ?_ trivial
    intro t' _ d' ht' eq'
    simp only [put_same,Option.some.injEq] at ht'
    subst ht'
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at eq'
    obtain ⟨u',hu',_,rfl⟩ := eq'
    obtain ⟨n2,rfl⟩ := not_names hu'
    simp only [Sql.names,List.map_cons,List.mem_cons,not_or] at n2
    exact ⟨_,by simp [World.device],n2.2,n1,rfl⟩
  · rintro _ _ ⟨a,b,rfl⟩
    refine gives_bind (P := fun _ d => i ∉ Sql.names s.dev.chunks ∧ d = Spec.grant s.dev i m) ?_ ?_
    · refine sat_dev _ _ ?_ trivial
      intro t _ d ht eq
      simp only [device_store,Option.some.injEq] at ht
      subst ht
      simp only [Option.map_eq_some_iff,Prod.mk.injEq] at eq
      obtain ⟨u,hu,_,rfl⟩ := eq
      obtain ⟨n,rfl⟩ := not_names hu
      exact ⟨_,rfl,n,rfl⟩
    · rintro _ _ ⟨c,rfl⟩
      exact gives_pure (by simp) ⟨lo,hi,⟨a,b,c⟩,rfl⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
