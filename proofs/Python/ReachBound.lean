import HostBase
import Python.FreshStep
import Python.Methods.EndpointLemmas
set_option autoImplicit false

/-!
Bounds that hold in every state reachable from a fresh pair, and from that in the files and the
process memory of every history of the translated controller:

* the start counter of every device is at most its start cap, and its answer counter at most its
  answer cap;
* an `opening` row of a device has at least one check left (`1 ≤ left`);
* a handle that is opened and still matches its store (`Fresh`) carries the start cap of that
  store, so the start counter of the store is within the handle's cap (`CapFits`).

The third fact is the condition `CapFits` of the start chain. The first gives `answers ≤ max_answers`, the condition under which
the leaf `max_answers - answers` of `status()` computes the same in integers and in naturals.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- An `opening` row, if the device has one, has at least one check left. -/
def OpeningOk (d : Device) : Prop := ∀ o, d.opening = some o → 1 ≤ o.left

/-- The start counter is at most the start cap, the answer counter at most the answer cap, and an
`opening` row has a check left. -/
def Bounded (d : Device) : Prop :=
  d.starts ≤ d.startCap ∧ d.answers ≤ d.answerCap ∧ OpeningOk d

/-- Every device of the state is bounded: the devices in place and the successors that are
written but not yet in place. No other field of `State` holds a device. -/
def SpecBounded (st : State) : Prop :=
  (∀ r d, st.dev r = some d → Bounded d) ∧ (∀ r d, st.ready r = some d → Bounded d)

/-- The bound is not vacuous: one start above a zero cap breaks it. -/
example : ¬ Bounded {freshDevice [] 0 0 0 0 0 0 .alice none with starts := 1} :=
  fun h => Nat.not_succ_le_zero 0 h.1

/-- The opening part is not vacuous: an opening row with no check left breaks it. -/
example : ¬ Bounded (freshDevice [] 0 0 0 0 0 0 .alice (some ⟨[],[],0,0⟩)) :=
  fun h => Nat.not_succ_le_zero 0 (h.2.2 _ rfl)

section Devices
variable {C : Crypto} {d : Device}

/-- A provisioned device is bounded if the opening row it is given (if any) has a check left:
it has made no start and given no answer. -/
theorem bounded_fresh (seed : Bytes) (label depth checkCap answerCap startCap sessionCap : Nat)
    (role : Role) (opening : Option Opening) (ho : ∀ o, opening = some o → 1 ≤ o.left) :
    Bounded (freshDevice seed label depth checkCap answerCap startCap sessionCap role opening) :=
  ⟨Nat.zero_le _,Nat.zero_le _,ho⟩

/-- The successor of a handoff is bounded: it is a provisioned device, and Alice's has an opening
row with 8 checks. -/
theorem bounded_heir (x y z : Bytes) (role : Role) : Bounded (Spec.heir C d x y z role) := by
  unfold Spec.heir
  refine bounded_fresh _ _ _ _ _ _ _ _ _ fun o ho => ?_
  by_cases hr : role = .alice
  · simp only [hr,↓reduceIte,Option.some.injEq] at ho
    subst ho
    exact (by decide : (1 : Nat) ≤ 8)
  · simp only [hr,↓reduceIte,reduceCtorEq] at ho

/-- A start spends one start, which the step allows only below the cap. -/
theorem bounded_start {i : Nat} {pad sample : Bytes} (h : Bounded d) (cap : d.starts < d.startCap) :
    Bounded (Spec.start C d i pad sample) :=
  ⟨Nat.succ_le_of_lt cap,h.2⟩

/-- Bob's decision keeps a device bounded: it changes neither the start and answer counters, their
caps, nor the opening row. -/
theorem bounded_receive {i : Nat} {raw claimed : Bytes} (h : Bounded d) :
    Bounded (Spec.receive C d i raw claimed).2 := by
  unfold Spec.receive
  split
  · exact h
  · split
    · exact h
    · split
      · exact h
      · exact h

/-- Alice's comparison spends one answer, which the step allows only below the cap. -/
theorem bounded_finish {live : Option Material} {i : Nat} {echo : Bytes} (h : Bounded d)
    (budget : d.answers < d.answerCap) : Bounded (Spec.finish d live i echo).2 := by
  unfold Spec.finish
  cases live with
  | none => exact ⟨h.1,Nat.succ_le_of_lt budget,h.2.2⟩
  | some m =>
    dsimp only
    repeat' split
    all_goals exact ⟨h.1,Nat.succ_le_of_lt budget,h.2.2⟩

/-- A refused receipt spends one check of the opening row, and the row is dropped when its last
check is spent. -/
theorem bounded_reject {o : Opening} (h : Bounded d) :
    Bounded (if o.left ≤ 1 then {d with opening := none, abandoned := true, closed := true}
      else {d with opening := some {o with left := o.left - 1}}) := by
  by_cases hl : o.left ≤ 1
  · simp only [hl,↓reduceIte]
    exact ⟨h.1,h.2.1,fun _ ho => by cases ho⟩
  · simp only [hl,↓reduceIte]
    refine ⟨h.1,h.2.1,fun o' ho => ?_⟩
    simp only [Option.some.injEq] at ho
    subst ho
    show 1 ≤ o.left - 1
    omega

/-- Activation drops the opening row. -/
theorem bounded_activate (h : Bounded d) : Bounded {d with opening := none, locked := false} :=
  ⟨h.1,h.2.1,fun _ ho => by cases ho⟩

end Devices

section States
variable {s t : State}

theorem SpecBounded.same (h : SpecBounded s) (dev : t.dev = s.dev) (ready : t.ready = s.ready) :
    SpecBounded t :=
  ⟨fun r d hd => h.1 r d (dev ▸ hd),fun r d hd => h.2 r d (ready ▸ hd)⟩

theorem bounded_put {f : Ref → Option Device} (h : ∀ r d, f r = some d → Bounded d) {q : Ref}
    {e : Device} (he : Bounded e) : ∀ r d, put f q (some e) r = some d → Bounded d := by
  intro r d hd
  by_cases k : r = q
  · subst k
    rw [put_same] at hd
    cases hd
    exact he
  · rw [put_other _ _ _ _ k] at hd
    exact h r d hd

/-- One device in place changes to a bounded one. -/
theorem SpecBounded.put_dev (h : SpecBounded s) {r : Ref} {d : Device}
    (dev : t.dev = put s.dev r (some d)) (ready : t.ready = s.ready) (hd : Bounded d) :
    SpecBounded t :=
  ⟨fun q e he => bounded_put h.1 hd q e (dev ▸ he),fun q e he => h.2 q e (ready ▸ he)⟩

/-- One device in place and one successor change to bounded ones. -/
theorem SpecBounded.put_both (h : SpecBounded s) {r q : Ref} {d e : Device}
    (dev : t.dev = put s.dev r (some d)) (ready : t.ready = put s.ready q (some e))
    (hd : Bounded d) (he : Bounded e) : SpecBounded t :=
  ⟨fun p x hx => bounded_put h.1 hd p x (dev ▸ hx),fun p x hx => bounded_put h.2 he p x (ready ▸ hx)⟩

end States

/-- Every action of the specification keeps all counters within their caps and every opening row
with a check left. -/
theorem Step.bounded {C : Crypto} : ∀ {s t : State}, Step C s t → SpecBounded s → SpecBounded t
  | _, _, .start (at_ := a) (cap := c) .., h => h.put_dev rfl rfl (bounded_start (h.1 _ _ a) c)
  | _, _, .receive (at_ := a) .., h => h.put_dev rfl rfl (bounded_receive (h.1 _ _ a))
  | _, _, .finish _ (at_ := a) (budget := b) .., h => h.put_dev rfl rfl (bounded_finish (h.1 _ _ a) b)
  | _, _, .fence (at_ := a) .., h => h.put_dev rfl rfl (h.1 _ _ a :)
  | _, _, .settle (at_ := a) .., h => h.put_dev rfl rfl (h.1 _ _ a :)
  | _, _, .recover .., h => h.same rfl rfl
  | _, _, .resend .., h => h.same rfl rfl
  | _, _, .issue (at_ := a) .., h => h.put_dev rfl rfl (h.1 _ _ a :)
  | _, _, .fetch (at_ := a) .., h => h.put_dev rfl rfl (h.1 _ _ a :)
  | _, _, .mismatch (at_ := a) .., h => h.put_dev rfl rfl (h.1 _ _ a :)
  | _, _, .site .., h => h.same rfl rfl
  | _, _, .spend .., h => h.same rfl rfl
  | _, _, .stop, h => h.same rfl rfl
  | _, _, .retired _, h => h.same rfl rfl
  | _, _, .freeze (at_ := a) .., h => h.put_dev rfl rfl (h.1 _ _ a :)
  | _, _, .handOver (at_ := a) .., h => h.put_both rfl rfl (h.1 _ _ a :) (bounded_heir _ _ _ _)
  | _, _, .offered .., h => h.same rfl rfl
  | _, _, .takeOver (at_ := a) .., h => h.put_both rfl rfl (h.1 _ _ a :) (bounded_heir _ _ _ _)
  | _, _, .refuse (at_ := a) .., h => h.put_dev rfl rfl (h.1 _ _ a :)
  | _, _, .adopt (at_ := a) .., h => h.put_dev rfl rfl (h.2 _ _ a :)
  | _, _, .activate (at_ := a) .., h => h.put_dev rfl rfl (bounded_activate (h.1 _ _ a))
  | _, _, .reject (at_ := a) .., h => h.put_dev rfl rfl (bounded_reject (h.1 _ _ a))
  | _, _, .resume (at_ := a) .., h => h.put_dev rfl rfl (h.1 _ _ a :)
  | _, _, .advance .., h => h.same rfl rfl
  | _, _, .drop, h => h.same rfl rfl

/-- A fresh pair: both devices of epoch 0, if present, come from provisioning without an opening
row, and no successor is written. No condition on the parameters is needed. -/
theorem Initial.bounded {label limit starts sessions : Nat} {st : State}
    (h : Initial label limit starts sessions st) : SpecBounded st := by
  obtain ⟨seed,_,k⟩ := h.dev
  refine ⟨fun r d hd => ?_,fun r d hd => by rw [h.ready] at hd; cases hd⟩
  rcases k r with e | ⟨_,e⟩
  · rw [e] at hd; cases hd
  · rw [e] at hd; cases hd
    exact bounded_fresh _ _ _ _ _ _ _ _ _ fun _ ho => by cases ho

theorem Reach.bounded {C : Crypto} {s t : State} (k : Reach C s t) (h : SpecBounded s) :
    SpecBounded t := by
  induction k with
  | refl => exact h
  | step _ k ih => exact k.bounded ih

/-- Showing a prepared result moves no device. -/
theorem History.bounded {C : Crypto} {s t : State} {xs : List Shown} (k : History C s xs t)
    (h : SpecBounded s) : SpecBounded t := by
  induction k with
  | refl => exact h
  | step _ k ih => exact k.bounded ih
  | show_ _ _ ih => exact ih.same rfl rfl

/-- Every state reachable from a fresh pair is bounded. -/
theorem Initial.reach_bounded {C : Crypto} {label limit starts sessions : Nat} {s t : State}
    (h : Initial label limit starts sessions s) (k : Reach C s t) : SpecBounded t :=
  k.bounded h.bounded

/-- Every state at the end of a history from a fresh pair is bounded. -/
theorem Initial.history_bounded {C : Crypto} {label limit starts sessions : Nat} {s t : State}
    {xs : List Shown} (h : Initial label limit starts sessions s) (k : History C s xs t) :
    SpecBounded t :=
  k.bounded h.bounded

/-- The files and the process memory of a world: every device store is bounded, and every
opened handle whose generation and mark are the ones in its store and its anchor (`Fresh`) has
a start cap
that its store's start counter does not exceed. -/
def WorldBounded (w : World) : Prop :=
  (∀ r s, w.store r = some s → Bounded s.dev) ∧
    (∀ r s, (w.handle r).identity ≠ 0 → Fresh w r s → s.dev.starts ≤ (w.handle r).startCap)

/-- The world before provisioning is bounded: it has no store and no opened handle. -/
example : WorldBounded World.empty :=
  ⟨fun _ _ hs => (by cases hs),fun _ _ k _ => absurd rfl k⟩

/-- A world that represents a bounded state is bounded. The handle part uses `Rep.cached`:
a fresh opened handle copied the start cap of its store. -/
theorem Rep.bounded {w : World} {st : State} (rep : Rep w st) (h : SpecBounded st) :
    WorldBounded w := by
  have store : ∀ r s, w.store r = some s → Bounded s.dev := fun r s hs =>
    h.1 r s.dev (by rw [rep.dev r,hs]; rfl)
  refine ⟨store,fun r s id f => ?_⟩
  rw [(rep.cached r s id f).startCap]
  exact (store r s f.here).1

/-- For any samples, tokens, faults, caller behaviour and restarts, after any list of
commands the files and memory of the translated controller are bounded. Since `history`
of a list is the run after exactly those commands, this holds at every point of every run.
No condition on the provisioning parameters is needed. -/
theorem history_world_bounded (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e : Env) (cs : List (Command × Env)) :
    WorldBounded ((provisioned client purpose label limit starts sessions e).history C cs).1.world := by
  obtain ⟨_,_,i,k,rep⟩ := every_history C client purpose label limit starts sessions e cs
  exact rep.1.bounded (i.history_bounded k)

/-- The same at every prefix of one list of commands. -/
theorem history_prefix_bounded (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e : Env) (cs : List (Command × Env)) (n : Nat) :
    WorldBounded
      ((provisioned client purpose label limit starts sessions e).history C (cs.take n)).1.world :=
  history_world_bounded C client purpose label limit starts sessions e (cs.take n)

/-- In the world after any list of commands of the translated controller, the answer counter of
every device store is at most its answer cap (`answers ≤ max_answers`), the condition under which
`max_answers - answers` is the same in integers and in naturals. -/
theorem history_answers_bounded (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e : Env) (cs : List (Command × Env)) (r : Ref) (s : Store)
    (hs : ((provisioned client purpose label limit starts sessions e).history C cs).1.world.store r =
      some s) :
    s.dev.answers ≤ s.dev.answerCap :=
  ((history_world_bounded C client purpose label limit starts sessions e cs).1 r s hs).2.1

/-- In the world after any list of commands of the translated controller, the start counter of
every device store is at most the start cap of that store. -/
theorem history_starts_bounded (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e : Env) (cs : List (Command × Env)) (r : Ref) (s : Store)
    (hs : ((provisioned client purpose label limit starts sessions e).history C cs).1.world.store r =
      some s) :
    s.dev.starts ≤ s.dev.startCap :=
  ((history_world_bounded C client purpose label limit starts sessions e cs).1 r s hs).1

namespace Py

/-- A bounded world satisfies `CapFits` for every handle. -/
theorem capFits_of_bounded {w : World} (h : WorldBounded w) : ∀ r, CapFits r w :=
  fun r s f hid => h.2 r s hid f

/-- In the world after any list of commands of the translated controller, every handle satisfies
`CapFits`: if it is opened and fresh for its store, the start counter of that store is within the
handle's start cap. -/
theorem history_capFits (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e : Env) (cs : List (Command × Env)) (r : Ref) :
    CapFits r ((provisioned client purpose label limit starts sessions e).history C cs).1.world :=
  capFits_of_bounded (history_world_bounded C client purpose label limit starts sessions e cs) r

end Py

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
