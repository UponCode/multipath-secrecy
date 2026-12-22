import Python.StatusKey
set_option autoImplicit false

/-!
`status()` on every world, for both roles.

In the Python model, Python computes the remaining starts as the integer `cap - starts`; the
translation subtracts naturals. The two differ when the start counter of the store exceeds the
start cap of the handle, and then only in that one component of the status dict. The remaining
answers are a leaf of the dump in natural numbers on both sides; CPython's integers agree with
it only while `answers ≤ max_answers`, which `history_answers_bounded` gives in the worlds that the
controller reaches. `Core_status_int` says that Python's dict
of a handle of Alice is `encAt starts cap` of the translation's status: the encoding with the
integer `cap - starts` in that component, for the counter and the cap of the world. With
`Core_status_bob` this gives `StatusAt`: from every environment and every world, Python's dict is
some encoding of the translation's status whose components `state` and `outstanding` are the
translation's. Callers that read only those components, or discard the dict, need no condition
on the world.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- Python's `-` on two encoded naturals is the integer difference. -/
theorem bin_sub_int (a b : Nat) : binSem .sub (enc a) (enc b) = pure (.int ((a : Int) - b)) := by
  simp only [enc_nat_def]
  rfl

/-- The start counter of the store of `r` (if it has one) is `x0`, and the start cap of the
handle `r` is `y0`. -/
def CountsAre (r : Ref) (x0 y0 : Nat) (w : World) : Prop :=
  (∀ s, w.store r = some s → s.dev.starts = x0) ∧ (w.handle r).startCap = y0

/-- `CountsAre` is not vacuous: it fixes the cap of the handle. -/
example (w : World) (r : Ref) (h : (w.handle r).startCap = 1) : ¬ CountsAre r 0 0 w :=
  fun hc => absurd (hc.2.symm.trans h) (by decide)

omit [Stop] in
/-- Where Python reads the start counter and then the cap, and the translation reads the counter
(its read of the cap is unused), on worlds where the counter of the store (if there is one) is
`x0` and the cap of the handle is `y0`: the rest of both programs runs with these two values. -/
theorem eqOn_starts_at {β : Type} {P : World → Prop} (r : Ref) (x0 y0 : Nat)
    (hP : ∀ w, P w → CountsAre r x0 y0 w)
    (F : Nat → Nat → M β) (G : Nat → M β) (h : F x0 y0 = G x0) :
    EqOn P
      (Sql.ask r Device.starts >>= fun x => attr r Handle.startCap >>= fun y => F x y)
      (Sql.ask r Device.starts >>= fun x => G x) := by
  intro e w hw
  simp only [Sql.ask,bind_assoc,pure_bind]
  rw [bind_run,bind_run]
  unfold Sql.row find access
  rcases e.fault with ⟨k,e'⟩
  cases k <;> simp only
  rcases hs : w.store r with _ | s
  · rfl
  · simp only [Option.map]
    rw [bind_run]
    show F s.dev.starts (w.handle r).startCap e' w = G s.dev.starts e' w
    rw [(hP w hw).1 s hs,(hP w hw).2,h]

/-- Python's status dict of a handle of Alice whose store has start counter `starts` and whose
handle has start cap `cap`: the encoding of the status with the integer `cap - starts` (which is
negative when the counter exceeds the cap) in place of the remaining starts. -/
def encAt (starts cap : Nat) (s : Status) : Val :=
  .tuple [enc s.state, enc s.outstanding, .int ((cap : Int) - starts), enc s.answersLeft,
    enc s.prefixFailed]

omit [Stop] in
/-- With the counter within the cap, `encAt` is the encoding of a status whose remaining starts
are `cap - starts`. -/
theorem encAt_eq_enc (starts cap : Nat) (s : Status) (hle : starts ≤ cap)
    (hs : s.startsLeft = cap - starts) : encAt starts cap s = enc s := by
  have key : ((cap : Int) - starts) = ((cap - starts : Nat) : Int) := by omega
  rw [enc_status,encAt,hs,key,enc_nat_def (cap - starts)]

/-- `encAt` is not `enc` when the counter exceeds the cap: the remaining starts are negative. -/
example (s : Status) : encAt 1 0 s ≠ enc s := by
  rw [enc_status,encAt,enc_nat_def s.startsLeft]
  intro h
  simp only [Val.tuple.injEq,List.cons.injEq] at h
  have h3 := Val.int.inj h.2.2.1
  omega

/-- Descends through two programs that agree on worlds where the role is Alice, the start counter
of the store is `x0` and the cap of the handle is `y0`. -/
syntax "eq_onI" : tactic
macro_rules
  | `(tactic| eq_onI) => `(tactic| first
    | (with_reducible refine eqOn_role _ Role.alice (fun _ h => by first | exact h | exact h.1) ?_
       simp only [eq_self_iff_true,↓reduceIte]; eq_onI)
    | (with_reducible refine eqOn_role_left _ Role.alice (fun _ h => by first | exact h | exact h.1) ?_
       simp only [eq_self_iff_true,↓reduceIte]; eq_onI)
    | (with_reducible refine eqOn_role_map_left _ Role.alice (fun _ h => by first | exact h | exact h.1) ?_
       simp only [eq_self_iff_true,↓reduceIte]; eq_onI)
    | (with_reducible refine eqOn_starts_at _ _ _ (fun _ h => h.2) _ _ ?_
       simp [ite_and_nest,bin_sub_int]
       all_goals py_close')
    | (with_reducible refine eqOn_bind_right (by still) (fun _ => ?_); eq_onI)
    | (with_reducible refine eqOn_bind_map_right (by still) (fun _ => ?_); eq_onI)
    | ((with_reducible refine eqOn_ite _ ?_ ?_) <;> eq_onI)
    | (with_reducible refine eqOn_attr_left _ _ (fun _ => ?_); eq_onI)
    | (split
       all_goals (rename_i hc; first | (simp at hc; done) | ((try simp only [hc,↓reduceIte,eq_self_iff_true]); eq_onI)))
    | (simp <;> eq_onI)
    | (apply eqOn_of_eq; (try simp); all_goals py_close))

set_option maxHeartbeats 4000000 in
/-- `status()` of a handle of Alice as Python runs it gives `encAt x0 y0` of the translation's
status, from every environment and from every world in which the handle's role is Alice, the
start counter of its store (if it has one) is `x0` and its start cap is `y0`; given that
`Endpoint._step` is `Endpoint.step` and `_transition()` is the translation's. No bound between
the counter and the cap is assumed. -/
theorem Core_status_int (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act)
    (hc_Core_transition : ∀ (x0 : Ref), meth "Core.transition" [enc x0] = enc <$> Core.transition x0)
    (x0 y0 : Nat) :
    EqOn (fun w => RoleIs self .alice w ∧ CountsAre self x0 y0 w)
      (run meth gens ["self"] (Core_statusAst C) [enc self]) (encAt x0 y0 <$> Core.status self) := by
  simp only [enc_ref] at hc_Core_transition
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Core_statusAst,Core.status,hg]
  rw [step_keep _ ["answers","ep","missing","pending","phase","self","starts_left"] _ _ (by
    intro o
    cases o with
    | next L g => cases g <;> simp [Out.keep,Locals.keep]
    | ret v => simp [Out.keep])]
  refine eqOn_bind_map (fun (q : Option Spot × Nat × Nat × Bool × Nat) => Out.next (fun x =>
      if x = "answers" then some (enc q.2.2.2.2) else if x = "ep" then some (enc self) else
      if x = "missing" then some (enc q.2.2.2.1) else if x = "pending" then some (enc q.1) else
      if x = "phase" then some (enc q.2.1) else if x = "self" then some (enc self) else
      if x = "starts_left" then some (.int ((y0 : Int) - x0)) else none) none) ?_
    (okInto_weaken (fun _ h => h.1) (okInto_step_role self self .alice (by still))) ?_
  · rw [← step_map]
    refine eqOn_step self ?_
    simp [Out.keep,Locals.keep,Locals.set,ite_and_nest]
    eq_onI
  · intro b
    obtain ⟨p,ph,sl,mi,an⟩ := b
    cases p <;> simp [encAt,hc_Core_transition] <;> eq_onI

/-- The start counter of the store of `r`, or 0 if there is none. -/
def startsOf (w : World) (r : Ref) : Nat :=
  match w.store r with
  | some s => s.dev.starts
  | none => 0

omit [Stop] in
theorem countsAre_world (w : World) (r : Ref) :
    CountsAre r (startsOf w r) (w.handle r).startCap w := by
  refine ⟨fun s hs => ?_,rfl⟩
  simp only [startsOf,hs]

/-- An encoding of the status dict whose components `state` and `outstanding` are the
translation's. -/
def StatusKeys (g : Status → Val) : Prop :=
  (∀ s, statusKey "state" (g s) = pure (enc s.state)) ∧
    (∀ s, statusKey "outstanding" (g s) = pure (enc s.outstanding))

theorem statusKeys_enc : StatusKeys (enc : Status → Val) := ⟨statusKey_state,statusKey_outstanding⟩

theorem statusKeys_encBob : StatusKeys encBob := ⟨statusKey_bob_state,statusKey_bob_outstanding⟩

theorem statusKeys_encAt (x0 y0 : Nat) : StatusKeys (encAt x0 y0) :=
  ⟨fun s => by simp [statusKey,encAt],fun s => by simp [statusKey,encAt]⟩

/-- The specification of `status()` that holds on every world: from every environment and every
world, the call gives `g` of the translation's status (same outcome, environment and world) for
an encoding `g` whose components `state` and `outstanding` are the translation's. Which `g` may
depend on the environment and the world. -/
def StatusAt (meth : Methods) : Prop :=
  ∀ x e w, ∃ g : Status → Val, StatusKeys g ∧
    meth "Core.status" [enc x] e w = (g <$> Core.status x) e w

/-- `StatusAt` from the two theorems on `status()`: `Core_status_int` for a handle of Alice (with
the counter and the cap of the world) and `Core_status_bob` for a handle of Bob. -/
theorem statusAt_of {meth : Methods}
    (ha : ∀ x x0 y0, EqOn (fun w => RoleIs x .alice w ∧ CountsAre x x0 y0 w)
      (meth "Core.status" [enc x]) (encAt x0 y0 <$> Core.status x))
    (hb : ∀ x, EqOn (RoleIs x .bob) (meth "Core.status" [enc x]) (encBob <$> Core.status x)) :
    StatusAt meth := by
  intro x e w
  rcases hr : (w.handle x).role with _ | _
  · exact ⟨encAt (startsOf w x) (w.handle x).startCap,statusKeys_encAt _ _,
      ha x _ _ e w ⟨hr,countsAre_world w x⟩⟩
  · exact ⟨encBob,statusKeys_encBob,hb x e w hr⟩

/-- A call of `status()` followed by a continuation: the continuations need to agree only for
encodings whose `state` and `outstanding` are the translation's, on the worlds that the
translation's `status()` reaches. -/
theorem eqOn_statusAt {β : Type} {P Q : World → Prop} {meth : Methods} (hs : StatusAt meth)
    (x : Ref) {F : Val → M β} {G : Status → M β} (hq : OkInto P Q (Core.status x))
    (h : ∀ g, StatusKeys g → ∀ s, EqOn Q (F (g s)) (G s)) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= F) (Core.status x >>= G) := by
  intro e w hw
  obtain ⟨g,hg,he⟩ := hs x e w
  simp only [enc_ref] at he
  have h1 : (meth "Core.status" [.obj (.ref x)] >>= F) e w = ((g <$> Core.status x) >>= F) e w := by
    rw [bind_run,bind_run,he]
  rw [h1,bind_map_left]
  exact eqOn_bind_map (Q := Q) id (by rw [id_map]; exact eqOn_of_eq rfl) hq
    (fun s => h g hg s) e w hw

/-- `status()[key]` for a key whose component is `f` of the status in every encoding of
`StatusKeys`, where the continuations agree on the worlds that `status()` reaches. -/
theorem eqOn_statusAt_key_on {β : Type} {P Q : World → Prop} {meth : Methods} (hs : StatusAt meth)
    (x : Ref) (k : String) (f : Status → Val)
    (hk : ∀ g, StatusKeys g → ∀ s, statusKey k (g s) = pure (f s))
    (hq : OkInto P Q (Core.status x)) {F : Val → M β} {G : Status → M β}
    (h : ∀ s, EqOn Q (F (f s)) (G s)) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F)
      (Core.status x >>= G) :=
  eqOn_statusAt hs x hq fun g hg s => by
    rw [hk g hg s,pure_bind]
    exact h s

/-- `status()[key]` where the continuations agree as programs. -/
theorem eqOn_statusAt_key {β : Type} {P : World → Prop} {meth : Methods} (hs : StatusAt meth)
    (x : Ref) (k : String) (f : Status → Val)
    (hk : ∀ g, StatusKeys g → ∀ s, statusKey k (g s) = pure (f s))
    {F : Val → M β} {G : Status → M β} (h : ∀ s, F (f s) = G s) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F)
      (Core.status x >>= G) :=
  eqOn_statusAt_key_on (Q := fun _ => True) hs x k f hk (fun _ _ _ _ _ _ _ => trivial)
    fun s => eqOn_of_eq (h s)

/-- `status()["state"]`, from every world. -/
theorem eqOn_statusAt_state {β : Type} {P : World → Prop} {meth : Methods} (hs : StatusAt meth)
    (x : Ref) {F : Val → M β} {G : Status → M β} (h : ∀ s, F (enc s.state) = G s) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey "state" v >>= F)
      (Core.status x >>= G) :=
  eqOn_statusAt_key hs x "state" (fun s => enc s.state) (fun _ hg => hg.1) h

/-- `status()["outstanding"]`, from every world. -/
theorem eqOn_statusAt_outstanding {β : Type} {P : World → Prop} {meth : Methods}
    (hs : StatusAt meth) (x : Ref) {F : Val → M β} {G : Status → M β}
    (h : ∀ s, F (enc s.outstanding) = G s) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey "outstanding" v >>= F)
      (Core.status x >>= G) :=
  eqOn_statusAt_key hs x "outstanding" (fun s => enc s.outstanding) (fun _ hg => hg.2) h

/-- `status()["outstanding"]`, where the continuations agree on a condition that `status()`
establishes. -/
theorem eqOn_statusAt_outstanding_on {β : Type} {P Q : World → Prop} {meth : Methods}
    (hs : StatusAt meth) (x : Ref) (hq : OkInto P Q (Core.status x)) {F : Val → M β}
    {G : Status → M β} (h : ∀ s, EqOn Q (F (enc s.outstanding)) (G s)) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey "outstanding" v >>= F)
      (Core.status x >>= G) :=
  eqOn_statusAt_key_on hs x "outstanding" (fun s => enc s.outstanding) (fun _ hg => hg.2) hq h

/-- `status()["state"]` followed by a continuation, from every environment and world. -/
theorem statusAt_state_bind {β : Type} {meth : Methods} (hs : StatusAt meth) (x : Ref)
    (F : Val → M β) :
    (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey "state" v >>= F) =
      (Core.status x >>= fun s => F (enc s.state)) :=
  M.ext fun e w => eqOn_statusAt_state (P := fun _ => True) hs x (fun _ => rfl) e w trivial

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
