import Python.PolicyKeep
set_option autoImplicit false

/-!
Helper lemmas for the translation-validation theorems of the controller methods `agree`,
`commit`, `fail`, `finish`, `offer`, `publish`, `open`, `receive`, `rotate`, `recoverPrefix`,
`select` and `settle` (files `Python/Methods/Controller_*.lean`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

theorem mapM_dec_enc' {α : Type} [Enc α] [Dec α] [Round α] (xs : List α) :
    (xs.map enc).mapM (Dec.dec (α := α)) = some xs := mapM_dec_enc xs

/-- A local batch read back gives the batch. -/
instance : Round Batch := ⟨fun b => by
  obtain ⟨l,g,n,i,k⟩ := b
  have h : (Dec.dec (enc (Batch.mk l g n i k)) : Option Batch) =
      ((Dec.dec (enc l) : Option Nat).bind fun l' =>
        (Dec.dec (enc g) : Option Nat).bind fun g' =>
        (Dec.dec (enc n) : Option (List Nat)).bind fun n' =>
        (Dec.dec (enc i) : Option (List KeyId)).bind fun i' =>
        (Dec.dec (enc k) : Option (List Bytes)).bind fun k' =>
        some (Batch.mk l' g' n' i' k')) := rfl
  rw [h]
  simp only [Round.round,Option.bind_some]⟩

/-! The bodies of the methods that `_guard` decorates, as the translation writes them inside
`Controller.guard`; `receive_guard` and the others check them against `HostSource.lean` (`rfl`).
The dumped body of such a method has no decorator, so its theorem compares it with this body;
`Python.Guard` adds the decorator, run as Python. -/

/-- The body of `Controller.receive` inside its decorator. -/
def receiveBody (C : Crypto) (req : Loose Request) (frames : Loose (List (Loose Bytes))) :
    M (Option Bytes) := do
  let _ ← Controller.authorize req
  let t4 ← self? Control.a
  let t5 ← (do let i ← Core.status t4; pure i.state)
  if (decide (t5 = Word.closed)) then do
    raise
  else do
    let t6 ← self? Control.b
    Core.receive C t6 frames

theorem receive_guard (C : Crypto) (req : Loose Request) (frames : Loose (List (Loose Bytes))) :
    Controller.receive C req frames = Controller.guard req (receiveBody C req frames) := rfl

/-- The body of `Controller.finish` inside its decorator. -/
def finishBody (req : Loose Request) (ack : Loose Bytes) : M Bool := do
  let _ ← Controller.authorize req
  let t2 ← self? Control.a
  Core.finish t2 ack

theorem finish_guard (req : Loose Request) (ack : Loose Bytes) :
    Controller.finish req ack = Controller.guard req (finishBody req ack) := rfl

/-- The body of `Controller.recover_prefix` inside its decorator. -/
def recoverPrefixBody (req : Loose Request) : M Recovered := do
  let _ ← Controller.authorize req
  let t3 ← self? Control.a
  let pos ← (do let i ← Core.status t3; pure i.outstanding)
  match pos with
  | none => do
    raise
  | some pos => do
    let t6 ← (if (decide (pos.name ≥ 12)) then pure true else
      do
          let t5 ← (do let a ← self? Control.a; let p ← attr a fun h => dictGet h.pending pos.name; pure p.isNone)
          pure t5)
    if t6 then do
      raise
    else do
      let t7 ← self? Control.b
      let t8 ← Endpoint.step t7 (do
          let t9 ← self? Control.b
          let row ← Sql.recovery t9 pos.name
          match row with
          | some row => do
            pure (Sum.inl (Recovered.ack row.1))
          | none => do
            let t11 ← (do let b ← self? Control.b; let m ← Sql.mask b pos.name; pure m.isNone)
            if t11 then do
              raise
            else do
              pure (Sum.inr ())
        )
      match t8 with
      | .inl v => pure v
      | .inr _ => do
        let t12 ← self? Control.a
        Endpoint.step t12 (do
          let t13 ← self? Control.a
          let frames ← Sql.recovery t13 pos.name
          let frames ← need frames
          pure (Recovered.frames frames.1 frames.2)
        )

theorem recoverPrefix_guard (req : Loose Request) :
    Controller.recoverPrefix req = Controller.guard req (recoverPrefixBody req) := rfl

/-- The body of `Controller.offer` inside its decorator. -/
def offerBody (C : Crypto) (req : Loose Request) : M Bytes := do
  let _ ← Controller.authorize req
  let record ← (do let a ← self? Control.a; let d ← self? Control.depth; Core.offerRotation C a ⟨.alice,d+1⟩)
  match record with
  | none => do
    raise
  | some record => do
    if (decide (record.state ≠ Word.handedOut)) then do
      raise
    else do
      pure record.document

theorem offer_guard (C : Crypto) (req : Loose Request) :
    Controller.offer C req = Controller.guard req (offerBody C req) := rfl

/-- The answer of a rollover step read back gives the answer. -/
instance : Round Answer := ⟨fun a => by
  obtain ⟨st,d⟩ := a
  have h : (Dec.dec (enc (Answer.mk st d)) : Option Answer) =
      ((Dec.dec (enc st) : Option Word).bind fun s' =>
        (Dec.dec (Val.bytes d) : Option Bytes).bind fun d' => some (Answer.mk s' d')) := rfl
  rw [h,Round.round st]
  rfl⟩

variable [Stop] in
@[simp] theorem test_answer (a : Answer) : (enc a : Val).test = pure (enc a : Val).truthy := rfl
@[simp] theorem truthy_answer (a : Answer) : (enc a : Val).truthy = true := rfl

instance : Round (Loose Int) := ⟨fun a => by cases a <;> rfl⟩

/-- A caller's tuple of block names read back. -/
instance : Round (Loose (List (Loose Int))) := ⟨fun a => by
  cases a with
  | val xs =>
    show Option.map Loose.val (Dec.dec (enc xs) : Option (List (Loose Int))) = _
    rw [Round.round xs]
    rfl
  | other => rfl⟩

/-- A read of the controller memory whose value nobody uses can be dropped. -/
@[simp] theorem selfA_drop {α β : Type} (f : Control → α) (k : M β) :
    (self? f >>= fun _ => k) = k := M.ext fun _ _ => rfl

instance : Round (Option (Bytes × Bytes)) := ⟨fun o => by
  cases o with
  | none => rfl
  | some p => obtain ⟨a,b⟩ := p; rfl⟩

variable [Stop] in
@[simp] theorem test_enc_opt_pair (o : Option (Bytes × Bytes)) :
    (enc o : Val).test = pure (enc o : Val).truthy := by cases o <;> rfl

@[simp] theorem truthy_enc_opt_pair (o : Option (Bytes × Bytes)) :
    (enc o : Val).truthy = o.isSome := by cases o <;> rfl

variable [Stop] in
@[simp] theorem cmp_is_none_spot (o : Option Spot) :
    cmpSem .is_ (enc o) .none = pure o.isNone := by cases o <;> rfl

/-- A step whose body returns `f` of what another body returns, as a returned Python value. -/
theorem step_ret_congr {α : Type} (r : Ref) (X : M Out) (Y : M α) (f : α → Val)
    (h : X = (fun a => Out.ret (f a)) <$> Y) :
    Out.value <$> Endpoint.step r X = f <$> Endpoint.step r Y := by
  rw [h,step_map,Functor.map_map]
  rfl

variable [Stop] in
@[simp] theorem decMA_spot (s : Spot) : (decM (Val.obj (.spot s)) : M Spot) = pure s := rfl

instance : Round (Loose Bool) := ⟨fun a => by cases a <;> rfl⟩

/-- The Python value of `Controller.settle`: the string `'retired'` after a retirement (where the
translation returns `true`), `None` after an application settlement (where it returns
`false`). -/
def settleVal (b : Bool) : Val := if b then .str "retired" else .none

instance : Round (Loose Nat) := ⟨fun a => by
  cases a with
  | val n => simp [enc,encNat,Dec.dec]
  | other => rfl⟩

variable [Stop] in
/-- An optional number read where the translation keeps a number: CPython would keep the `None`, so a
`None` there is outside the model. `witness_isSome` proves that the claim of `Controller.__init__`
returns a number. -/
def knownM {α : Type} : Option α → M α
  | some n => pure n
  | none => bad
variable [Stop] in
@[simp] theorem decM_opt_nat (o : Option Nat) : (decM (enc o) : M Nat) = knownM o := by
  cases o with
  | none => rfl
  | some n => simp [knownM]

@[simp] theorem unit_map_const (m : M Unit) : (fun _ => ()) <$> m = m := by
  have : (fun _ : Unit => ()) = id := funext fun _ => rfl
  rw [this,id_map]

/-- A pure map after `try: ... except BaseException: handler; raise` moves into the body. -/
theorem cleanup_map {α β : Type} (f : α → β) (X : M α) (H : M Unit) :
    f <$> cleanup X H = cleanup (f <$> X) H := by
  apply M.ext; intro e w
  rw [map_run]
  unfold cleanup
  rw [map_run]
  rcases X e w with ⟨r,e',w'⟩
  cases r with
  | ok a => rfl
  | raised =>
    dsimp only
    rcases H e' w' with ⟨r2,e2,w2⟩
    cases r2 <;> rfl
  | died => rfl

theorem cleanup_congr {α : Type} {X Y : M α} {H H' : M Unit} (h : X = Y) (h' : H = H') :
    cleanup X H = cleanup Y H' := by rw [h,h']

/-! The catching `try` (`Stmt.tryExcept`) against the translation's `attempt`. -/

/-- Every successful run of `X`, from any environment and world, ends with a value that satisfies
`Q`. -/
def OkAll {α : Type} (X : M α) (Q : α → Prop) : Prop :=
  ∀ e w a e' w', X e w = (.ok a,e',w') → Q a

theorem okAll_pure {α : Type} (a : α) (Q : α → Prop) (h : Q a) : OkAll (pure a : M α) Q := by
  intro e w b e' w' hr
  simp only [pure_run,Prod.mk.injEq,Res.ok.injEq] at hr
  exact hr.1 ▸ h

theorem okAll_raise {α : Type} (Q : α → Prop) : OkAll (raise : M α) Q := by
  intro e w b e' w' hr
  simp [raise_run] at hr

theorem okAll_bind {α β : Type} (m : M α) (f : α → M β) (Q : β → Prop)
    (h : ∀ a, OkAll (f a) Q) : OkAll (m >>= f) Q := by
  intro e w b e' w' hr
  rw [bind_run] at hr
  rcases hm : m e w with ⟨r,e1,w1⟩
  rw [hm] at hr
  cases r with
  | ok a => exact h a e1 w1 b e' w' hr
  | raised => simp at hr
  | died => simp at hr

theorem okAll_map {α β : Type} (f : α → β) (m : M α) (Q : β → Prop) (h : ∀ a, Q (f a)) :
    OkAll (f <$> m) Q := by
  intro e w b e' w' hr
  rw [map_run] at hr
  rcases hm : m e w with ⟨r,e1,w1⟩
  rw [hm] at hr
  cases r with
  | ok a =>
    simp only [Prod.mk.injEq,Res.ok.injEq] at hr
    exact hr.1 ▸ h a
  | raised => simp at hr
  | died => simp at hr

theorem okAll_ite {α : Type} (c : Prop) [Decidable c] (a b : M α) (Q : α → Prop)
    (ha : OkAll a Q) (hb : OkAll b Q) : OkAll (if c then a else b) Q := by
  by_cases hc : c
  · simpa [hc] using ha
  · simpa [hc] using hb

theorem okAll_connection {α : Type} (b : M α) (Q : α → Prop) (h : OkAll b Q) :
    OkAll (connection b) Q := okAll_bind _ _ _ fun _ => h

/-- A program followed by two continuations that agree on the values that it can return. -/
theorem eqOn_bind_okAll {α β : Type} {P P' : World → Prop} {m : M α} {Q : α → Prop} {F G : α → M β}
    (hm : OkAll m Q) (hw : OkInto P P' m) (h : ∀ a, Q a → EqOn P' (F a) (G a)) :
    EqOn P (m >>= F) (m >>= G) := by
  intro e w hP
  rw [bind_run,bind_run]
  rcases hr : m e w with ⟨r,e',w'⟩
  cases r with
  | ok a => exact h a (hm e w a e' w' hr) e' w' (hw e w a e' w' hP hr)
  | raised => rfl
  | died => rfl

theorem okAll_transaction {α : Type} (p : Part) (b : M α) (Q : α → Prop) (h : OkAll b Q) :
    OkAll (transaction p b) Q := by
  intro e w a e' w' hr
  unfold transaction at hr
  generalize e.fault = fe at hr
  obtain ⟨k,e1⟩ := fe
  cases k <;> simp only [reduceCtorEq,Prod.mk.injEq,false_and] at hr
  rcases hb : b e1 w with ⟨r,e2,w2⟩
  rw [hb] at hr
  cases r with
  | ok x =>
    simp only at hr
    generalize e2.fault = fe2 at hr
    obtain ⟨k2,e3⟩ := fe2
    cases k2 <;> simp only [reduceCtorEq,Prod.mk.injEq,false_and,Res.ok.injEq] at hr
    exact hr.1 ▸ h e1 w x e2 w2 hb
  | raised => simp at hr
  | died => simp at hr

/-- `site_ledger.witness` without `revoke` returns a value, never `None`: every path that returns ends
with `return row[6]` (the first test, `if path is None: return`, is false for the registered
controller). So `self._stamp = witness(...)` of `Controller.__init__` stores a text. -/
theorem witness_isSome (pair epoch serial : Nat) (marks : Nat × Nat) (publish : Bool) (owner : Nat)
    (claim : Bool) (expected : List Nat) (successor : Nat) (names : List Nat) (label : Option Nat) :
    OkAll (witness pair epoch serial marks publish false owner claim expected successor names label)
      (fun o => o.isSome = true) := by
  unfold witness
  refine okAll_connection _ _ (okAll_transaction _ _ _ (okAll_bind _ _ _ fun row => ?_))
  cases row with
  | none => exact okAll_raise _
  | some row =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact okAll_ite _ _ _ _ (okAll_raise _) (okAll_ite _ _ _ _ (okAll_raise _)
      (okAll_bind _ _ _ fun _ => okAll_bind _ _ _ fun _ => okAll_pure _ _ rfl))

/-- A catching `try` followed by a continuation, against the translation's `attempt` followed
by one: they agree when the body is the translation's up to its value (`hA`), every value of the
body leads the continuation to the translation's continuation on `true` (`hX`), and the handler
followed by the continuation is the translation's continuation on `false` (`hH`). -/
theorem catchRaised_bind {α β : Type} (X H : M α) (A : M Unit) (K : α → M β) (G : Bool → M β)
    (hA : (fun _ => ()) <$> X = A) (hX : OkAll X (fun o => K o = G true))
    (hH : (H >>= K) = G false) :
    (catchRaised X H >>= K) = (attempt A >>= G) := by
  subst hA
  apply M.ext; intro e w
  rw [bind_run,bind_run]
  unfold catchRaised attempt
  rw [map_run]
  rcases h : X e w with ⟨r,e',w'⟩
  cases r with
  | ok a => exact congrFun (congrFun (hX e w a e' w' h) e') w'
  | raised =>
    have h2 := congrFun (congrFun hH e') w'
    rw [bind_run] at h2
    exact h2
  | died => rfl

variable [Stop] in
/-- Why the dump reads `status()[key]` with `statusKey` and does not decode the dict: Python's
status dict of a Bob handle has `None` under `remaining_starts` and `remaining_answers` (`core.py`
builds it so; see `encBob` in `Python.StatusBob`), and reading it with `decM : Status`, which needs
numbers there, is outside the model where Python reads the state. -/
theorem decM_status_none_fields (s : Status) :
    (decM (Val.tuple [enc s.state, enc s.outstanding, .none, .none, enc s.prefixFailed]) :
      M Status) = bad := by
  have h : (Dec.dec (Val.tuple [enc s.state, enc s.outstanding, .none, .none,
      enc s.prefixFailed]) : Option Status) =
      ((Dec.dec (enc s.state) : Option Word).bind fun a =>
        (Dec.dec (enc s.outstanding) : Option (Option Spot)).bind fun b =>
        (Dec.dec Val.none : Option Nat).bind fun c =>
        (Dec.dec Val.none : Option Nat).bind fun d =>
        (Dec.dec (enc s.prefixFailed) : Option Bool).bind fun e =>
        some (Status.mk a b c d e)) := rfl
  unfold decM
  rw [h,Round.round,Round.round]
  rfl

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
