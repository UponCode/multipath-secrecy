import Python.Methods.HandoffLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

attribute [local simp] cmp_isNot_handover

/-! The test of the ticket text: the operands of Python's `or`, one by one, are the tests of
`ticketTest`. -/

variable [Stop] in
theorem evalOr_one (meth : Methods) (env : Locals) (x : Expr) (t : M Bool)
    (h : evalE meth env x = Val.bool <$> t) : evalOr meth env [x] = Val.bool <$> t := by
  rw [evalOr,h]

variable [Stop] in
theorem evalOr_two (meth : Methods) (env : Locals) (x y : Expr) (xs : List Expr) (t u : M Bool)
    (h : evalE meth env x = Val.bool <$> t) (k : evalOr meth env (y::xs) = Val.bool <$> u) :
    evalOr meth env (x::y::xs) = Val.bool <$> orTest t u := by
  rw [evalOr,h,k]
  unfold orTest
  simp only [bind_map_left,map_bind]
  refine bind_ext fun b => ?_
  cases b <;> simp
  intro h; exact absurd h (by simp)

/-- A byte of `text[8:]` is a byte of the text. -/
theorem byteAt_field (text : Bytes) (i : Nat) : byteAt (text.drop 8) i = byteAt text (8+i) := by
  unfold byteAt
  rw [List.getElem?_drop]

theorem slice_old (text : Bytes) : slice (text.drop 8) 2 10 = slice text 10 18 := by
  simp only [slice,List.drop_drop]

theorem slice_new (text : Bytes) : slice (text.drop 8) 10 18 = slice text 18 26 := by
  simp only [slice,List.drop_drop]

variable [Stop] in
theorem cmp_ne_bytes (a b : Bytes) :
    cmpSem .ne (.bytes a) (.bytes b) = pure (decide (a ≠ b)) := by
  simp only [cmpSem,eqSem,Val.plain,Val.numBytes,Bool.and_self,Bool.not_false,↓reduceIte]
  by_cases h : a = b
  · subst h; simp
  · rw [show (a == b) = false from beq_false_of_ne h]; simp [h]

/-- A test that does not touch the run lets two continuations differ only where they differ. -/
theorem orTest_run {a : M Bool} (h : PureTest a) {b c : M Bool} {e : Env} {w : World}
    (k : b e w = c e w) : orTest a b e w = orTest a c e w := by
  rcases h with ⟨x,rfl⟩ | rfl
  · cases x
    · exact k
    · rfl
  · rfl

/-- Reading the label and the role where Python reads them, or before the test, is the same. -/
theorem ticketTest_reads (self : Ref) (other : Role) (label count : Nat) (names : List Nat)
    (text : Bytes) :
    (orTest (pure (decide (text.take 6 ≠ [73,67,45,67,84,76]))) <|
     orTest (do let x ← byteAt text 6; pure (decide (x ≠ 2))) <|
     orTest (do let x ← byteAt text 7; pure (decide (x ≠ 5))) <|
     orTest (do let x ← byteAt text 8; pure (decide (x ≠ 6))) <|
     orTest (do let x ← byteAt text 9; pure (decide (x ≠ roleCode other))) <|
     orTest (do let old ← attr self Handle.label; pure (decide (slice text 10 18 ≠ long old))) <|
     orTest (pure (decide (slice text 18 26 ≠ long label))) <|
     orTest (do let x ← byteAt text 26; pure (decide (x ≠ count))) <|
     orTest (pure ((text.drop (27+4*count)).any fun x => decide (x ≠ 0))) <|
     orTest (pure (!decide (names.Pairwise (· < ·)))) <|
     (do let me ← attr self Handle.role; pure (names.any fun _ => decide (me = .alice)))) =
    (do let old ← attr self Handle.label; let me ← attr self Handle.role
        ticketTest me other old label count names text) := by
  funext e w
  unfold ticketTest
  show _ = (orTest _ _) e w
  refine orTest_run (.inl ⟨_,rfl⟩) (orTest_run (.at _ _ _) (orTest_run (.at _ _ _)
    (orTest_run (.at _ _ _) (orTest_run (.at _ _ _) ?_))))
  show (orTest (pure _) _) e w = _
  exact orTest_run (.inl ⟨_,rfl⟩) (orTest_run (.inl ⟨_,rfl⟩) (orTest_run (.at _ _ _)
    (orTest_run (.inl ⟨_,rfl⟩) (orTest_run (.inl ⟨_,rfl⟩) rfl))))

theorem still_ticketTest (self : Ref) (other : Role) (label count : Nat) (names : List Nat)
    (text : Bytes) : Still (do let old ← attr self Handle.label; let me ← attr self Handle.role
                               ticketTest me other old label count names text) := by
  refine still_bind (still_attr _ _) fun old => still_bind (still_attr _ _) fun me => ?_
  rcases ticketTest_pure me other old label count names text with ⟨b,h⟩ | h <;> rw [h]
  · exact still_pure _
  · exact still_raise

variable [Stop] in
set_option maxHeartbeats 4000000 in
/-- **`Endpoint.take_over` as Python runs it** gives the encoded result of the translation, from
every environment and world, given that its callees are the translation's. `new_anchor` is the
given value `anchor`, which `_paths` hands back. A refusal is the body of the nested function
`refused`, inlined; the dict that it returns is an `Answer` with no document. `_finish` gets the
record that was read, or `None`, which raises. The test of the ticket text runs operand by operand,
as Python's `or` does, and is `ticketTest`; the identifiers of the spent keys and the digest of the
ticket are placeholders. -/
theorem Endpoint_takeOver_sem (C : Crypto) (meth : Methods) (gens : Gens) (anchor : Val)
    (self new_store : Ref) (ticket : Bytes)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act)
    (hc_samePlace : ∀ (h : Handover) (b : Ref),
      meth "Endpoint.samePlace" [enc h, enc b, anchor] = enc <$> Endpoint.samePlace h b)
    (hc_finish : ∀ (s : Ref) (h : Option Handover), meth "Endpoint.finish" [enc s, enc h] =
      (need h >>= fun h => enc <$> Endpoint.finish s h))
    (hc_live : ∀ s : Ref, meth "Endpoint.live" [enc s] = enc <$> Endpoint.live s)
    (hc_parseFrame : ∀ (b : Bytes) (k : Nat),
      meth "parseFrame" [enc b, enc k] = enc <$> parseFrame b k)
    (hc_paths : ∀ s b : Ref, meth "Endpoint.paths" [enc s, enc b, anchor] =
      (fun b => Val.tuple [enc b, anchor]) <$> Endpoint.paths s b)
    (hc_successor : ∀ (s : Ref) (v : Val),
      meth "Endpoint.successor" [enc s, v] = enc <$> Endpoint.successor s)
    (hc_newStore : ∀ (s b : Ref) (seed : Bytes) (label : Nat),
      meth "Endpoint.newStore" [enc s, enc b, anchor, enc seed, enc label, .none] =
      enc <$> Endpoint.newStore s b seed label none)
    (hc_takeChunk : ∀ (s : Ref) (k : Nat), meth "Endpoint.takeChunk" [enc s, enc k, .str "ticket"] =
      enc <$> Endpoint.takeChunk s k .ticket)
    (hc_remember : ∀ (s : Ref) (label : Nat) (document : Bytes) (b : Ref),
      meth "Endpoint.remember" [enc s, .str "taker", enc label, .obj .other, enc document,
        .obj .other, enc b, anchor] = enc <$> Endpoint.remember s false label document b)
    (hc_sweep : ∀ s : Ref, meth "Endpoint.sweep" [enc s] = enc <$> Endpoint.sweep s) :
    run meth gens ["self", "ticket", "new_store", "new_anchor"] (Endpoint_takeOverAst C)
        [enc self, enc ticket, enc new_store, anchor] =
      enc <$> Endpoint.takeOver C self ticket new_store := by
  simp only [enc_ref,enc_bytes] at hc_samePlace hc_finish hc_live hc_parseFrame hc_paths hc_successor hc_newStore hc_takeChunk hc_remember hc_sweep
  rw [run_args _ _ _ _ _ rfl]
  unfold Endpoint_takeOverAst Endpoint.takeOver
  rw [exec_record meth gens _ _ self _ _ hg rfl (by simp)]
  simp only [map_bind]
  refine bind_ext fun record => ?_
  rw [exec_raise_if meth gens _ _ _ _ (do
    let a ← attr self Handle.depth
    let b ← attr self Handle.sessionCap
    pure (decide (a + 1 ≥ b))) (by
      simp [argsEnv,evalE,evalL,evalCmp,evalAnd,lookupM,Locals.set])]
  simp only [bind_assoc,pure_bind,map_bind]
  refine bind_ext fun _ => ?_
  refine bind_ext fun _ => ?_
  simp only [map_ite,map_raise]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [exec_check meth gens _ _ self _ _ _ _ hg rfl rfl (by simp; rfl)]
  simp only [map_bind]
  refine bind_ext fun _ => ?_
  have hf1 := fun s h => hc_finish s (some h)
  have hf0 := fun s => hc_finish s none
  simp only [enc_some,enc_none,need,pure_bind,raise_bind] at hf1 hf0
  cases record with
  | some h =>
    simp [argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,hc_samePlace,hf1]
  | none =>
    simp [argsEnv,exec,execOne,evalE,evalL,evalCmp,evalAnd,lookupM,bindNames,Locals.set,
      bind_map_left,hc_live,hc_parseFrame,cmp_isNot_none]
    refine bind_ext fun _ => ?_
    refine bind_ext fun _ => ?_
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    refine bind_ext fun fr => ?_
    obtain ⟨carrier,payload⟩ := fr
    simp [enc_prod,Locals.set,hc_paths,hc_successor,hc_newStore,hc_takeChunk,hc_sweep,hg,
      bind_map_left]
    refine bind_ext fun _ => ?_
    refine bind_ext fun b => ?_
    refine bind_ext fun other => ?_
    refine cleanup_step_bind self ["self"] _ _ (fun (t : Answer ⊕ Unit) => match t with
      | .inl v => Out.ret (enc v)
      | .inr _ => Out.next (fun x => if x = "self" then some (.obj (.ref self)) else none) none)
      _ _ _ ?_ ?_ ?_
    · intro o
      cases o with
      | next L g =>
        simp only [Out.keep,andThen_next]
        cases hL : L "self" with
        | none => simp [Locals.keep,hL]
        | some v =>
          by_cases hr : ∃ r : Ref, v = .obj (.ref r)
          · obtain ⟨r,rfl⟩ := hr
            simp [Locals.keep,hL,hg,Locals.set,step_map,bind_map_left]
          · simp [Locals.keep,hL,decM_not_ref v hr]
      | ret v => rfl
    · simp only [map_ite]
      refine ite_congr rfl (fun _ => ?_) fun _ => by simp [Out.keep]
      refine ite_congr rfl (fun _ => by simp [Out.keep]) fun _ => ?_
      simp only [map_bind]
      refine bind_ext fun chunk => ?_
      cases chunk with
      | none => simp [Out.keep]
      | some chunk =>
        simp [Out.keep]
        refine bind_ext fun _ => ?_
        refine bind_ext fun _ => ?_
        refine attr_bind_eqOn self _ _ _ fun old => ?_
        refine eqOn_ite _ ?_ (eqOn_of_eq rfl)
        rw [mapM_enc _ (fun i => number (slice (xorBytes (payload.take 1024) (chunk.take 1024))
          (27+4*i) (31+4*i))) (fun i => by simp [← slice_field,slice_zero])]
        rw [pure_bind]
        generalize (List.range 3).map (fun i => number (slice (xorBytes (payload.take 1024)
          (chunk.take 1024)) (27+4*i) (31+4*i))) = names
        refine eqOn_bind_right (still_successor _) fun label => ?_
        rw [show (evalOr meth _ _ : M Val) = Val.bool <$> (do
            let old ← attr self Handle.label; let me ← attr self Handle.role
            ticketTest me other.other old label 3 names (xorBytes (payload.take 1024) (chunk.take 1024)))
          from by
            rw [← ticketTest_reads]
            refine evalOr_two _ _ _ _ _ _ _ ?_ (evalOr_two _ _ _ _ _ _ _ ?_ (evalOr_two _ _ _ _ _ _ _ ?_
              (evalOr_two _ _ _ _ _ _ _ ?_ (evalOr_two _ _ _ _ _ _ _ ?_ (evalOr_two _ _ _ _ _ _ _ ?_
              (evalOr_two _ _ _ _ _ _ _ ?_ (evalOr_two _ _ _ _ _ _ _ ?_ (evalOr_two _ _ _ _ _ _ _ ?_
              (evalOr_two _ _ _ _ _ _ _ ?_ (evalOr_one _ _ _ _ ?_))))))))))
            all_goals simp [evalE,evalL,evalCmp,lookupM,Locals.set,byteAt_field,
              slice_zero,cmp_ne_bytes,slice_old,slice_new]]
        simp only [bind_map_left]
        refine eqOn_bind_right (still_ticketTest _ _ _ _ _ _) fun t => ?_
        simp [cmp_ne_roots]
        refine eqOn_ite _ (eqOn_of_eq rfl) ?_
        refine eqOn_ite _ ?_ (eqOn_of_eq rfl)
        refine eqOn_bind_right (still_mapEach _ (fun _ => still_ask _ _) _) fun chunks => ?_
        refine eqOn_ite _ (eqOn_of_eq rfl) ?_
        refine eqOn_attr_again self _ old _ _ ?_
        refine bind_ext fun _ => ?_
        refine loop_take_names meth gens bad self hc_takeChunk _ (fun _ _ => rfl) _
          (by simp [Locals.set]) _ _ _ fun loc h => ?_
        have e1 := h "self" (by decide)
        have e2 := h "label" (by decide)
        have e3 := h "identifiers" (by decide)
        have e4 := h "receipt" (by decide)
        have e5 := h "new_store" (by decide)
        have e6 := h "new_anchor" (by decide)
        simp [Locals.set] at e1 e2 e3 e4 e5 e6
        simp [andThen_next,e1,e2,e3,e4,e5,e6,hc_remember,Out.keep,Locals.keep]
    · intro t
      cases t with
      | inl v => simp
      | inr u =>
        simp [Locals.set,hg,step_map,bind_map_left]
        refine bind_ext fun _ => ?_
        refine bind_ext fun r => ?_
        cases r <;> simp [need,hf0,hf1]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
