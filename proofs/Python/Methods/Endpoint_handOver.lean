import Python.Methods.HandoffLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

attribute [local simp] cmp_isNot_handover

set_option maxHeartbeats 4000000 in
/-- **`Endpoint.hand_over` as Python runs it**, with `again=False` as its only caller
among the translated functions passes it,
gives the encoded result of the translation, from every environment and world, given that its
callees are the translation's. `new_anchor` is the given value `anchor`, which `_paths` hands
back. `_finish` gets the record that was read, or `None`, which raises. The identifiers of the
spent keys and the digest of the ticket are placeholders. With `again=True`, which the
translation does not have, nothing is stated. -/
theorem Endpoint_handOver_sem (C : Crypto) (meth : Methods) (gens : Gens) (anchor : Val)
    (self new_store : Ref)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act)
    (hc_samePlace : ∀ (h : Handover) (b : Ref),
      meth "Endpoint.samePlace" [enc h, enc b, anchor] = enc <$> Endpoint.samePlace h b)
    (hc_finish : ∀ (s : Ref) (h : Option Handover), meth "Endpoint.finish" [enc s, enc h] =
      (need h >>= fun h => enc <$> Endpoint.finish s h))
    (hc_live : ∀ s : Ref, meth "Endpoint.live" [enc s] = enc <$> Endpoint.live s)
    (hc_paths : ∀ s b : Ref, meth "Endpoint.paths" [enc s, enc b, anchor] =
      (fun b => Val.tuple [enc b, anchor]) <$> Endpoint.paths s b)
    (hc_successor : ∀ (s : Ref) (v : Val),
      meth "Endpoint.successor" [enc s, v] = enc <$> Endpoint.successor s)
    (hc_newStore : ∀ (s b : Ref) (seed : Bytes) (label : Nat) (k m : Bytes) (old : Nat),
      meth "Endpoint.newStore" [enc s, enc b, anchor, enc seed, enc label,
        .tuple [enc k, enc m, enc old]] =
      enc <$> Endpoint.newStore s b seed label (some ⟨k,m,old,8⟩))
    (hc_takeChunk : ∀ (s : Ref) (k : Nat), meth "Endpoint.takeChunk" [enc s, enc k, .str "ticket"] =
      enc <$> Endpoint.takeChunk s k .ticket)
    (hc_remember : ∀ (s : Ref) (label : Nat) (document : Bytes) (b : Ref),
      meth "Endpoint.remember" [enc s, .str "issuer", enc label, .obj .other, enc document,
        .obj .other, enc b, anchor] = enc <$> Endpoint.remember s true label document b)
    (hc_sweep : ∀ s : Ref, meth "Endpoint.sweep" [enc s] = enc <$> Endpoint.sweep s) :
    run meth gens ["self", "new_store", "new_anchor", "again"] (Endpoint_handOverAst C)
        [enc self, enc new_store, anchor, .bool false] =
      enc <$> Endpoint.handOver C self new_store := by
  simp only [enc_ref,enc_bytes] at hc_samePlace hc_finish hc_live hc_paths hc_successor hc_newStore hc_takeChunk hc_remember hc_sweep
  rw [run_args _ _ _ _ _ rfl]
  unfold Endpoint_handOverAst Endpoint.handOver
  rw [exec_record meth gens _ _ self _ _ hg rfl (by simp)]
  simp only [map_bind]
  refine bind_ext fun record => ?_
  rw [exec_raise_if meth gens _ _ _ _ (do
    let a ← attr self Handle.depth
    let b ← attr self Handle.sessionCap
    pure (decide (a + 1 ≥ b))) (by
      simp [argsEnv,evalE,evalL,evalCmp,evalAnd,evalOr,lookupM,Locals.set])]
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
    simp [argsEnv,exec,execOne,evalE,evalL,evalCmp,evalAnd,lookupM,bindNames,Locals.set,hg,
      step_map,bind_map_left,hc_live,hc_paths,hc_sweep,cmp_isNot_none,cmp_ne_roots,
      slice_list_to,hc_successor,hc_newStore,-List.map_take,-List.map_map]
    refine bind_ext fun _ => ?_
    refine bind_ext fun _ => ?_
    refine bind_ext fun _ => ?_
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    refine bind_ext fun _ => ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine bind_ext fun b => ?_
    refine cleanup_step_bind self ["self"] _ _ (fun (t : Option Answer ⊕ Unit) => match t with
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
    · simp only [map_bind]
      refine bind_ext fun rows => ?_
      simp only [map_ite,map_bind,map_raise]
      refine ite_congr rfl (fun _ => ?_) fun _ => ?_
      · simp [Out.keep]
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      refine bind_ext fun row => ?_
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      iterate 6 refine bind_ext fun _ => ?_
      refine loop_take meth gens bad self ["name", "_"] (fun x : Nat × Bytes => x.1)
        (fun loc a => ⟨(loc.set "name" (enc a.1)).set "_" (enc a.2), by obtain ⟨x,y⟩ := a; rfl,
          by simp [Locals.set], fun x hx => by simp at hx; simp [Locals.set,hx]⟩)
        (by decide) hc_takeChunk _ (fun _ _ => rfl) _ (by simp [Locals.set]) _ _ _ fun loc h => ?_
      have e1 := h "self" (by decide)
      have e2 := h "label" (by decide)
      have e3 := h "identifiers" (by decide)
      have e4 := h "ticket" (by decide)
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
