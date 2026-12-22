import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

omit [Stop] in
theorem eqSem_none (v : Val) (h : v ≠ .none) : eqSem v .none = false := by
  cases v <;> (try cases ‹Obj›) <;> first | exact absurd rfl h | rfl

/-- `x is not None` for a value that is not `None`. -/
theorem cmp_isNot_some (v : Val) (h : v ≠ .none) : cmpSem .isNot v .none = pure true := by
  simp [cmpSem,eqSem_none v h]

/-- `x is None` for a value that is not `None`. -/
theorem cmp_is_some (v : Val) (h : v ≠ .none) : cmpSem .is_ v .none = pure false := by
  simp [cmpSem,eqSem_none v h]

theorem cmp_isNot_opening (o : Option (Bytes × Bytes × Nat)) :
    cmpSem .isNot (openingVal o) .none = pure o.isSome := by
  cases o <;> rfl

/-- The row that `tuple(opening) + (RECEIPT_ATTEMPTS,)` gives, followed by its use. -/
theorem opening_row {β : Type} (k m : Bytes) (s : Nat) (F : Opening → M β) :
    (binSem .add (openingVal (some (k,m,s))) (.tuple [enc (8 : Nat)]) >>= fun v =>
      (decM v : M Opening) >>= F) = F ⟨k,m,s,8⟩ := by
  simp [openingVal,binSem,decM,Dec.dec,enc_nat_def]

set_option maxHeartbeats 4000000 in
/-- **`provision` as Python runs it** gives the translation, from every environment and world, for a
final or a staging place (`Enc Slot`), any `direction`, `profile`, `strict` and `status`, an anchor that is
not `None`, and the values of the controller's stores for the flags: `whole_batches`, `stream` and `managed` are
`True`, and both caps are numbers. `opening` is `None` or the tuple `(key, masks, old_session)`,
whose row gets 8 attempts (`openingRow`).

The refusals that read `direction`, `profile`, `strict` and `status` are choices of the environment,
and the leaves that write the rows of `config` and `options` leave these values out, with the flag
`anchor` and `CONTROL_VERSION`. The theorem does not say what Python stores for them;
`profile_sources` checks the values that the two callers pass. -/
theorem provision_sem (C : Crypto) (meth : Methods) (gens : Gens)
    (direction profile anchor strict status : Val) (hanchor : anchor ≠ .none) (path : Slot)
    (role : Role) (seed : Bytes) (session checks answers : Nat)
    (opening : Option (Bytes × Bytes × Nat)) (depth starts cap : Nat) :
    run meth gens ["path", "role", "seed", "direction", "profile", "session", "max_checks",
        "max_answers", "anchor", "strict", "status", "opening", "depth", "whole_batches",
        "rotation_starts", "session_cap", "stream", "managed"] (provisionAst C)
      [enc path, enc role, enc seed, direction, profile, enc session, enc checks, enc answers, anchor,
        strict, status, openingVal opening, enc depth, .bool true, enc starts, enc cap, .bool true,
        .bool true] =
      enc <$> provision path role seed session checks answers (openingRow opening) depth starts
        cap := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,
    provisionAst,provision]
  refine bind_ext fun _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  iterate 7 refine bind_ext fun _ => ?_
  rw [map_cleanup,map_cleanup]
  refine congrArg (fun b => cleanup b _) ?_
  simp only [map_bind]
  refine bind_ext fun _ => ?_
  rw [transaction_keep _ ["path","anchor","stream","identity"] _ _ (by
    intro o
    cases o with
    | next L g => simp [Out.keep,Locals.keep]
    | ret v => rfl)]
  refine transaction_bind_congr _ _ _ (fun i : Nat => Out.next (fun x =>
    if x = "path" then some (enc path) else if x = "anchor" then some anchor else
    if x = "stream" then some (.bool true) else if x = "identity" then some (enc i) else none) none)
    _ _ ?_ ?_
  · simp only [map_bind]
    refine bind_ext fun _ => ?_
    refine bind_ext fun _ => ?_
    refine loop_each meth gens bad ["i"] _ _
      (fun (_ : Unit) (loc : Locals) => ∀ x, x ≠ "i" → x ≠ "offset" → loc x = argsEnv ["masks", "path", "role", "seed",
          "direction", "profile", "session", "max_checks", "max_answers", "anchor", "strict",
          "status", "opening", "depth", "whole_batches", "rotation_starts", "session_cap", "stream",
          "managed"] [enc (2144 : Nat), enc path, enc role, enc seed, direction, profile,
          enc session, enc checks, enc answers, anchor, strict, status, openingVal opening,
          enc depth, .bool true, enc starts, enc cap, .bool true, .bool true] x) ?_ (List.range 8) () _ _ _ ?_ ?_
    · intro _ loc i k k' h hk
      have e1 := h "masks" (by decide) (by decide)
      have e2 := h "path" (by decide) (by decide)
      have e3 := h "seed" (by decide) (by decide)
      simp [argsEnv] at e1 e2 e3
      simp [bindNames,exec,execOne,evalE,evalL,lookupM,Locals.set,e1,e2,e3]
      refine bind_ext fun _ => hk () _ fun x hx hy => ?_
      simp [Locals.set,hx,hy,h x hx hy]
    · intro _ loc h
      have e := fun x hx hy => h x hx hy
      have e1 := e "path" (by decide) (by decide)
      have e2 := e "role" (by decide) (by decide)
      have e3 := e "opening" (by decide) (by decide)
      have e4 := e "depth" (by decide) (by decide)
      have e5 := e "whole_batches" (by decide) (by decide)
      have e6 := e "rotation_starts" (by decide) (by decide)
      have e7 := e "session_cap" (by decide) (by decide)
      have e8 := e "stream" (by decide) (by decide)
      have e9 := e "managed" (by decide) (by decide)
      have e10 := e "anchor" (by decide) (by decide)
      have e11 := e "max_checks" (by decide) (by decide)
      have e12 := e "max_answers" (by decide) (by decide)
      simp [argsEnv] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
      simp [e1,e2,e3,e4,e5,e6,e7,e8,e9,e11,e12,cmp_isNot_opening]
      cases opening with
      | none =>
        simp [openingRow,Out.keep,Locals.keep,Locals.set,e1,e8,e10]
      | some o =>
        obtain ⟨k,m,s⟩ := o
        simp [openingRow,opening_row,Out.keep,Locals.keep,Locals.set,e1,e8,e10]
    · intro x hx hy
      simp [argsEnv,Locals.set]
  · intro i
    simp [Out.andThen,cmp_isNot_some _ hanchor]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
