import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Controller.revoke` as Python runs it equals the translation `Controller.revoke`, from every
environment and every world, given that `site_ledger.witness` called with `revoke=True` is the
translation's (`hc_witness`, with the values Python passes: the registry path of the controller,
the placeholder `.obj .other`; the pair and the epoch of the controller memory, the serial 0, the
marks `(0, 0)`, `revoke=True`, and the defaults `publish=False`, `owner=None`, `claim=False`,
`expected=()`, `successor=None`, `names=()` and `label=None`). The hypothesis is stated for every
pair, epoch, serial and marks; the proof uses it only at the serial 0 and the marks `(0, 0)`.
Python returns `None`.

* The two blocks `try: ... except Exception as exc: local_error = exc` (and `site_error`) are
  catching `try` statements (`Stmt.tryExcept`). Exceptions carry no type in the model, so each
  handler runs on every exception of its body, as the translation's `attempt` does; a lost
  process passes through both. In the handler `exc` is the placeholder `.obj .other`, which is
  not `None`.
* `if self._registry is not None` is the table leaf `true` (the controller's registry is a
  configured path); the translation has no such test.
* `updated.rowcount` is the value of the table leaf of the update (`_x.rowcount` is represented
  by `x`, the row count).
* `status = ...`, which the translation drops, is computed; the operands of the two `raise`
  statements are not evaluated (the dump checks that they have no effect). -/
theorem Controller_revoke_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (hc_witness : ∀ (p d s : Nat) (m : Nat × Nat),
      meth "witness" [.obj .other, enc p, enc d, enc s, enc m, .bool false, .bool true, .none,
        .bool false, .tuple [], .none, .tuple [], .none] =
      enc <$> witness p d s m false true 0 false [] 0 [] none) :
    run meth gens ["self"] (Controller_revokeAst C) [self] = enc <$> Controller.revoke := by
  have hw : ∀ (p d : Nat), meth "witness" [.obj .other, enc p, enc d, enc (0 : Nat),
      .tuple [enc (0 : Nat), enc (0 : Nat)], .bool false, .bool true, .none, .bool false,
      .tuple [], .none, .tuple [], .none] =
      enc <$> witness p d 0 (0,0) false true 0 false [] 0 [] none :=
    fun p d => hc_witness p d 0 (0,0)
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,
    Controller_revokeAst,Controller.revoke,hw]
  apply bind_ext; intro _
  refine catchRaised_bind _ _ _ _ _ ?_ ?_ ?_
  · simp
  · apply okAll_transaction
    apply okAll_bind; intro t
    apply okAll_bind; intro u
    refine okAll_ite _ _ _ _ ?_ (okAll_raise _)
    apply okAll_pure
    simp
    refine catchRaised_bind _ _ _ _ _ ?_ ?_ ?_
    · simp
    · apply okAll_bind; intro p
      apply okAll_bind; intro d
      apply okAll_map
      intro _
      simp [Locals.set, cmpSem, eqSem]
    · simp [Locals.set, Locals.del, cmpSem, eqSem]
  · simp
    refine catchRaised_bind _ _ _ _ _ ?_ ?_ ?_
    · simp
    · apply okAll_bind; intro p
      apply okAll_bind; intro d
      apply okAll_map
      intro _
      simp [Locals.set, Locals.del, cmpSem, eqSem]
    · simp [Locals.set, Locals.del, cmpSem, eqSem]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
