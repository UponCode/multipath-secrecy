import Python.Witness
import Python.Kept
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `site_ledger.witness` as `Controller._authorize` calls it: the registry path, four
positional arguments, `owner=` and `expected=(stamp,)` by keyword, every other keyword parameter
at its default (`False`, `None`, `()`). The translation receives the same values, with `0` for the
default `None` of `successor`, `[]` for `names` and `none` for `label`; it reads none of the
three when `publish` is false. The owner is an `OwnerId` (`None` for the owner 0). The dump is the one with the table leaf for `path is None`. -/
theorem witness_auth (C : Crypto) (meth : Methods) (gens : Gens) (path : Val)
    (pair epoch serial : Nat) (marks : Nat × Nat) (owner s : Nat) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessAst C)
      [path, enc pair, enc epoch, enc serial, enc marks, .bool false, .bool false, enc (OwnerId.of owner),
        .bool false, .tuple [enc s], .none, .tuple [], .none] =
    enc <$> witness pair epoch serial marks false false owner false [s] 0 [] none := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,
    Val.truthy,witnessAst,witness]
  all_goals py_close
  all_goals (apply transaction_congr; apply bind_ext; intro a; cases a)
  · simp
  · simp only [enc_some, decM_row, rowCols_epoch, rowCols_serial, rowCols_sender, rowCols_receiver,
      rowCols_revoked, rowCols_owner, rowCols_stamp,   pure_bind]
    simp
    rename_i row
    by_cases he : row.stamp = s <;> simp [he]
    all_goals (by_cases hq : epoch = row.epoch <;> by_cases hs : row.sender ≤ marks.fst <;>
      simp [hq, hs])
    all_goals py_close

/-- The same with Python's own first statement `if path is None: return`, for the registry
path of the controller, which is a value other than `None`. -/
theorem witness_auth_path (C : Crypto) (meth : Methods) (gens : Gens)
    (pair epoch serial : Nat) (marks : Nat × Nat) (owner s : Nat) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessPathAst C)
      [.obj .other, enc pair, enc epoch, enc serial, enc marks, .bool false, .bool false,
        enc (OwnerId.of owner),
        .bool false, .tuple [enc s], .none, .tuple [], .none] =
    enc <$> witness pair epoch serial marks false false owner false [s] 0 [] none := by
  rw [← witness_auth C meth gens (.obj .other) pair epoch serial marks owner s]
  have hw : witnessAst C = (.if_ (.leaf (fun vs => match vs with | [] => do pure (enc (false)) | _ => bad) []) [(.ret (.const .none))] []) :: (witnessAst C).tail := rfl
  rw [run_args _ _ _ _ _ rfl]
  unfold witnessPathAst
  conv => rhs; rw [hw]
  congr 1
  apply exec_cons_congr
  simp [execOne, evalE, evalL, evalCmp, lookupM, argsEnv, cmpSem, eqSem, exec]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
