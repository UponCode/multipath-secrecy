import Python.WitnessCall
set_option autoImplicit false

/-!
`site_ledger.witness` with the arguments of the calls in `Controller._commit` and
`Controller.__init__`, which `witness_sem` does not cover: these calls pass tuples (`expected=
(self._stamp,)`, `names=()`) where `witness_sem` takes lists, and `None` (the default of
`successor`) where it takes a number. The default `owner=None` is the owner 0 (`OwnerId`). Each theorem is proved for the body of the dump and then
for the body with Python's own first statement `if path is None: return`, for the registry path
of the controller, which is a value other than `None` (the placeholder `.obj .other`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- For a registry path other than `None` (the placeholder `.obj .other`), the body with
Python's own first statement `if path is None: return` runs as the body of the dump, whose first
statement is the table leaf `false`. -/
theorem witness_path_other (C : Crypto) (meth : Methods) (gens : Gens) (vs : List Val) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessPathAst C) (.obj .other :: vs) =
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessAst C) (.obj .other :: vs) := by
  have hw : witnessAst C = (.if_ (.leaf (fun vs => match vs with
      | [] => do pure (enc (false)) | _ => bad) []) [(.ret (.const .none))] []) ::
      (witnessAst C).tail := rfl
  unfold run witnessPathAst
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  conv => rhs; rw [hw]
  congr 1
  apply exec_cons_congr
  simp [execOne, evalE, evalL, evalCmp, lookupM, argsEnv, cmpSem, eqSem, exec]

/-- For every registry path other than `None`, the body with Python's own first statement
`if path is None: return` runs as the body of the dump. -/
theorem witness_path_ne (C : Crypto) (meth : Methods) (gens : Gens) (path : Val)
    (hp : path ≠ .none) (vs : List Val) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessPathAst C) (path :: vs) =
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessAst C) (path :: vs) := by
  have he : eqSem path .none = false := by
    cases path <;> (try cases ‹Obj›) <;> first | exact absurd rfl hp | rfl
  have hw : witnessAst C = (.if_ (.leaf (fun vs => match vs with
      | [] => do pure (enc (false)) | _ => bad) []) [(.ret (.const .none))] []) ::
      (witnessAst C).tail := rfl
  unfold run witnessPathAst
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  conv => rhs; rw [hw]
  congr 1
  apply exec_cons_congr
  simp [execOne, evalE, evalL, evalCmp, lookupM, argsEnv, cmpSem, he, exec]

/-- `witness` as `Controller._commit` calls it when `_publish` passes the default `names=()`:
`publish=True`, `owner=self._owner`, `expected=(self._stamp,)` (a one-element tuple),
`successor=pending`, `names=()` (the empty tuple) and `label`, which the function reads only
when `names` is not empty. -/
theorem witness_commit (C : Crypto) (meth : Methods) (gens : Gens) (path : Val)
    (pair epoch serial : Nat) (marks : Nat × Nat) (owner s pending : Nat) (label : Option Nat) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessAst C)
      [path, enc pair, enc epoch, enc serial, enc marks, .bool true, .bool false, enc (OwnerId.of owner),
        .bool false, .tuple [enc s], enc pending, .tuple [], enc label] =
    enc <$> witness pair epoch serial marks true false owner false [s] pending [] label := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,
    Val.truthy,witnessAst,witness]
  all_goals py_close
  all_goals (apply transaction_congr; apply bind_ext; intro a; cases a)
  all_goals try (simp; done)
  all_goals
    simp only [enc_some, decM_row, rowCols_epoch, rowCols_serial, rowCols_sender, rowCols_receiver,
      rowCols_revoked, rowCols_owner, rowCols_stamp, pure_bind]
    simp
    rename_i row
    by_cases he : row.stamp = s <;> simp [he]
    all_goals (by_cases hq : epoch = row.epoch <;> by_cases hs : row.sender ≤ marks.fst <;>
      simp [hq, hs])
    all_goals py_close

set_option maxHeartbeats 1000000 in
/-- `witness` as `Controller._commit` calls it when `_publish` passes a list of names: `publish=True`,
`owner=self._owner`, `expected=(self._stamp,)` (a one-element tuple), `successor=pending`, the
names and `label`, which the function reads only when `names` is not empty. -/
theorem witness_commit_names (C : Crypto) (meth : Methods) (gens : Gens) (path : Val)
    (pair epoch serial : Nat) (marks : Nat × Nat) (owner s pending : Nat) (names : List Nat)
    (label : Option Nat) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessAst C)
      [path, enc pair, enc epoch, enc serial, enc marks, .bool true, .bool false, enc (OwnerId.of owner),
        .bool false, .tuple [enc s], enc pending, enc names, enc label] =
    enc <$> witness pair epoch serial marks true false owner false [s] pending names label := by
  cases names <;>
    simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,
      Val.truthy,witnessAst,witness]
  all_goals py_close
  all_goals (apply transaction_congr; apply bind_ext; intro a; cases a)
  all_goals try (simp; done)
  all_goals
    simp only [enc_some, decM_row, rowCols_epoch, rowCols_serial, rowCols_sender, rowCols_receiver,
      rowCols_revoked, rowCols_owner, rowCols_stamp, pure_bind]
    simp
    rename_i row
    by_cases he : row.stamp = s <;> simp [he]
    all_goals (by_cases hq : epoch = row.epoch <;> by_cases hs : row.sender ≤ marks.fst <;>
      simp [hq, hs])
    all_goals py_close

/-- `witness` as `Controller.__init__` calls it on a revoked policy: `revoke=True` and every
other keyword parameter at its default (`False`, `None`, `()`). The translation receives `0` for
`owner` and `successor`, which it does not read when `revoke` is true. -/
theorem witness_revoke (C : Crypto) (meth : Methods) (gens : Gens) (path : Val)
    (pair epoch serial : Nat) (marks : Nat × Nat) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessAst C)
      [path, enc pair, enc epoch, enc serial, enc marks, .bool false, .bool true, .none,
        .bool false, .tuple [], .none, .tuple [], .none] =
    enc <$> witness pair epoch serial marks false true 0 false [] 0 [] none := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,
    Val.truthy,witnessAst,witness]
  all_goals py_close
  all_goals (apply transaction_congr; apply bind_ext; intro a; cases a)
  all_goals simp

/-- `witness` as `Controller.__init__` calls it to claim the pair: `owner=self._owner`,
`claim=True`, `expected` the list that `_history` returns, and the defaults `successor=None`,
`names=()`, `label=None`, which the function does not read when `publish` is false. -/
theorem witness_claim (C : Crypto) (meth : Methods) (gens : Gens) (path : Val)
    (pair epoch serial : Nat) (marks : Nat × Nat) (owner : Nat) (h : List Nat) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
      "expected", "successor", "names", "label"] (witnessAst C)
      [path, enc pair, enc epoch, enc serial, enc marks, .bool false, .bool false, enc (OwnerId.of owner),
        .bool true, enc h, .none, .tuple [], .none] =
    enc <$> witness pair epoch serial marks false false owner true h 0 [] none := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,
    Val.truthy,witnessAst,witness]
  all_goals py_close
  all_goals (apply transaction_congr; apply bind_ext; intro a; cases a)
  all_goals try (simp; done)
  all_goals
    simp only [enc_some, decM_row, rowCols_epoch, rowCols_serial, rowCols_sender, rowCols_receiver,
      rowCols_revoked, rowCols_stamp, pure_bind]
    simp
    rename_i row
    by_cases he : row.stamp ∈ h <;> simp [he]
    all_goals (by_cases hq : epoch = row.epoch <;> by_cases hs : row.sender ≤ marks.fst <;>
      simp [hq, hs])
    all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
