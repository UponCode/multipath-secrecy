import Python.Ast
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- The semantics of `site_ledger.witness`, called with every parameter bound (positional or by
keyword) to the encoding of a Lean value, equals the translation `witness` on those values.
The owner is passed as an `OwnerId` (`None` for the owner 0).
`path` is any Python value: the dump takes the table leaf `path is None` ↦ `false`, so this
statement does not cover the Python branch `path is None`; `witness_sem_path` does. Rows and
optional rows are encoded as in `ExtW.lean` (the nine columns of the query). -/
theorem witness_sem (C : Crypto) (meth : Methods) (gens : Gens) (path : Val) (pair : Nat) (epoch : Nat) (serial : Nat) (marks : Nat × Nat) (publish : Bool) (revoke : Bool) (owner : Nat) (claim : Bool) (expected : List Nat) (successor : Nat) (names : List Nat) (label : Option Nat) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim", "expected", "successor", "names", "label"] (witnessAst C) [path, enc pair, enc epoch, enc serial, enc marks, enc publish, enc revoke, enc (OwnerId.of owner), enc claim, enc expected, enc successor, enc names, enc label] = enc <$> witness pair epoch serial marks publish revoke owner claim expected successor names label := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,witnessAst,witness]
  all_goals py_close
  -- Inside the connection: the two transactions agree on their bodies.
  all_goals (apply transaction_congr; apply bind_ext; intro a; cases a)
  · simp
  · simp only [enc_some, decM_row, rowCols_epoch, rowCols_serial, rowCols_sender, rowCols_receiver,
      rowCols_revoked, rowCols_owner, rowCols_stamp, rowCols_low, rowCols_high, pure_bind]
    simp
    rename_i row
    -- `split` inside `py_close` exceeds the simp step limit on the whole tree: the short-circuit
    -- `or`/`and` of the eligibility arguments copy the rest of the body into six branches.
    -- Decide those tests first.
    cases revoke <;> simp
    by_cases he : row.stamp ∈ expected <;> simp [he]
    cases claim <;> by_cases hq : epoch = row.epoch <;> by_cases hs : row.sender ≤ marks.fst <;>
      simp [hq, hs]
    all_goals py_close

/-- The first statement of the Python function as written, `if path is None: return`, in place of
the table leaf `false`. -/
def witnessPathAst (C : Crypto) : List Stmt :=
  (.if_ (.cmp (.name "path") [.is_] [(.const .none)]) [(.ret (.const .none))] []) :: (witnessAst C).tail

/-- `exec` of two statement lists that differ only in their first statement, where the two first
statements have the same outcome. -/
theorem exec_cons_congr (meth : Methods) (gens : Gens) (y : M Out) (loc : Locals) (got : Option Out)
    (s t : Stmt) (ss : List Stmt) (h : execOne meth gens y loc got s = execOne meth gens y loc got t) :
    exec meth gens y loc got (s :: ss) = exec meth gens y loc got (t :: ss) := by
  simp only [exec, h]

/-- `witness_sem` with Python's own test `path is None`: when `path` is not `None` the semantics
of the function as written equals the translation. The hypothesis `path ≠ None` is the condition
under which the translation (which has no `path`) and Python agree. -/
theorem witness_sem_path (C : Crypto) (meth : Methods) (gens : Gens) (path : Val) (pair : Nat) (epoch : Nat) (serial : Nat) (marks : Nat × Nat) (publish : Bool) (revoke : Bool) (owner : Nat) (claim : Bool) (expected : List Nat) (successor : Nat) (names : List Nat) (label : Option Nat)
    (hp : path ≠ .none) :
    run meth gens ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim", "expected", "successor", "names", "label"] (witnessPathAst C) [path, enc pair, enc epoch, enc serial, enc marks, enc publish, enc revoke, enc (OwnerId.of owner), enc claim, enc expected, enc successor, enc names, enc label] = enc <$> witness pair epoch serial marks publish revoke owner claim expected successor names label := by
  rw [← witness_sem C meth gens path pair epoch serial marks publish revoke owner claim expected
    successor names label]
  have he : eqSem path .none = false := by
    cases path <;> (try cases ‹Obj›) <;> first | exact absurd rfl hp | rfl
  have hw : witnessAst C = (.if_ (.leaf (fun vs => match vs with | [] => do pure (enc (false)) | _ => bad) []) [(.ret (.const .none))] []) :: (witnessAst C).tail := rfl
  rw [run_args _ _ _ _ _ rfl]
  unfold witnessPathAst
  conv => rhs; rw [hw]
  congr 1
  apply exec_cons_congr
  simp [execOne, evalE, evalL, evalCmp, lookupM, argsEnv, cmpSem, he, exec]

/-! Boundary examples for `witness_sem_path`: with `path = None` Python returns `None` before it
opens the ledger, which the translation does not model, so the hypothesis cannot be dropped. -/

example (C : Crypto) (meth : Methods) (gens : Gens) :
    run meth gens ["path"] (witnessPathAst C) [.none] = pure .none := by
  simp [run, witnessPathAst, exec, execOne, evalE, evalCmp, lookupM, argsEnv, cmpSem, eqSem]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
