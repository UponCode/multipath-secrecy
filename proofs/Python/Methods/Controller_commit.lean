import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Controller._commit` as Python runs it equals the translation `Controller.commit`, for any
Python value `nv` of `names` whose truth value is that of the list `names` (a list or a tuple
of the names). The call of `site_ledger.witness` is specified with the values Python passes:
the registry path is the placeholder `.obj .other`, `expected=(self._stamp,)` is a one-element
tuple, and `label` is `None` when `names` is empty. The translation reads `self._label` also
when `names` is empty; that read changes nothing. -/
theorem Controller_commit_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (epoch serial : Nat) (marks : Nat × Nat) (pending : Nat) (names : List Nat) (nv : Val)
    (hnv : nv.test = pure (!names.isEmpty))
    (hc_witness : ∀ (pair owner s : Nat) (label : Option Nat),
      meth "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks, .bool true,
        .bool false, enc (OwnerId.of owner), .bool false, .tuple [enc s], enc pending, nv,
        enc label] =
      enc <$> witness pair epoch serial marks true false owner false [s] pending names label) :
    run meth gens ["self", "epoch", "serial", "marks", "pending", "names"] (Controller_commitAst C)
      [self, enc epoch, enc serial, enc marks, enc pending, nv] =
    enc <$> Controller.commit epoch serial marks pending names := by
  have h1 := fun p o s => hc_witness p o s none
  have h2 := fun p o s l => hc_witness p o s (some l)
  simp only [enc_none,enc_some] at h1 h2
  cases names with
  | nil =>
    simp only [List.isEmpty_nil,Bool.not_true] at hnv
    simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Controller_commitAst,Controller.commit,
      hnv,h1]
  | cons x xs =>
    simp only [List.isEmpty_cons,Bool.not_false] at hnv
    simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Controller_commitAst,Controller.commit,
      hnv,h2]

/-- The call as `_publish` makes it, with the list `names`. -/
theorem Controller_commit_sem_list (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (epoch serial : Nat) (marks : Nat × Nat) (pending : Nat) (names : List Nat)
    (hc_witness : ∀ (pair owner s : Nat) (label : Option Nat),
      meth "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks, .bool true,
        .bool false, enc (OwnerId.of owner), .bool false, .tuple [enc s], enc pending, enc names,
        enc label] =
      enc <$> witness pair epoch serial marks true false owner false [s] pending names label) :
    run meth gens ["self", "epoch", "serial", "marks", "pending", "names"] (Controller_commitAst C)
      [self, enc epoch, enc serial, enc marks, enc pending, enc names] =
    enc <$> Controller.commit epoch serial marks pending names :=
  Controller_commit_sem C meth gens self epoch serial marks pending names (enc names)
    (by cases names <;> rfl) hc_witness

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
