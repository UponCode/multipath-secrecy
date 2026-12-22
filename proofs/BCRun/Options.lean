import BCRun.Lib3b

set_option autoImplicit false

/-! `dict(db.execute("SELECT name, value FROM options"))`: the table `options` as a dictionary. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Store)

def optPairs (x : Store) : List (V × V) :=
  [(strV n!"anchor", nat 1), (strV n!"mark", nat x.mark), (strV n!"strict", nat 1),
   (strV n!"status", nat 0), (strV n!"closed", bit x.dev.closed), (strV n!"locked", bit x.dev.locked),
   (strV n!"abandoned", bit x.dev.abandoned), (strV n!"control", nat 2), (strV n!"depth", nat x.dev.depth),
   (strV n!"released", nat x.dev.released), (strV n!"whole_batches", nat 4),
   (strV n!"stream_phase", nat x.dev.phase), (strV n!"outstanding", nat x.dev.outstanding),
   (strV n!"session_cap", nat x.dev.sessionCap), (strV n!"last_accepted", nat x.dev.floor),
   (strV n!"max_starts", nat x.dev.startCap), (strV n!"starts", nat x.dev.starts)]

theorem rowsOf_map : ∀ rs : List (List V), rowsOf (rs.map .tup) = some rs
  | [] => rfl
  | r :: rs => by
    show (rowsOf (rs.map .tup)).map (r :: ·) = _
    rw [rowsOf_map rs]; rfl

/-- The names of the options are different, so the dictionary has the rows in their order. -/
theorem options_dict (x : Store) :
    ((rowsOf ((optionRows x).map .tup)).bind fun rs => (pairUp rs.flatten).bind (dictMake [])) = some (optPairs x) := by
  rw [rowsOf_map]
  show dictMake [] (optPairs x) = _
  simp only [optPairs, dictMake, bc, Option.bind_some]

theorem optPairs_phase (x : Store) : dictFind (.lit (.str n!"stream_phase")) (optPairs x) = some (some (nat x.dev.phase)) := by
  simp only [optPairs, bc]
theorem optPairs_outstanding (x : Store) :
    dictFind (.lit (.str n!"outstanding")) (optPairs x) = some (some (nat x.dev.outstanding)) := by
  simp only [optPairs, bc]

end BCRun
