import BCRun.Loop
import BCRun.Step
import BCRun.Options

set_option autoImplicit false

/-!
Blocks that only read the store of an endpoint. The translation is used through four facts about its run (`Reads`), so
the reads of Python need not stand beside the reads of the translation.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Part)

/-! ### Frozen methods of an endpoint that read its store -/

def onContents (x : Option Store) (k : Store → St → Res St) (s : St) : Res St :=
  match x with
  | some x => k x s
  | none => throwC .SqlOperational s
def onConnCell (c : Option Cell) (k : Store → St → Res St) (s : St) : Res St :=
  match c with
  | some (.conn p opened _) =>
    if opened = false then throwC .SqlProgramming s else
    reading .SqlOperational (fun s => onContents (storeIn s.world p) k s) s
  | _ => odd "endpoint" s
def onField (v : Option V) (k : Store → St → Res St) (s : St) : Res St :=
  match v with
  | some (.obj (.ref i)) => onConnCell (s.cell i) k s
  | _ => odd "endpoint" s
@[bc] theorem onStore_eq (self : V) (k : Store → St → Res St) (s : St) :
    onStore self k s = onField (field s self n!"db") k s := rfl
section
variable (i n : Nat) (p : Part) (opened : Bool) (k : Store → St → Res St) (s : St) (x : Store)
@[bc] theorem onField_ref : onField (some (.obj (.ref i))) k s = onConnCell (s.cell i) k s := rfl
@[bc] theorem onConnCell_conn : onConnCell (some (.conn p opened n)) k s =
    if opened = false then throwC .SqlProgramming s else
    reading .SqlOperational (fun s => onContents (storeIn s.world p) k s) s := rfl
@[bc] theorem onContents_some : onContents (some x) k s = k x s := rfl
@[bc] theorem onContents_none : onContents none k s = throwC .SqlOperational s := rfl
end

/-- The program `t` only reads the store of `r`: it returns `v x` for the store `x`, it raises if there is no store, and
its first read can fail. -/
structure Reads {α : Type} (q : Prop) (t : HM α) (r : Ref) (w : World) (u : Supply) (v : Store → α) : Prop where
  ok : ∀ x, w.store r = some x → Runs q t w u (.ok (v x)) w u
  no : w.store r = none → Runs q t w u .raised w u
  refused : ¬q → Runs q t w u .raised w u
  lost : ¬q → Runs q t w u .died w u

/-- `op` in a block that only reads: `hr : Reads ..` is in the context. The exceptions leave
`w' = w ∧ s'.world = s.world ∧ Grow [] s s'`. -/
macro "opR" e:ident : tactic => `(tactic| focus (
  disk $e he
  rotate_left
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) ‹_› (isExc _ _) (Reads.refused ‹Reads _ _ _ _ _ _›) ⟨rfl, rfl, by grows⟩
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl (Reads.lost ‹Reads _ _ _ _ _ _›) (Files.undone ‹Files _ _›)
  try simp only [bc] at he
  have hue := he.supply
  have hqe := he.next ‹_›
  clear he))

end BCRun
