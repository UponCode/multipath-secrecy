import Python.Joined.Whole
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open Py Py.Program
namespace Py.Joined
variable [Stop]
variable (C : Crypto) (n : Nat)

open Execution

/-- What a Python value returned for the command `c` shows, read back: the decoding of the value
at the type of the command, and for `settle` the value `None` (an application settlement) or the
string `'retired'` (a retirement). Commands that show nothing read nothing. -/
def readValue (c : Command) (x : Val) : Option Shown :=
  match c with
  | .start _ => Shown.frames <$> Dec.dec x
  | .receive _ _ => Shown.reply <$> Dec.dec x
  | .finish _ _ => Shown.verdict <$> Dec.dec x
  | .settle _ _ _ => match x with
    | .none => some (.settled false)
    | .str "retired" => some (.settled true)
    | _ => none
  | .recoverPrefix _ => Shown.recovered <$> Dec.dec x
  | .release _ _ => Shown.batch <$> Dec.dec x
  | .offer _ => Shown.document <$> Dec.dec x
  | .rotate _ _ => Shown.epoch <$> Dec.dec x
  | _ => none

/-! Examples of `readValue`: the two values of `settle`, and a command that shows nothing. -/
example : readValue (.settle .other .other (.val false)) .none = some (.settled false) := rfl
example : readValue (.settle .other .other (.val true)) (.str "retired") = some (.settled true) :=
  rfl
example : readValue .revoke .none = none := rfl

omit [Stop] in
private theorem frames (r : Loose Request) (xs : List Bytes) :
    readValue (.start r) (showVal (.frames xs)) = some (.frames xs) := by
  change Shown.frames <$> (xs.map enc).mapM Dec.dec = _
  rw [mapM_dec_enc' xs]; rfl

omit [Stop] in
private theorem back (m : Process) (e : Env) (c : Command) :
    ((m.next C c e).2.map showVal).bind (readValue c) = (m.next C c e).2 := by
  cases c <;> simp only [Process.next,Command.run,bind_run,pure_run]
  all_goals
    repeat' first | rfl | split
    all_goals
      rename_i he
      split at he <;> cases he
      simp only [Option.map_some,Option.bind_some]
      first
      | rfl
      | exact frames _ _
      | simp only [readValue,showVal,Shown.py,Round.round]
      | skip
  all_goals first | rfl | (rename_i a h; cases a <;> rfl)

variable (v root registry : Val)
/-- One step of `next` with its Python value read back by `readValue`. -/
def advance (m : Process) (e : Env) (c : Command) : Option (Process × Option Shown) :=
  (next C n v root registry m e c).map fun z => (z.1,z.2.bind (readValue c))

/-- The joined history over a list of commands with their environments: the process at the end
and, for each command, what its Python value shows (`none` for a command that shows nothing);
`none` if a step has none. -/
def history (m : Process) : List Call → Option (Process × List (Option Shown))
  | [] => some (m,[])
  | (c,e)::cs => do
    let (m',x) ← advance C n v root registry m e c
    let (z,xs) ← history m' cs
    pure (z,x::xs)

variable (b : Boot)
/-- In the process after any list `pre` of translated commands from the translated provisioning
of any boot record, one step of `advance` is the translated step `Process.next`: the same process,
and the Python value reads back to what the translation shows. -/
theorem advance_eq (pre : List Call) (c : Command) (e : Env) :
    advance C n v root registry (b.process.history C pre).1 e c =
      some ((b.process.history C pre).1.next C c e) := by
  unfold advance Boot.process
  rw [next_eq,Option.map_some,back]

/-- **Whole histories of all eleven commands.** From the process after any list `pre` of translated
commands from the translated provisioning of any boot record, the joined history over any list
`cs` of commands is `trace` of the translated controller: the same process at the end and, for
each command, the same shown value or none. No condition on the commands or the world. -/
theorem history_eq (cs pre : List Call) :
    history C n v root registry (b.process.history C pre).1 cs =
      some (trace C (b.process.history C pre).1 cs) := by
  induction cs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨c,e⟩ := x
    specialize ih (pre ++ [(c,e)])
    rw [history_snoc] at ih
    simp [history,advance_eq,trace,ih]
end Py.Joined
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
