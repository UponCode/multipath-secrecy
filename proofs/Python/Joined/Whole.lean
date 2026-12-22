import Python.CommandTrees
import Python.PyHistory
import JournalGame
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open Py Py.Program
namespace Py.Joined
variable [Stop]
variable (C : Crypto) (n : Nat)

open Execution

/-- The Python value of what the translated controller shows, for all eleven commands: a batch is
its encoding `enc b` (where `Shown.py` has `None`), everything else is `Shown.py`. -/
def showVal : Shown → Val
  | .batch b => enc b
  | x => x.py

/-- The position that the joined history passes to Python's `settle`: a position with a Python
value (`posVal`) is itself; any other one (a `StreamPosition` whose fields have other types or
are negative) is represented by `.other`, the placeholder `.obj .other` of a value that is not a
`StreamPosition`. No such position equals an outstanding spot of the translation
(`settle_normal`); in CPython it fails the type tests of `settle` or its comparison with the
outstanding position, as `.other` does, which is read from the source, not proved. -/
def normal (p : Loose Position) : Loose Position :=
  if (posVal p).isSome then p else .other

omit [Stop] in
/-- Every normalized position has a Python value. -/
theorem normal_ok (p : Loose Position) : (posVal (normal p)).isSome = true := by
  unfold normal
  split
  · assumption
  · rfl

omit [Stop] in
/-- The translation compares a normalized position with an outstanding spot as the position
itself. -/
theorem compare_normal (p : Loose Position) (s : Option Spot) :
    samePosition (normal p) s = samePosition p s := by
  unfold normal
  split
  · rfl
  · rename_i h
    cases p with
    | other => rfl
    | val q =>
      cases s with
      | none => rfl
      | some t =>
        have ne : q ≠ ⟨.val t.session,.val t.generation,.val t.name⟩ := by
          intro eq
          subst q
          simp [posVal] at h
        simp [samePosition,ne]

omit [Stop] in
/-- The translation's `Controller.settle` gives the same computation on `normal p` as on `p`. -/
theorem settle_normal (r : Loose Request) (p : Loose Position) (b : Loose Bool) :
    Controller.settle r (normal p) b = Controller.settle r p b := by
  simp only [Controller.settle,compare_normal]

/-! Examples of `normal`: a position with a Python value is kept; one with a negative field or a
field of another type becomes `.other`. -/
example : normal (.val ⟨.val 3, .val 1, .val 12⟩) = .val ⟨.val 3, .val 1, .val 12⟩ := rfl
example : normal (.val ⟨.val 3, .val (-1), .val 12⟩) = .other := rfl
example : normal (.val ⟨.other, .val 1, .val 12⟩) = .other := rfl
example : normal .other = .other := rfl

variable (v root registry : Val)

/-- One command of the joined history, for all eleven commands. Every command except `close` and
`construct` is, while the controller runs, one call of its entry in the program `prog` on encoded
arguments (`Process.pyCall`, as `Process.pyNext` makes them), with calls at most `n+7` deep: a
value is kept (except that of `revoke`), `raised` leaves the controller running and shows nothing,
a lost process ends it. `construct` is one call of `Controller.open`, after which `raised` ends the
process as well; `close` calls nothing and ends the process. `release`, `offer` and `rotate` are the calls of the
entries `Controller.release`, `Controller.offer` and `Controller.rotate` of `progTree`, whose
bodies are the dumped ones (`controller_release_composed` and the others of
`Python.CommandTrees`); `settle r p b` is `Process.pyNext` on `settle r (normal p) b`, so a
position with no Python value is represented by `.other`; every other command is
`Process.pyNext`. `v` is the controller object, and `root` and `registry` are the constructor's
arguments. -/
def next (m : Process) (e : Env) : Command → Option (Process × Option Val)
  | .release r xs => some (m.pyCall C (n+7) e "Controller.release" [v, enc r, enc xs])
  | .offer r => some (m.pyCall C (n+7) e "Controller.offer" [v, enc r])
  | .rotate r t => some (m.pyCall C (n+7) e "Controller.rotate" [v, enc r, enc t])
  | .settle r p b => m.pyNext C (n+7) v root registry e (.settle r (normal p) b)
  | c => m.pyNext C (n+7) v root registry e c

omit [Stop] in
private theorem old_view (m : Process) (e : Env) (c : Command) (h : c.Covered) :
    (m.next C c e).2.map Shown.py = (m.next C c e).2.map showVal := by
  cases c <;> try exact False.elim h
  all_goals
    simp only [Process.next,Command.run,bind_run,pure_run]
    repeat' first | rfl | split
    all_goals rename_i he; split at he <;> cases he <;> rfl

/-- One call of a command: when, while the controller runs, the entry of `prog` gives the encoding
of what the translated method `t` returns in the world of the process, and `showVal` writes that
value as its encoding, the call takes the step of the translated `Process.next` and returns
`showVal` of what it shows. A process that is not running is left as it is on both sides. -/
private theorem call_next {α : Type} [Enc α] (m : Process) (e : Env) (f : String) (args : List Val)
    (t : M α) (g : α → Shown) (hg : ∀ a, showVal (g a) = enc a) (c : Command)
    (hc : ∀ w, Command.run C c e w = ((fun a => some (g a)) <$> t) e w)
    (hn : m.next C c e = if m.live then
        match Command.run C c e m.world with
        | (.ok x,_,v) => (⟨v,true⟩,x)
        | (.raised,_,v) => (⟨v,true⟩,none)
        | (.died,_,v) => (⟨v.lost,false⟩,none)
      else (m,none))
    (h : m.live = true → (prog C (n+7)).1 f args e m.world = (enc <$> t) e m.world) :
    m.pyCall C (n+7) e f args = ((m.next C c e).1, (m.next C c e).2.map showVal) := by
  rw [hn]
  unfold Process.pyCall
  by_cases hl : m.live = true
  · simp only [hl, ↓reduceIte]
    rw [h hl, hc, map_run, map_run]
    rcases t e m.world with ⟨r,e',w'⟩
    cases r <;> simp [hg]
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.map_none]

variable (client purpose label limit starts sessions : Nat) (e0 : Env)
local notation "base" => provisioned client purpose label limit starts sessions e0

/-- **One step of the joined history for every command.** In the process after any list `pre` of
commands of the translated controller from the translated provisioning (`provisioned`, any
parameters and environment), one step of `next` on any of the eleven commands with any
environment takes the step of the translated `Process.next` and returns the Python value
(`showVal`) of what it shows. No condition on the command, its arguments or the world; `n`,
`v`, `root` and `registry` are any. -/
theorem next_eq (pre : List Call) (c : Command) (e : Env) :
    next C n v root registry ((base).history C pre).1 e c =
      some ((((base).history C pre).1.next C c e).1,
        (((base).history C pre).1.next C c e).2.map showVal) := by
  have old (z : Command) (h : z.Covered) :=
    (pyNext_eq C client purpose label limit starts sessions e0 n v root registry pre z e h).trans
      (congrArg (fun a => some (((((base).history C pre).1.next C z e).1),a))
        (old_view C _ e z h))
  cases c with
  | settle r p b =>
    rw [next,old (.settle r (normal p) b) (normal_ok p)]
    simp only [Process.next,Command.run,settle_normal]
  | release r xs =>
    exact congrArg some (call_next C n _ e _ _ _ .batch (fun _ => rfl) (.release r xs)
      (fun _ => rfl) rfl fun _ => by rw [controller_release_composed C (n+1) v r xs])
  | offer r =>
    exact congrArg some (call_next C n _ e _ _ _ .document (fun _ => rfl) (.offer r)
      (fun _ => rfl) rfl fun _ => by rw [controller_offer_composed C n v r])
  | rotate r t =>
    exact congrArg some (call_next C n _ e _ _ _ .epoch (fun _ => rfl) (.rotate r t)
      (fun _ => rfl) rfl fun _ => by rw [controller_rotate_composed C (n+1) v r t])
  | close => exact old .close trivial
  | construct p => exact old (.construct p) trivial
  | start r => exact old (.start r) trivial
  | receive r f => exact old (.receive r f) trivial
  | finish r a => exact old (.finish r a) trivial
  | recoverPrefix r => exact old (.recoverPrefix r) trivial
  | revoke => exact old .revoke trivial
end Py.Joined
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
