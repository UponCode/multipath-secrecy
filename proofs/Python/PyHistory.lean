import Python.Reachable
set_option autoImplicit false

/-!
# The Python controller over whole histories

`Process.history` (`HostHistory`) runs the translated controller over a list of commands, and
`every_history` (`HostBase`) relates what it shows to a history of the specification. Here the
same process runs the Python model: each command other than closing calls its entry in `prog`
(`Python.Program`) on encoded arguments, the position of `settle` given by `posVal`, and the
process keeps the Python value it returns. In these entries the dumped bodies run as Python, and
so does the decorator `_guard` of `start`, `receive`, `finish` and `recover_prefix`: its wrapper
(`guardAst`, written by hand from the text of `_guard`, which `scripts/python_dump.py` locks by
a hash) calls the body, then the
dumped `_publish`. The leaves of the dump keep the translation's meaning. Calls may be `n+7` deep: `receive` and `finish` need
seven, the wrapper included.

This file covers eight of the eleven commands (`Command.Covered`): construction, closing, `start`,
`receive`, `finish`, `recover_prefix`, `revoke`, and `settle` with any `retire_pair` and a
position that has a Python value. `Process.pyNext` has no step for `release`, `offer` and
`rotate`; `Python.Joined` joins all eleven commands, those three as calls of their entries in
`prog` as well (`Python.CommandTrees`). `revoke` and the retirement branch of `settle` use the
catching `try` of the model, whose `except Exception` catches every exception (exceptions carry
no type).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open Py Py.Program
variable [Stop]

/-- The Python value of a position given by a caller: `.obj .other` for a value that is not a
`StreamPosition` (`Loose.other`; `.obj .other` is the one placeholder for all such values), and
the stream position (`.obj (.spot s)`) for one whose session has Python's type (`bytes`, a natural
number in the translation) and whose generation and name are integers at least 0. Other
positions, with fields of other types or negative fields, have no value in `Val` (`none`). -/
def posVal : Loose Position → Option Val
  | .other => some (.obj .other)
  | .val ⟨.val s, .val g, .val k⟩ =>
    if 0 ≤ g ∧ 0 ≤ k then some (.obj (.spot ⟨s, g.toNat, k.toNat⟩)) else none
  | .val _ => none

/-- The commands of this file: those whose Python call tree has a composed theorem for every
argument. A `settle` is covered, with any `retire_pair`, when the position has a Python value.
`release`, `offer` and `rotate` are covered by `Python.Joined`, not here. -/
def Command.Covered : Command → Prop
  | .construct _ | .close | .start _ | .receive _ _ | .finish _ _ | .recoverPrefix _ | .revoke =>
    True
  | .settle _ p _ => (posVal p).isSome = true
  | .release _ _ | .offer _ | .rotate _ _ => False

/-- The Python value of what the translated controller shows: the encoding of the value that the
composed theorems state. `settled` is `settleVal`: the string `'retired'` after a retirement
(`settled true`), `None` after an application settlement (`settled false`). The values of
`release`, `offer` and `rotate`, which no covered command shows, are given the encodings of their
types where these exist and `None` for a batch. -/
def Shown.py : Shown → Val
  | .frames xs => enc xs
  | .reply a => enc a
  | .verdict b => enc b
  | .recovered x => enc x
  | .settled b => settleVal b
  | .batch _ => .none
  | .document d => enc d
  | .epoch k => enc k

/-- One call of the Python controller in a running process, as `Process.next` runs one command
of the translation: a raised exception leaves the controller running and shows nothing, a lost
process ends it. -/
def Process.pyCall (C : Crypto) (N : Nat) (m : Process) (e : Env) (f : String) (args : List Val) :
    Process × Option Val :=
  if m.live then
    match (prog C N).1 f args e m.world with
    | (.ok x,_,u) => (⟨u,true⟩,some x)
    | (.raised,_,u) => (⟨u,true⟩,none)
    | (.died,_,u) => (⟨u.lost,false⟩,none)
  else (m,none)

/-- One command of the Python controller with its surroundings, as `Process.next`: the controller
object is `v`, and the constructor gets `root`, the pair and `registry`. Closing ends the process
without a call. The constructor runs on a process whose handles are cleared; an exception that it
raises ends the process, as a lost process does. `revoke` returns `None`, which the translation does not show (`Command.run`), so
its value is not kept. `none` for a command that `Command.Covered` excludes. -/
def Process.pyNext (C : Crypto) (N : Nat) (v root registry : Val) (m : Process) (e : Env) :
    Command → Option (Process × Option Val)
  | .close => some (⟨m.world.lost,false⟩,none)
  | .construct p =>
    some (match (prog C N).1 "Controller.open" [v, root, enc p, registry] e m.world.lost with
      | (.ok _,_,u) => (⟨u,true⟩,none)
      | (.raised,_,u) | (.died,_,u) => (⟨u.lost,false⟩,none))
  | .start r => some (m.pyCall C N e "Controller.start" [v, enc r])
  | .receive r f => some (m.pyCall C N e "Controller.receive" [v, enc r, enc f])
  | .finish r a => some (m.pyCall C N e "Controller.finish" [v, enc r, enc a])
  | .recoverPrefix r => some (m.pyCall C N e "Controller.recoverPrefix" [v, enc r])
  | .settle r p q => (posVal p).map fun x => m.pyCall C N e "Controller.settle" [v, enc r, x, enc q]
  | .revoke => some ((m.pyCall C N e "Controller.revoke" [v]).1, none)
  | .release _ _ | .offer _ | .rotate _ _ => none

/-- The Python controller over a list of commands with their environments: the process at the
end and the Python values it returned, in order; `none` if a command is not covered. -/
def Process.pyHistory (C : Crypto) (N : Nat) (v root registry : Val) (m : Process) :
    List (Command × Env) → Option (Process × List Val)
  | [] => some (m,[])
  | (c,e)::rest =>
    match m.pyNext C N v root registry e c with
    | none => none
    | some (n,x) =>
      match n.pyHistory C N v root registry rest with
      | none => none
      | some (z,xs) => some (z,x.toList ++ xs)

/-- The process after `provision_pair` run as Python: its files, with no controller running,
however the provisioning ended. -/
def pyProvisioned (C : Crypto) (N : Nat) (root registry : Val)
    (client purpose label limit starts sessions : Nat) (e : Env) : Process :=
  ⟨((prog C N).1 "provisionPair"
      [root, enc client, enc purpose, enc label, enc limit, enc starts, enc sessions, registry]
      e .empty).2.2.lost,false⟩

/-- Python provisioning ends in the process of the translated provisioning, for a registry other
than `None` and `1 ≤ label + sessions` (the last label `label + sessions - 1` is not negative, so
Python and the translation compute it alike). -/
theorem pyProvisioned_eq (C : Crypto) (n : Nat) (root registry : Val) (hreg : registry ≠ .none)
    (client purpose label limit starts sessions : Nat) (hpos : 1 ≤ label + sessions) (e : Env) :
    pyProvisioned C (n+7) root registry client purpose label limit starts sessions e =
      provisioned client purpose label limit starts sessions e := by
  unfold pyProvisioned provisioned
  rw [provisionPair_composed C (n+1) root registry hreg client purpose label limit starts sessions
      hpos,
    map_run]
  rcases provisionPair client purpose label limit starts sessions e .empty with ⟨r,e',w'⟩
  cases r <;> rfl

omit [Stop] in
/-- A position with a Python value decodes back to itself. -/
theorem posVal_dec (p : Loose Position) (x : Val) (h : posVal p = some x) :
    (Dec.dec x : Option (Loose Position)) = some p := by
  cases p with
  | other => cases h; rfl
  | val q =>
    obtain ⟨a,b,c⟩ := q
    cases a <;> cases b <;> cases c <;> simp only [posVal, reduceCtorEq] at h
    rename_i s g k
    by_cases hg : 0 ≤ g ∧ 0 ≤ k
    · simp only [hg, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      show some (Loose.val (⟨.val s, .val (g.toNat : Int), .val (k.toNat : Int)⟩ : Position)) = _
      rw [Int.toNat_of_nonneg hg.1, Int.toNat_of_nonneg hg.2]
    · simp only [hg, ↓reduceIte, reduceCtorEq] at h

omit [Stop] in
/-- The process after commands `pre` and one more is one step of the process after `pre`. -/
theorem history_snoc (C : Crypto) (m : Process) (pre : List (Command × Env)) (c : Command)
    (e : Env) : (m.history C (pre ++ [(c,e)])).1 = ((m.history C pre).1.next C c e).1 := by
  induction pre generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨c',e'⟩ := hd
    exact ih _

/-- One live call: when the Python call gives `Shown.py ∘ g` of what the translated command `t`
gives, the Python process takes the step of the translated process and returns the Python value
of what it shows. -/
theorem pyCall_next {α : Type} (C : Crypto) (N : Nat) (m : Process) (e : Env) (f : String)
    (args : List Val) (t : M α) (g : α → Shown) (c : Command)
    (hc : Command.run C c e m.world = ((fun a => some (g a)) <$> t) e m.world)
    (hn : m.next C c e = if m.live then
        match Command.run C c e m.world with
        | (.ok x,_,v) => (⟨v,true⟩,x)
        | (.raised,_,v) => (⟨v,true⟩,none)
        | (.died,_,v) => (⟨v.lost,false⟩,none)
      else (m,none))
    (h : (prog C N).1 f args e m.world = ((fun a => Shown.py (g a)) <$> t) e m.world) :
    m.pyCall C N e f args = ((m.next C c e).1, (m.next C c e).2.map Shown.py) := by
  rw [hn]
  unfold Process.pyCall
  by_cases hl : m.live = true
  · simp only [hl, ↓reduceIte]
    rw [h, hc, map_run, map_run]
    rcases t e m.world with ⟨r,e',w'⟩
    cases r <;> rfl
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.map_none]

/-- Construction, from any process: the Python constructor and the translated one agree from
every world (`controller_open_composed`). -/
theorem pyNext_construct (C : Crypto) (n : Nat) (v root registry : Val) (m : Process) (e : Env)
    (p : Loose Nat) :
    m.pyNext C (n+7) v root registry e (.construct p) =
      some ((m.next C (.construct p) e).1, (m.next C (.construct p) e).2.map Shown.py) := by
  simp only [Process.pyNext, Process.next, Command.run, bind_run]
  rw [controller_open_composed C (n+1) v root registry p, map_run]
  rcases Controller.open p e m.world.lost with ⟨r,e',w'⟩
  cases r <;> rfl

/-- `revoke`, from any process: the Python call and the translated one agree from every world
(`controller_revoke_composed`); neither shows a value. -/
theorem pyNext_revoke (C : Crypto) (n : Nat) (v root registry : Val) (m : Process) (e : Env) :
    m.pyNext C (n+7) v root registry e .revoke =
      some ((m.next C .revoke e).1, (m.next C .revoke e).2.map Shown.py) := by
  unfold Process.pyNext Process.pyCall Process.next
  by_cases hl : m.live = true
  · simp only [hl, ↓reduceIte, Command.run, bind_run]
    rw [controller_revoke_composed C (n+5) v, map_run]
    rcases Controller.revoke e m.world with ⟨r,e',w'⟩
    cases r <;> rfl
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.map_none]

/-- One covered command in the world after any list `pre` of commands of the translated
controller. -/
theorem pyNext_eq (C : Crypto) (client purpose label limit starts sessions : Nat) (e0 : Env)
    (n : Nat) (v root registry : Val) (pre : List (Command × Env)) (c : Command) (e : Env)
    (hc : c.Covered) :
    ((provisioned client purpose label limit starts sessions e0).history C pre).1.pyNext
        C (n+7) v root registry e c =
      some ((((provisioned client purpose label limit starts sessions e0).history C pre).1.next C c e).1,
        (((provisioned client purpose label limit starts sessions e0).history C pre).1.next C c e).2.map
          Shown.py) := by
  cases c with
  | close => rfl
  | construct p => exact pyNext_construct C n v root registry _ e p
  | start r =>
    exact congrArg some (pyCall_next C (n+7) _ e _ _ (Controller.start C r) .frames (.start r) rfl rfl
      (Program.controller_start_reachable C client purpose label limit starts sessions e0 pre (n+1)
        v r e))
  | receive r f =>
    exact congrArg some (pyCall_next C (n+7) _ e _ _ (Controller.receive C r f) .reply
      (.receive r f) rfl rfl
      (controller_receive_reachable C client purpose label limit starts sessions e0 pre n v r f e))
  | finish r a =>
    exact congrArg some (pyCall_next C (n+7) _ e _ _ (Controller.finish r a) .verdict
      (.finish r a) rfl rfl
      (controller_finish_reachable C client purpose label limit starts sessions e0 pre n v r a e))
  | recoverPrefix r =>
    exact congrArg some (pyCall_next C (n+7) _ e _ _ (Controller.recoverPrefix r) .recovered
      (.recoverPrefix r) rfl rfl
      (controller_recoverPrefix_reachable C client purpose label limit starts sessions e0 pre (n+1)
        v r e))
  | settle r p q =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hc
    simp only [Process.pyNext, hx, Option.map_some]
    exact congrArg some (pyCall_next C (n+7) _ e _ _ (Controller.settle r p q) .settled
      (.settle r p q) rfl rfl
      (controller_settle_reachable C client purpose label limit starts sessions e0 pre (n+1) v r x p
        (posVal_dec p x hx) q e))
  | revoke => exact pyNext_revoke C n v root registry _ e
  | release _ _ => exact hc.elim
  | offer _ => exact hc.elim
  | rotate _ _ => exact hc.elim

/-- The induction of `pyHistory_eq`, from the process after any list `pre` of commands. -/
theorem pyHistory_from (C : Crypto) (client purpose label limit starts sessions : Nat) (e0 : Env)
    (n : Nat) (v root registry : Val) :
    ∀ (cs pre : List (Command × Env)), (∀ x ∈ cs, x.1.Covered) →
      ((provisioned client purpose label limit starts sessions e0).history C pre).1.pyHistory
          C (n+7) v root registry cs =
        some ((((provisioned client purpose label limit starts sessions e0).history C pre).1.history
            C cs).1,
          (((provisioned client purpose label limit starts sessions e0).history C pre).1.history
            C cs).2.map Shown.py)
  | [], _, _ => rfl
  | (c,e)::rest, pre, hc => by
    have h1 := pyNext_eq C client purpose label limit starts sessions e0 n v root registry pre c e
      (hc _ List.mem_cons_self)
    have h2 := pyHistory_from C client purpose label limit starts sessions e0 n v root registry rest
      (pre ++ [(c,e)]) (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    rw [history_snoc] at h2
    simp only [Process.pyHistory, h1, h2, Process.history]
    rcases (((provisioned client purpose label limit starts sessions e0).history C pre).1.next C c e)
      with ⟨m',x⟩
    cases x <;> simp

/-- For any provisioning parameters, environments, controller object `v`, constructor arguments
`root` and `registry`, depth `n` and list `cs` of covered commands with their environments: the
Python controller, started from the process that the translated provisioning leaves, returns the
Python values of what the translated controller shows over `cs`, and ends in the same process
(the same files and memory). -/
theorem pyHistory_eq (C : Crypto) (client purpose label limit starts sessions : Nat) (e0 : Env)
    (n : Nat) (v root registry : Val) (cs : List (Command × Env)) (hc : ∀ x ∈ cs, x.1.Covered) :
    (provisioned client purpose label limit starts sessions e0).pyHistory C (n+7) v root registry cs =
      some (((provisioned client purpose label limit starts sessions e0).history C cs).1,
        ((provisioned client purpose label limit starts sessions e0).history C cs).2.map Shown.py) :=
  pyHistory_from C client purpose label limit starts sessions e0 n v root registry cs [] hc

/-- The complete statement for the Python model. Assume a registry other than `None` and
`1 ≤ label + sessions` (the last label `label + sessions - 1` is not negative). For any samples,
tokens, faults, caller behaviour and restarts in the environments, and any list of commands
without `release`, `offer` and `rotate`, and without a `settle` whose position has no Python
value (`posVal`), `provision_pair` and then the controller, run in the Python model (`prog`), return the Python values of the shown part of one
history of the specification from a common fresh seed, and the files at the end represent the
state that history reaches.

* `revoke` and `settle` with `retire_pair=True` are among the commands: `revoke` runs as Python,
  its `except Exception` handlers included (`Stmt.tryExcept`, which catches every exception of
  the model), and a retirement returns the Python string `'retired'` (`Shown.py`).
* In the model the dumped bodies run as Python, and so does the decorator `_guard` of `start`,
  `receive`, `finish` and `recover_prefix`: its wrapper `guardAst` (written by hand; its Python
  text is locked by a hash in `scripts/python_dump.py`) calls the body, then the dumped
  `_publish` with its calls. The leaves of the dump (the Lean texts of the entries of
  `scripts/host_table.py`) are the translation's; closing calls nothing.
* `n` is any number (calls at most `n+7` deep); the receiver `v` and `root` are any values, and
  neither is read: the controller's attributes are the world's `ctl`, and the files are the
  handles `Ref.mk role depth`. `registry` is read only by provisioning, as `registry is not None`;
  the controller's own registry is the placeholder `.obj .other`, a configured path.
* Python's texts and byte strings (client, purpose, pair, label, session) are the translation's
  natural numbers, and Python's type checks on them are refusals that the environment may
  choose. -/
theorem python_every_history (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e0 : Env) (n : Nat) (v root registry : Val) (hreg : registry ≠ .none)
    (hpos : 1 ≤ label + sessions) (cs : List (Command × Env)) (hc : ∀ x ∈ cs, x.1.Covered) :
    ∃ z ys, (pyProvisioned C (n+7) root registry client purpose label limit starts sessions e0).pyHistory
        C (n+7) v root registry cs = some (z, ys) ∧
      ∃ st0 st xs, Initial label limit starts sessions st0 ∧ History C st0 xs st ∧
        Represents z st ∧ ys = xs.map Shown.py := by
  rw [pyProvisioned_eq C n root registry hreg client purpose label limit starts sessions hpos,
    pyHistory_eq C client purpose label limit starts sessions e0 n v root registry cs hc]
  obtain ⟨st0,st,hi,hh,hr⟩ := every_history C client purpose label limit starts sessions e0 cs
  exact ⟨_,_,rfl,st0,st,_,hi,hh,hr,rfl⟩

/-! ### Self-checks of the definitions -/

example : Command.Covered (.start .other) := trivial
example : Command.Covered .revoke := trivial
example : ¬ Command.Covered (.offer .other) := fun h => h
example : Command.Covered (.settle .other .other (.val false)) := rfl
example : Command.Covered (.settle .other .other (.val true)) := rfl
example : ¬ Command.Covered (.settle .other (.val ⟨.other, .val 1, .val 12⟩) (.val true)) :=
  fun h => Bool.false_ne_true h
example : posVal (.val ⟨.val 3, .val 1, .val 12⟩) = some (.obj (.spot ⟨3, 1, 12⟩)) := rfl
example : posVal (.val ⟨.val 3, .val (-1), .val 12⟩) = none := rfl
example : posVal (.val ⟨.other, .val 1, .val 12⟩) = none := rfl
example (m : Process) (C : Crypto) (e : Env) (v root registry : Val) :
    m.pyNext C 0 v root registry e (.offer .other) = none := rfl
example (m : Process) (C : Crypto) (e : Env) (v root registry : Val) :
    m.pyNext C 0 v root registry e .close = some (⟨m.world.lost,false⟩,none) := rfl
example (m : Process) (C : Crypto) (v root registry : Val) :
    m.pyHistory C 0 v root registry [] = some (m,[]) := rfl
example (m : Process) (C : Crypto) (e : Env) (v root registry : Val) :
    m.pyHistory C 0 v root registry [(.offer .other, e)] = none := rfl
example : Shown.py (.settled false) = .none := rfl
example : Shown.py (.settled true) = .str "retired" := rfl

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
