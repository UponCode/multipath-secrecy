import BCRun.History

set_option autoImplicit false

/-!
How a command ended: what `step` shows is `none` for an exception, for a lost process and for the return of `revoke` alike. `End`
keeps them apart. `stepEnd`, `commandEnds`, `driveEnds` and `provisionEnd` run the same calls as `step`, `history`, `drive` and
`provisioned`, and say how each of them ended; the lemmas `.._shown` at the end say that the older functions show the projection of it.

Which exception was raised is not kept: the translation has only one.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Bytes Crypto Shown Command)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)

/-- How a call ended, for the caller of the Python method. -/
inductive End (α : Type)
  /-- The method has returned; `x` is what the value shows. For `revoke` and for the constructor nothing but the return: `none`. -/
  | returned (x : α)
  /-- The method has raised an exception. After a command the controller goes on; a constructor that raises leaves no controller. -/
  | raised
  /-- The process was lost during the method. -/
  | lost
  /-- No method was called: the command `close`, or a command without a controller. -/
  | skipped
  /-- The run has no meaning in the model, or the method has returned a value of another type than every result of the command. The
  translation never ends like this. -/
  | noMeaning

/-- What the older functions show of it. -/
def End.shown {α : Type} : End (Option α) → Option α
  | .returned x => x
  | _ => none

/-- The end of a call. `read` reads the returned value. -/
def callEnd {α : Type} (read : V → Option α) : Res St → End α
  | (r, s) =>
    match s.mode with
    | .live =>
      match r with
      | .ok v => match read v with
        | some x => .returned x
        | none => .noMeaning
      | .error _ => .raised
    | .dead => .lost
    | _ => .noMeaning

/-- `revoke` that returns, `revoke` that raises and a process that is lost in it: three ends, and all three show `none`. -/
example (s : St) (e : V) (h : s.mode = .live) :
    callEnd (shownOf .revoke) (.ok (.lit .none), s) = .returned none ∧ callEnd (shownOf .revoke) (.error e, s) = .raised ∧
      callEnd (shownOf .revoke) (.error e, s.setMode .dead) = .lost ∧
      (finished e .revoke (.ok (.lit .none), s)).2 = none ∧ (finished e .revoke (.error e, s)).2 = none := by
  simp only [callEnd, finished, h, St.setMode, shownOf, and_self]

/-- The number in the name of a pair, which `provision_pair` returns. Python returns `"site-" + secrets.token_hex(16)`; the model keeps
the number of the token. -/
def siteOf : V → Option Nat
  | .obj (.named true n) => some n
  | _ => none

section
variable (C : Crypto) (run : Runner) (root registry : V)

/-- How the command `c` ends in its surroundings `e`: the calls are those of `step`. -/
def stepEnd (m : Proc) (e : HEnv) (c : Command) : End (Option Shown) :=
  match m.st.mode with
  | .live =>
    match c with
    | .close => .skipped
    | .construct p =>
      callEnd (fun _ => some none) (callV C run (clsV .Controller) [root, looseV siteV p] [(n!"registry", registry)]
        ((fresh m.st.world .live).setEnv e))
    | c =>
      match m.ctl, target c with
      | some v, some (f, args, kw) =>
        callEnd (shownOf c) (callFn run f (v :: args) kw {(m.st.setEnv e) with saves := [], out := []})
      | _, _ => .skipped
  | _ => .noMeaning

/-- How provisioning ends: with the number of the pair, if it returns. -/
def provisionEnd (client purpose label limit starts sessions : Nat) (e : HEnv) : End Nat :=
  callEnd siteOf (callV C run (.obj (.fn .provisionPair))
    [root, namedV client, namedV purpose, labelV label]
    [(n!"limit", nat limit), (n!"starts", nat starts), (n!"sessions", nat sessions), (n!"registry", registry)]
    ((fresh noFiles .live).setEnv e))

def bootEnd (b : Boot) : End Nat :=
  provisionEnd C run root registry b.client b.purpose b.label b.limit b.starts b.sessions b.env

/-- How each command of a list ends. -/
def commandEnds (m : Proc) : List Call → List (End (Option Shown))
  | [] => []
  | (c, e) :: cs => stepEnd C run root registry m e c :: commandEnds (step C run root registry m e c).1 cs

/-- How each command of a peer ends. The peer sees only what is shown. -/
def driveEnds (p : Peer) : List (List Bytes) → Proc → List (Option Shown) → List (End (Option Shown))
  | [], _, _ => []
  | w :: ws, m, seen =>
    match p.act seen with
    | none => []
    | some (c, e) =>
      let z := step C run root registry m {e with coins := w} c
      stepEnd C run root registry m {e with coins := w} c :: driveEnds p ws z.1 (seen ++ [z.2])

theorem step_shown (m : Proc) (e : HEnv) (c : Command) :
    (step C run root registry m e c).2 = (stepEnd C run root registry m e c).shown := by
  unfold step stepEnd
  cases hm : m.st.mode <;> try rfl
  cases c <;> try rfl
  case construct p =>
    dsimp only
    generalize callV C run (clsV .Controller) _ _ _ = o
    rcases o with ⟨x | x, s⟩ <;> simp only [callEnd] <;> cases s.mode <;> rfl
  all_goals
    cases hv : m.ctl with
    | none => rfl
    | some v =>
      simp only [target]
      generalize callFn run _ _ _ _ = o
      rcases o with ⟨x | x, s⟩ <;> simp only [callEnd, finished]
      · cases s.mode <;> rfl
      · cases s.mode <;> try rfl
        dsimp only
        split <;> rename_i h <;> rw [h] <;> rfl

theorem history_shown (cs : List Call) : ∀ m : Proc,
    (history C run root registry m cs).2 = (commandEnds C run root registry m cs).map End.shown := by
  induction cs with
  | nil => exact fun _ => rfl
  | cons x cs ih => exact fun m => by simp only [history, commandEnds, List.map_cons, ih, step_shown]

theorem drive_shown (p : Peer) (ws : List (List Bytes)) : ∀ (m : Proc) (seen : List (Option Shown)),
    (drive C run root registry p ws m seen).2 = (driveEnds C run root registry p ws m seen).map End.shown := by
  induction ws with
  | nil => exact fun _ _ => rfl
  | cons w ws ih =>
    intro m seen
    simp only [drive, driveEnds]
    cases p.act seen with
    | none => rfl
    | some y => obtain ⟨c, e⟩ := y; simp only [List.map_cons, ih, step_shown]

end

/-- How each command of the peer ends, in the run `online`. -/
noncomputable def onlineEnds (d : Nat) (root registry : V) (p : Peer) (b : Boot) (ws : List (List Bytes)) : List (End (Option Shown)) :=
  let C := _root_.profile6
  driveEnds C (call C d) root registry p ws (boot C (call C d) root registry b) []

end BCRun
