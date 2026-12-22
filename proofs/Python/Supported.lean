import Python.SourceRun
set_option autoImplicit false

/-!
# No run of the controller meets what the model does not have

`Python.Sem` ends a run with `bad` at every place that the model does not have: an operation on
values outside the subset, a value that a leaf does not decode, an unknown function name, a call
deeper than allowed, a part that the dump calls never run. `bad` gives the outcome `died`, the world
as it is, and the environment `Stop.env e w` of the parameter `[Stop]`, on which every definition of
the semantics and every theorem about it depends and of which nothing is assumed.

A program of the semantics is therefore a family `Stop → M α`.

* `Supported m e w`: from `(e,w)` the family has one result for all values of the unknown.
* `Stopped m e w`: from `(e,w)` the family ends with `bad`: for some `e₁`, `w₁` (the environment and
  the world where it stopped) and some `w₂` its result is `(died, s.env e₁ w₁, w₂)` for every `s`.
  `w₂` need not be `w₁`: a database transaction around the place restores its database.

`not_stopped`: a supported run is not stopped. This is the formal meaning of "not reached" here:
the run does not END in an unsupported place. Three things it does not say.

* It is about the result of a run, not about its steps. What makes the end of a run the right place
  to look is that nothing goes on after `died` and its environment is kept: `bind_died`,
  `cleanup_died`, `catchRaised_died`, `transaction_died`, `coreBlock_died`, `connection_died`. These
  are the sequence, the handlers and all wrappers that the dump uses; that a leaf of the dump calls
  nothing else that swallows a `died` is read from the dump, not proved for each leaf.
* `died` alone does not tell a stop from a lost process. The environment does, and only as long as it
  is in the result. The functions that run whole histories (`SourceRun.call`, `SourceRun.step`,
  `SourceRun.boot`) drop it: there, an unsupported place would look like a lost process, and an
  equation for a history that holds for every `Stop` does not exclude one. So the statements for
  histories below are about the runs of the entries that a history makes, with their environments:
  provisioning (`provision_supported`), every command after every history (`history_supported`), and
  the calls of an online run, which are a history (`online_supported`).
* It is about what the semantics marks with `bad`. A leaf of the dump has a meaning written by hand
  (`scripts/host_table.py`); that CPython does the same on the values it decodes is not proved, and
  neither are the parts that the notes of the dump call skipped or not evaluated.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open Py Py.Program Py.SourceBindings Execution
namespace Py.Supported

/-- One result for all values of the unknown. -/
def Supported {α : Type} (m : Stop → M α) (e : Env) (w : World) : Prop :=
  ∃ r, ∀ s, m s e w = r

/-- The run ends at a place that the model does not have, reached with `e₁` and `w₁`. -/
def Stopped {α : Type} (m : Stop → M α) (e : Env) (w : World) : Prop :=
  ∃ e₁ w₁ w₂, ∀ s, m s e w = (.died,s.env e₁ w₁,w₂)

/-- Two environments that differ. -/
theorem envs_differ : (⟨[],[],[],[]⟩ : Env) ≠ ⟨[.none],[],[],[]⟩ := by
  intro h
  injection h with h
  cases h

/-- **A run with one result for all values of the unknown does not end in an unsupported place.** -/
theorem not_stopped {α : Type} {m : Stop → M α} {e : Env} {w : World} (h : Supported m e w) :
    ¬Stopped m e w := by
  rintro ⟨e₁,w₁,w₂,hs⟩
  obtain ⟨r,hr⟩ := h
  have h1 := (hr ⟨fun _ _ => ⟨[],[],[],[]⟩⟩).symm.trans (hs ⟨fun _ _ => ⟨[],[],[],[]⟩⟩)
  have h2 := (hr ⟨fun _ _ => ⟨[.none],[],[],[]⟩⟩).symm.trans (hs ⟨fun _ _ => ⟨[.none],[],[],[]⟩⟩)
  have h3 := h1.symm.trans h2
  simp only [Prod.mk.injEq,true_and,and_true] at h3
  exact envs_differ h3

/-- `bad` itself is stopped, everywhere: the two notions are not empty and `Supported` is not
always true. -/
theorem bad_stopped {α : Type} (e : Env) (w : World) : Stopped (fun s => @bad s α) e w :=
  ⟨e,w,w,fun _ => rfl⟩

theorem bad_not_supported {α : Type} (e : Env) (w : World) : ¬Supported (fun s => @bad s α) e w :=
  fun h => not_stopped h (bad_stopped e w)

/-- An equation with a program that does not mention the unknown, for every value of it. -/
theorem supported_of_eq {α : Type} {m : Stop → M α} {t : M α} {e : Env} {w : World}
    (h : ∀ s, m s e w = t e w) : Supported m e w := ⟨_,h⟩

/-! Nothing goes on after the outcome `died`, and the environment stays as it was then: a sequence, the
two forms of `try`, and the three wrappers that the dump uses for a `with` block (`transaction`,
`connection`, `coreBlock`). So a `bad` anywhere inside ends the run with its own environment. -/

theorem bind_died {α β : Type} {m : M α} {f : α → M β} {e e₁ : Env} {w w₁ : World}
    (h : m e w = (.died,e₁,w₁)) : (m >>= f) e w = (.died,e₁,w₁) := by
  rw [bind_run,h]

theorem cleanup_died {α : Type} {m : M α} (k : M Unit) {e e₁ : Env} {w w₁ : World}
    (h : m e w = (.died,e₁,w₁)) : cleanup m k e w = (.died,e₁,w₁) := by
  unfold cleanup
  rw [h]

theorem catchRaised_died {α : Type} {m : M α} (k : M α) {e e₁ : Env} {w w₁ : World}
    (h : m e w = (.died,e₁,w₁)) : catchRaised m k e w = (.died,e₁,w₁) := by
  unfold catchRaised
  rw [h]

/-- The transaction starts (`e.fault`), and its body ends with `died`: its database is restored. -/
theorem transaction_died {α : Type} (p : Part) {m : M α} {e e₁ e₂ : Env} {w w₂ : World}
    (hf : e.fault = (.none,e₁)) (h : m e₁ w = (.died,e₂,w₂)) :
    transaction p m e w = (.died,e₂,p.restore w w₂) := by
  unfold transaction
  rw [hf]
  simp only [h]

theorem coreBlock_died {α : Type} (r : Ref) {m : M α} {e e₁ : Env} {w w₁ : World}
    (h : m e w = (.died,e₁,w₁)) : coreBlock r m e w = (.died,e₁,w₁) :=
  bind_died (cleanup_died _ h)

theorem connection_died {α : Type} {m : M α} {e e₁ e₂ : Env} {w w₁ w₂ : World}
    (h₀ : mayRefuse e w = (.ok (),e₁,w₁)) (h : m e₁ w₁ = (.died,e₂,w₂)) :
    connection m e w = (.died,e₂,w₂) := by
  unfold connection
  rw [bind_run,h₀]
  exact h

variable (C : Crypto) (n : Nat) (v root registry : Val)

/-- The entry of the dispatcher that a command calls, with the Python values of its arguments, as
`SourceRun.step` calls it. `close` calls nothing. -/
def entry : Command → Option (String × List Val)
  | .close => none
  | .construct p => some ("Controller.open",[v,root,enc p,registry])
  | .start r => some ("Controller.start",[v,enc r])
  | .receive r f => some ("Controller.receive",[v,enc r,enc f])
  | .finish r a => some ("Controller.finish",[v,enc r,enc a])
  | .recoverPrefix r => some ("Controller.recoverPrefix",[v,enc r])
  | .settle r p q => (posVal (Joined.normal p)).map fun x => ("Controller.settle",[v,enc r,x,enc q])
  | .revoke => some ("Controller.revoke",[v])
  | .release r xs => some ("Controller.release",[v,enc r,enc xs])
  | .offer r => some ("Controller.offer",[v,enc r])
  | .rotate r t => some ("Controller.rotate",[v,enc r,enc t])

/-- The family of the runs of one entry of the program, with calls at most `n+7` deep. -/
def runs (f : String) (args : List Val) : Stop → M Val :=
  fun _ => (sourceProgram C (n+7)).1 f args

/-- **Every command, from every environment and every world in which the numbers of the stores are
within their caps** (`CapFits`, which every reached world satisfies and which only `start` needs):
the run of its entry is supported. -/
theorem command_supported (c : Command) (f : String) (args : List Val)
    (h : entry v root registry c = some (f,args)) (e : Env) (w : World) (hw : ∀ q, CapFits q w) :
    Supported (runs C n f args) e w := by
  cases c with
  | close => cases h
  | construct p =>
    cases h
    exact supported_of_eq fun _ => by
      rw [runs,program_eq,controller_open_composed C (n+1)]
  | start r =>
    cases h
    exact supported_of_eq fun _ => by
      rw [runs,program_eq]
      exact Program.controller_start_fresh_composed C (n+1) v r e w hw
  | receive r f =>
    cases h
    exact supported_of_eq fun _ => by rw [runs,program_eq,controller_receive_any C n]
  | finish r a =>
    cases h
    exact supported_of_eq fun _ => by rw [runs,program_eq,controller_finish_any C n]
  | recoverPrefix r =>
    cases h
    exact supported_of_eq fun _ => by rw [runs,program_eq,controller_recoverPrefix_any C (n+1)]
  | settle r p q =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.1 (Joined.normal_ok p)
    simp only [entry,hx,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact supported_of_eq fun _ => by
      rw [runs,program_eq,controller_settle_any C (n+1) v r x _ (posVal_dec _ x hx) q]
  | revoke =>
    cases h
    exact supported_of_eq fun _ => by rw [runs,program_eq,controller_revoke_composed C (n+5)]
  | release r xs =>
    cases h
    exact supported_of_eq fun _ => by rw [runs,program_eq,controller_release_composed C (n+1)]
  | offer r =>
    cases h
    exact supported_of_eq fun _ => by rw [runs,program_eq,controller_offer_composed C n]
  | rotate r t =>
    cases h
    exact supported_of_eq fun _ => by rw [runs,program_eq,controller_rotate_composed C (n+1)]

/-- **The constructor, from every environment and every world.** -/
theorem construct_supported (p : Loose Nat) (e : Env) (w : World) :
    Supported (runs C n "Controller.open" [v,root,enc p,registry]) e w :=
  supported_of_eq fun _ => by rw [runs,program_eq,controller_open_composed C (n+1)]

/-- **Provisioning, from every environment and every world**, under the two conditions of
`provisionPair_composed`: a registry other than `None`, and `1 ≤ label + sessions`. -/
theorem provision_supported (hr : registry ≠ .none) (client purpose label limit starts sessions : Nat)
    (hp : 1 ≤ label + sessions) (e : Env) (w : World) :
    Supported (runs C n "provisionPair" [root,enc client,enc purpose,enc label,enc limit,enc starts,
      enc sessions,registry]) e w :=
  supported_of_eq fun _ => by
    rw [runs,program_eq,
      provisionPair_composed C (n+1) root registry hr client purpose label limit starts sessions hp]

/-- The process after a history run as Python, for each value of the unknown. -/
def after (b : Boot) (cs : List Call) : Stop → Option Process := fun _ =>
  (SourceRun.history (sourceProgram C (n+7)).1 v root registry
    (SourceRun.boot (sourceProgram C (n+7)).1 root registry b) cs).map (·.1)

/-- The world that a command starts from: the constructor starts from the files alone. -/
def startWorld (m : Process) : Command → World
  | .construct _ => m.world.lost
  | _ => m.world

/-- **Whole histories.** After provisioning and any list `cs` of commands with any environments, all
run as Python, the process is the same for every value of the unknown, and the run of the entry of
any next command `c`, with any environment and any arguments, is supported. Taken at every prefix of
a list of commands, this covers every call that the history makes. The conditions are those of
`SourceRun.all_histories`. -/
theorem history_supported (b : Boot) (hr : registry ≠ .none) (hp : 1 ≤ b.label + b.sessions)
    (cs : List Call) :
    ∃ m, (∀ s, after C n v root registry b cs s = some m) ∧
      ∀ (c : Command) (f : String) (args : List Val), entry v root registry c = some (f,args) →
        ∀ e, Supported (runs C n f args) e (startWorld m c) ∧
          ¬Stopped (runs C n f args) e (startWorld m c) := by
  refine ⟨(trace C b.process cs).1,fun s => ?_,fun c f args h e => ?_⟩
  · unfold after
    rw [SourceRun.history_eq,SourceRun.boot_eq,Joined.boot_eq C n root registry b hr hp]
    exact congrArg (Option.map (·.1)) (Joined.history_eq C n v root registry b cs [])
  · have hs : Supported (runs C n f args) e (startWorld (trace C b.process cs).1 c) := by
      cases c with
      | construct p => cases h; exact construct_supported C n v root registry p e _
      | _ =>
        refine command_supported C n v root registry _ f args h e _ fun q => ?_
        have hw := history_capFits C b.client b.purpose b.label b.limit b.starts b.sessions b.env cs q
        have ht := trace_history C b.process cs
        simp only [startWorld]
        change CapFits q (b.process.history C cs).1.world at hw
        rw [ht] at hw
        exact hw
    exact ⟨hs,not_stopped hs⟩

/-- **Online runs.** The run of a peer `p` against the controller run as Python (`SourceRun.online`,
the run of `experiment_eq`, `pointwise` and `bound`) is, for every value of the unknown, the history
of one list `cs` of commands, and at every command `(c,e)` of that list, after the commands `pre`
before it, the run of its entry with its environment is supported. -/
theorem online_supported (p : Peer) (b : Boot) (hr : registry ≠ .none)
    (hp : 1 ≤ b.label + b.sessions) (ws : List (List Bytes)) :
    ∃ cs : List Call,
      (∀ _s : Stop, SourceRun.online v root registry n p b ws =
        SourceRun.history (sourceProgram _root_.profile6 (n+7)).1 v root registry
          (SourceRun.boot (sourceProgram _root_.profile6 (n+7)).1 root registry b) cs) ∧
      ∀ (pre post : List Call) (c : Command) (e : Env), cs = pre ++ (c,e) :: post →
        ∃ m, (∀ s, after _root_.profile6 n v root registry b pre s = some m) ∧
          ∀ (f : String) (args : List Val), entry v root registry c = some (f,args) →
            Supported (runs _root_.profile6 n f args) e (startWorld m c) ∧
              ¬Stopped (runs _root_.profile6 n f args) e (startWorld m c) := by
  refine ⟨p.script _root_.profile6 ws b.process [],fun _ => ?_,fun pre _ c e _ => ?_⟩
  · rw [SourceRun.online_eq,Joined.online_eq n v root registry p b hr hp,SourceRun.history_eq,
      SourceRun.boot_eq,Joined.boot_eq _ n root registry b hr hp]
    exact (Joined.history_eq _ n v root registry b _ []).symm
  · obtain ⟨m,hm,h⟩ := history_supported _root_.profile6 n v root registry b hr hp pre
    exact ⟨m,hm,fun f args hf => h c f args hf e⟩

end Py.Supported
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
