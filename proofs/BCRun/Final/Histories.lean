import BCRun.Final.Rollover
import BCRun.Fuel
import JournalGame

set_option autoImplicit false

/-!
**Histories of the captured bytecode, with failures.**

What runs is the bytecode of the 81 functions, captured from CPython 3.13.14, in the model of the interpreter `BCRun`
(`call`: calls nested at most `d` deep; `callF`: with a limit of instructions too, the machine that is compared with CPython). The
surroundings of every command are arbitrary: every storage operation may fail, happen and report a failure, or end the process.

The theorems say that such a run is a history of the translated program (HostSource), with the same commands, samples and tokens and
with failure decisions of its own, and therefore a history of the specification.

`root` and `registry` of the constructor are the values `rootV` and `registryV`: the model has one root directory and one registry, and
these two values stand for their path objects. `registry = None` is excluded, as `SourceRun` excludes it with `hr`. Paths of another type
or to another place are outside these theorems.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Bytes Crypto Shown Command Undisturbed State History Initial Env batchesOf)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call SafeSize)
namespace Final

/-- The process `z` represents the state `st` of the specification: through a process of the translation. -/
def Represents (z : Proc) (st : State) : Prop := ∃ p, Same z p ∧ Host.Represents p st

/-- A process that represents one of the translation has a meaning. -/
theorem Same.wrong {z : Proc} {p : Host.Process} (h : Same z p) : z.wrong = none := by
  unfold Proc.wrong St.wrong; rw [h.mode]

/-- How deep the calls of the program are nested: `release` or `rotate`, `fetch_local` or `hand_over`, and what they call. -/
def deep : Nat := 9

/-- The run from provisioning, for a list of commands with their surroundings. -/
def outcome (C : Crypto) (run : Runner) (b : Boot) (cs : List Call) : Proc × List (Option Shown) :=
  history C run rootV registryV (boot C run rootV registryV b) cs

/-- How each of the commands of that run ends: returned, raised, lost with its process, or not called (`End`). -/
def outcomeEnds (C : Crypto) (run : Runner) (b : Boot) (cs : List Call) : List (End (Option Shown)) :=
  commandEnds C run rootV registryV (boot C run rootV registryV b) cs

/-- What the run has shown is the projection of how its commands ended. -/
theorem outcome_shown (C : Crypto) (run : Runner) (b : Boot) (cs : List Call) :
    (outcome C run b cs).2 = (outcomeEnds C run b cs).map End.shown := history_shown C run rootV registryV cs _

section
variable {q : Prop} {C : Crypto} {d : Nat}

/-- The facts about all commands, for a condition `q` and for what `q` gives at the later stages of `offer` and `rotate`. -/
theorem facts (S : q → Host.Shapes C)
    (F : q → ∀ w req, Reached C ⟨w, true⟩ → Fine ⟨w, true⟩ (.offer req) → ∀ w1, Gave q (Host.Controller.authorize req) () w w1 →
      Rolls w1 ⟨.alice, w.ctl.depth⟩ ⟨.alice, w.ctl.depth + 1⟩)
    (G : q → ∀ w req ticket, Reached C ⟨w, true⟩ → Fine ⟨w, true⟩ (.rotate req ticket) → TurnFits q C req w.ctl.depth w) :
    Facts q C (call C (d + 9)) Fine BootFits := by
  refine ⟨fun c => ?_, opens_controller, fun b hq hf => boots_pair b hq hf⟩
  · cases c with
    | construct n => rintro _ _ _ ⟨⟩
    | close => rintro _ _ _ ⟨⟩
    | start r => exact ok_start r
    | receive r f => exact ok_receive r f
    | finish r a => exact ok_finish r a
    | settle r p z => exact ok_settle r p z
    | recoverPrefix r => exact ok_recover r
    | release r n => exact ok_release r n
    | offer r => exact ok_offer r fun x w => F x w r
    | rotate r t => exact ok_rotate S r t fun x w => G x w r t
    | revoke => exact ok_revoke

theorem facts_sim : Facts False C (call C (d + 9)) Fine BootFits := facts nofun nofun nofun
end

/-- **One command, with failures.** The bytecode, on a process that a process of the translation represents, shows what the translation
shows, it ends as the translation does (`End`: it returns, raises an exception, or the process is lost), and the processes stay
related. Which exception it is, is not compared: the translation has only one. The translation runs in surroundings with the same samples and tokens; the decisions about its
failures are its own: it refuses at places where Python cannot fail, and has a free choice where Python compares two values. -/
theorem step_sim (C : Crypto) (d : Nat) {z : Proc} {p : Host.Process} (h : Same z p) (r : Reached C p) (e : Env) (c : Command) :
    ∃ e' : Env, e'.coins = e.coins ∧ e'.tokens = e.tokens ∧
      (step C (call C (d + deep)) rootV registryV z e c).2 = (p.next C c e').2 ∧
      stepEnd C (call C (d + deep)) rootV registryV z e c = nextEnd C p c e' ∧
      Same (step C (call C (d + deep)) rootV registryV z e c).1 (p.next C c e').1 := by
  obtain ⟨e', a, b, _, k⟩ := step_ends False C _ Fine (facts_sim (d := d)).command (facts_sim (d := d)).opens h r e c nofun nofun
  exact ⟨e', a, b, same_shown k.1, k⟩

/-- **Every history of the bytecode ends, command by command, like a history of the translation.** Provisioning returns the same number of a
pair, raises, or loses its process in both. Each command returns the same result, raises an exception, loses its process, or is not
called, in both. The boot, the commands, the samples and the tokens are the same; the decisions about failures are the translation's own.

This says more than `history_sim`, where an exception, a lost process and the return of `revoke` all show `none`. Two things are not
compared: the class and the text of an exception, because the translation has only one, and the name of the pair, in Python
`"site-" + secrets.token_hex(16)`, of which the model keeps the number of the token. An end without a meaning (`End.noMeaning`) does not occur, because the translation has none (`traceEnds_meaning`). -/
theorem history_ends (C : Crypto) (d : Nat) (b : Boot) (cs : List Call) :
    ∃ (b' : Boot) (cs' : List Call),
      (∃ e : Env, b' = {b with env := e} ∧ e.coins = b.env.coins ∧ e.tokens = b.env.tokens) ∧
      cs'.map (fun x => (x.1, x.2.coins, x.2.tokens)) = cs.map (fun x => (x.1, x.2.coins, x.2.tokens)) ∧
      bootEnd C (call C (d + deep)) rootV registryV b = pairEnd b' ∧
      outcomeEnds C (call C (d + deep)) b cs = traceEnds C b'.process cs' ∧
      Same (outcome C (call C (d + deep)) b cs).1 (Host.Execution.trace C b'.process cs').1 := by
  have F := facts_sim (d := d) (C := C)
  obtain ⟨e, a1, a2, _, be, s⟩ := F.boot b nofun nofun
  obtain ⟨cs', m, _, j1, j2⟩ := F.history cs s (.boot C _) nofun
  exact ⟨_, cs', ⟨e, rfl, a1, a2⟩, m, be, j1, j2⟩

/-- **Every history of the bytecode is a history of the translation**, with the same results, for every list of calls: provisioning with
any numbers, any commands, any surroundings. The boot, the commands, the samples and the tokens are the same; the decisions about failures
are the translation's own. The run has a meaning at every point (`Same.mode`). -/
theorem history_sim (C : Crypto) (d : Nat) (b : Boot) (cs : List Call) :
    ∃ (b' : Boot) (cs' : List Call) (z : Proc) (ys : List (Option Shown)),
      outcome C (call C (d + deep)) b cs = (z, ys) ∧ z.wrong = none ∧
      (∃ e : Env, b' = {b with env := e} ∧ e.coins = b.env.coins ∧ e.tokens = b.env.tokens) ∧
      cs'.map (fun x => (x.1, x.2.coins, x.2.tokens)) = cs.map (fun x => (x.1, x.2.coins, x.2.tokens)) ∧
      (Host.Execution.trace C b'.process cs').2 = ys ∧ Same z (Host.Execution.trace C b'.process cs').1 := by
  obtain ⟨b', cs', h, m, _, j, s⟩ := history_ends C d b cs
  exact ⟨b', cs', _, _, rfl, s.wrong, h, m, (same_history j).symm, s⟩

/-- **All histories.** For every initial numbers, every list of commands and all surroundings, failures and lost processes included, the run of
the bytecode has a meaning at the end, what it has shown is a history of the specification from an initial state, and its last process
represents the state that this history reaches. Since the list is arbitrary, this holds for every prefix too.

`SourceRun.all_histories` says the same about the translation. Its condition `1 ≤ label + sessions` is not needed here: Python refuses
the label 0 before it computes the end of the range. -/
theorem all_histories (C : Crypto) (d : Nat) (b : Boot) (cs : List Call) :
    ∃ z ys st0 st, outcome C (call C (d + deep)) b cs = (z, ys) ∧ z.wrong = none ∧
      Initial b.label b.limit b.starts b.sessions st0 ∧ History C st0 (ys.filterMap id) st ∧ Represents z st := by
  obtain ⟨b', cs', z, ys, h1, h2, ⟨e, rfl, _⟩, _, h4, h5⟩ := history_sim C d b cs
  obtain ⟨s, t, i, k, r⟩ := Host.every_history C b.client b.purpose b.label b.limit b.starts b.sessions e cs'
  change History C s ((Boot.process {b with env := e}).history C cs').2 t at k
  change Host.Represents ((Boot.process {b with env := e}).history C cs').1 t at r
  rw [Host.Execution.trace_history] at k r
  rw [h4] at k
  exact ⟨z, ys, s, t, h1, h2, i, k, _, h5, r⟩

/-- A longer run goes through the outcome of every prefix, so `all_histories` speaks about every process on the way. -/
theorem outcome_append (C : Crypto) (run : Runner) (b : Boot) (cs ds : List Call) :
    outcome C run b (cs ++ ds) = ((history C run rootV registryV (outcome C run b cs).1 ds).1,
      (outcome C run b cs).2 ++ (history C run rootV registryV (outcome C run b cs).1 ds).2) := by
  unfold outcome
  generalize boot C run rootV registryV b = m
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih => obtain ⟨c, e⟩ := c; simp only [List.cons_append, history, ih]

/-- **No process on the way is without a meaning**, after any part of any list of commands. -/
theorem never_wrong (C : Crypto) (d : Nat) (b : Boot) (cs : List Call) (n : Nat) :
    (outcome C (call C (d + deep)) b (cs.take n)).1.wrong = none := by
  obtain ⟨z, ys, _, _, e, h, _⟩ := all_histories C d b (cs.take n)
  rw [e]; exact h

/-- **The machine that is compared with CPython agrees.** `callF` runs at most `fuel` instructions of a frame. If it gives a history a
meaning, with any limits, then it is the outcome of `call`, about which the theorems speak. -/
theorem agree (C : Crypto) (fuel d : Nat) (b : Boot) (cs : List Call) (h : (outcome C (callF C fuel d) b cs).1.wrong = none) :
    outcome C (callF C fuel d) b cs = outcome C (call C d) b cs := BCRun.agree C fuel d rootV registryV b cs h
/-- **It finishes.** With enough instructions the executable machine runs every history to its end, with this outcome. -/
theorem finishes (C : Crypto) (d : Nat) (b : Boot) (cs : List Call) :
    ∃ least, ∀ fuel, least ≤ fuel → outcome C (callF C fuel (d + deep)) b cs = outcome C (call C (d + deep)) b cs := by
  obtain ⟨z, ys, _, _, e, hw, _⟩ := all_histories C d b cs
  exact finishes_of C (d + deep) rootV registryV b cs (by unfold outcome at e; rw [e]; exact hw)

/-- **`agree` for the ends**: under the same condition provisioning and every command also end in the same way: returned with the same value,
raised, lost with the process, not called. -/
theorem agree_ends (C : Crypto) (fuel d : Nat) (b : Boot) (cs : List Call) (h : (outcome C (callF C fuel d) b cs).1.wrong = none) :
    bootEnd C (callF C fuel d) rootV registryV b = bootEnd C (call C d) rootV registryV b ∧
      outcomeEnds C (callF C fuel d) b cs = outcomeEnds C (call C d) b cs := BCRun.agree_ends C fuel d rootV registryV b cs h
/-- **`finishes` for the ends**, together with the outcome. -/
theorem finishes_ends (C : Crypto) (d : Nat) (b : Boot) (cs : List Call) :
    ∃ least, ∀ fuel, least ≤ fuel → outcome C (callF C fuel (d + deep)) b cs = outcome C (call C (d + deep)) b cs ∧
      bootEnd C (callF C fuel (d + deep)) rootV registryV b = bootEnd C (call C (d + deep)) rootV registryV b ∧
      outcomeEnds C (callF C fuel (d + deep)) b cs = outcomeEnds C (call C (d + deep)) b cs := by
  obtain ⟨n, k⟩ := finishes C d b cs
  obtain ⟨z, ys, _, _, e, hw, _⟩ := all_histories C d b cs
  exact ⟨n, fun fuel l => ⟨k fuel l, agree_ends C fuel (d + deep) b cs (by rw [k fuel l, e]; exact hw)⟩⟩

/-- **A peer that chooses its commands**, with failures: every peer, every surroundings that it brings, every list of random words. What the
run of the bytecode has shown is a history of the specification, and no key identifier is shown twice. `SafeSize t` says one thing about sizes:
in every store of Bob, also in one that waits under its staging name, the round key has 1104 bytes and every mask has 16. -/
theorem online_history (d : Nat) (p : Peer) (b : Boot) (ws : List (List Bytes)) :
    ∃ z t xs st0, online (d + deep) rootV registryV p b ws = (z, xs) ∧ z.wrong = none ∧
      Initial b.label b.limit b.starts b.sessions st0 ∧ History _root_.profile6 st0 (xs.filterMap id) t ∧
      Represents z t ∧ SafeSize t ∧ ((batchesOf (xs.filterMap id)).flatMap (·.identifiers)).Nodup := by
  have F := facts_sim (d := d) (C := _root_.profile6)
  obtain ⟨e, _, _, _, _, s⟩ := F.boot b nofun nofun
  obtain ⟨cs, _, j1, j2⟩ := F.drive p ws [] s (.boot _ _) nofun
  replace j1 := same_drive j1
  obtain ⟨st, t, i, k, r⟩ := Host.every_history _root_.profile6 b.client b.purpose b.label b.limit b.starts b.sessions e cs
  change History _ st ((Boot.process {b with env := e}).history _ cs).2 t at k
  change Host.Represents ((Boot.process {b with env := e}).history _ cs).1 t at r
  rw [Host.Execution.trace_history] at k r
  refine ⟨_, t, _, st, rfl, j2.wrong, i, ?_, ⟨_, j2, r⟩, ?_, ?_⟩
  · rw [show d + deep = d + 9 from rfl, j1]; exact k
  · exact Host.Execution.sized_history (Host.Execution.bob_initial i) (by rw [Host.Execution.crypto_eq]; exact k)
  · rw [show d + deep = d + 9 from rfl, j1]; exact (Host.shown_once i k).1
end Final
end BCRun
