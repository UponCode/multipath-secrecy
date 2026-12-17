import HostClaims
import StreamLifetime

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words Tape)

local notation "docScale" => (2^128 * R 1024 16 * List.length (words 512))
local notation "docFee" => (R 1024 16 * List.length (words 512) + 8*(2^128*R 1024 16))

/-!
# From a run of the program to the probabilistic experiment

What is proved about the program elsewhere in `proofs/Host*.lean` is safety: for every
admissible finite execution of the registered managed profile, what the program shows is the
shown part of one history of the specification (`every_history`), and the consequences of that
history (`program_shows_once`, `program_keys`, `program_stays_stopped`). None of it is a
probability: there is no adversary in that model, only faults, callers and restarts.

The numerical bounds of the project (`lifetime_stream`, `stream_alarm`) speak about a different
object: a chain whose every step draws fresh words, against a strategy that reads the visible
part of the history. This file states exactly what is still missing between the two and proves
what the missing part yields once it holds.

What is proved here.

* `Peer`, `Peer.script`: one participant of the environment, fixed before any word is drawn.
  Its only input is what the program has shown so far, so a `Peer` is a single causal strategy
  for all outcomes of the randomness, not one strategy per outcome. The words of a draw enter
  only through `Env.coins`.
* `peer_history`: every run under a fixed participant, for every list of drawn words, is an
  admissible finite execution in the sense of `every_history`.
* `host_chance`: if the program's experiment and the chain of `stream_alarm` are the same
  experiment in the sense of `Mirror` below, then the program's experiment obeys the bound of
  `stream_alarm` with no change of constants.

What is not proved here, and is the whole content of `Mirror.same`.

* That the byte functions of the program (`Crypto`) are the functions the chain evaluates:
  the profile-6 layouts of `pilot/HostRun.lean` and `Post.wideHash`. The executable layouts are
  tested against the reference vectors, not proved equal (`SOUNDNESS.md`, section 5).
* That the sending steps of a run under a `Peer` are the steps of one `Wide` plan of the chain,
  with the same names, the same masks and the same receiver decisions. The obstacle is the one
  named in `pilot/CONTROLLER.md`: a release of application blocks has no step of the earlier
  command alphabet (`old_keeps_credit`), so the plan has to be built for the extended
  specification, not transported along the old automaton.
* That the event `Mirror.bad` of a program run is the alarm of the chain. The program model has
  no adversary, so this cannot be stated inside it; it is a premise.

`Mirror.atRest` shows the structure is not empty, at the horizon zero, where both sides are the
stopping test. Nothing else is claimed to be an instance.
-/

/-- A participant of the environment, fixed before any word is drawn: a total function from
what the program has shown so far to the next command and the surroundings of that command
(faults, token order, choices). The coins are not an input of `act`: the randomness of the
experiment is supplied to the run, so one `Peer` is one strategy for all outcomes. -/
structure Peer where
  act : List (Option Shown) → Option (Command × Env)

namespace Peer

/-- The commands of a run with the words `ws`: step `i` receives bundle `i` in `Env.coins`,
and everything else at that step comes from `act`, hence from the transcript shown so far. A
participant that answers `none`, and an exhausted list of words, both end the run. -/
def script (C : Crypto) (p : Peer) :
    List (List Bytes) → Process → List (Option Shown) → List (Command × Env)
  | [], _, _ => []
  | w::ws, m, seen =>
    match p.act seen with
    | none => []
    | some (c,e) =>
      let f := {e with coins := w}
      let z := m.next C c f
      (c,f) :: p.script C ws z.1 (seen ++ [z.2])

/-- The words of one draw, one bundle per step. -/
def drawn {A : Type} (f : A → List Bytes) : {n : Nat} → Tape A n → List (List Bytes)
  | 0, _ => []
  | _+1, .cons c cs => f c :: drawn f cs

end Peer

/-- **Every run under a fixed participant is an admissible finite execution.** For every
participant, every list of drawn words and every outcome of the faults inside those words,
what the program shows is the shown part of one history of the specification from a common
fresh seed, and the files at the end represent the state that history reaches. -/
theorem peer_history (C : Crypto) (p : Peer) (client purpose label limit starts sessions : Nat)
    (e : Env) (ws : List (List Bytes)) :
    let m := provisioned client purpose label limit starts sessions e
    let run := m.history C (p.script C ws m [])
    ∃ st0 st, Initial label limit starts sessions st0 ∧ History C st0 run.2 st ∧
      Represents run.1 st :=
  every_history C client purpose label limit starts sessions e _

/-- What is still missing between a run of the program and the chain of `stream_alarm`: one
translation of a draw into the words of the program, one event of a program run, and the
statement that the two experiments agree outcome by outcome. The fields `feed` and `bad` are
data; the field `same` is the whole content, and it is not proved for any non-trivial
instance. -/
structure Mirror (cfg : Config) {X : Type} {r l : Nat} (n : Nat) (C : Crypto) (p : Peer)
    (q : Controller X r l) (make : X → Choice X) (x : X) (start : Full → Process) where
  /-- The words the program consumes at one step of one draw. -/
  feed : Full → Random r l → List Bytes
  /-- The event of a program run the bound is to be about. -/
  bad : Process × List Shown → Bool
  /-- The two experiments agree on every key and every draw. -/
  same : ∀ (k : Full) (cs : Tape (Random r l) n),
    bad ((start k).history C (p.script C (Peer.drawn (feed k) cs) (start k) [])) =
      (machine cfg q make (fun _ => false)).run false k x cs

namespace Mirror
variable {cfg : Config} {X : Type} {r l n : Nat} {C : Crypto} {p : Peer}
  {q : Controller X r l} {make : X → Choice X} {x : X} {start : Full → Process}

/-- The experiment of the program: the same keys and the same draws as the chain. -/
def score (M : Mirror cfg n C p q make x start) :=
  mass fullKeys fun k => mass (WC.tapes (randoms r l) n) fun cs =>
    flag (M.bad ((start k).history C (p.script C (Peer.drawn (M.feed k) cs) (start k) [])))

theorem score_eq (M : Mirror cfg n C p q make x start) :
    M.score = (machine cfg q make (fun _ => false)).score n false x := by
  simp only [Mirror.score,Chain.score,machine]
  exact mass_congr _ fun k => mass_congr _ fun cs => congrArg flag (M.same k cs)

/-- The structure is not empty. At the horizon zero both sides are the stopping test, which
the chain of `stream_alarm` fixes to `false`; the bound is then zero on both sides. This
instance carries no information about any sending step. -/
def atRest (cfg : Config) (C : Crypto) (p : Peer) (q : Controller X r l)
    (make : X → Choice X) (x : X) (start : Full → Process) :
    Mirror cfg 0 C p q make x start where
  feed := fun _ _ => []
  bad := fun _ => false
  same := by intro k cs; cases cs; rfl

end Mirror

/-- **The transfer.** If a run of the program under a fixed participant and the chain of
`stream_alarm` are the same experiment, then the probability that the program's run shows the
event, counted on the same keys and draws, obeys the bound of `stream_alarm` with the same
constants: `n` steps, each costing the control price `docScale * charge cfg r l + scale *
docFee` out of `scale * docScale` times the number of keys and draws. The premise is
`Mirror.same`; nothing here proves it. -/
theorem host_chance (cfg : Config) {X : Type} {r l n : Nat} (C : Crypto) (p : Peer)
    (q : Controller X r l) (make : X → Choice X) (x : X) (start : Full → Process)
    (M : Mirror cfg n C p q make x start) (strict : cfg.strict = true) :
    let t := machine cfg q make (fun _ => false)
    scale * docScale * M.score ≤
      n * (docScale * charge cfg r l + scale * docFee) *
        (t.keys.length * (WC.tapes t.coins n).length) := by
  intro t
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun z => scale * docScale * z) M.score_eq))
    (stream_alarm cfg q make strict n x)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
