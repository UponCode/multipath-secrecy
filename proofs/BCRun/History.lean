import BCRun.Run
import Dispatcher
import Fixture.NClient

set_option autoImplicit false

/-!
Histories of commands on the captured bytecode, the run of a peer, the network log of the fixed
client and its score, with the types and the structure of `Python.SourceRun`. Runs are total here:
a run without a meaning is a process with `wrong`.
-/
namespace BCRun
open PyBC
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Bytes Crypto Shown)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
  (Dispatcher Log driver visibleLog withSeed supply)
open Retry.RootPair (flag)
open WC (mass)

abbrev Peer := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Peer

section
variable (C : Crypto) (run : Runner) (root registry : V)

def boot (b : Boot) : Proc :=
  provisioned C run root registry b.client b.purpose b.label b.limit b.starts b.sessions b.env

/-- The commands of a list in their order, with what each of them shows. -/
def history (m : Proc) : List Call → Proc × List (Option Shown)
  | [] => (m, [])
  | (c, e) :: cs =>
    let (m, x) := step C run root registry m e c
    let (z, xs) := history m cs
    (z, x :: xs)

/-- The run of a peer that chooses every command after what it has seen. -/
def drive (p : Peer) : List (List Bytes) → Proc → List (Option Shown) → Proc × List (Option Shown)
  | [], m, _ => (m, [])
  | w :: ws, m, seen =>
    match p.act seen with
    | none => (m, [])
    | some (c, e) =>
      let (z, x) := step C run root registry m {e with coins := w} c
      let (last, out) := drive p ws z (seen ++ [x])
      (last, x :: out)

end

/-- Provisioning, then the peer, on the bytes of profile 6, with calls nested at most `d` deep. -/
noncomputable def online (d : Nat) (root registry : V) (p : Peer) (b : Boot) (ws : List (List Bytes)) :
    Proc × List (Option Shown) :=
  let C := _root_.profile6
  drive C (call C d) root registry p ws (boot C (call C d) root registry b) []

/-- What the observer of one route sees of the run under the dispatcher `d`. -/
noncomputable def network (depth : Nat) (root registry : V) (b : Boot) (d : Dispatcher)
    (ws : List (List Bytes)) : Log :=
  visibleLog d.right (online depth root registry (driver d) b ws).2

/-- The number of runs of the fixed client of `epochs` epochs, over every seed and every tape, whose
network log passes `test`. The same sum as `SourceRun.score`. -/
noncomputable def score (depth : Nat) (root registry : V) (epochs : Nat) (test : Log → Bool) : Nat :=
  let a := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch.Fixture.systemN epochs
  mass (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Transfer.draws 2272) fun key =>
    mass (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch.tapes 6 0 epochs) fun cs =>
      flag (test (network depth root registry (withSeed a.b key) a.d (supply a.order cs)))

end BCRun
