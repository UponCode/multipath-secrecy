import BCRun.End
import JournalGame

set_option autoImplicit false

/-!
How a command of the TRANSLATION ends, in the words of `BCRun.End`. A method of the translation returns, raises or dies (`Host.Res`);
`Process.next` shows `none` for the last two and for the return of `revoke`. `nextEnd` keeps them apart.
-/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Shown Command)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)

/-- The end of a run of the translation. It is never `noMeaning`. -/
def End.of {α : Type} : Host.Res α → End α
  | .ok x => .returned x
  | .raised => .raised
  | .died => .lost

/-- The translation has no end without a meaning. -/
theorem End.of_meaning {α : Type} (r : Host.Res α) : End.of r ≠ .noMeaning := by cases r <;> nofun

namespace Final

/-- How the command `c` of the translation ends in the surroundings `e`: the runs are those of `Process.next`. -/
def nextEnd (C : Crypto) (p : Host.Process) (c : Command) (e : HEnv) : End (Option Shown) :=
  match c with
  | .close => .skipped
  | .construct n => .of (Command.run C (.construct n) e p.world.lost).1
  | c => if p.live then .of (c.run C e p.world).1 else .skipped

/-- How provisioning ends in the translation. -/
def pairEnd (b : Boot) : End Nat :=
  .of (Host.provisionPair b.client b.purpose b.label b.limit b.starts b.sessions b.env .empty).1

/-- How each command of a list ends, from the process `p`. -/
def traceEnds (C : Crypto) (p : Host.Process) : List Call → List (End (Option Shown))
  | [] => []
  | (c, e) :: cs => nextEnd C p c e :: traceEnds C (p.next C c e).1 cs

theorem next_shown (C : Crypto) (p : Host.Process) (c : Command) (e : HEnv) : (p.next C c e).2 = (nextEnd C p c e).shown := by
  cases c <;> simp only [Host.Process.next, nextEnd] <;> first
    | rfl
    | (rcases Command.run C _ e _ with ⟨x | _ | _, e', v⟩ <;> rfl)
    | (split
       · rcases Command.run C _ e _ with ⟨x | _ | _, e', v⟩ <;> rfl
       · rfl)

theorem trace_shown (C : Crypto) (cs : List Call) : ∀ p : Host.Process,
    (Host.Execution.trace C p cs).2 = (traceEnds C p cs).map End.shown := by
  induction cs with
  | nil => exact fun _ => rfl
  | cons x cs ih => exact fun p => by simp only [Host.Execution.trace, traceEnds, List.map_cons, ih, next_shown]

theorem nextEnd_meaning (C : Crypto) (p : Host.Process) (c : Command) (e : HEnv) : nextEnd C p c e ≠ .noMeaning := by
  have k : ∀ (b : Bool) (r : Host.Res (Option Shown)), (if b then End.of r else .skipped) ≠ End.noMeaning := by
    intro b r; cases b
    · exact fun h => by cases h
    · exact End.of_meaning r
  cases c <;> first | exact k _ _ | exact End.of_meaning _ | exact fun h => by cases h

theorem traceEnds_meaning (C : Crypto) (cs : List Call) : ∀ p : Host.Process, ∀ x ∈ traceEnds C p cs, x ≠ .noMeaning := by
  induction cs with
  | nil => exact fun _ _ h => absurd h List.not_mem_nil
  | cons y cs ih =>
    intro p x h
    rcases List.mem_cons.mp h with rfl | h
    · exact nextEnd_meaning _ _ _ _
    · exact ih _ x h

end Final
end BCRun
