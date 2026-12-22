import BCRun.History
import BCRun.Raw.provisionPairParts
import BCRun.Final.TightRules
import BCRun.Rolled

set_option autoImplicit false

/-!
The condition on numbers of the exact theorems (`step_exact`, `history_exact`, `online_exact`).

The model counts in natural numbers. Python counts without a limit too, but it writes the counts into columns of SQLite, which end
at `2^63`, and the session labels into eight bytes. `Fits p c` says that the numbers which the command `c` can reach from the process
`p` are inside. It speaks about numbers only: about the stores and the handles of the two present endpoints, for `offer` and `rotate`
about the stores of the next epoch too, and for the constructor about the two stores that the policy names. It says nothing about
older epochs, and nothing about the run of the bytecode. It is decidable.

`Free p c` is the second condition, about the place of the next store (`NextFree`). As long as the device has no record of a rollover,
there is no file at that place, and the device has no unfinished intent for it. After the record files may lie there: a staged file and
a file under the final name are one file, or one of them is missing. The condition is no difference between Python and
the model. `_paths`
(oem_pilot.py, "already exists") refuses when a file of the next store is there, under its final or under its staging name, and
the translation says `mayRefuse` at that point: a refusal is allowed and not certain. `Free` is the condition under which Python's
refusal is certain not to happen. Python refuses before anything is spent. The condition is needed only for a single command in an
arbitrary state (`step_exact`, `exact_after`); a history without failures leaves no such file behind, so it is proved there and is no
condition of `history_exact` and `online_exact`.

`Settles p c`, the third, says something only for `settle`: see there.

`fits_example`, `fits_edge`, `free_edge`: processes that satisfy both, up to the largest change count, one with a count larger by one that
does not fit, and one whose next place is not free. `settles_edge` is the same for `Settles`.
-/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Handle Command Process Allot)
namespace Final

/-- `P` holds for the value, if there is one. -/
def Each {α : Type} (o : Option α) (P : α → Prop) : Prop := match o with | some x => P x | none => True
instance {α : Type} (o : Option α) (P : α → Prop) [DecidablePred P] : Decidable (Each o P) := by
  unfold Each; cases o <;> infer_instance
theorem Each.at_ {α : Type} {o : Option α} {P : α → Prop} (h : Each o P) {x : α} (e : o = some x) : P x := by subst e; exact h
instance {label depth starts cap : Nat} : Decidable (Allot label depth starts cap) := by unfold Allot; infer_instance

/-- The numbers of one device store.
* The label, the epoch, the limit of starts and the limit of epochs are numbers that Python accepts for a store (`Allot`): the label has
  eight bytes and is larger than the epoch, the epoch is below the limit of epochs, at least 4 starts are allowed.
* The limits of checks and of answers are positive and below `2^63`.
* The change count has room for 100 more transactions. No command makes that many on one store.
* The store can be opened once more.
* The label of the last epoch, which a store keeps until its receipt has come, has eight bytes. -/
def StoreFits (s : Store) : Prop :=
  Allot s.dev.label s.dev.depth s.dev.startCap s.dev.sessionCap ∧
    (1 ≤ s.dev.checkCap ∧ s.dev.checkCap < 9223372036854775808) ∧ (1 ≤ s.dev.answerCap ∧ s.dev.answerCap < 9223372036854775808) ∧
    s.mark + 100 < 9223372036854775808 ∧ s.generation + 1 < 9223372036854775808 ∧
    Each s.dev.opening fun o => o.old < 18446744073709551616
/-- The numbers of an open endpoint object: the same four numbers, and room for 100 more transactions. -/
def HandleFits (h : Handle) : Prop :=
  Allot h.label h.depth h.startCap h.sessionCap ∧ h.mark + 100 < 9223372036854775808
/-- The store of `r`, and the one that waits for `r` under the staging name. -/
def PlaceFits (w : World) (r : Ref) : Prop := Each (w.store r) StoreFits ∧ Each (w.staged r).join StoreFits

/-- The numbers of the two endpoints that the controller holds, and its epoch. -/
def Steps (w : World) : Prop :=
  w.ctl.depth + 1 < 9223372036854775808 ∧ HandleFits (w.handle w.ctl.a) ∧ HandleFits (w.handle w.ctl.b)

/-- The numbers that the command `c` can reach from `p`. A command of a process without a controller does nothing. `close` and `revoke`
ask for nothing. `offer` and `rotate` also work on the stores of the present epoch as a source and on those of the next one. -/
def Fits (p : Process) (c : Command) : Prop :=
  match c with
  | .construct _ => Each p.world.policy fun x => x.epoch < 9223372036854775808 ∧ x.serial < 9223372036854775808 ∧
      PlaceFits p.world ⟨.alice, x.epoch⟩ ∧ PlaceFits p.world ⟨.bob, x.epoch⟩
  | .close | .revoke => True
  | .start _ | .receive _ _ | .finish _ _ | .settle _ _ _ | .recoverPrefix _ | .release _ _ => p.live = true → Steps p.world
  | .offer _ | .rotate _ _ => p.live = true → Steps p.world ∧
      (PlaceFits p.world p.world.ctl.a ∧ PlaceFits p.world p.world.ctl.b) ∧
      PlaceFits p.world p.world.ctl.a.next ∧ PlaceFits p.world p.world.ctl.b.next

/-- The numbers with which a pair is provisioned: neither name is empty (they are numbers in the model, zero is the empty name), the
label, the limit of starts and the number of sessions are accepted for a store (`Allot`, at the epoch 0), at least 5 starts are allowed,
and the limit of checks and answers is between 5 and `2^63 - 1`. The translation has none of these tests and says `mayRefuse`; with
`sessions = 2^63` Python raises ValueError "invalid allocation" and the undisturbed translation goes on. -/
def BootFits (b : Host.Execution.Boot) : Prop :=
  (b.client ≠ 0 ∧ b.purpose ≠ 0) ∧ Allot b.label 0 b.starts b.sessions ∧ 5 ≤ b.starts ∧ 5 ≤ b.limit ∧ b.limit < 9223372036854775808
instance (b : Host.Execution.Boot) : Decidable (BootFits b) := by unfold BootFits; infer_instance
theorem BootFits.bootable {b : Host.Execution.Boot} (h : BootFits b) : Bootable b.client b.purpose b.label b.limit b.starts b.sessions := by
  obtain ⟨⟨h1, h2⟩, ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, h3, h4, h5⟩ := h
  exact ⟨h1, h2, ⟨a2, a1, a4, a5⟩, ⟨h4, by omega⟩, h3, ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩⟩

instance (s : Store) : Decidable (StoreFits s) := by unfold StoreFits; infer_instance
instance (h : Handle) : Decidable (HandleFits h) := by unfold HandleFits; infer_instance
instance (w : World) (r : Ref) : Decidable (PlaceFits w r) := by unfold PlaceFits; infer_instance
instance (w : World) : Decidable (Steps w) := by unfold Steps; infer_instance
instance (p : Process) (c : Command) : Decidable (Fits p c) := by unfold Fits; cases c <;> infer_instance

/-- The place of the next store of the device `r`. As long as `r` has no record of a rollover, there is no file at that place, and
`r` has no unfinished intent for it. After the record, a staged file and a file under the final name are one file, or one of them is
missing: the move of the two files is not done, done, or half done. -/
def NextFree (w : World) (r : Ref) : Prop := Each (w.store r) fun s =>
  (s.dev.record = none → FreePlace w r.next ∧ s.intent ≠ some r.next) ∧ (s.dev.record ≠ none → OneFile w r.next)
/-- The places at which the command makes a store are free. -/
def Free (p : Process) (c : Command) : Prop :=
  match c with
  | .offer _ => p.live = true → NextFree p.world p.world.ctl.a
  | .rotate _ _ => p.live = true → NextFree p.world p.world.ctl.a ∧ NextFree p.world p.world.ctl.b
  | _ => True

/-- Alice waits for the answer to a round of an application block (names from 12), and Bob has not accepted that block and not fenced
it: his floor is below the name. Without such a round the condition is empty. -/
def NotYetAccepted (w : World) : Prop := Each (w.store w.ctl.a) fun x => Each (w.store w.ctl.b) fun y =>
  12 ≤ x.dev.outstanding → y.dev.floor < x.dev.outstanding
/-- The third condition concerns `settle` only. `settle` first fences Bob (core.py, `fence`):
`UPDATE options SET value=? WHERE name='last_accepted'`, with the larger one of the present value and the name. If Bob has accepted or fenced this
block already, the UPDATE writes the value that is there. SQLite counts the row as changed, so Python raises Bob's change count by one. The
translation compares the contents, sees no difference and leaves the count to a decision of the surroundings, and in undisturbed surroundings
that decision is no. So in this one case the change count of Bob's store differs by one, and the theorems of Exact.lean leave the case out.
`step_sim` and `history_sim` say that there is a decision with which the two agree. Counted.lean names it, and there the exact theorems
hold for every `settle` (`step_counted`, `history_counted`, `online_counted`). -/
def Settles (p : Process) (c : Command) : Prop :=
  match c with
  | .settle _ _ _ => p.live = true → NotYetAccepted p.world
  | _ => True

instance (w : World) : Decidable (NotYetAccepted w) := by unfold NotYetAccepted; infer_instance
instance (p : Process) (c : Command) : Decidable (Settles p c) := by unfold Settles; cases c <;> infer_instance
instance (w : World) (r : Ref) : Decidable (FreePlace w r) :=
  decidable_of_iff (w.store r = none ∧ w.staged r = none ∧ w.anchor r = none ∧ w.stagedAnchor r = none)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.store, h.staged, h.anchor, h.stagedAnchor⟩⟩
instance (w : World) (r : Ref) : Decidable (OneFile w r) :=
  decidable_of_iff ((w.stagedAnchor r = none ∨ w.anchor r = none ∨ w.stagedAnchor r = w.anchor r) ∧
      (w.staged r = none ∨ w.store r = none ∨ w.staged r = some (w.store r)))
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.anchor, h.store⟩⟩
instance (w : World) (r : Ref) : Decidable (NextFree w r) := by unfold NextFree; infer_instance
instance (p : Process) (c : Command) : Decidable (Free p c) := by unfold Free; cases c <;> infer_instance

/-! Examples: a controller in its first epoch whose two endpoints have the change count `m`. -/

/-- A handle with small numbers and the change count `m`. -/
def sampleHandle (m : Nat) : Handle := {Handle.blank with label := 1, startCap := 20, sessionCap := 3, mark := m}
/-- A store with the same numbers. -/
def sampleStore (role : Host.Role) (m : Nat) : Store := {Host.madeStore role [] 1 5 5 none 0 20 3 1 with mark := m}
/-- A live process with such handles, with the two stores of the first epoch and with no other file. -/
def sample (m : Nat) : Process :=
  ⟨{World.empty with
      handle := fun _ => sampleHandle m
      store := fun r => if r.index = 0 then some (sampleStore r.role m) else none
      ctl := {World.empty.ctl with a := ⟨.alice, 0⟩, b := ⟨.bob, 0⟩}}, true⟩
/-- The numbers of the fixed client for 4 sessions, up to the largest number of sessions, and one more. -/
theorem boot_example (e : Host.Env) : BootFits ⟨1, 2, 24, 24, 20, 4, e⟩ ∧ BootFits ⟨1, 2, 24, 24, 20, 9223372036854775807, e⟩ ∧
    ¬BootFits ⟨1, 2, 24, 24, 20, 9223372036854775808, e⟩ := by
  have h : ∀ n, BootFits ⟨1, 2, 24, 24, 20, n, e⟩ ↔ Allot 24 0 20 n := fun n =>
    ⟨fun h => h.2.1, fun h => ⟨⟨Nat.one_ne_zero, Nat.succ_ne_zero 1⟩, h, (by decide : 5 ≤ 20), (by decide : 5 ≤ 24), (by decide : 24 < 9223372036854775808)⟩⟩
  rw [h, h, h]; decide
/-- The numbers of the sample fit, and its next places are free. -/
theorem fits_example : Fits (sample 5) (.start .other) ∧ Fits (sample 5) (.offer .other) ∧ Fits (sample 5) (.rotate .other .other) ∧
    Free (sample 5) (.rotate .other .other) := by decide
/-- The edge: room for 100 transactions, and for 99. -/
theorem fits_edge : Fits (sample 9223372036854775707) (.offer .other) ∧ ¬Fits (sample 9223372036854775708) (.offer .other) := by decide
/-- An anchor file of the next epoch that somebody has left: the place is not free. -/
theorem free_edge : ¬Free ⟨{(sample 5).world with anchor := fun r => if r.index = 1 then some (1, 1) else none}, true⟩ (.offer .other) := by
  decide
/-- The sample with a round that Alice waits for, about the block `n`, and with Bob's floor `f`. -/
def waiting (n f : Nat) : Process :=
  ⟨{(sample 5).world with store := fun r => if r.index = 0 then some {sampleStore r.role 5 with
      dev := {(sampleStore r.role 5).dev with outstanding := (if r.role = .alice then n else 0), floor := f}} else none}, true⟩
/-- Bob has seen the block 12 and Alice waits for 13: `settle` is covered. He has accepted 13 too, and only the answer was lost: it is not. -/
theorem settles_edge : Settles (waiting 13 12) (.settle .other .other .other) ∧ ¬Settles (waiting 13 13) (.settle .other .other .other) ∧
    Settles (sample 5) (.settle .other .other .other) := by decide

end Final
end BCRun
