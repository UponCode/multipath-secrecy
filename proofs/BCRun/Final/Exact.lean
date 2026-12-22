import BCRun.Final.Stages
import BCRun.Final.Vacant
import BCRun.Final.Unspoilt
import BCRun.Final.Histories

set_option autoImplicit false

/-!
**The exact theorems: undisturbed surroundings.**

`Undisturbed e`: no storage operation fails and every free decision of the translation is "no". In such surroundings the bytecode and the
translation do the same with the SAME surroundings: the same result, the same end (`End`: returned, raised, not called), and processes that
stay related (`Same`). The class of an exception is not compared, since the translation has only one. The conditions are about the
process of the translation before the command, and all are decidable:

* `Fits p c`: numbers that SQLite and the eight-byte labels can hold.
* `Free p c`: before the record of the rollover there is no file at the place of the next store and no unfinished intent for it; after
  the record, a staged file and a file under the final name are one file, or one of them is missing (`NextFree`). For histories it is
  proved, not asked for.
* `Settles p c`: only for `settle`, that Bob has neither accepted nor fenced the block before. Counted.lean does without this condition.

`Shapes C`: the primitives give byte strings of the widths that Python checks. `profile6_shapes` proves it for the primitives of the product.
Python tests these widths and the translation says `mayRefuse` there, so without `Shapes` nobody could exclude a refusal.

No condition speaks about the run of the bytecode. With failures nothing of this is needed: see Histories.lean.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Bytes Crypto Shown Command Loose Request Undisturbed Env Tidy)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)
namespace Final

section
variable {C : Crypto} {d : Nat}

/-- The facts about all commands under undisturbed surroundings. -/
theorem facts_exact (S : Host.Shapes C) : Facts True C (call C (d + 9)) Fine BootFits := by
  refine facts (fun _ => S) (fun _ w req r f w1 g => ?_) fun _ w req ticket r f => ?_
  · have k := r.wired
    have a := f.free rfl
    dsimp only at a
    rw [k.a] at a
    exact offer_fits S r f.fits g (offer_place r rfl a g)
  · have k := r.wired
    obtain ⟨a, b⟩ := f.free rfl
    dsimp only at a b
    rw [k.a] at a
    rw [k.b] at b
    exact turn_fits S r f.fits ⟨fun t w1 g => hand_place r rfl a g, fun t w1 g => take_place r rfl b g⟩
end

/-- **One command in undisturbed surroundings.** For every process of the bytecode that a process `p` of the translation represents, where the
translation can reach `p` by any history with any failures: the bytecode shows the same result as the translation with the same surroundings,
it raises an exception exactly where the translation does (`End`), and the processes stay related. -/
theorem step_exact (C : Crypto) (S : Host.Shapes C) (d : Nat) {z : Proc} {p : Host.Process} (h : Same z p) (r : Reached C p) (e : Env)
    (quiet : Undisturbed e) (c : Command) (fit : Fits p c) (free : Free p c) (settles : Settles p c) :
    (step C (call C (d + deep)) rootV registryV z e c).2 = (p.next C c e).2 ∧
      stepEnd C (call C (d + deep)) rootV registryV z e c = nextEnd C p c e ∧
      Same (step C (call C (d + deep)) rootV registryV z e c).1 (p.next C c e).1 := by
  obtain ⟨e', _, _, i, k⟩ := step_ends True C _ Fine (facts_exact (d := d) S).command (facts_exact (d := d) S).opens h r e c
    (fun _ => quiet) fun _ => ⟨fit, free, settles⟩
  rw [i trivial] at k; exact ⟨same_shown k.1, k⟩

/-- **After any history, exact again.** Provisioning and commands with failures and lost processes lead the bytecode to a process that a
process `p` of the translation represents: the one that `history_sim` gives. From there one undisturbed command does exactly what the
translation does, if the three conditions hold at `p`. -/
theorem exact_after (C : Crypto) (S : Host.Shapes C) (d : Nat) (b : Boot) (cs : List Call) :
    ∃ (b' : Boot) (cs' : List Call) (p : Host.Process),
      (∃ e : Env, b' = {b with env := e} ∧ e.coins = b.env.coins ∧ e.tokens = b.env.tokens) ∧
      cs'.map (fun x => (x.1, x.2.coins, x.2.tokens)) = cs.map (fun x => (x.1, x.2.coins, x.2.tokens)) ∧
      p = (Host.Execution.trace C b'.process cs').1 ∧ Same (outcome C (call C (d + deep)) b cs).1 p ∧
      ∀ (e : Env) (c : Command), Undisturbed e → Fits p c → Free p c → Settles p c →
        (step C (call C (d + deep)) rootV registryV (outcome C (call C (d + deep)) b cs).1 e c).2 = (p.next C c e).2 ∧
          stepEnd C (call C (d + deep)) rootV registryV (outcome C (call C (d + deep)) b cs).1 e c = nextEnd C p c e ∧
          Same (step C (call C (d + deep)) rootV registryV (outcome C (call C (d + deep)) b cs).1 e c).1 (p.next C c e).1 := by
  obtain ⟨b', cs', z, ys, h1, _, h3, h4, _, h6⟩ := history_sim C d b cs
  rw [h1]
  exact ⟨b', cs', _, h3, h4, rfl, h6, fun e c u f g k => step_exact C S d h6 ⟨b', cs', rfl⟩ e u c f g k⟩

/-- The same for the weaker condition that the numbers fit as long as no store waits under a staging name. In an undisturbed history none does. -/
theorem history_still (C : Crypto) (S : Host.Shapes C) (d : Nat) (b : Boot) (cs : List Call) (hb : BootFits b) (ub : Undisturbed b.env)
    (u : ∀ x ∈ cs, Undisturbed x.2) (f : Along C (fun p c => Still p → Fits p c ∧ Settles p c) b.process cs) :
    (outcome C (call C (d + deep)) b cs).2 = (Host.Execution.trace C b.process cs).2 ∧
      bootEnd C (call C (d + deep)) rootV registryV b = pairEnd b ∧
      outcomeEnds C (call C (d + deep)) b cs = traceEnds C b.process cs ∧
      Same (outcome C (call C (d + deep)) b cs).1 (Host.Execution.trace C b.process cs).1 := by
  have F := facts_exact (d := d) S
  obtain ⟨e, _, _, i, be, s⟩ := F.boot b (fun _ => ub) fun _ => hb
  rw [i trivial] at s be
  obtain ⟨cs', _, j, k1, k2⟩ := F.history cs s (.boot C b) fun _ => fine_boot b cs u f
  rw [j trivial] at k1 k2
  exact ⟨same_history k1, be, k1, k2⟩

/-- `P` along a history follows from what gives `P` at each command. -/
theorem along_mono {C : Crypto} {P Q : Host.Process → Command → Prop} (k : ∀ p c, P p c → Q p c) (cs : List Call) :
    ∀ {p : Host.Process}, Along C P p cs → Along C Q p cs := by
  induction cs with
  | nil => exact fun _ => trivial
  | cons x cs ih => exact fun h => ⟨k _ _ h.1, ih h.2⟩

/-- **Every undisturbed history, exactly.** Provisioning with numbers that Python accepts and a list of commands in undisturbed surroundings,
with `Fits` and `Settles` at each process that the translation goes through: the bytecode shows the results of the translation in the same
surroundings, provisioning and each command end as in the translation (`End`), and the last processes are related. That the places of the new stores are free is proved: an undisturbed history leaves no file
behind. -/
theorem history_exact (C : Crypto) (S : Host.Shapes C) (d : Nat) (b : Boot) (cs : List Call) (hb : BootFits b) (ub : Undisturbed b.env)
    (u : ∀ x ∈ cs, Undisturbed x.2) (f : Along C (fun p c => Fits p c ∧ Settles p c) b.process cs) :
    ∃ z ys, outcome C (call C (d + deep)) b cs = (z, ys) ∧ ys = (Host.Execution.trace C b.process cs).2 ∧
      bootEnd C (call C (d + deep)) rootV registryV b = pairEnd b ∧
      outcomeEnds C (call C (d + deep)) b cs = traceEnds C b.process cs ∧
      Same z (Host.Execution.trace C b.process cs).1 :=
  ⟨_, _, rfl, history_still C S d b cs hb ub u (along_mono (Q := fun p c => Still p → Fits p c ∧ Settles p c) (fun _ _ h _ => h) cs f)⟩

/-- `Settles` says nothing about other commands: without `settle` the numbers are enough. -/
theorem along_other {C : Crypto} (cs : List Call) : ∀ {p : Host.Process}, (∀ x ∈ cs, ∀ r y z, x.1 ≠ .settle r y z) → Along C FitsStill p cs →
    Along C (fun p c => Still p → Fits p c ∧ Settles p c) p cs := by
  induction cs with
  | nil => exact fun _ _ => trivial
  | cons x cs ih =>
    obtain ⟨c, e⟩ := x
    refine fun n h => ⟨fun s => ⟨h.1 s, ?_⟩, ih (fun y hy => n y (List.mem_cons_of_mem _ hy)) h.2⟩
    have k := n _ (List.mem_cons_self ..)
    cases c <;> first | trivial | exact absurd rfl (k _ _ _)

/-- **A peer that chooses its commands, exactly**, on the bytes of profile 6. The commands `cs` are those that the peer gives to the translation,
where it sees the results of the translation. If they are undisturbed, their numbers fit, and each `settle` fences a block that Bob has not
accepted (`Settles`), then the peer sees the same results from the bytecode, each command ends as in the translation (`End`), and the last
processes are related. Both conditions are asked for only where no store waits under a staging name (`Still`); that this is so everywhere is
proved for these histories. For a peer without `settle` the second one is trivial (`along_other`). -/
theorem online_exact (d : Nat) (p : Peer) (b : Boot) (ws : List (List Bytes)) (hb : BootFits b) (ub : Undisturbed b.env) :
    let cs := p.script _root_.profile6 ws b.process []
    (∀ x ∈ cs, Undisturbed x.2) → Along _root_.profile6 (fun p c => Still p → Fits p c ∧ Settles p c) b.process cs →
    (online (d + deep) rootV registryV p b ws).2 = (Host.Execution.trace _root_.profile6 b.process cs).2 ∧
      onlineEnds (d + deep) rootV registryV p b ws = traceEnds _root_.profile6 b.process cs ∧
      Same (online (d + deep) rootV registryV p b ws).1 (Host.Execution.trace _root_.profile6 b.process cs).1 := by
  intro cs u f
  have F := facts_exact (d := d) Host.profile6_shapes
  obtain ⟨e, _, _, i, _, s⟩ := F.boot b (fun _ => ub) fun _ => hb
  rw [i trivial] at s
  obtain ⟨cs', j, k1, k2⟩ := F.drive p ws [] s (.boot _ b) fun _ => fine_boot b cs u f
  rw [j trivial] at k1 k2
  exact ⟨same_drive k1, k1, k2⟩
end Final
end BCRun
