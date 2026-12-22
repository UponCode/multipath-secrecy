import BCRun.Final.Exact
import BCRun.Final.Decisions

set_option autoImplicit false

/-!
**The exact theorems for every `settle`.** Exact.lean leaves out one case (`Settles`): `settle` fences a block whose name Bob's floor has
reached already. Either Bob has accepted the block and only the answer was lost, which is the ordinary use of `settle`, or an earlier `settle`
has fenced it and its process was lost before Alice's part. Here the case is covered, with the same results and related processes.

The translation then needs one decision "yes", and this file says which one (`counted`). Nothing else differs from Exact.lean.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Bytes Crypto Shown Command Loose Request Undisturbed Env Process Tidy Joins Even Twin noes)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)
namespace Final

/-- The surroundings in which the translation does what the bytecode does in the undisturbed `e`.

`fence` writes the larger one of Bob's floor and the name of the block. If Bob has accepted the block, or has fenced it
in an earlier `settle` that did not come to its end, this is the value that is there already.
Python then executes `UPDATE options SET value=?`, SQLite counts the row as changed, and `_step` raises Bob's mark by one. The translation
compares the contents of the store before and after the block. It sees no difference and leaves it open whether the count has moved: it asks
for a free decision. "Yes" means: the count has moved, so Bob's mark is raised. The decision says nothing about failures or refusals.

If `Settles p c` holds, there is no such case and the surroundings are `e` itself. If it fails, the fifth decision is "yes". The four before
it belong to the four readings of the status, which are blocks of `_step` too: in `authorize` for both devices, in `settle` for Alice, in
`fence` for Bob. They only read, the count does not move, and they stay "no". The fifth is the one of the `fence` itself. That there are
exactly four before it is proved for every request, every position and every world in which `Settles` fails (`Joins.settle`), with a registry or
without. A `settle` that is refused before the `fence`, for example for a used serial number or another position, does not reach the fifth
decision, and then it has no effect.

A "yes" at another place can give the same marks: the second and the fourth reading are Bob's too. It would not be the right one, for it would
say that reading a status has moved the count. -/
def counted (p : Process) (c : Command) (e : Env) : Env := if Settles p c then e else e.saying (noes 4 (true :: e.choices))

/-- The same for the commands of a history, each at the process that the translation has reached. -/
def countedAll (C : Crypto) : Process → List Call → List Call
  | _, [] => []
  | p, (c, e) :: cs => (c, counted p c e) :: countedAll C (p.next C c (counted p c e)).1 cs

/-- The commands of a peer that sees the results of the translation in these surroundings. -/
def countedScript (C : Crypto) (peer : Peer) : List (List Bytes) → Process → List (Option Shown) → List Call
  | [], _, _ => []
  | w :: ws, p, seen => match peer.act seen with
    | none => []
    | some (c, e) =>
      let e := counted p c {e with coins := w}
      (c, e) :: countedScript C peer ws (p.next C c e).1 (seen ++ [(p.next C c e).2])

/-! ### The surroundings -/

theorem counted_of {p : Process} {c : Command} (h : Settles p c) (e : Env) : counted p c e = e := ite_eq_left h
theorem counted_else {p : Process} {c : Command} (h : ¬ Settles p c) (e : Env) : counted p c e = e.saying (noes 4 (true :: e.choices)) := ite_eq_right h
/-- Failures, samples and tokens stay as they are. -/
theorem counted_same (p : Process) (c : Command) (e : Env) :
    (counted p c e).faults = e.faults ∧ (counted p c e).coins = e.coins ∧ (counted p c e).tokens = e.tokens := by
  unfold counted; split <;> exact ⟨rfl, rfl, rfl⟩
/-- The commands, the samples and the tokens of the history are those of `cs`. -/
theorem countedAll_bare (C : Crypto) (cs : List Call) : ∀ p, (countedAll C p cs).map bare = cs.map bare := by
  induction cs with
  | nil => exact fun _ => rfl
  | cons x cs ih =>
    obtain ⟨c, e⟩ := x
    exact fun p => by simp only [countedAll, List.map_cons, ih, bare, (counted_same p c e).2]
/-- Where every command satisfies `Settles`, nothing is changed: then these are the exact theorems of Exact.lean. -/
theorem countedAll_of {C : Crypto} (cs : List Call) : ∀ {p : Process}, Along C Settles p cs → countedAll C p cs = cs := by
  induction cs with
  | nil => exact fun _ => rfl
  | cons x cs ih =>
    obtain ⟨c, e⟩ := x
    exact fun h => by simp only [countedAll, counted_of h.1, ih h.2]

/-- The case that Exact.lean leaves out: a live process, Alice waits for the answer to an application block, and Bob's floor is not below its
name. -/
theorem settles_not {p : Process} {c : Command} (h : ¬ Settles p c) : ∃ req x y, c = .settle req x y ∧ p.live = true ∧
    ∃ za zb, p.world.store p.world.ctl.a = some za ∧ p.world.store p.world.ctl.b = some zb ∧
      12 ≤ za.dev.outstanding ∧ za.dev.outstanding ≤ zb.dev.floor := by
  cases c with
  | settle req x y =>
    unfold Settles NotYetAccepted Each at h
    simp only [Classical.not_imp] at h
    obtain ⟨l, h⟩ := h
    refine ⟨req, x, y, rfl, l, ?_⟩
    cases ha : p.world.store p.world.ctl.a with
    | none => rw [ha] at h; exact absurd trivial h
    | some za =>
      cases hb : p.world.store p.world.ctl.b with
      | none => rw [ha, hb] at h; exact absurd trivial h
      | some zb =>
        rw [ha, hb] at h
        simp only [Classical.not_imp, Nat.not_lt] at h
        exact ⟨za, zb, rfl, rfl, h⟩
  | _ => exact absurd trivial h

/-! ### One command -/

theorem even_stepAs {α : Type} {ch : HM Bool} (h : Even ch) (r : Ref) {b : HM α} (k : Even b) : Even (stepAs ch r b) := by
  unfold stepAs stepBody
  have := @Host.EvenOf.publishMark
  evens
theorem even_fenceAs {ch : HM Bool} (h : Even ch) (r : Ref) (x : Host.Spot) : Even (fenceAs ch r x) := by
  have := fun r {α : Type} {b : HM α} => even_stepAs (α := α) (b := b) h r
  unfold fenceAs
  evens
theorem even_settleAs {ch : HM Bool} (h : Even ch) (req : Loose Request) (x : Loose Host.Position) (y : Loose Bool) : Even (settleAs ch req x y) := by
  have := even_fenceAs h
  unfold settleAs
  evens

/-- The command `settle` of the translation in which the UPDATE of the `fence` always counts as a change. Nothing is asked of the surroundings
there. All other blocks of `_step` are as in the translation. -/
def settleCounting (req : Loose Request) (x : Loose Host.Position) (y : Loose Bool) : HM (Option Shown) := do
  let a ← settleAs (pure true) req x y
  pure (some (.settled a))
theorem even_settleCounting (req : Loose Request) (x : Loose Host.Position) (y : Loose Bool) : Even (settleCounting req x y) :=
  .bind (even_settleAs (.pure _) req x y) fun _ => .pure _

/-- **`settle` of the bytecode counts the UPDATE of the `fence`, always**: in undisturbed surroundings it ends as `settleCounting`, whether Bob's
floor has reached the block already or not. -/
theorem settled_ends {C : Crypto} {d : Nat} {z : Proc} {p : Process} (h : Same z p) (r : Reached C p) {e : Env} (quiet : Undisturbed e)
    {req : Loose Request} {x : Loose Host.Position} {y : Loose Bool} (fit : Fits p (.settle req x y)) (l : p.live = true) :
    let o := settleCounting req x y e p.world
    stepEnd C (call C (d + deep)) rootV registryV z e (.settle req x y) = .of o.1 ∧
      Same (step C (call C (d + deep)) rootV registryV z e (.settle req x y)).1
        ⟨match o.1 with | .died => o.2.2.lost | _ => o.2.2, match o.1 with | .died => false | _ => true⟩ := by
  intro o
  have m := h.mode
  obtain ⟨v, hv⟩ : ∃ v, z.ctl = some v := by
    have := h.live; rw [l, Proc.live] at this
    cases hz : z.ctl with
    | none => rw [hz] at this; cases this
    | some v => exact ⟨v, rfl⟩
  obtain ⟨a, na, nb, rfl, ct, la, lb⟩ := h.object v hv
  obtain ⟨f, args, kw, ht, hs, he⟩ := step_live (C := C) (run := call C (d + deep)) (c := .settle req x y) e nofun nofun m hv
  cases ht
  have hp : (⟨p.world, true⟩ : Process) = p := by rw [← l]
  have r' : Reached C ⟨p.world, true⟩ := by rw [hp]; exact r
  have k := raw_ctlSettleAs (pure true) (fun _ => .pure _) True C (d + 3) {(z.st.setEnv e) with saves := [], out := []} p.world m
    (fun _ => undisturbed_quiet quiet) h.files a na nb (ct.same rfl fun _ => rfl)
    (ready_of h.closed la lb r' (fun _ => fit l) (by decide) (by decide)) req x y
    (r'.floor _) (r'.out _) fun _ _ _ _ _ _ _ _ => .pure _
  rw [show ({(z.st.setEnv e) with saves := [], out := []} : St).txns = [] from h.closed] at k
  have k := shows (g := fun a => some (Shown.settled a)) (E' := fun s' w' => Kept a s' w')
    (K' := fun b v s' w' => shownOf (.settle req x y) v = some b ∧ Kept a s' w')
    (out := callFn (call C (d + deep)) .Controller_settle (.obj (.ref a.obj) :: [requestV req, positionV x])
      [(n!"retire_pair", looseV boolV y)] {(z.st.setEnv e) with saves := [], out := []}) k
    (fun b v s' w' e => ⟨by
      rw [e.1]
      cases b
      · rfl
      · simp only [shownOf, settledV, ite_true], e.2.kept h.closed⟩) fun _ _ e => e.kept h.closed
  revert o
  rw [hs, he]
  have done : ∀ {b : Host.Res (Option Shown)} {w1 : World} {u' : Supply}, Runs True (settleCounting req x y) p.world (supply e) b w1 u' →
      ∃ e2, settleCounting req x y e p.world = (b, e2, w1) := fun ru => by
    obtain ⟨e', e2, _, _, i, hr⟩ := Runs.env (even_settleCounting req x y) ru fun _ => quiet
    rw [i trivial] at hr
    exact ⟨e2, hr⟩
  revert k
  generalize callFn (call C (d + deep)) .Controller_settle _ _ _ = out
  intro k
  rcases out with ⟨b | b, s⟩
  · rcases k with ⟨hm, _, _, w1, ru, kp⟩ | ⟨hm, w1, ru, f⟩
    · obtain ⟨e2, hr⟩ := done ru
      rw [hr]
      simp only [finished, callEnd, End.of, hm]
      exact ⟨trivial, kp.same hm la lb⟩
    · obtain ⟨e2, hr⟩ := done ru
      rw [hr]
      simp only [finished, callEnd, End.of, hm]
      exact ⟨trivial, same_ended f (by rw [hm]; nofun)⟩
  · obtain ⟨hm, _, _, w1, ru, sh, kp⟩ := k
    obtain ⟨e2, hr⟩ := done ru
    rw [hr]
    simp only [finished, callEnd, End.of, hm, sh]
    exact ⟨trivial, kp.same hm la lb⟩

/-- The translation in the counted surroundings does what `settleCounting` does in the undisturbed ones. -/
theorem counted_run (C : Crypto) {w : World} {e : Env} (quiet : Undisturbed e) (req : Loose Request) (x : Loose Host.Position) (y : Loose Bool)
    (h : ∃ za zb, w.store w.ctl.a = some za ∧ w.store w.ctl.b = some zb ∧ 12 ≤ za.dev.outstanding ∧ za.dev.outstanding ≤ zb.dev.floor) :
    let o := Command.run C (.settle req x y) (e.saying (noes 4 (true :: e.choices))) w
    o.1 = (settleCounting req x y e w).1 ∧ o.2.2 = (settleCounting req x y e w).2.2 := by
  obtain ⟨za, zb, ha, hb, l1, l2⟩ := h
  have j := Joins.then_ (Joins.settle (w := w) req x y (fun za' zb' h1 h2 => by rw [ha] at h1; rw [hb] at h2; cases h1; cases h2; exact ⟨l1, l2⟩)
    (by rw [ha]; nofun) (by rw [hb]; nofun)) fun a => pure (some (Shown.settled a))
  obtain ⟨r, e1, e2, v, h1, h2, _⟩ := j e e.choices
  have tw : Twin e (e.saying (noes 4 e.choices)) := ⟨quiet, ⟨quiet.1, fun c hc => by
    rcases List.mem_append.mp hc with k | k
    · exact (List.mem_replicate.mp k).2
    · exact quiet.2 c k⟩, rfl, rfl⟩
  obtain ⟨a, b⟩ := (even_settleCounting req x y).run tw w
  dsimp only
  rw [a, b]
  unfold settleCounting
  rw [h1]
  have run : Command.run C (.settle req x y) = (Host.Controller.settle req x y >>= fun a => pure (some (.settled a))) := rfl
  rw [run, h2]
  exact ⟨rfl, rfl⟩

/-- **One command in undisturbed surroundings, `settle` without exception.** As `step_exact`, and without its condition `Settles`: the bytecode
runs in the undisturbed `e`, the translation in `counted p c e`. If `Settles p c` holds, this is `e` itself; if not, the UPDATE of the `fence`
writes the value that is there, and the translation is told that the row has been counted. That is the whole difference. In both cases the results are
the same, the command ends in the same way, and the processes stay related. -/
theorem step_counted (C : Crypto) (S : Host.Shapes C) (d : Nat) {z : Proc} {p : Process} (h : Same z p) (r : Reached C p) (e : Env)
    (quiet : Undisturbed e) (c : Command) (fit : Fits p c) (free : Free p c) :
    (step C (call C (d + deep)) rootV registryV z e c).2 = (p.next C c (counted p c e)).2 ∧
      stepEnd C (call C (d + deep)) rootV registryV z e c = nextEnd C p c (counted p c e) ∧
      Same (step C (call C (d + deep)) rootV registryV z e c).1 (p.next C c (counted p c e)).1 := by
  by_cases s : Settles p c
  · rw [counted_of s]; exact step_exact C S d h r e quiet c fit free s
  obtain ⟨req, x, y, rfl, l, m⟩ := settles_not s
  rw [counted_else s]
  obtain ⟨a, b⟩ := settled_ends (d := d) h r quiet fit l
  obtain ⟨c1, c2⟩ := counted_run C quiet req x y m
  rw [← c1] at a b
  rw [← c2] at b
  have k : stepEnd C (call C (d + deep)) rootV registryV z e (.settle req x y) = nextEnd C p (.settle req x y) (e.saying (noes 4 (true :: e.choices))) := by
    rw [a, nextEnd_live (c := .settle req x y) _ nofun nofun l]
  refine ⟨same_shown k, k, ?_⟩
  rw [next_live (c := .settle req x y) _ nofun nofun l]
  revert b
  rcases Command.run C (.settle req x y) (e.saying (noes 4 (true :: e.choices))) p.world with ⟨_ | _ | _, e', v⟩ <;> exact id

/-! ### Histories -/

/-- A command in the counted surroundings leaves no file under a staging name and no rollover half done. `settle` begins no rollover, whatever
the surroundings do (`Inert`); the other commands run undisturbed. -/
theorem tidy_counted {C : Crypto} {p : Process} (r : Reached C p) (h : Tidy p.world) (c : Command) {e : Env} (u : Undisturbed e) :
    Tidy (p.next C c (counted p c e)).1.world := by
  obtain ⟨st, g⟩ := r.bounds
  by_cases s : Settles p c
  · rw [counted_of s]; exact h.process C g.rep.2 c u
  obtain ⟨req, x, y, rfl, l, -⟩ := settles_not s
  rw [next_live (c := .settle req x y) _ nofun nofun l]
  have i : Host.Inert (Command.run C (.settle req x y)) := .bind (Host.InertOf.Controller.settle req x y) fun _ => .pure _
  have k := i.at_ h.clear (counted p (.settle req x y) e)
  revert k
  rcases Command.run C (.settle req x y) (counted p (.settle req x y) e) p.world with ⟨_ | _ | _, e', v⟩ <;> dsimp only
  · exact h.tame
  · exact h.tame
  · exact fun k => (h.tame k).lost

/-- Commands from a related pair of processes. -/
theorem commands_counted (C : Crypto) (S : Host.Shapes C) (d : Nat) (cs : List Call) : ∀ {z : Proc} {p : Process}, Same z p → Reached C p →
    Tidy p.world → (∀ x ∈ cs, Undisturbed x.2) → Along C FitsStill p (countedAll C p cs) →
    commandEnds C (call C (d + deep)) rootV registryV z cs = traceEnds C p (countedAll C p cs) ∧
      Same (BCRun.history C (call C (d + deep)) rootV registryV z cs).1 (Host.Execution.trace C p (countedAll C p cs)).1 := by
  induction cs with
  | nil => exact fun h _ _ _ _ => ⟨rfl, h⟩
  | cons x cs ih =>
    obtain ⟨c, e⟩ := x
    intro z p h r t u ⟨f, a⟩
    have ue := u _ (List.mem_cons_self ..)
    obtain ⟨_, k1, k2⟩ := step_counted C S d h r e ue c (f (still_of t)) (free_of t c)
    obtain ⟨j1, j2⟩ := ih k2 (r.next c _) (tidy_counted r t c ue) (fun y hy => u y (List.mem_cons_of_mem _ hy)) a
    exact ⟨by simp only [commandEnds, countedAll, traceEnds, k1, j1], j2⟩

/-- **Every undisturbed history, exactly, `settle` without exception.** As `history_exact`, and without `Settles`: the only condition on the
commands is that the numbers fit (`Fits`) at each process that the translation goes through. The translation runs with the same commands, samples and
tokens (`countedAll_bare`), without failures, and with the decision "yes" exactly at a `settle` for a block that Bob has accepted
or fenced already (`counted`). -/
theorem history_counted (C : Crypto) (S : Host.Shapes C) (d : Nat) (b : Boot) (cs : List Call) (hb : BootFits b) (ub : Undisturbed b.env)
    (u : ∀ x ∈ cs, Undisturbed x.2) (f : Along C FitsStill b.process (countedAll C b.process cs)) :
    (outcome C (call C (d + deep)) b cs).2 = (Host.Execution.trace C b.process (countedAll C b.process cs)).2 ∧
      bootEnd C (call C (d + deep)) rootV registryV b = pairEnd b ∧
      outcomeEnds C (call C (d + deep)) b cs = traceEnds C b.process (countedAll C b.process cs) ∧
      Same (outcome C (call C (d + deep)) b cs).1 (Host.Execution.trace C b.process (countedAll C b.process cs)).1 := by
  obtain ⟨e, _, _, i, be, s⟩ := (facts_exact (d := d) S).boot b (fun _ => ub) fun _ => hb
  rw [i trivial] at s be
  obtain ⟨k1, k2⟩ := commands_counted C S d cs s (.boot C b) (Tidy.boot b) u f
  exact ⟨same_history k1, be, k1, k2⟩

/-- A peer from a related pair of processes. -/
theorem drive_counted (C : Crypto) (S : Host.Shapes C) (d : Nat) (peer : Peer) (ws : List (List Bytes)) :
    ∀ {z : Proc} {p : Process} (seen : List (Option Shown)), Same z p → Reached C p → Tidy p.world →
      (∀ s c e, peer.act s = some (c, e) → Undisturbed e) → Along C FitsStill p (countedScript C peer ws p seen) →
      driveEnds C (call C (d + deep)) rootV registryV peer ws z seen = traceEnds C p (countedScript C peer ws p seen) ∧
        Same (BCRun.drive C (call C (d + deep)) rootV registryV peer ws z seen).1
          (Host.Execution.trace C p (countedScript C peer ws p seen)).1 := by
  induction ws with
  | nil => exact fun _ h _ _ _ _ => ⟨rfl, h⟩
  | cons w ws ih =>
    intro z p seen h r t u a
    simp only [BCRun.drive, driveEnds]
    simp only [countedScript] at a ⊢
    rcases ha : peer.act seen with _ | ⟨c, e⟩
    · exact ⟨rfl, h⟩
    simp only [ha] at a ⊢
    have ue : Undisturbed {e with coins := w} := have k := u _ _ _ ha; ⟨k.1, k.2⟩
    obtain ⟨k0, k1, k2⟩ := step_counted C S d h r _ ue c (a.1 (still_of t)) (free_of t c)
    obtain ⟨j1, j2⟩ := ih (seen ++ [(p.next C c (counted p c {e with coins := w})).2]) k2 (r.next c _) (tidy_counted r t c ue) u a.2
    rw [k0]
    exact ⟨by simp only [traceEnds]; rw [k1, j1], j2⟩

/-- **A peer that chooses its commands, exactly, `settle` without exception**, on the bytes of profile 6. The peer gives every command in undisturbed
surroundings, whatever it has seen (`online_exact` asks this only for the commands of the run); `cs` are the commands that
it gives to the translation, where a `settle` for a block that Bob has accepted or fenced already runs with the decision "yes"
(`countedScript`). If the numbers fit at each process, the peer sees the same results from the bytecode, each command ends in the same way, and the last processes are related. -/
theorem online_counted (d : Nat) (p : Peer) (b : Boot) (ws : List (List Bytes)) (hb : BootFits b) (ub : Undisturbed b.env)
    (u : ∀ s c e, p.act s = some (c, e) → Undisturbed e) :
    let cs := countedScript _root_.profile6 p ws b.process []
    Along _root_.profile6 FitsStill b.process cs →
    (online (d + deep) rootV registryV p b ws).2 = (Host.Execution.trace _root_.profile6 b.process cs).2 ∧
      onlineEnds (d + deep) rootV registryV p b ws = traceEnds _root_.profile6 b.process cs ∧
      Same (online (d + deep) rootV registryV p b ws).1 (Host.Execution.trace _root_.profile6 b.process cs).1 := by
  intro cs f
  obtain ⟨e, _, _, i, _, s⟩ := (facts_exact (d := d) Host.profile6_shapes).boot b (fun _ => ub) fun _ => hb
  rw [i trivial] at s
  obtain ⟨k1, k2⟩ := drive_counted _ Host.profile6_shapes d p ws [] s (.boot _ b) (Tidy.boot b) u f
  exact ⟨same_drive k1, k1, k2⟩

end Final
end BCRun
