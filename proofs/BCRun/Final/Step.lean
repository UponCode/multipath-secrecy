import BCRun.History
import BCRun.Controller
import BCRun.Final.Pad
import BCRun.Final.Ended

set_option autoImplicit false

/-!
One command: the captured bytecode and the translation side by side.

`Same z p` relates a process of the run to a process of the translation. `Ok` says what a method of the
controller gives, in the shape of `Ends`; the raw theorems prove it for each command. `step_ends` turns it into one
statement about `BCRun.step` and `Process.next`, with a condition `q`:

* for `q` false the surroundings are arbitrary. The translation runs with the same samples and tokens and with failure
  decisions of its own, because it refuses at places where Python cannot fail, and has a free test where Python compares;
* for `q` true the surroundings are undisturbed, and the translation runs in the SAME surroundings.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Bytes Crypto Shown Command Undisturbed Twin Even)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)
namespace Final

/-- The process `z` of the run and the process `p` of the translation.

* The files are the same, always.
* Both have a controller object or neither has.
* If there is one, the object in the memory of the run represents the controller of `p` and the two handles that it
  names. Both endpoints were opened on stores without foreign data keys (`loaded`).
* No transaction is open, and the run has a meaning.

A process without a controller has no memory that matters: `object` says nothing about it. -/
structure Same (z : Proc) (p : Host.Process) : Prop where
  live : p.live = z.live
  files : Files z.world p.world
  object : ∀ v, z.ctl = some v → ∃ c na nb, v = .obj (.ref c.obj) ∧ Ct z.st p.world c na nb ∧ c.a.loaded = 0 ∧ c.b.loaded = 0
  closed : z.st.txns = []
  mode : z.st.mode = .live

/-- `p` arises in the translation from some provisioning and some commands, in ANY surroundings, with failures and
lost processes. -/
def Reached (C : Crypto) (p : Host.Process) : Prop :=
  ∃ (b : Boot) (cs : List Call), p = (Host.Execution.trace C b.process cs).1

theorem trace_append (C : Crypto) (cs ds : List Call) : ∀ p, (Host.Execution.trace C p (cs ++ ds)).1 =
    (Host.Execution.trace C (Host.Execution.trace C p cs).1 ds).1 := by
  induction cs with
  | nil => intro p; rfl
  | cons c cs ih => intro p; exact ih _

theorem Reached.boot (C : Crypto) (b : Boot) : Reached C b.process := ⟨b, [], rfl⟩
theorem Reached.next {C : Crypto} {p : Host.Process} (h : Reached C p) (c : Command) (e : HEnv) :
    Reached C (p.next C c e).1 := by
  obtain ⟨b, cs, rfl⟩ := h
  exact ⟨b, cs ++ [(c, e)], (trace_append C cs [(c, e)] _).symm⟩
theorem Reached.trace {C : Crypto} {p : Host.Process} (h : Reached C p) (cs : List Call) :
    Reached C (Host.Execution.trace C p cs).1 := by
  obtain ⟨b, ds, rfl⟩ := h
  exact ⟨b, ds ++ cs, (trace_append C ds cs _).symm⟩

/-- What a command leaves behind in a process that goes on. -/
structure Kept (a : CAdr) (s : St) (w : World) : Prop where
  ct : ∃ na nb, Ct s w a na nb
  files : Files s.world w
  closed : s.txns = []

/-- The method of the controller for the command `c`, called on the controller of a reached process, under `q` in
quiet surroundings and with `fit`: it ends as the translation does, and the returned value shows the same result. -/
def Ok (q : Prop) (C : Crypto) (run : Runner) (fit : Host.Process → Command → Prop) (c : Command) : Prop :=
  ∀ f args kw, target c = some (f, args, kw) → ∀ (s : St) (w : World) (a : CAdr) (na nb : Nat),
    s.mode = .live → (q → Quiet s.env) → Files s.world w → Ct s w a na nb → s.txns = [] →
    a.a.loaded = 0 → a.b.loaded = 0 → Reached C ⟨w, true⟩ → (q → fit ⟨w, true⟩ c) →
    Ends q [] (c.run C) w (supply s.env) (fun x v s' w' => shownOf c v = some x ∧ Kept a s' w') (fun s' w' => Kept a s' w')
      (callFn run f (.obj (.ref a.obj) :: args) kw s)

/-- The constructor of the controller, in a new process on the files of a reached one. -/
def Opens (q : Prop) (C : Crypto) (run : Runner) (fit : Host.Process → Command → Prop) (n : Host.Loose Nat) : Prop :=
  ∀ (p : Host.Process) (w0 : World) (e : HEnv), Files w0 p.world → Reached C p → (q → Quiet e) → (q → fit p (.construct n)) →
    Ends q [] (Host.Controller.open n) p.world.lost (supply e)
      (fun _ v s' w' => ∃ a, v = .obj (.ref a.obj) ∧ Kept a s' w' ∧ a.a.loaded = 0 ∧ a.b.loaded = 0)
      (fun s' w' => Files s'.world w' ∧ s'.txns = [])
      (callV C run (clsV .Controller) [rootV, looseV siteV n] [(n!"registry", registryV)] ((fresh w0 .live).setEnv e))

/-! ### From the lists of decisions to surroundings -/

section
variable {q : Prop} {α : Type} {t : HM α} {w w' : World} {e : HEnv} {r : HRes α} {u' : Supply}

/-- A run of the translation in the sense of `Runs` is a run in some surroundings with the same samples and tokens; under
`q`, when the surroundings `e` are undisturbed, it is the run in `e` itself. -/
theorem Runs.env (even : Even t) (h : Runs q t w (supply e) r w' u') (hq : q → Undisturbed e) :
    ∃ e' e'', e'.coins = e.coins ∧ e'.tokens = e.tokens ∧ (q → e' = e) ∧ t e' w = (r, e'', w') := by
  obtain ⟨p, c, h, k⟩ := h
  have h0 := h [] []
  by_cases x : q
  · obtain ⟨k1, k2⟩ := k x
    have tw : Twin ⟨p ++ [], e.coins, e.tokens, c ++ []⟩ e := ⟨⟨by simpa using k1, by simpa using k2⟩, hq x, rfl, rfl⟩
    obtain ⟨a, b⟩ := even.run tw w
    simp only [supply] at h0
    rw [h0] at a b
    exact ⟨e, (t e w).2.1, rfl, rfl, fun _ => rfl, by dsimp only at a b; rw [a, b]⟩
  · exact ⟨⟨p ++ [], e.coins, e.tokens, c ++ []⟩, _, rfl, rfl, fun y => absurd y x, h0⟩
end

theorem undisturbed_quiet {e : HEnv} (h : Undisturbed e) : Quiet e := h.1

theorem same_ended {s : St} {w : World} (h : Files s.world w) (k : ∀ x, s.mode ≠ .wrong x) :
    Same (ended s) ⟨w.lost, false⟩ := by
  refine ⟨rfl, ⟨h.store, h.anchor, h.staged, h.stagedAnchor, h.policy, h.site⟩, nofun, rfl, ?_⟩
  show (match s.mode with | .wrong w => Mode.wrong w | _ => .live) = .live
  cases hm : s.mode with
  | wrong x => exact absurd hm (k x)
  | _ => rfl

theorem Kept.same {a : CAdr} {s : St} {w : World} (h : Kept a s w) (m : s.mode = .live) (la : a.a.loaded = 0)
    (lb : a.b.loaded = 0) : Same ⟨s, some (.obj (.ref a.obj))⟩ ⟨w, true⟩ := by
  obtain ⟨na, nb, ct⟩ := h.ct
  exact ⟨rfl, h.files, fun v e => by cases e; exact ⟨a, na, nb, rfl, ct, la, lb⟩, h.closed, m⟩

/-- What the translation does with a command of a live process. -/
theorem next_live {C : Crypto} {p : Host.Process} {c : Command} (e : HEnv) (h1 : ∀ n, c ≠ .construct n) (h2 : c ≠ .close)
    (l : p.live = true) : p.next C c e = match c.run C e p.world with
      | (.ok x, _, v) => (⟨v, true⟩, x)
      | (.raised, _, v) => (⟨v, true⟩, none)
      | (.died, _, v) => (⟨v.lost, false⟩, none) := by
  cases c <;> first
    | exact absurd rfl (h1 _)
    | exact absurd rfl h2
    | (simp only [Host.Process.next, l, ite_true]; rfl)

/-- How a command of a live process ends in the translation. -/
theorem nextEnd_live {C : Crypto} {p : Host.Process} {c : Command} (e : HEnv) (h1 : ∀ n, c ≠ .construct n) (h2 : c ≠ .close)
    (l : p.live = true) : nextEnd C p c e = .of (c.run C e p.world).1 := by
  cases c <;> first
    | exact absurd rfl (h1 _)
    | exact absurd rfl h2
    | (simp only [nextEnd, l, ite_true])

/-- What the run does with a command of a live process. -/
theorem step_live {C : Crypto} {run : Runner} {z : Proc} {c : Command} (e : HEnv) (h1 : ∀ n, c ≠ .construct n)
    (h2 : c ≠ .close) (m : z.st.mode = .live) {v : V} (hv : z.ctl = some v) :
    ∃ f args kw, target c = some (f, args, kw) ∧ step C run rootV registryV z e c =
      finished v c (callFn run f (v :: args) kw {(z.st.setEnv e) with saves := [], out := []}) ∧
      stepEnd C run rootV registryV z e c = callEnd (shownOf c) (callFn run f (v :: args) kw {(z.st.setEnv e) with saves := [], out := []}) := by
  cases c <;> first
    | exact absurd rfl (h1 _)
    | exact absurd rfl h2
    | exact ⟨_, _, _, rfl, by simp only [step, m, hv, target], by simp only [stepEnd, m, hv, target]⟩

/-- One command, for both conditions: see the head of the file. -/
theorem step_ends (q : Prop) (C : Crypto) (run : Runner) (fit : Host.Process → Command → Prop)
    (ok : ∀ c, Ok q C run fit c) (opens : ∀ n, Opens q C run fit n) {z : Proc} {p : Host.Process} (h : Same z p)
    (r : Reached C p) (e : HEnv) (c : Command) (hq : q → Undisturbed e) (hf : q → fit p c) :
    ∃ e', e'.coins = e.coins ∧ e'.tokens = e.tokens ∧ (q → e' = e) ∧
      stepEnd C run rootV registryV z e c = nextEnd C p c e' ∧
      Same (step C run rootV registryV z e c).1 (p.next C c e').1 := by
  have m := h.mode
  by_cases h2 : c = .close
  · subst h2
    refine ⟨e, rfl, rfl, fun _ => rfl, by simp only [stepEnd, m]; rfl, ?_⟩
    simp only [step, m, Host.Process.next]
    exact same_ended h.files (by rw [m]; nofun)
  by_cases h1 : ∃ n, c = .construct n
  · obtain ⟨n, rfl⟩ := h1
    have k := opens n p z.st.world e h.files r (fun x => undisturbed_quiet (hq x)) hf
    simp only [step, stepEnd, m, Host.Process.next, nextEnd]
    generalize callV C run (clsV .Controller) [rootV, looseV siteV n] [(n!"registry", registryV)]
      ((fresh z.st.world .live).setEnv e) = out at k ⊢
    have run_ : ∀ {e1 : HEnv} {x : HRes Unit} {e2 : HEnv} {v : World}, Host.Controller.open n e1 p.world.lost = (x, e2, v) →
        Command.run C (.construct n) e1 p.world.lost =
          ((match x with | .ok _ => .ok none | .raised => .raised | .died => .died), e2, v) := by
      intro e1 x e2 v hx
      simp only [Command.run, Bind.bind, hx]
      cases x <;> rfl
    rcases out with ⟨x | x, s⟩
    · rcases k with ⟨hm, qu, _, w1, ru, f, tx⟩ | ⟨hm, w1, ru, f⟩
      · obtain ⟨e', e2, c1, c2, c3, hr⟩ := Runs.env (Host.EvenOf.Controller.open n) ru hq
        refine ⟨e', c1, c2, c3, ?_⟩
        rw [run_ hr]
        exact ⟨by simp only [callEnd, hm, End.of], same_ended f (by rw [hm]; nofun)⟩
      · obtain ⟨e', e2, c1, c2, c3, hr⟩ := Runs.env (Host.EvenOf.Controller.open n) ru hq
        refine ⟨e', c1, c2, c3, ?_⟩
        rw [run_ hr]
        exact ⟨by simp only [callEnd, hm, End.of], same_ended f (by rw [hm]; nofun)⟩
    · obtain ⟨hm, qu, y, w1, ru, a, rfl, kp, la, lb⟩ := k
      obtain ⟨e', e2, c1, c2, c3, hr⟩ := Runs.env (Host.EvenOf.Controller.open n) ru hq
      refine ⟨e', c1, c2, c3, ?_⟩
      rw [run_ hr]
      simp only [hm]
      exact ⟨by simp only [callEnd, hm, End.of], kp.same hm la lb⟩
  have h1 : ∀ n, c ≠ .construct n := fun n k => h1 ⟨n, k⟩
  rcases hv : z.ctl with _ | v
  · have hl : p.live = false := by rw [h.live, Proc.live, hv]; rfl
    refine ⟨e, rfl, rfl, fun _ => rfl, ?_⟩
    have e1 : step C run rootV registryV z e c = (z, none) := by
      cases c <;> first
        | exact absurd rfl (h1 _)
        | exact absurd rfl h2
        | simp only [step, m, hv]
    have e2 : p.next C c e = (p, none) := by
      cases c <;> first
        | exact absurd rfl (h1 _)
        | exact absurd rfl h2
        | simp only [Host.Process.next, hl, Bool.false_eq_true, ite_false]
    have e3 : stepEnd C run rootV registryV z e c = .skipped := by
      cases c <;> first
        | exact absurd rfl (h1 _)
        | exact absurd rfl h2
        | simp only [stepEnd, m, hv]
    have e4 : nextEnd C p c e = .skipped := by
      cases c <;> first
        | exact absurd rfl (h1 _)
        | exact absurd rfl h2
        | simp only [nextEnd, hl, Bool.false_eq_true, ite_false]
    rw [e1, e2, e3, e4]
    exact ⟨rfl, h⟩
  have hl : p.live = true := by rw [h.live, Proc.live, hv]; rfl
  obtain ⟨a, na, nb, rfl, ct, la, lb⟩ := h.object v hv
  obtain ⟨f, args, kw, ht, hs, he⟩ := step_live (C := C) (run := run) e h1 h2 m hv
  have hp : (⟨p.world, true⟩ : Host.Process) = p := by rw [← hl]
  have k := ok c f args kw ht {(z.st.setEnv e) with saves := [], out := []} p.world a na nb m
    (fun x => undisturbed_quiet (hq x)) h.files (ct.same rfl fun _ => rfl) h.closed la lb (by rw [hp]; exact r)
    (by rw [hp]; exact hf)
  rw [hs, he]
  generalize callFn run f (.obj (.ref a.obj) :: args) kw _ = out at k ⊢
  rcases out with ⟨x | x, s⟩
  · rcases k with ⟨hm, qu, _, w1, ru, kp⟩ | ⟨hm, w1, ru, f⟩
    · obtain ⟨e', e2, c1, c2, c3, hr⟩ := Runs.env (Host.EvenOf.Command.run C c) ru hq
      refine ⟨e', c1, c2, c3, ?_⟩
      rw [next_live e' h1 h2 hl, nextEnd_live e' h1 h2 hl, hr]
      simp only [finished, callEnd, End.of, hm]
      exact ⟨trivial, kp.same hm la lb⟩
    · obtain ⟨e', e2, c1, c2, c3, hr⟩ := Runs.env (Host.EvenOf.Command.run C c) ru hq
      refine ⟨e', c1, c2, c3, ?_⟩
      rw [next_live e' h1 h2 hl, nextEnd_live e' h1 h2 hl, hr]
      simp only [finished, callEnd, End.of, hm]
      exact ⟨trivial, same_ended f (by rw [hm]; nofun)⟩
  · obtain ⟨hm, qu, y, w1, ru, sh, kp⟩ := k
    obtain ⟨e', e2, c1, c2, c3, hr⟩ := Runs.env (Host.EvenOf.Command.run C c) ru hq
    refine ⟨e', c1, c2, c3, ?_⟩
    rw [next_live e' h1 h2 hl, nextEnd_live e' h1 h2 hl, hr]
    simp only [finished, callEnd, End.of, hm, sh]
    exact ⟨trivial, kp.same hm la lb⟩

/-- Commands that end alike show the same. -/
theorem same_shown {C : Crypto} {run : Runner} {z : Proc} {p : Host.Process} {e e' : HEnv} {c : Command}
    (h : stepEnd C run rootV registryV z e c = nextEnd C p c e') : (step C run rootV registryV z e c).2 = (p.next C c e').2 := by
  rw [step_shown, next_shown, h]

end Final
end BCRun
