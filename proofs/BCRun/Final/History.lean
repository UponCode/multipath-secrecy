import BCRun.Final.Step

set_option autoImplicit false

/-!
Lists of commands and peers, from the statement about one command. `q` is the condition of `Step.lean`: for `q` false the
surroundings are arbitrary, for `q` true they are undisturbed at every command and the condition `fit` holds along the
history OF THE TRANSLATION.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Bytes Crypto Shown Command Undisturbed)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)
namespace Final

/-- Provisioning, for both conditions. -/
def Boots (q : Prop) (C : Crypto) (run : Runner) (fitB : Boot → Prop) : Prop := ∀ b : Boot, (q → Quiet b.env) → (q → fitB b) →
    Ends q [] (Host.provisionPair b.client b.purpose b.label b.limit b.starts b.sessions) .empty (supply b.env)
      (fun x v s' w' => v = siteV x ∧ Files s'.world w' ∧ s'.txns = []) (fun s' w' => Files s'.world w' ∧ s'.txns = [])
      (callV C run (.obj (.fn .provisionPair)) [rootV, namedV b.client, namedV b.purpose, labelV b.label]
        [(n!"limit", nat b.limit), (n!"starts", nat b.starts), (n!"sessions", nat b.sessions), (n!"registry", registryV)]
        ((fresh noFiles .live).setEnv b.env))

/-- Everything that the raw theorems give for whole histories. This is a conjunction and no structure: for a structure the independent checker
nanoda reduces the types of the fields, and here it would begin to run the bytecode on variables. -/
def Facts (q : Prop) (C : Crypto) (run : Runner) (fit : Host.Process → Command → Prop) (fitB : Boot → Prop) : Prop :=
  (∀ c, Ok q C run fit c) ∧ (∀ n, Opens q C run fit n) ∧ Boots q C run fitB

section
variable {q : Prop} {C : Crypto} {run : Runner} {fit : Host.Process → Command → Prop} {fitB : Boot → Prop}

/-- The command, the samples and the tokens of a call: everything but the decisions about failures. -/
def bare (x : Call) : Command × List Bytes × List Nat := (x.1, x.2.coins, x.2.tokens)

/-- Undisturbed calls whose commands satisfy `fit` where the translation meets them. -/
def Quietly (C : Crypto) (fit : Host.Process → Command → Prop) : Host.Process → List Call → Prop
  | _, [] => True
  | p, (c, e) :: cs => Undisturbed e ∧ fit p c ∧ Quietly C fit (p.next C c e).1 cs

theorem Facts.command (F : Facts q C run fit fitB) : ∀ c, Ok q C run fit c := F.1
theorem Facts.opens (F : Facts q C run fit fitB) : ∀ n, Opens q C run fit n := F.2.1
theorem Facts.boots (F : Facts q C run fit fitB) : Boots q C run fitB := F.2.2

theorem Facts.boot (F : Facts q C run fit fitB) (b : Boot) (hq : q → Undisturbed b.env)
    (hf : q → fitB b) : ∃ e', e'.coins = b.env.coins ∧ e'.tokens = b.env.tokens ∧ (q → e' = b.env) ∧
      bootEnd C run rootV registryV b = pairEnd {b with env := e'} ∧
      Same (BCRun.boot C run rootV registryV b) (Boot.process {b with env := e'}) := by
  have k := F.boots b (fun x => undisturbed_quiet (hq x)) hf
  unfold BCRun.boot provisioned bootEnd provisionEnd
  generalize callV C run (.obj (.fn .provisionPair)) [rootV, namedV b.client, namedV b.purpose, labelV b.label]
    [(n!"limit", nat b.limit), (n!"starts", nat b.starts), (n!"sessions", nat b.sessions), (n!"registry", registryV)]
    ((fresh noFiles .live).setEnv b.env) = out at k ⊢
  have done : ∀ {x : HRes Nat} {w1 : World} {u' : Supply} {s : St} {y : End Nat},
      Runs q (Host.provisionPair b.client b.purpose b.label b.limit b.starts b.sessions) .empty (supply b.env) x w1 u' →
      Files s.world w1 → (∀ x, s.mode ≠ .wrong x) → y = .of x → ∃ e', e'.coins = b.env.coins ∧ e'.tokens = b.env.tokens ∧
        (q → e' = b.env) ∧ y = pairEnd {b with env := e'} ∧ Same (ended s) (Boot.process {b with env := e'}) := by
    intro x w1 u' s y ru f m hy
    obtain ⟨e', e2, c1, c2, c3, hr⟩ := Runs.env (Host.EvenOf.provisionPair ..) ru hq
    refine ⟨e', c1, c2, c3, by unfold pairEnd; rw [hr, hy], ?_⟩
    have := same_ended f m
    simpa only [Boot.process, Host.provisioned, hr] using this
  rcases out with ⟨x | x, s⟩
  · rcases k with ⟨hm, qu, _, w1, ru, f, _⟩ | ⟨hm, w1, ru, f⟩
    · exact done ru f (by rw [hm]; nofun) (by simp only [callEnd, hm]; rfl)
    · exact done ru f (by rw [hm]; nofun) (by simp only [callEnd, hm]; rfl)
  · obtain ⟨hm, qu, y, w1, ru, rfl, f, _⟩ := k
    exact done ru f (by rw [hm]; nofun) (by simp only [callEnd, hm, siteV, siteOf]; rfl)

theorem Facts.history (F : Facts q C run fit fitB) (cs : List Call) : ∀ {z : Proc} {p : Host.Process}, Same z p →
    Reached C p → (q → Quietly C fit p cs) →
    ∃ cs' : List Call, cs'.map bare = cs.map bare ∧ (q → cs' = cs) ∧
      commandEnds C run rootV registryV z cs = traceEnds C p cs' ∧
      Same (BCRun.history C run rootV registryV z cs).1 (Host.Execution.trace C p cs').1 := by
  induction cs with
  | nil => intro z p h _ _; exact ⟨[], rfl, fun _ => rfl, rfl, h⟩
  | cons x cs ih =>
    obtain ⟨c, e⟩ := x
    intro z p h r a
    obtain ⟨e', c1, c2, c3, hs, k⟩ := step_ends q C run fit F.command F.opens h r e c (fun x => (a x).1) fun x => (a x).2.1
    obtain ⟨cs', m, i, j1, j2⟩ := ih k (r.next c e') fun x => by rw [c3 x]; exact (a x).2.2
    refine ⟨(c, e') :: cs', by simp only [List.map_cons, m, bare, c1, c2], fun x => by rw [c3 x, i x], ?_, j2⟩
    simp only [commandEnds, traceEnds, hs, j1]

theorem Facts.drive (F : Facts q C run fit fitB) (peer : Peer) (ws : List (List Bytes)) :
    ∀ {z : Proc} {p : Host.Process} (seen : List (Option Shown)), Same z p → Reached C p →
      (q → Quietly C fit p (peer.script C ws p seen)) →
      ∃ cs' : List Call, (q → cs' = peer.script C ws p seen) ∧
        driveEnds C run rootV registryV peer ws z seen = traceEnds C p cs' ∧
        Same (BCRun.drive C run rootV registryV peer ws z seen).1 (Host.Execution.trace C p cs').1 := by
  induction ws with
  | nil => intro z p seen h _ _; exact ⟨[], fun _ => rfl, rfl, h⟩
  | cons w ws ih =>
    intro z p seen h r a
    simp only [BCRun.drive, driveEnds]
    simp only [Host.Peer.script] at a ⊢
    rcases ha : peer.act seen with _ | ⟨c, e⟩
    · exact ⟨[], fun _ => rfl, rfl, h⟩
    simp only [ha] at a ⊢
    obtain ⟨e', c1, c2, c3, he, k⟩ := step_ends q C run fit F.command F.opens h r {e with coins := w} c (fun x => (a x).1)
      fun x => (a x).2.1
    have hs := same_shown he
    obtain ⟨cs', i, j1, j2⟩ := ih (seen ++ [(step C run rootV registryV z {e with coins := w} c).2]) k (r.next c e')
      fun x => by rw [hs, c3 x]; exact (a x).2.2
    refine ⟨(c, e') :: cs', fun x => by rw [i x, hs, c3 x], ?_, j2⟩
    simp only [traceEnds]
    rw [j1, he]

end

/-- Histories that end alike show the same. -/
theorem same_history {C : Crypto} {run : Runner} {z : Proc} {p : Host.Process} {cs cs' : List Call}
    (h : commandEnds C run rootV registryV z cs = traceEnds C p cs') :
    (BCRun.history C run rootV registryV z cs).2 = (Host.Execution.trace C p cs').2 := by
  rw [history_shown, trace_shown, h]
theorem same_drive {C : Crypto} {run : Runner} {peer : Peer} {ws : List (List Bytes)} {z : Proc} {seen : List (Option Shown)}
    {p : Host.Process} {cs' : List Call} (h : driveEnds C run rootV registryV peer ws z seen = traceEnds C p cs') :
    (BCRun.drive C run rootV registryV peer ws z seen).2 = (Host.Execution.trace C p cs').2 := by
  rw [drive_shown, trace_shown, h]
end Final
end BCRun
