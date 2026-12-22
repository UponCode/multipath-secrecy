import Python.SourceBindings
import Python.Joined.Linked
set_option autoImplicit false

/-! Calls enter through the generated positional dispatcher. Process supervision, the
representation of arguments and the observation map remain explicit model operations. -/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open Py Py.Program Py.SourceBindings Execution
namespace Py.SourceRun
variable [Stop]

variable (methods : Methods) (v root registry : Val)

def call (m : Process) (e : Env) (name : String) (xs : List Val) : Process × Option Val :=
  if m.live then
    match methods name xs e m.world with
    | (.ok x,_,w) => (⟨w,true⟩,some x)
    | (.raised,_,w) => (⟨w,true⟩,none)
    | (.died,_,w) => (⟨w.lost,false⟩,none)
  else (m,none)

def step (m : Process) (e : Env) : Command → Option (Process × Option Val)
  | .close => some (⟨m.world.lost,false⟩,none)
  | .construct p =>
    some (match methods "Controller.open" [v,root,enc p,registry] e m.world.lost with
      | (.ok _,_,u) => (⟨u,true⟩,none)
      | (.raised,_,u) | (.died,_,u) => (⟨u.lost,false⟩,none))
  | .start r => some (call methods m e "Controller.start" [v,enc r])
  | .receive r f => some (call methods m e "Controller.receive" [v,enc r,enc f])
  | .finish r a => some (call methods m e "Controller.finish" [v,enc r,enc a])
  | .recoverPrefix r => some (call methods m e "Controller.recoverPrefix" [v,enc r])
  | .settle r p q => (posVal (Joined.normal p)).map fun x =>
    call methods m e "Controller.settle" [v,enc r,x,enc q]
  | .revoke => some ((call methods m e "Controller.revoke" [v]).1,none)
  | .release r xs => some (call methods m e "Controller.release" [v,enc r,enc xs])
  | .offer r => some (call methods m e "Controller.offer" [v,enc r])
  | .rotate r t => some (call methods m e "Controller.rotate" [v,enc r,enc t])

def boot (b : Boot) : Process :=
  ⟨(methods "provisionPair"
    [root,enc b.client,enc b.purpose,enc b.label,enc b.limit,enc b.starts,enc b.sessions,registry]
    b.env .empty).2.2.lost,false⟩

def observe (m : Process) (e : Env) (c : Command) :=
  (step methods v root registry m e c).map fun z => (z.1,z.2.bind (Joined.readValue c))

def history (m : Process) : List Call → Option (Process × List (Option Shown))
  | [] => some (m,[])
  | (c,e)::cs => do
    let (m',x) ← observe methods v root registry m e c
    let (z,xs) ← history m' cs
    pure (z,x::xs)

def drive (p : Peer) : List (List Bytes) → Process → List (Option Shown) →
    Option (Process × List (Option Shown))
  | [], m, _ => some (m,[])
  | w::ws, m, seen =>
    match p.act seen with
    | none => some (m,[])
    | some (c,e) => do
      let (z,x) ← observe methods v root registry m {e with coins := w} c
      let (last,out) ← drive p ws z (seen ++ [x])
      pure (last,x::out)

variable (C : Crypto) (n : Nat)
local notation "src" => Prod.fst (sourceProgram C (n+7))

theorem step_eq (m : Process) (e : Env) (c : Command) :
    step src v root registry m e c = Joined.next C n v root registry m e c := by
  rw [program_eq]
  cases c <;> rfl

theorem boot_eq (b : Boot) :
    boot src root registry b = Joined.booted C n root registry b := by
  rw [program_eq]
  rfl

theorem observe_eq : observe src v root registry = Joined.advance C n v root registry := by
  funext m e c
  unfold observe Joined.advance
  rw [step_eq]

theorem history_eq (cs : List Call) (m : Process) :
    history src v root registry m cs = Joined.history C n v root registry m cs := by
  induction cs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨c,e⟩ := x
    simp only [history,Joined.history,observe_eq,ih]

theorem all_histories (b : Boot) (hr : registry ≠ .none) (hp : 1 ≤ b.label + b.sessions)
    (cs : List Call) :
    ∃ z ys st0 st, history src v root registry (boot src root registry b) cs = some (z,ys) ∧
      Initial b.label b.limit b.starts b.sessions st0 ∧ History C st0 (ys.filterMap id) st ∧
      Represents z st := by
  rw [history_eq,boot_eq]
  exact Joined.all_histories C n v root registry b hr hp cs

theorem drive_eq (p : Peer) (ws : List (List Bytes)) (m : Process) (seen : List (Option Shown)) :
    drive src v root registry p ws m seen = Joined.live C n v root registry p ws m seen := by
  induction ws generalizing m seen with
  | nil => rfl
  | cons w ws ih =>
    simp only [drive,Joined.live,observe_eq,ih]
    cases p.act seen with
    | none => rfl
    | some x => cases x; rfl

def online (p : Peer) (b : Boot) (ws : List (List Bytes)) :=
  let f := (sourceProgram _root_.profile6 (n+7)).1
  drive f v root registry p ws (boot f root registry b) []

theorem online_eq (p : Peer) (b : Boot) (ws : List (List Bytes)) :
    online v root registry n p b ws = Joined.online n v root registry p b ws := by
  simp only [online,drive_eq,boot_eq,Joined.online]

theorem experiment_eq (p : Peer) (b : Boot) (hr : registry ≠ .none)
    (hp : 1 ≤ b.label + b.sessions) (ws : List (List Bytes)) :
    ∃ z t xs, online v root registry n p b ws = some (z,xs) ∧
      experiment b p ws = some (t,xs) ∧ Represents z t ∧ SafeSize t ∧
      ((batchesOf (xs.filterMap id)).flatMap (·.identifiers)).Nodup := by
  rw [online_eq]
  exact Joined.experiment_eq n v root registry p b hr hp ws

open Host.Dispatch Host.HashBridge Counting
open WC (mass Tape)
open Retry.RootPair (flag)
open Host.Fix (Adm)

variable (depth : Nat)

theorem pointwise (hr : registry ≠ .none) (n : Nat) (adm : Adm n)
    (k : Full) (hk : k ∈ fullKeys) (cs : Tape (Coins 6 0) n) (hcs : cs ∈ tapes 6 0 n) :
    let a := Fixture.systemN n
    let b := withSeed a.b (Host.Transfer.pack k)
    let ws := supply a.order cs
    ∃ z t xs, online v root registry depth (driver a.d) b ws = some (z,xs) ∧
      experiment b (driver a.d) ws = some (t,xs) ∧ Represents z t ∧ SafeSize t ∧
      (∀ test : Log → Bool, (byteMachine a.cfg a.p a.f test).run false k [] cs =
        test (visibleLog a.d.right xs)) ∧
      ((batchesOf (xs.filterMap id)).flatMap (·.identifiers)).Nodup := by
  dsimp only
  rw [online_eq]
  exact Joined.pointwise depth v root registry hr n adm k hk cs hcs

def network (b : Boot) (d : Dispatcher) (ws : List (List Bytes)) : Log :=
  match online v root registry depth (driver d) b ws with
  | none => []
  | some (_,xs) => visibleLog d.right xs

noncomputable def score (epochs : Nat) (test : Log → Bool) :=
  let a := Fixture.systemN epochs
  mass (Host.Transfer.draws 2272) fun key =>
    mass (tapes 6 0 epochs) fun cs =>
      flag (test (network v root registry depth (withSeed a.b key) a.d (supply a.order cs)))

theorem score_eq : score v root registry depth = Joined.score depth v root registry := by
  funext epochs test
  have h : network v root registry depth = Joined.network depth v root registry := by
    funext b d ws
    unfold network Joined.network
    rw [online_eq]
    cases Joined.online depth v root registry (driver d) b ws <;> rfl
  unfold score Joined.score
  rw [h]

theorem bound (hr : registry ≠ .none) (n : Nat) (adm : Adm n) (test : Log → Bool) :
    (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * score v root registry depth n test ≤
      (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * (byteMachine (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
        test).score n true [] +
      (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
        charge (Fixture.systemN n).cfg 6 0 +
        scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
          8*(2^128*Retry.Renewal.R 1024 16))) *
      (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) ∧
    (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * (byteMachine (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
        test).score n true [] ≤
      (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * score v root registry depth n test +
      (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
        charge (Fixture.systemN n).cfg 6 0 +
        scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
          8*(2^128*Retry.Renewal.R 1024 16))) *
      (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) +
      (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
        charge (Fixture.systemN n).cfg 6 0 +
        scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
          8*(2^128*Retry.Renewal.R 1024 16))) *
      (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) := by
  rw [score_eq]
  exact Joined.bound depth v root registry hr n adm test

end Py.SourceRun
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
