import Dispatcher
set_option autoImplicit false

/-!
# The online simulation and the four-epoch bound of the fixed client

`Simulation` is the proof obligation for a host system: an invariant that holds at the start,
follows the game's decision at every epoch boundary, and keeps the host silent after a plain
stop. `online_privacy` turns a `Simulation` into a two-sided bound between `hostScore` and the
ideal side of `byteMachine`.

`check` tests the same fact for one key and one tape: at every epoch boundary the host's network
log equals the game's prediction, and no alarm occurs. `to_experiment` derives from `check` that
the host run finishes and agrees with the real side of the game on every test. `four_epochs`
derives the bound from `check` on every key and tape of the fixed client.

`Fixture` defines that client: the dispatcher `fixed`, its commands `command`, the slot order
`slots`, the boot record `boot` and the policy `specimen`.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution Host.HashBridge Counting
open WC (mass Tape)

variable {r l n : Nat}

/-- An exhausted caller stays stopped even when more random bundles arrive. -/
structure Cursor where
  proc : Process
  shown : List (Option Shown)
  halted : Bool

/-- Runs the host on a list of random words, one command per word, until the dispatcher
stops. -/
def advance (d : Dispatcher) (q : Cursor) (ws : List (List Bytes)) : Cursor :=
  match ws with
  | [] => q
  | w :: tail =>
    if q.halted then q else
    match (driver d).act q.shown with
    | none => {q with halted := true}
    | some (c,e) =>
      let z := q.proc.next _root_.profile6 c {e with coins := w}
      advance d ⟨z.1,q.shown ++ [z.2],false⟩ tail

theorem frozen (d : Dispatcher) (q : Cursor) (ws : List (List Bytes)) (h : q.halted = true) :
    advance d q ws = q := by cases ws <;> simp [advance,h]

theorem advance_append (d : Dispatcher) (q : Cursor) (xs ys : List (List Bytes)) :
    advance d q (xs ++ ys) = advance d (advance d q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : q.halted = true
    · rw [frozen _ _ _ h,frozen _ _ _ h,frozen _ _ _ h]
    simp only [List.cons_append,advance,h]
    cases (driver d).act q.shown with
    | none => exact (frozen _ _ _ rfl).symm
    | some z => exact ih _

theorem execution (d : Dispatcher) (q : Cursor) (h : q.halted = false) (ws : List (List Bytes)) :
    (advance d q ws).shown =
      q.shown ++ (trace _root_.profile6 q.proc
        ((driver d).script _root_.profile6 ws q.proc q.shown)).2 := by
  induction ws generalizing q with
  | nil => simp [advance,Peer.script,trace]
  | cons x xs ih =>
    simp only [advance,h,Bool.false_eq_true,ite_false,Peer.script]
    cases (driver d).act q.shown with
    | none => simp [trace]
    | some z =>
      obtain ⟨c,e⟩ := z
      simp only [trace]
      rw [ih _ rfl]
      simp

variable (a : System r l)

/-- The host before the first command, provisioned from the seed `pack k`. -/
def initial (k : Full) : Cursor :=
  ⟨(withSeed a.b (Host.Transfer.pack k)).process,[],false⟩

/-- The network log of the run so far. -/
def observation (q : Cursor) := visibleLog a.d.right q.shown

theorem exact_run (k : Full) (cs : Tape (Coins r l) n) :
    observation a (advance a.d (initial a k) (supply a.order cs)) = sampleLog a k cs := by
  unfold observation
  rw [execution _ _ rfl]
  rfl

/-- One epoch of the host: the words of one random bundle over the slot order. -/
def epoch (q : Cursor) (c : Coins r l) :=
  advance a.d q (distribute a.order (wordsOf c.1) (wordsOf c.2.1))

/-- Local invariant at a live boundary. A normal game stop must stay silent on the host. -/
structure Simulation (inv : Full → Cursor → Prop) (quiet : Cursor → Prop) : Prop where
  init : ∀ k ∈ fullKeys, inv k (initial a k)
  silent : ∀ q, quiet q → ∀ c ∈ randoms r l,
    quiet (epoch a q c) ∧ observation a (epoch a q c) = observation a q
  step : ∀ k q, inv k q → ∀ c ∈ randoms r l,
    match emit a.cfg a.p a.f (observation a q) k c with
    | none | some (_, .inl true) => True
    | some (y,.inl false) => quiet (epoch a q c) ∧ observation a (epoch a q c) = y
    | some (_,.inr (k',y)) => inv k' (epoch a q c) ∧ observation a (epoch a q c) = y


private theorem components {α : Type} {xs : List α} {c : α} {cs : Tape α n}
    (h : Tape.cons c cs ∈ WC.tapes xs (n+1)) : c ∈ xs ∧ cs ∈ WC.tapes xs n := by
  rw [WC.tapes,List.mem_flatMap] at h
  obtain ⟨v,hv,t⟩ := h
  obtain ⟨u,hu,e⟩ := List.mem_map.mp t
  cases e
  exact ⟨hv,hu⟩

variable {inv : Full → Cursor → Prop} {quiet : Cursor → Prop}
    (sim : Simulation a inv quiet)
include sim

theorem tail_silent (q : Cursor) (hq : quiet q) (cs : Tape (Coins r l) n)
    (hc : cs ∈ tapes r l n) :
    observation a (advance a.d q (supply a.order cs)) = observation a q := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h,t⟩ := components hc
    obtain ⟨v,e⟩ := sim.silent q hq c h
    rw [supply,advance_append]
    exact (ih _ v t).trans e

theorem path (k : Full) (q : Cursor) (hq : inv k q) (cs : Tape (Coins r l) n)
    (hc : cs ∈ tapes r l n) :
    miss (observation a (advance a.d q (supply a.order cs)))
      (shadow a.cfg a.p a.f k (observation a q) cs) = 0 := by
  induction cs generalizing q k with
  | nil => simp [shadow,miss,supply,advance]
  | cons c cs ih =>
    obtain ⟨h,t⟩ := components hc
    have z := sim.step k q hq c h
    rw [supply,advance_append,shadow]
    generalize emit a.cfg a.p a.f (observation a q) k c = p at z ⊢
    cases p with
    | none => rfl
    | some p =>
      obtain ⟨y,p⟩ := p
      cases p with
      | inl stop =>
        cases stop with
        | true => rfl
        | false =>
          have hq' : quiet (epoch a q c) ∧ observation a (epoch a q c) = y := z
          have e := (tail_silent a sim _ hq'.1 cs t).trans hq'.2
          change miss (observation a (advance a.d (epoch a q c) (supply a.order cs))) (some y) = 0
          rw [e]; simp [miss]
      | inr succ =>
        obtain ⟨k',y'⟩ := succ
        have hq' : inv k' (epoch a q c) ∧ observation a (epoch a q c) = y' := z
        have go := ih k' _ hq'.1 t
        rw [hq'.2] at go
        exact go

theorem online_zero (n : Nat) : unmatched a n = 0 := by
  unfold unmatched count
  refine Eq.trans (b := mass fullKeys (fun _ => 0)) ?_ (by rw [mass_const,Nat.mul_zero])
  apply mass_congr_mem
  intro k hk
  refine Eq.trans (b := mass (tapes r l n) (fun _ => 0)) ?_ (by rw [mass_const,Nat.mul_zero])
  apply mass_congr_mem
  intro cs hc
  have p := path a sim k _ (sim.init k hk) cs hc
  rw [exact_run] at p
  exact p

omit sim in
private theorem removeGap {u v err x y : Nat}
    (p : u ≤ v + err + x * y ∧ v ≤ u + x * y + err + err) (z : y = 0) :
    u ≤ v + err ∧ v ≤ u + err + err := by
  simpa only [z,Nat.mul_zero,Nat.add_zero] using p


local notation "D" => (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)))
/-- The two-sided bound for a system with a `Simulation`, a strict receiver and an increasing
policy. With the common scale `D`, `D * hostScore` is at most `D` times the ideal score plus the
allowance, and the ideal side is at most the host side plus twice the allowance. -/
theorem online_privacy (strict : a.cfg.strict = true) (inc : Increasing a.p)
    (n : Nat) (test : Log → Bool) :
    D * hostScore a n test ≤ D * (byteMachine a.cfg a.p a.f test).score n true [] +
      (n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge a.cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)) ∧
    D * (byteMachine a.cfg a.p a.f test).score n true [] ≤ D * hostScore a n test +
      (n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge a.cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)) + (n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge a.cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)) :=
  removeGap (joint a strict inc n test) (online_zero a sim n)

omit sim

namespace Fixture
/-- The slots of one epoch: one silent slot (reopen), six trips of one ordinary slot and two
silent slots, and four silent slots (release, transition or revocation, rotation, close). -/
def slots : List Slot :=
  [.silent] ++ (List.replicate 6 [Slot.ordinary,.silent,.silent]).flatten ++
    [.silent,.silent,.silent,.silent]

/-- The environment of command `i`: no faults, no coins of its own and the tokens `32 * i` to
`32 * i + 31`. -/
def env (i : Nat) : Env := ⟨[],[],(List.range 32).map (fun j => 32*i+j),[]⟩
/-- The boot record of the fixed client. -/
def boot : Boot := ⟨1,2,24,24,20,4,env 0⟩

/-- Reopen, six trips, local release, transition or final revocation, close. -/
def command (xs : List (Option Shown)) : Option Command :=
  let i := xs.length
  let e := i / 23
  let j := i % 23
  let req : Loose Request := .val ⟨.val 1,.val 1,.val 2,.val (e : Int),.val ((21*e+j : Nat) : Int)⟩
  if 4 ≤ e then none
  else if j = 0 then some (.construct (.val 1))
  else if j ≤ 18 then
    match j % 3, xs.getLast? with
    | 1,_ => some (.start req)
    | 2,some (some (.frames [x,y])) => some (.receive req (.val [.val x,.val y]))
    | 0,some (some (.reply (some v))) => some (.finish req (.val v))
    | _,_ => none
  else if j = 19 then some (.release req (.val [.val 12,.val 13]))
  else if j = 20 then some (if e = 3 then .revoke else .offer req)
  else if j = 21 && e < 3 then
    match xs.getLast? with
    | some (some (.document ticket)) => some (.rotate req (.val ticket))
    | _ => none
  else some .close

/-- The fixed client: it observes route `false`, always delivers, and issues `command` with the
environment of the next command. -/
def fixed : Dispatcher :=
  ⟨false,fun _ => .deliver,fun xs _ => (command xs).map fun cmd => (cmd,env (xs.length+1))⟩

def sample (key : Bytes) : Cursor := ⟨(withSeed boot key).process,[],false⟩

theorem slot_count : slots.length = 23 := by decide
theorem first_command : (driver fixed).act [] = some (.construct (.val 1),env 1) := by rfl

/-- After 92 results the fixed client issues no command. -/
theorem stopped (xs : List (Option Shown)) (h : 92 ≤ xs.length) :
    (driver fixed).act xs = none := by
  have e : 4 ≤ xs.length / 23 := by omega
  simp [driver,fixed,command,e]

/-- The six trips of one epoch, under the names 8 to 13. -/
def schedule : Live.Schedule 6 :=
  .step 8 (by decide) (by decide) (Post.echoAt 8) fun _ _ =>
  .step 9 (by decide) (by decide) (Post.echoAt 9) fun _ _ =>
  .step 10 (by decide) (by decide) (Post.echoAt 10) fun _ _ =>
  .step 11 (by decide) (by decide) (Post.echoAt 11) fun _ _ =>
  .step 12 (by decide) (by decide) (Post.echoAt 12) fun _ _ =>
  .step 13 (by decide) (by decide) (Post.echoAt 13) fun _ _ =>
  .done

def heads (i : Nat) : {n : Nat} → Post.SplitTape n → Log
  | _,.nil => []
  | _,.cons v vs => .frame (HashBridge.frame i 0 (Post.openShare v)) :: heads (i+1) vs

/-- The number of published documents in a network log. -/
def number (x : Log) := (x.filter fun o => match o with
    | .ticket _ => true
    | _ => false).length

/-- The policy of the fixed client: a strict receiver with limit 24, the six trips of `schedule`,
labels from the number of published documents, and a rotation while fewer than three documents
are published. -/
def specimen : Specimen 6 0 where
  cfg := ⟨some 24,true⟩
  planner := {
    select := fun _ y => ⟨[0,0,0,0,0,0,0,24],rfl,launch rfl schedule y.1,
      fun _ _ _ => none,fun _ _ => []⟩
    read := fun _ _ _ _ _ => .done }
  heads := fun _ y => heads 8 y.1
  labels := fun x => ⟨BitVec.ofNat 64 (24+number x),BitVec.ofNat 64 (25+number x)⟩
  rotate := fun x => decide (number x < 3)

/-- The fixed client as a host system. -/
def system := installed specimen boot fixed slots

/-- The policy of the fixed client is `Increasing`. -/
theorem increasing : Increasing system.p := by
  intro x y
  obtain ⟨t,_⟩ := y
  cases t with | cons v t =>
  cases t with | cons v t =>
  cases t with | cons v t =>
  cases t with | cons v t =>
  cases t with | cons v t =>
  cases t with | cons v t =>
  cases t
  iterate 6
    constructor
    · decide
    intro _ _
  trivial


/-- Once the fixture has ended, no input can restart it. -/
theorem no_restart (q : Cursor) (h : 92 ≤ q.shown.length) (ws : List (List Bytes)) :
    (advance fixed q ws).shown = q.shown := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    rw [advance]
    split
    · rfl
    · rw [stopped q.shown h]

theorem progress (q : Cursor) (ws : List (List Bytes)) :
    (advance fixed q ws).halted = true ∨
      (advance fixed q ws).shown.length = q.shown.length + ws.length := by
  induction ws generalizing q with
  | nil => exact .inr rfl
  | cons w tail ih =>
    rw [advance]
    split
    · exact .inl (by assumption)
    cases (driver fixed).act q.shown with
    | none => exact .inl rfl
    | some call =>
      obtain ⟨cmd,e⟩ := call
      let z := q.proc.next _root_.profile6 cmd {e with coins := w}
      rcases ih ⟨z.1,q.shown ++ [z.2],false⟩ with stop | len
      · exact .inl stop
      · right
        exact len.trans (by simp; omega)

theorem width (sch : List Slot) (xs ys : List Bytes) :
    (distribute sch xs ys).length = sch.length := by
  induction sch generalizing xs ys with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [distribute,ih]

theorem size (cs : Tape (Coins 6 0) n) : (supply slots cs).length = 23*n := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [supply,List.length_append,width,slot_count,ih,Nat.mul_succ,Nat.add_comm]

theorem final_prefix (q : Cursor) (cs : Tape (Coins 6 0) 4) (extra : List (List Bytes)) :
    (advance fixed q (supply slots cs ++ extra)).shown = (advance fixed q (supply slots cs)).shown := by
  rw [advance_append]
  rcases progress q (supply slots cs) with stop | len
  · rw [frozen _ _ _ stop]
  · apply no_restart
    rw [len,size]
    omega
end Fixture

/-- Check adjacent boundaries without replaying the prefix. Alarms never pass. -/
def check : {n : Nat} → Cursor → Full → Tape (Coins r l) n → Bool
  | _,_,_,.nil => true
  | _,q,k,.cons c cs =>
    let u := epoch a q c
    match emit a.cfg a.p a.f (observation a q) k c with
    | none | some (_,.inl true) => false
    | some (y,.inl false) =>
      decide (observation a (advance a.d u (supply a.order cs)) = y) &&
      decide (observation a u = y)
    | some (_,.inr (k',y)) => decide (observation a u = y) && check u k' cs

/-- If `check` passes, the game's prediction equals the host's network log after the tape. -/
theorem reflection (q : Cursor) (k : Full) (cs : Tape (Coins r l) n)
    (ok : check a q k cs = true) :
    shadow a.cfg a.p a.f k (observation a q) cs =
      some (observation a (advance a.d q (supply a.order cs))) := by
  induction cs generalizing q k with
  | nil => rfl
  | cons c cs ih =>
    rw [check] at ok
    rw [shadow,supply,advance_append]
    generalize emit a.cfg a.p a.f (observation a q) k c = p at ok ⊢
    cases p with
    | none => contradiction
    | some p =>
      obtain ⟨y,z⟩ := p
      cases z with
      | inl stop =>
        cases stop with
        | true => contradiction
        | false =>
          have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
          exact congrArg some h.symm
      | inr succ =>
        obtain ⟨k',y'⟩ := succ
        obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
        have e : observation a (epoch a q c) = y' := of_decide_eq_true h
        have g := ih (epoch a q c) k' t
        rw [e] at g
        exact g

/-- If `check` passes for key `k` and tape `cs`, the host experiment finishes, every test takes
on its network log the value of the real side of `byteMachine`, and the issued identifiers are
distinct. -/
theorem to_experiment (k : Full) (cs : Tape (Coins r l) n)
    (ok : check a (initial a k) k cs = true) :
    ∃ t xs, experiment (withSeed a.b (Host.Transfer.pack k)) (driver a.d) (supply a.order cs) =
      some (t,xs) ∧
      (∀ test : Log → Bool, (byteMachine a.cfg a.p a.f test).run false k [] cs =
        test (visibleLog a.d.right xs)) ∧
      ((batchesOf (xs.filterMap id)).flatMap (·.identifiers)).Nodup := by
  obtain ⟨t,h,_,_,nd⟩ := full_trace (withSeed a.b (Host.Transfer.pack k)) (driver a.d)
      (supply a.order cs)
  refine ⟨t,_,h,?_,nd⟩
  intro test
  have e := reflection a _ _ _ ok
  rw [exact_run] at e
  change shadow a.cfg a.p a.f k [] cs = some (sampleLog a k cs) at e
  rw [← shadow_eq,e]
  rfl

/-- If `check` passes on every key and tape, no prediction differs from the host's network
log. -/
theorem checked_zero (n : Nat)
    (ok : ∀ k ∈ fullKeys, ∀ cs ∈ tapes r l n, check a (initial a k) k cs = true) :
    unmatched a n = 0 := by
  unfold unmatched count
  refine Eq.trans (b := mass fullKeys (fun _ => 0)) ?_ (by rw [mass_const,Nat.mul_zero])
  apply mass_congr_mem
  intro k hk
  refine Eq.trans (b := mass (tapes r l n) (fun _ => 0)) ?_ (by rw [mass_const,Nat.mul_zero])
  apply mass_congr_mem
  intro cs hc
  have e := reflection a _ _ _ (ok k hk cs hc)
  rw [exact_run] at e
  change prediction a k cs = some (sampleLog a k cs) at e
  change miss (sampleLog a k cs) (prediction a k cs) = 0
  rw [e]
  simp [miss]

/-- The bound of `online_privacy` for the fixed client over four epochs, from `check` on every
key of `fullKeys` and every tape of four bundles. -/
theorem four_epochs
    (ok : ∀ k ∈ fullKeys, ∀ cs ∈ tapes 6 0 4,
        check Fixture.system (initial Fixture.system k) k cs = true)
    (test : Log → Bool) :
    D * hostScore Fixture.system 4 test ≤ D * (byteMachine Fixture.system.cfg Fixture.system.p Fixture.system.f test).score 4 true [] +
      (4 *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge Fixture.system.cfg 6 0 +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) ∧
    D * (byteMachine Fixture.system.cfg Fixture.system.p Fixture.system.f test).score 4 true [] ≤ D * hostScore Fixture.system 4 test +
      (4 *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge Fixture.system.cfg 6 0 +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) + (4 *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge Fixture.system.cfg 6 0 +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) :=
  removeGap (joint Fixture.system rfl Fixture.increasing 4 test) (checked_zero Fixture.system 4 ok)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
