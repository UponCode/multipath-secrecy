import StreamRules

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Machine

/-!
Executable name projection. No key bytes. The environment supplies tag and
answer equality and the commit outcome. Effect lists are in insertion order
with newest elements first. Trace fixtures observe sets of names.
-/

structure Pool where
  masks : List Nat
  credits : List Nat

def consume (p : Pool) (i : Nat) : Pool := { p with masks := p.masks.erase i }

def grant (p : Pool) (i : Nat) : Pool :=
  ⟨2*i :: (2*i+1) :: p.masks, i :: p.credits⟩

structure Receiver where
  gate : Gate
  pool : Pool

def masked (s : Receiver) : Event → Event
  | .check i ok => .check i (s.pool.masks.contains i && ok)
  | other => other

/-- Specification using the original admission gate. Only an eligible
check removes an existing mask. The accepted output names the new credit. -/
def spec (s : Receiver) (ev : Event) : Receiver × Option Nat :=
  let z := stepGate s.gate (masked s ev)
  let p := match ev with
    | .check i _ =>
      if s.gate.left ≠ 0 ∧ s.gate.floor < i ∧ s.pool.masks.contains i then consume s.pool i
      else s.pool
    | _ => s.pool
  (⟨z.1, match z.2 with | some j => grant p j | none => p⟩,z.2)

/-- Device transaction effects selected by the emitted action number. -/
def commit (s : Receiver) : Event → Receiver × Option Nat
  | .check i ok =>
    let k := Dispatch.action s.gate i (s.pool.masks.contains i) ok
    let p := if 2 ≤ k then consume s.pool i else s.pool
    let z := Dispatch.applyAction s.gate i k
    (⟨z.1, if k = 3 then grant p i else p⟩,z.2)
  | .fence i =>
    let f := Dispatch.evaluate ⟨s.gate.floor,i,0,0,0⟩ (Dispatch.lower Dispatch.fenceDecisionTree)
    (⟨⟨f,s.gate.left⟩,s.pool⟩,none)
  | .reopen => (s,none)

theorem receiver_exact (s : Receiver) (ev : Event) : commit s ev = spec s ev := by
  cases ev with
  | reopen => rfl
  | fence i => simp [commit,spec,masked,stepGate,Dispatch.fence_max]
  | check i ok =>
    simp only [commit,spec,masked,Dispatch.spend_exact,← Dispatch.gate_exact s.gate i
      (s.pool.masks.contains i) ok]
    generalize Dispatch.action s.gate i (s.pool.masks.contains i) ok = k
    by_cases h : k = 3
    · simp [Dispatch.applyAction,h]
    · by_cases z : k = 0 <;> simp [Dispatch.applyAction,h,z]

def execute (f : Receiver → Event → Receiver × Option Nat) (s : Receiver) :
    List Event → Receiver × List Nat
  | [] => (s,[])
  | ev :: tail =>
    let z := f s ev
    let r := execute f z.1 tail
    (r.1,z.2.toList ++ r.2)

def project (s : Receiver) : List Event → List Event
  | [] => []
  | ev :: tail => masked s ev :: project (commit s ev).1 tail

theorem effects_exact (s : Receiver) (xs : List Event) :
    execute commit s xs = execute spec s xs := by
  rw [show commit = spec from funext fun r => funext (receiver_exact r)]

theorem project_exact (s : Receiver) (xs : List Event) :
    let z := execute commit s xs
    (z.1.gate,z.2) = traceGate s.gate (project s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons ev tail ih =>
    have h := ih (commit s ev).1
    simp only [execute,project,traceGate]
    have a : (commit s ev).1.gate = (stepGate s.gate (masked s ev)).1 := by
      rw [receiver_exact]; rfl
    have b : (commit s ev).2 = (stepGate s.gate (masked s ev)).2 := by
      rw [receiver_exact]; rfl
    rw [← a,← b,← h]

structure Sender where
  starts : Nat
  answers : Nat
  outstanding : Nat
  live : Nat
  pool : Pool

def answer (s : Sender) (i : Nat) (ok : Bool) : Sender :=
  let active := s.live != 0 && s.live == i
  let k := Dispatch.evaluate ⟨s.answers,active.toNat,ok.toNat,0,0⟩
    (Dispatch.lower Dispatch.answerDecisionTree)
  if k = 0 then s else
    ⟨s.starts,s.answers - 1,if k = 3 then 0 else s.outstanding,
      if 2 ≤ k then 0 else s.live,if k = 3 then grant s.pool i else s.pool⟩

def answerSpec (s : Sender) (i : Nat) (ok : Bool) : Sender :=
  if s.answers = 0 then s else
    let charged := {s with answers := s.answers - 1}
    if s.live = 0 ∨ s.live ≠ i then charged
    else if ok then {charged with live := 0, outstanding := 0, pool := grant s.pool i}
    else {charged with live := 0}

theorem answer_exact (s : Sender) (i : Nat) (ok : Bool) :
    answer s i ok = answerSpec s i ok := by
  have h := Dispatch.first_answer s.answers (s.live != 0 && s.live == i) ok
  dsimp only at h
  have z := not_congr h.1
  simp [ne_eq] at z
  simp only [answer,answerSpec,z,h.2.1,h.2.2,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  by_cases zero : s.answers = 0
  · simp [zero]
  by_cases empty : s.live = 0
  · simp [zero,empty]
  by_cases yes : s.live = i
  · subst i; cases ok <;> simp [zero,empty]
  · simp [zero,empty,yes]

def reopen (managed : Bool) (s : Sender) : Sender :=
  if managed && s.live < 12 then s else {s with live := 0}

theorem one_comparison (s : Sender) (ok : Bool) (mode : Bool)
    (budget : s.answers ≠ 0) :
    (reopen mode (answer s s.live ok)).live = 0 := by
  rw [answer_exact]
  by_cases empty : s.live = 0 <;> cases ok <;> cases mode <;>
    simp [answerSpec,budget,empty,reopen]

structure Pair where
  alice : Sender
  bob : Receiver
  startCap : Nat
  managed : Bool

def beginSend (p : Pair) : Sender :=
  let s := p.alice
  let due := min 4 (p.startCap - s.starts)
  if s.outstanding ≠ 0 ∨ s.starts = 0 ∨ s.answers = 0 ∨
    (s.pool.credits.filter (fun i => 8 ≤ i && i < 12)).length < due then s
  else match s.pool.masks.min? with
    | none => s
    | some i => if i < 2^31 then ⟨s.starts-1,s.answers,i,i,consume s.pool i⟩ else s

inductive Command where
  | start
  | receive (ev : Event)
  | finish (i : Nat) (ok : Bool)
  | settled
  | restartAlice
  | refused

/-- Trusted settlement occurs only after a successful receiver barrier.
Budget exhaustion and pre-commit failures have no transaction effects. -/
def transition (p : Pair) : Command → Pair
  | .start => {p with alice := beginSend p}
  | .receive ev => {p with bob := (commit p.bob ev).1}
  | .finish i ok => {p with alice := answer p.alice i ok}
  | .settled => {p with alice := {p.alice with live := 0, outstanding := 0}}
  | .restartAlice => {p with alice := reopen p.managed p.alice}
  | .refused => p

def abstractStep (p : Pair) : Command → Pair
  | .receive ev => {p with bob := (spec p.bob ev).1}
  | .finish i ok => {p with alice := answerSpec p.alice i ok}
  | cmd => transition p cmd

theorem serial_exact (p : Pair) (xs : List Command) :
    xs.foldl transition p = xs.foldl abstractStep p := by
  have h : transition = abstractStep := by
    funext q cmd
    cases cmd <;> simp [transition,abstractStep,receiver_exact,answer_exact]
  rw [h]


/-- Public projection. Compare names rather than secrets or physical row order. -/
def namesView (ns : List Nat) : List Nat := ns.length :: ns.mergeSort

def snapshot (p : Pair) : List Nat :=
  [p.bob.gate.floor,p.bob.gate.left,p.alice.answers,p.alice.starts,
   p.alice.outstanding,p.alice.live] ++ namesView p.alice.pool.masks ++
   namesView p.bob.pool.masks ++ namesView p.alice.pool.credits ++ namesView p.bob.pool.credits

abbrev Record := List Command × List Nat

def validate (p : Pair) : List Record → Bool
  | [] => true
  | (cmds,shown) :: rest =>
    let q := cmds.foldl transition p
    decide (snapshot q = shown) && validate q rest

def faithful (p : Pair) : List Record → Prop
  | [] => True
  | (cmds,shown) :: rest =>
    let q := cmds.foldl abstractStep p
    snapshot q = shown ∧ faithful q rest

/-- Acceptance certifies every recorded public post-state under the supplied
command projection. It cannot certify completeness of the recording. -/
theorem validate_iff (p : Pair) (rs : List Record) :
    validate p rs = true ↔ faithful p rs := by
  induction rs generalizing p with
  | nil => simp [validate,faithful]
  | cons r rs ih =>
    rcases r with ⟨cmds,shown⟩
    simp only [validate,serial_exact,Bool.and_eq_true,decide_eq_true_eq,ih,faithful]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Machine
