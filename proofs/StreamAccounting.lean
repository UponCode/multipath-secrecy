import StreamFence

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Accounting

/-!
A deterministic accounting projection for serial schedules. A span covers
one settled attempt or background traffic. Provenance and the verification
verdict are inputs. Neither is inferred from the public name on a frame.
The result counts charged checks, not just successful checks.
-/

structure Arrival where
  id : Nat
  valid : Bool
  fromAttempt : Bool

structure Span where
  target : Option Nat
  arrivals : List Arrival

def events (xs : List Span) : List Event :=
  xs.flatMap fun s =>
    s.arrivals.map (fun a => Event.check a.id a.valid) ++ s.target.toList.map Event.fence

def admitted (g : Gate) (s : Span) : Gate :=
  (traceGate g (s.arrivals.map fun a => Event.check a.id a.valid)).1

def closeSpan (g : Gate) (s : Span) : Gate :=
  (traceGate (admitted g s) (s.target.toList.map Event.fence)).1

/-- Count the designated delivery at most once, even on retries. Only the
prefix within budget can be charged. A fallback name match is insufficient. -/
def seen (g : Gate) (s : Span) : Bool :=
  (s.arrivals.take g.left).any fun a => a.fromAttempt && s.target == some a.id

def sent (xs : List Span) : Nat := (xs.filterMap Span.target).length

structure Counts where
  checks : Nat
  processed : Nat
  missing : Nat

def count (g : Gate) : List Span → Counts
  | [] => ⟨0,0,0⟩
  | s::xs =>
    let r := count (closeSpan g s) xs
    let p := if seen g s then 1 else 0
    ⟨min g.left s.arrivals.length + r.checks, p + r.processed,
     (s.target.toList.length - p) + r.missing⟩

/-- A rejected delivery still counts. A matching injected name alone
does not turn a missing send into a processed one. -/
example :
    let x := count ⟨0,3⟩
      [⟨some 8,[⟨8,false,false⟩]⟩, ⟨some 9,[⟨9,false,true⟩,⟨9,true,true⟩]⟩,
       ⟨some 10,[⟨10,true,true⟩]⟩]
    (x.checks,x.processed,x.missing) = (3,1,2) := by decide

theorem trace_append_gate (g : Gate) (xs ys : List Event) :
    (traceGate g (xs ++ ys)).1 = (traceGate (traceGate g xs).1 ys).1 := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih => exact ih (stepGate g x).1

theorem close_eq (g : Gate) (s : Span) (xs : List Span) :
    (traceGate g (events (s::xs))).1 =
      (traceGate (closeSpan g s) (events xs)).1 := by
  simp only [events,List.flatMap_cons,closeSpan,admitted]
  rw [trace_append_gate,trace_append_gate]

theorem remaining (g : Gate) (xs : List Arrival) :
    (traceGate g (xs.map fun a => Event.check a.id a.valid)).1.left =
      g.left - xs.length := by
  induction xs generalizing g with
  | nil => simp [traceGate]
  | cons a xs ih =>
    simp only [List.map_cons,traceGate,List.length_cons]
    rw [ih]
    simp only [stepGate]
    split
    · simp only; omega
    · split <;> simp only <;> omega

theorem span_left (g : Gate) (s : Span) :
    (closeSpan g s).left = g.left - s.arrivals.length := by
  unfold closeSpan
  cases s.target <;> exact remaining g s.arrivals

theorem seen_cost (g : Gate) (s : Span) (h : seen g s = true) :
    s.target.isSome = true ∧ 0 < min g.left s.arrivals.length := by
  cases s with
  | mk t xs =>
    cases t with
    | none => simp [seen] at h
    | some i =>
      cases xs <;> cases q : g.left <;> simp [seen,q] at h ⊢

/-- Exact budget conservation and classification for every finite list,
including exhaustion, pre-existing traffic and failed checks. -/
theorem balance (g : Gate) (xs : List Span) :
    let r := count g xs
    r.checks + (traceGate g (events xs)).1.left = g.left ∧
    r.processed + r.missing = sent xs ∧ r.processed ≤ r.checks ∧
    r.missing ≤ sent xs := by
  induction xs generalizing g with
  | nil => simp [count,events,traceGate,sent]
  | cons s xs ih =>
    have h := ih (closeSpan g s)
    have one := seen_cost g s
    have eq : sent (s::xs) = s.target.toList.length + sent xs := by
      cases t : s.target <;> simp [sent,t,Nat.add_comm]
    simp only [close_eq,eq,count]
    simp only [span_left] at h
    cases yes : seen g s <;> simp only [yes,Bool.false_eq_true,ite_false,ite_true] at one ⊢
    · omega
    · have positive := (seen_cost g s yes).2
      have hlen : s.target.toList.length = 1 := by
        cases t : s.target <;> simp [t] at one ⊢
      omega

/-- After this settled span, a later acceptance of its name is impossible,
including after exhausting the check budget or reopening the receiver. -/
theorem cannot_return (g : Gate) (s : Span) (id : Nat) (h : s.target = some id)
    (tail : List Span) :
    id ∉ (traceGate (closeSpan g s) (events tail)).2 := by
  unfold closeSpan
  rw [h]
  exact permanent (admitted g s) id (events tail)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Accounting
