import RootFeedback

set_option autoImplicit false

/-!
# Limits compared across any finite number of points of adaptation (stage A3.3d)

`Retry.Boundaries`: two ordered limits (`PairLimit.Tighter`), one counting mode, one starting
state, one strategy. The strategy is a finite list of `Step`s: each sees its own memory, the
bytes sent so far and all decision rows of the receiver on them, from the start, and returns new
memory and new bytes (`follow`). The rows include the receiver's states: this is a comparison of
runs, not a probability bound for a strategy that sees states.
* `ordered`: every acceptance under any name, child names included, in order, with its material
  and confirmation frame. `select_name`, `ordered_implies`: the acceptances under one name are a
  function of it, so the prefix relation carries over to each name.
* `split_rows`, `split_bytes`: on a common first input, either the rows at the two limits agree,
  or the ordered acceptances at the tighter limit are a prefix of those at the larger one for any
  two continuations; the second case arises when the tighter limit is reached on that input.
* `many`, `many_name`: for any finite list of steps, each limit choosing its own continuations,
  the ordered acceptances at the tighter limit are a prefix of those at the larger one, and so
  under each name. This is the order of all acceptances, stronger than `PairLimit.adaptive`.

`Retry.ThreeRoots`: three honest sendings under 8, 9 and 10 with values `x`, `y`, `z` fixed
before the draw and two points of adaptation (`Plan`). The first segment is a function of the
tag of 8; the second of the tags of 8 and 9 and of the report on the first segment; the third of
the three tags, that report and the report on the first two segments. The reports are
`RootFeedback.report` at the run's limit. `fault`: at 8, 9 or 10 an acceptance other than
Alice's result over the whole input; any acceptance at 9 on the first segment; any acceptance at
10 on the first two segments; any acceptance at 11 to 15. Acceptances under child names are not
in the event. `direct` writes the plan as `follow` with two steps; `ordered_three`, `safe` and
`triple_mono` carry the absence of a fault from a larger limit to a tighter one at every draw.
`TripleBound` bounds the count.

Examples: three honest sendings with and without a limit (`honest_three`); the limit changes
both continuations (`both_boundaries`); an early acceptance at 10 (`early_ten`); a set of 10
split over the first and third segments (`partial_ten`); a rejected set of 10 spends its mask
(`rejected_ten`).
-/

namespace Retry.Boundaries
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Retry.PairLimit Retry.RootFeedback
open WC (tag)
variable {d w m : Nat} {S K : Type}

/-- Acceptances in order: name, material, confirmation frame. -/
abbrev Log (d w : Nat) := List (Nat × Mat d w × Bytes)

/-- Prepend an acceptance; other decisions add nothing. -/
def put (i : Nat) (r : Decision d w) (tail : Log d w) : Log d w :=
  match r with
  | .accepted mat ack => (i,mat,ack) :: tail
  | _ => tail

/-- All acceptances of the rows, under any name, in order. -/
def ordered : Rows d w → Log d w
  | [] => []
  | (n,r,_) :: rs => put n r (ordered rs)

/-- The acceptances under the name `i` in a log. -/
def byName (i : Nat) (l : Log d w) : Answers d w :=
  l.filterMap (fun x => if x.1 = i then some x.2 else none)

/-- The acceptances under one name are selected from `ordered`. -/
theorem select_name (i : Nat) (rs : Rows d w) :
    byName i (ordered rs) = answers i rs := by
  induction rs with
  | nil => rfl
  | cons x rs ih =>
    obtain ⟨n,r,s⟩ := x
    rw [ordered,answers]
    cases r <;> try exact ih
    unfold byName at ih ⊢
    by_cases e : n = i <;> simp [put,emit,e,ih]

/-- A prefix of the ordered acceptances gives a prefix under each name. -/
theorem ordered_implies {a b : Rows d w} (pr : ordered a <+: ordered b) (i : Nat) :
    answers i a <+: answers i b := by
  rw [← select_name,← select_name]
  obtain ⟨l,eq⟩ := pr
  exact ⟨byName i l, by unfold byName; rw [← eq,List.filterMap_append]⟩

/-- Prepending the same decision keeps a prefix relation. -/
theorem put_pre (n : Nat) (r : Decision d w) {a b : Log d w} (pr : a <+: b) :
    put n r a <+: put n r b := by
  cases r <;> try exact pr
  exact List.cons_prefix_cons.mpr ⟨rfl,pr⟩

variable (H : Hash d w) (strict : Bool) {lo hi : Option Nat} (ord : Tighter lo hi)

/-- Once the limit is reached, nothing is accepted under any name. -/
theorem no_accept (cfg : Config) (s : State w) (xs : Tests d w m)
    (hc : atLimit cfg s.checks = true) :
    ordered (runDecide (m := m) H cfg s xs) = [] := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have he := exhausted (m := m) cfg H s hc x.1 x.2
    rw [runDecide, ordered, ih _ he.2]
    have ha := he.1
    cases h : (decideRound (m := m) H cfg s x.1 x.2).1 <;> try rfl
    rw [h] at ha
    cases ha

include ord in
/-- If a common prefix has already produced different rows, later inputs
may differ arbitrarily. The chronological prefix relation still holds. -/
theorem split_rows (s : State w) (xs : Tests d w m) :
    runDecide (m := m) H ⟨lo,strict⟩ s xs = runDecide (m := m) H ⟨hi,strict⟩ s xs ∨
    ∀ (ys zs : Tests d w m),
      ordered (runDecide (m := m) H ⟨lo,strict⟩ s (xs ++ ys)) <+:
      ordered (runDecide (m := m) H ⟨hi,strict⟩ s (xs ++ zs)) := by
  induction xs generalizing s with
  | nil => exact .inl rfl
  | cons x xs ih =>
    cases hc : atLimit ⟨lo,strict⟩ s.checks with
    | true =>
      right
      intro ys zs
      rw [no_accept H _ _ _ hc]
      exact List.nil_prefix
    | false =>
      have step := same_step (m := m) H ord strict s x.1 x.2 hc
      rcases ih (decideRound (m := m) H ⟨hi,strict⟩ s x.1 x.2).2 with eq | halt
      · left
        rw [runDecide,runDecide,step,eq]
      · right
        intro ys zs
        rw [List.cons_append,List.cons_append,runDecide,runDecide,ordered,ordered,step]
        exact put_pre _ _ (halt ys zs)

variable (m : Nat) (label : Bytes) (s : State w)

/-- The decision rows on the input `xs` from the state `s` at the limit `cap`. -/
def readRows (cap : Option Nat) (xs : Inputs) : Rows d w :=
  decisions (stream m H ⟨cap,strict⟩ label s xs)

include ord in
/-- `split_rows` on input bytes. -/
theorem split_bytes (xs : Inputs) :
    readRows H strict m label s lo xs = readRows H strict m label s hi xs ∨
    ∀ ys zs, ordered (readRows H strict m label s lo (xs ++ ys)) <+:
      ordered (readRows H strict m label s hi (xs ++ zs)) := by
  simp only [readRows,stream_trace]
  rcases split_rows (m := m) H strict ord s (sets d w m label xs) with eq | stop
  · exact .inl eq
  · right
    intro ys zs
    obtain ⟨a,ha⟩ := sets_prefix d w m label xs ys
    obtain ⟨b,hb⟩ := sets_prefix d w m label xs zs
    unfold sets at ha hb
    rw [← ha,← hb]
    exact stop a b

/-- A callback may use its own memory, the bytes already submitted, and all
completed rows so far. It returns its updated memory and only the new bytes. -/
abbrev Step (d w : Nat) (S : Type) := S → Inputs → Rows d w → S × Inputs

/-- The whole input of a list of steps at the limit `cap`, each step reading the rows of the
receiver with that limit on the input so far. -/
def follow (cap : Option Nat) : List (Step d w S) → S → Inputs → Inputs
  | [], _, xs => xs
  | f :: fs, z, xs =>
    let next := f z xs (readRows H strict m label s cap xs)
    follow cap fs next.1 (xs ++ next.2)

/-- The steps only append. -/
theorem extends_input (cap : Option Nat) (fs : List (Step d w S)) (z : S) (xs : Inputs) :
    xs <+: follow H strict m label s cap fs z xs := by
  induction fs generalizing xs z with
  | nil => exact List.prefix_refl _
  | cons f fs ih =>
    rw [follow]
    exact (List.prefix_append _ _).trans (ih _ _)

include ord in
/-- All names together in chronological order, including interleaved children.
At every finite horizon the smaller cap yields a prefix of acceptances. -/
theorem many (fs : List (Step d w S)) (z : S) (xs : Inputs) :
    let run := fun cap => readRows H strict m label s cap
      (follow H strict m label s cap fs z xs)
    ordered (run lo) <+: ordered (run hi) := by
  dsimp only
  induction fs generalizing xs z with
  | nil =>
    simp only [follow]
    rcases split_bytes H strict ord m label s xs with eq | halt
    · rw [eq]; exact List.prefix_refl _
    · simpa using halt [] []
  | cons f fs ih =>
    rcases split_bytes H strict ord m label s xs with eq | halt
    · simp only [follow,eq]
      exact ih _ _
    · obtain ⟨a,ha⟩ := extends_input H strict m label s lo (f::fs) z xs
      obtain ⟨b,hb⟩ := extends_input H strict m label s hi (f::fs) z xs
      rw [← ha,← hb]
      exact halt a b

include ord in
/-- `many` under each name. -/
theorem many_name (fs : List (Step d w S)) (z : S) (xs : Inputs) (i : Nat) :
    let run := fun cap => readRows H strict m label s cap
      (follow H strict m label s cap fs z xs)
    answers i (run lo) <+: answers i (run hi) :=
  ordered_implies (many H strict ord m label s fs z xs) i

end Retry.Boundaries

namespace Retry.ThreeRoots

open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Retry.PairLimit Retry.RootFeedback
open Retry.Boundaries
open WC (tag)
variable {d w m : Nat} {K : Type}

/-- Honest sends at 8, then 9, then 10. One report after each of the first
two segments. The second report is cumulative and the first is retained.
The experiment is fixed before the draw; the functions may use the three values and the
parameters. What the types forbid the strategy: states, counters and stored masks; decisions
under child names or names below 8; decisions within a segment; a third point of adaptation;
choosing `y` or `z` after a report. -/
structure Plan (d w m : Nat) where
  label : Bytes
  strict : Bool
  checks : Nat
  x : Raw d w
  y : Raw d w
  z : Raw d w
  first : Pad w → Inputs
  second : Pad w → Report d w → Pad w → Inputs
  third : Pad w → Report d w → Pad w → Report d w → Pad w → Inputs

variable (H : Hash d w) (P : Plan d w m) (cap : Option Nat)
  (ps : List (Pad w)) (u v t : Pad w)

/-- An empty buffer, the masks `ps` under 8 and up, the plan's starting counter. -/
def startState : State w := ⟨numbered 8 ps, P.checks⟩

/-- The rows on the input `xs` at the limit `cap`. -/
def readAt (xs : Inputs) :=
  readRows H P.strict m P.label (startState P ps) cap xs

/-- The report on the first segment. -/
def firstReport := report (readAt H P cap ps (P.first u))

/-- The first two segments. -/
def two := P.first u ++ P.second u (firstReport H P cap ps u) v

/-- The whole input: the third segment reads the first report and the report on `two`. -/
def three := two H P cap ps u v ++
  P.third u (firstReport H P cap ps u) v (report (readAt H P cap ps (two H P cap ps u v))) t

/-- The acceptances under the name `n` on the input `xs`. -/
def checkpoint (xs : Inputs) (n : Nat) := answers n (readAt H P cap ps xs)

/-- Wrong result under an authorized name, premature use of 9 or 10,
or any use of names 11 through 15. No child acceptance is counted. -/
def fault : Bool :=
  let obs := checkpoint H P cap ps (three H P cap ps u v t)
  mismatch 8 P.x (obs 8) || mismatch 9 P.y (obs 9) || mismatch 10 P.z (obs 10) ||
    !(checkpoint H P cap ps (P.first u) 9).isEmpty ||
    !(checkpoint H P cap ps (two H P cap ps u v) 10).isEmpty ||
    (List.range 5).any (fun i => !(obs (11+i)).isEmpty)

/-- The second segment as a step: it keeps the first report as memory. -/
def stepTwo : Step d w (Report d w) :=
  fun _ _ rs => (report rs,P.second u (report rs) v)

/-- The third segment as a step: it reads the kept first report and the current one. -/
def stepThree : Step d w (Report d w) :=
  fun first _ rs => (first,P.third u first v (report rs) t)

/-- The plan's input is `follow` of the two steps. -/
theorem direct :
    follow H P.strict m P.label (startState P ps) cap [stepTwo P u v, stepThree P u v t]
      [] (P.first u) = three H P cap ps u v t := rfl

variable {lo hi : Option Nat} (ord : Tighter lo hi)

include ord in
/-- The ordered acceptances of the plan at the tighter limit are a prefix of those at the
larger one. -/
theorem ordered_three :
    ordered (readAt H P lo ps (three H P lo ps u v t)) <+:
      ordered (readAt H P hi ps (three H P hi ps u v t)) :=
  many H P.strict ord m P.label (startState P ps) [stepTwo P u v,stepThree P u v t]
    [] (P.first u)

include ord in
/-- A fault at the tighter limit implies a fault at the larger one, at every draw. -/
theorem safe (ok : fault H P hi ps u v t = false) : fault H P lo ps u v t = false := by
  have whole (i : Nat) := ordered_implies (ordered_three H P ps u v t ord) i
  have early9 := many_name H P.strict ord m P.label (startState P ps)
    ([] : List (Step d w (Report d w))) [] (P.first u) 9
  have early10 := many_name H P.strict ord m P.label (startState P ps)
    [stepTwo P u v] [] (P.first u) 10
  simp [fault] at ok ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩ := ok
  exact ⟨⟨⟨⟨⟨mismatch_back _ _ (whole 8) a,mismatch_back _ _ (whole 9) b⟩,
    mismatch_back _ _ (whole 10) c⟩,nil_back early9 e⟩,nil_back early10 f⟩,
    fun i h => nil_back (whole _) (g i h)⟩

/-- The number of draws with a fault at the limit `cap`: the key, the masks of 8, 9 and 10, and
five further masks, with the honest tags. -/
def triples (ks : List K) (hash : K → Hash d w) :=
  avg2 ks fun k a b => WC.mass (WC.words (8*w)) fun c => padMass (8*w) 5 (fun tail =>
    flag (fault (hash k) P cap (a::b::c::tail)
      (tag (hash k) a P.x) (tag (hash k) b P.y) (tag (hash k) c P.z)))

include ord in
/-- The count does not decrease as the limit grows. -/
theorem triple_mono (ks : List K) (hash : K → Hash d w) :
    triples P lo ks hash ≤ triples P hi ks hash := by
  apply le2
  intro k a b
  apply Counting.mass_mono
  intro c
  apply pad_mono
  intro tail _
  let ps := a::b::c::tail
  let u := tag (hash k) a P.x
  let v := tag (hash k) b P.y
  let t := tag (hash k) c P.z
  change flag (fault (hash k) P lo ps u v t) ≤ flag (fault (hash k) P hi ps u v t)
  cases hh : fault (hash k) P hi ps u v t with
  | false =>
    rw [safe (hash k) P ps u v t ord hh]
    exact Nat.le_refl _
  | true => simp [flag]; split <;> decide

section Examples

/-- Strict counting; 9 follows a nonempty first report, 10 follows a first report of one entry
and a second of two. -/
def plain : Plan 1 1 1 :=
  ⟨lab,true,0,0,0,0,fun _ => bytes 8,fun _ r _ => if r.isEmpty then [] else bytes 9,
    fun _ r _ q _ => if r.length = 1 ∧ q.length = 2 then bytes 10 else []⟩

/-- The codes of the report on the whole input, with zero masks and tags. -/
def codes (p : Plan 1 1 1) (cap : Option Nat) :=
  compact (report (readAt zeroHash p cap zeros (three zeroHash p cap zeros 0 0 0)))

/-- Three honest sendings: all accepted without a limit; with limit 2, 10 is refused for the
limit; no fault. -/
theorem honest_three :
    codes plain none = [(8,4),(9,4),(10,4)] ∧ fault zeroHash plain none zeros 0 0 0 = false ∧
    codes plain (some 2) = [(8,4),(9,4),(10,1)] ∧
    fault zeroHash plain (some 2) zeros 0 0 0 = false := by decide

/-- A set of 32 first; the continuations depend on the reports. -/
def switchPlan : Plan 1 1 1 :=
  { plain with
    first := fun _ => bytes 32 ++ bytes 8
    second := fun _ r _ => if compact r = [(8,4)] then bytes 9 else bytes 11
    third := fun _ _ _ q _ =>
      if compact q = [(8,4),(9,4)] then bytes 10 else bytes 12 }

/-- The limit changes the continuation at both points of adaptation. -/
theorem both_boundaries :
    codes switchPlan (some 1) = [(8,1),(11,1),(12,1)] ∧
    codes switchPlan (some 2) = [(8,4),(9,1),(12,1)] ∧
    codes switchPlan none = [(8,4),(9,4),(10,4)] := by decide

/-- A set of 10 accepted in the second segment is a fault. -/
theorem early_ten :
    let p : Plan 1 1 1 := {plain with
      second := fun _ _ _ => bytes 10 ++ bytes 9}
    codes p none = [(8,4),(10,4),(9,4)] ∧
    fault zeroHash p none zeros 0 0 0 = true := by decide

/-- A set of 10 begun in the first segment and completed in the third is no fault. -/
theorem partial_ten :
    let p : Plan 1 1 1 := {plain with
      first := fun _ => (bytes 10).take 1 ++ bytes 8
      third := fun _ _ _ _ _ => (bytes 10).drop 1}
    codes p none = [(8,4),(9,4),(10,4)] ∧
    fault zeroHash p none zeros 0 0 0 = false := by decide

/-- A rejected set of 10 in the second segment spends its mask; the later set finds none. -/
theorem rejected_ten :
    let p : Plan 1 1 1 := {plain with
      second := fun _ _ _ => bytes 9 ++ bytes 10
      third := fun _ _ _ _ _ => bytes 10}
    let masks : List (Pad 1) := [0,0,1,0,0,0,0,0]
    compact (report (readAt zeroHash p none masks (three zeroHash p none masks 0 0 1))) =
      [(8,4),(9,4),(10,3),(10,2)] ∧
    fault zeroHash p none masks 0 0 1 = false := by decide

end Examples
end Retry.ThreeRoots
