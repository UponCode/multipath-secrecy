import RootPair

set_option autoImplicit false

/-!
# A fixed check limit in the two-root experiment (stage A3.3b)

The experiment of `RootPair` with a check limit `cap`, fixed in advance together with the
counting mode and the starting counter. At each limit the receiver's actual answers at 8 on the
first segment choose the second segment, so different limits can lead to different inputs; the
strategy's functions, Alice's values and the draw are the same. `violation` is the event
`failure` of `RootPair` for the receiver with the limit; without a limit it is `failure` itself
(`no_limit`, `no_limit_count`).

`limit_bound`, `pilot3_limit`: for every limit, `2^t · limitedCount ≤ 8 · total`, so the event
has probability at most `8 / 2^64` for `IC-PILOT-3`. With the limit already reached at the
start, a zero limit included, there is no violation (`no_checks_left`), and no set is accepted at
all (`stopped`, through `stream_trace`).

The proof compares two limits `lo` and `hi` with `Tighter lo hi` (whenever `lo` is not reached,
`hi` is not reached either; no limit is the largest) in one counting mode:
* `same_step`, `truncates`: until `lo` is reached the two receivers make the same decisions with
  the same states; once it is reached, no later set is accepted, in loose mode too, where a name
  without a mask is still answered `noMask`. On one input, the acceptances under each name at
  `lo` are a prefix of those at `hi`.
* `frozen`: on a first segment, either all decision rows agree, or, for any two continuations,
  even different ones, the acceptances under each name at `lo` are a prefix of those at `hi`.
  The second case arises when `lo` is reached within the first segment, after which the
  receiver at `lo` accepts nothing more. No equality of the two states after the boundary is
  needed.
* `sets_prefix`, `decisions_prefix`: appending inputs keeps the complete sets and every
  completed decision with its state, in place; a set incomplete at the boundary may complete
  later.
* `adaptive`: a continuation chosen by one function of the decision rows of the first segment
  keeps the prefix relation. The function may read the full rows; this is a comparison of
  limits, not a probability bound for such feedback.
* `on_whole`, `subevent`, `count_le`: with the feedback of `Scenario` (the answers at 8), a
  violation at `lo` implies one at `hi` at every draw, so `limitedCount` does not decrease as
  the limit grows (`count_chain`), and `RootPair.pair_bound` bounds the count without a limit.

The comparison needs the same strategy functions, counting mode, starting counter, values and
draw; it does not compare modes, counters or strategies (`repeated_nine`: with one limit the
modes decide differently).

`mixed`: a wrapper in which each move of the second segment refers to the sending under 8 or to
the sending under 9, so an unread honest frame of 8 can be delivered late. `mixed_inputs` ties it
to `Attempt.flightOf`, and `pilot3_mixed` gives the bound. The strategy still gets only the two
views and the answers at 8.

Not claimed: availability (a limit already reached at the start prevents every acceptance, and
a positive budget may still run out before delivery); delivery of confirmations to
Alice; secrecy under full reading; quotas of the bench other than the reference receiver's check
limit; child names; feedback beyond the answers at 8; a whole session.
-/

namespace Retry.PairLimit

open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair
open WC (tag)

variable {d w m : Nat} {K : Type}
variable (H : Hash d w) (cfg : Config)

/-- The acceptances under the name `i` when the complete sets `xs` are decided from `s`. -/
def seen (s : State w) (xs : Tests d w m) (i : Nat) :=
  answers i (runDecide (m := m) H cfg s xs)

/-- Once the limit is reached, nothing more is accepted. -/
theorem stopped (s : State w) (xs : Tests d w m) (i : Nat)
    (hc : atLimit cfg s.checks = true) : seen H cfg s xs i = [] := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have he := exhausted (m := m) cfg H s hc x.1 x.2
    have tail := ih _ he.2
    unfold seen at tail ⊢
    rw [runDecide, answers, tail]
    have ha := he.1
    cases h : (decideRound (m := m) H cfg s x.1 x.2).1 <;> try rfl
    rw [h] at ha
    cases ha

/-- The order of limits, with no limit as the largest: whenever `small` is not reached at a
counter value, `large` is not reached either. -/
def Tighter (small large : Option Nat) : Prop :=
  ∀ c, atLimit ⟨small,false⟩ c = false → atLimit ⟨large,false⟩ c = false

/-- Finite limits are ordered as numbers. -/
theorem finite_order {x y : Nat} (h : x ≤ y) : Tighter (some x) (some y) := by
  intro c
  simp [atLimit]
  omega

/-- No limit is the largest. -/
theorem top (x : Option Nat) : Tighter x none := fun _ _ => rfl

variable {lo hi : Option Nat} (ord : Tighter lo hi) (strict : Bool)

/-- Prepending the same decision keeps a prefix relation. -/
theorem emit_pre (i n : Nat) (r : Decision d w) {a b : Answers d w}
    (pr : a <+: b) : emit i n a r <+: emit i n b r := by
  cases r <;> try exact pr
  simp only [emit]
  split
  · obtain ⟨l,eq⟩ := pr
    exact ⟨l, by simp only [List.cons_append,eq]⟩
  · exact pr

include ord in
/-- Before the tighter limit is reached, both receivers take the same step. -/
theorem same_step (s : State w) (n : Nat) (t : Tuple d w m)
    (h : atLimit ⟨lo,strict⟩ s.checks = false) :
    decideRound (m := m) H ⟨lo,strict⟩ s n t = decideRound (m := m) H ⟨hi,strict⟩ s n t :=
  (free_step (m := m) ⟨lo,strict⟩ H s h n t).trans
    (free_step (m := m) ⟨hi,strict⟩ H s (ord s.checks h) n t).symm

include ord in
/-- On the same sets, the acceptances under each name at the tighter limit are a prefix of
those at the larger one. -/
theorem truncates (s : State w) (xs : Tests d w m) (i : Nat) :
    seen H ⟨lo,strict⟩ s xs i <+: seen H ⟨hi,strict⟩ s xs i := by
  induction xs generalizing s with
  | nil => exact List.prefix_refl _
  | cons x xs ih =>
    cases hc : atLimit ⟨lo,strict⟩ s.checks with
    | true => rw [stopped H _ s _ _ hc]; exact List.nil_prefix
    | false =>
      unfold seen
      rw [runDecide, runDecide, answers, answers, same_step (m := m) H ord strict s _ _ hc]
      exact emit_pre _ _ _ (ih _)

include ord in
/-- Either the first sets produce the same rows at both limits, or the acceptances under each
name at the tighter limit are a prefix of those at the larger one for every pair of
continuations, even different ones. The second case arises when the tighter limit is reached
within the first sets. -/
theorem frozen (s : State w) (xs : Tests d w m) :
    runDecide (m := m) H ⟨lo,strict⟩ s xs = runDecide (m := m) H ⟨hi,strict⟩ s xs ∨
    ∀ (ys zs : Tests d w m) (i : Nat),
      seen H ⟨lo,strict⟩ s (xs ++ ys) i <+: seen H ⟨hi,strict⟩ s (xs ++ zs) i := by
  induction xs generalizing s with
  | nil => exact .inl rfl
  | cons x xs ih =>
    cases hc : atLimit ⟨lo,strict⟩ s.checks with
    | true =>
      right
      intro ys zs i
      rw [stopped H _ _ _ _ hc]
      exact List.nil_prefix
    | false =>
      have step := same_step (m := m) H ord strict s x.1 x.2 hc
      rcases ih (decideRound (m := m) H ⟨hi,strict⟩ s x.1 x.2).2 with eq | halt
      · left
        rw [runDecide,runDecide,step,eq]
      · right
        intro ys zs i
        unfold seen
        rw [List.cons_append,List.cons_append,runDecide,runDecide,answers,answers,step]
        exact emit_pre _ _ _ (halt ys zs i)

/-- Assembling a longer list of frames keeps the old complete sets, even with a partial set at
the boundary. -/
theorem tuples_prefix {X : Type} (n : Nat) (buf xs ys : List (Frames.Frame X)) :
    tuplesFrom n buf xs <+: tuplesFrom n buf (xs ++ ys) := by
  induction xs generalizing buf with
  | nil => exact List.nil_prefix
  | cons f xs ih =>
    rw [List.cons_append,tuplesFrom,tuplesFrom]
    cases h : Frames.gather f.name n 0 (buf ++ [f]) with
    | none => exact ih _
    | some t =>
      simp only [Option.elim_some]
      exact List.cons_prefix_cons.mpr ⟨rfl,ih _⟩

/-- The complete sets of the inputs `xs`, assembled from an empty buffer. -/
def sets (d w m : Nat) (label : Bytes) (xs : Inputs) :=
  tuplesFrom (m+1) [] (parsed d w m label xs)

/-- Appending inputs keeps the complete sets. -/
theorem sets_prefix (d w m : Nat) (label : Bytes) (xs ys : Inputs) :
    sets d w m label xs <+: sets d w m label (xs ++ ys) := by
  unfold sets parsed
  rw [List.filterMap_append]
  exact tuples_prefix ..

/-- Appending sets keeps the decision rows. -/
theorem rows_prefix (s : State w) (xs ys : Tests d w m) :
    runDecide (m := m) H cfg s xs <+: runDecide (m := m) H cfg s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    rw [List.cons_append,runDecide,runDecide]
    exact List.cons_prefix_cons.mpr ⟨rfl,ih _⟩

/-- Every completed decision, refusals included, with its resulting state, is kept in place
when more input is appended. -/
theorem decisions_prefix (s : State w) (label : Bytes) (xs ys : Inputs) :
    decisions (stream m H cfg label s xs) <+:
      decisions (stream m H cfg label s (xs ++ ys)) := by
  rw [stream_trace,stream_trace]
  obtain ⟨zs,hz⟩ := sets_prefix d w m label xs ys
  unfold sets at hz
  rw [← hz]
  exact rows_prefix _ _ _ _ _

include ord in
/-- A continuation chosen by one function `next` of the decision rows of the first segment,
evaluated at each limit, keeps the prefix relation on the acceptances under each name. `next`
may read the full rows here; this is a comparison of limits, not a probability bound for such a
continuation. -/
theorem adaptive (s : State w) (label : Bytes) (xs : Inputs)
    (next : Rows d w → Inputs) (i : Nat) :
    let run := fun cap bs => decisions (stream m H ⟨cap,strict⟩ label s bs)
    answers i (run lo (xs ++ next (run lo xs))) <+:
      answers i (run hi (xs ++ next (run hi xs))) := by
  dsimp only
  simp only [stream_trace]
  let ts := sets d w m label xs
  let a := next (runDecide (m := m) H ⟨lo,strict⟩ s ts)
  let b := next (runDecide (m := m) H ⟨hi,strict⟩ s ts)
  change seen H ⟨lo,strict⟩ s (sets d w m label (xs ++ a)) i <+:
    seen H ⟨hi,strict⟩ s (sets d w m label (xs ++ b)) i
  rcases frozen H ord strict s ts with eq | halt
  · have e : a = b := congrArg next eq
    rw [e]
    exact truncates H ord strict s _ i
  · obtain ⟨ys,hy⟩ := sets_prefix d w m label xs a
    obtain ⟨zs,hz⟩ := sets_prefix d w m label xs b
    rw [← hy,← hz]
    exact halt ys zs i

variable (C : Scenario d w m) (cap : Option Nat)

/-- The receiver's configuration: the limit `cap` and the scenario's counting mode. -/
def policy : Config := ⟨cap,C.strict⟩

/-- The acceptances under the name `i` on the inputs `xs` at the limit `cap`. -/
def observe (ps : List (Pad w)) (xs : Inputs) (i : Nat) :=
  answers i (decisions (stream m H (policy C cap) C.label ⟨numbered 8 ps,C.checks⟩ xs))

/-- The whole input at the limit `cap`: the second segment is chosen from the actual answers at
8 of the receiver with that limit. -/
def input (ps : List (Pad w)) (u v : Pad w) :=
  C.first u ++ C.next u (observe H C cap ps (C.first u) 8) v

/-- The four conditions of `RootPair.failure` for the receiver with the limit `cap`. -/
def violation (ps : List (Pad w)) (u v : Pad w) : Bool :=
  let obs := observe H C cap ps (input H C cap ps u v)
  mismatch 8 C.x (obs 8) || !(observe H C cap ps (C.first u) 9).isEmpty ||
    mismatch 9 C.y (obs 9) || (List.range 6).any (fun p => !(obs (10+p)).isEmpty)

/-- With the limit reached at the start there is no violation. That no set is accepted at all
is `stopped`, through `stream_trace`. -/
theorem no_checks_left (ps : List (Pad w)) (u v : Pad w)
    (h : atLimit (policy C cap) C.checks = true) : violation H C cap ps u v = false := by
  have e : ∀ xs i, observe H C cap ps xs i = [] := by
    intro xs i
    unfold observe
    rw [stream_trace]
    exact stopped H (policy C cap) _ _ _ h
  simp [violation,e,mismatch]

/-- Without a limit, `violation` is `RootPair.failure`, by definition. -/
theorem no_limit (ps : List (Pad w)) (u v : Pad w) :
    violation H C none ps u v = failure H C ps u v := rfl

/-- A prefix of an empty list is empty. -/
theorem nil_back {α : Type} {x y : List α} (pr : x <+: y) (e : y = []) : x = [] :=
  (pr.eq_of_length_le (by rw [e]; simp)).trans e

/-- A prefix of a list without a mismatch has no mismatch. -/
theorem mismatch_back (i : Nat) (z : Raw d w) {x y : Answers d w} (pr : x <+: y)
    (e : mismatch i z y = false) : mismatch i z x = false := by
  simp [mismatch] at e ⊢
  intro hx
  have hy := e (fun h => hx (nil_back pr h))
  apply Eq.trans _ hy
  apply pr.eq_of_length_le
  rw [hy]
  cases x with
  | nil => contradiction
  | cons => simp

include ord in
/-- On one input, the acceptances at the tighter limit are a prefix of those at the larger. -/
theorem on_prefix (ps : List (Pad w)) (xs : Inputs) (i : Nat) :
    observe H C lo ps xs i <+: observe H C hi ps xs i := by
  unfold observe
  rw [stream_trace,stream_trace]
  exact truncates H ord C.strict _ _ i

include ord in
/-- On the whole inputs, which can differ between the limits, the acceptances at the tighter
limit are a prefix of those at the larger. -/
theorem on_whole (ps : List (Pad w)) (u v : Pad w) (i : Nat) :
    observe H C lo ps (input H C lo ps u v) i <+:
      observe H C hi ps (input H C hi ps u v) i :=
  adaptive (m := m) H ord C.strict ⟨numbered 8 ps,C.checks⟩ C.label (C.first u)
    (fun rs => C.next u (answers 8 rs) v) i

include ord in
/-- A violation at the tighter limit implies a violation at the larger, at every draw. -/
theorem subevent (ps : List (Pad w)) (u v : Pad w)
    (good : violation H C hi ps u v = false) :
    violation H C lo ps u v = false := by
  simp [violation] at good ⊢
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := good
  exact ⟨⟨⟨mismatch_back _ _ (on_whole H ord C ps u v 8) a,
    nil_back (on_prefix H ord C ps _ _) b⟩,
    mismatch_back _ _ (on_whole H ord C ps u v 9) c⟩,
    fun p hp => nil_back (on_whole H ord C ps u v _) (e p hp)⟩

/-- The number of draws with a violation at the limit `cap`, over the same draw as
`RootPair.sampleCount`. -/
def limitedCount (ks : List K) (hash : K → Hash d w) :=
  avg2 ks fun k a b => padMass (8*w) 6 (fun ps =>
    flag (violation (hash k) C cap (a::b::ps) (tag (hash k) a C.x) (tag (hash k) b C.y)))

/-- Without a limit, `limitedCount` is `RootPair.sampleCount`, by definition. -/
theorem no_limit_count (ks : List K) (hash : K → Hash d w) :
    limitedCount C none ks hash = sampleCount C ks hash := rfl

include ord in
/-- The count does not decrease as the limit grows. -/
theorem count_le (ks : List K) (hash : K → Hash d w) :
    limitedCount C lo ks hash ≤ limitedCount C hi ks hash := by
  apply le2
  intro k a b
  apply pad_mono
  intro ps _
  let u := tag (hash k) a C.x
  let v := tag (hash k) b C.y
  change flag (violation (hash k) C lo (a::b::ps) u v) ≤
    flag (violation (hash k) C hi (a::b::ps) u v)
  cases hh : violation (hash k) C hi (a::b::ps) u v with
  | false =>
    rw [subevent (hash k) ord C _ u v hh]
    exact Nat.le_refl _
  | true => simp [flag]; split <;> decide

/-- For finite limits `x ≤ y`: the count at `x` is at most that at `y`, which is at most the
count without a limit. -/
theorem count_chain {x y : Nat} (h : x ≤ y) (ks : List K) (hash : K → Hash d w) :
    limitedCount C (some x) ks hash ≤ limitedCount C (some y) ks hash ∧
      limitedCount C (some y) ks hash ≤ sampleCount C ks hash :=
  ⟨count_le (finite_order h) C ks hash, count_le (top _) C ks hash⟩

/-- For an exact XOR-universal family and any fixed limit, the event has probability at most
`8 / 2^t`. -/
theorem limit_bound {ks : List K} {share : Nat} {hash : K → Hash d w}
    (xu : AuthRound.ExactXU ks hash share) :
    2^(8*w) * limitedCount C cap ks hash ≤ 8 * RootPair.total w ks.length :=
  Nat.le_trans (Nat.mul_le_mul_left _ (count_le (top cap) C ks hash))
    (pair_bound C xu)

/-- `IC-PILOT-3` with any fixed limit, counting mode and starting counter: at most `8 / 2^64`.
The same fixed strategy is used, with the actual answers at 8 at that limit; the feedback is
that of `Scenario`. -/
theorem pilot3_limit (B : Scenario 1024 8 2) :
    2^64 * limitedCount B cap (byteKeys 1064) pilot3Hash ≤
      8 * RootPair.total 8 (byteKeys 1064).length :=
  limit_bound B cap pilot3_xu

/-! ## Moves of the second segment on either sending -/

/-- A move on the sending under 8 (`inl`) or under 9 (`inr`). -/
abbrev ChoiceOf (d w : Nat) := Sum (Move d w) (Move d w)

variable (label : Bytes) (checks : Nat)

/-- The inputs of a list of moves, each applied to its sending. -/
def interleave (f g : Flight d w m) (xs : List (ChoiceOf d w)) : Inputs :=
  xs.filterMap (Sum.elim (realize label 8 f) (realize label 9 g))

/-- The scenario of two flights in which the second segment may mix moves on both sendings: an
unread honest frame of 8 can be passed late, without its bytes being known. The strategy `B`
gets the two views and the answers at 8, as in `RootPair.fromFlights`. -/
def mixed (D E : DataFlight d w m) (A : View d w m → List (Move d w))
    (B : View d w m → Answers d w → View d w m → List (ChoiceOf d w)) : Scenario d w m :=
  ⟨label,strict,checks,Multipath.combine D.packets,Multipath.combine E.packets,
   fun u => inputsOf label 8 (asFlight D u) (A (viewOf (asFlight D u))),
   fun u reply v => interleave label (asFlight D u) (asFlight E v)
     (B (viewOf (asFlight D u)) reply (viewOf (asFlight E v)))⟩

/-- With the honest tags, both segments of `mixed` are the inputs of the moves applied to the
two flights `flightOf` makes, each move to the sending it names. -/
theorem mixed_inputs (D E : DataFlight d w m) (A : View d w m → List (Move d w))
    (B : View d w m → Answers d w → View d w m → List (ChoiceOf d w))
    (a b : Pad w) (r : Answers d w) :
    let F := mixed strict label checks D E A B
    let f := flightOf (fun _ : Unit => H) () a D.taps D.packets D.masks
    let g := flightOf (fun _ : Unit => H) () b E.taps E.packets E.masks
    F.first (tag H a F.x) = inputsOf label 8 f (A (viewOf f)) ∧
    F.next (tag H a F.x) r (tag H b F.y) =
      interleave label f g (B (viewOf f) r (viewOf g)) := by
  intro F f g
  have ld : realize label 8 (asFlight D (tag H a F.x)) = realize label 8 f := by
    funext mv; cases mv <;> rfl
  have le : realize label 9 (asFlight E (tag H b F.y)) = realize label 9 g := by
    funext mv; cases mv <;> rfl
  constructor
  · change List.filterMap (realize label 8 (asFlight D (tag H a F.x))) (A (viewOf f)) = _
    rw [ld]; rfl
  · change interleave label (asFlight D (tag H a F.x)) (asFlight E (tag H b F.y))
      (B (viewOf f) r (viewOf g)) = _
    unfold interleave
    rw [ld,le]

/-- `IC-PILOT-3` with mixed moves and any fixed limit: at most `8 / 2^64`, for every pair of
fixed value shares and tag-splitting masks. -/
theorem pilot3_mixed (D E : DataFlight 1024 8 2) (A : View 1024 8 2 → List (Move 1024 8))
    (B : View 1024 8 2 → Answers 1024 8 → View 1024 8 2 → List (ChoiceOf 1024 8)) :
    2^64 * limitedCount (mixed strict label checks D E A B) cap (byteKeys 1064) pilot3Hash ≤
      8 * RootPair.total 8 (byteKeys 1064).length :=
  pilot3_limit cap _

section Examples

/-- A set of the name 32, which no place has, then 8; the continuation is 9 after an answer at
8 and 10 after silence. -/
def branches : Scenario 1 1 1 :=
  exampleCase (bytes 32 ++ bytes 8) (fun r => if r.isEmpty then bytes 10 else bytes 9)

/-- Strict counting with limit 1: the set of 32 uses the check, 8 is refused, and the strategy
continues with 10, which the limited receiver refuses; without a limit it continues with 9, and
on the limited run's input the unlimited receiver would accept 10. -/
theorem different_inputs :
    input zeroHash branches (some 1) zeros 0 0 = bytes 32 ++ bytes 8 ++ bytes 10 ∧
    actual zeroHash branches zeros 0 0 = bytes 32 ++ bytes 8 ++ bytes 9 ∧
    observe zeroHash branches (some 1) zeros (input zeroHash branches (some 1) zeros 0 0) 10 =
      [] ∧
    observeRoot zeroHash branches zeros (input zeroHash branches (some 1) zeros 0 0) 10 ≠ [] := by
  decide

/-- Loose counting with limit 1: the set of 32 costs nothing, 8 is accepted, 9 is refused. -/
theorem loose_missing :
    let c : Scenario 1 1 1 := { branches with strict := false }
    input zeroHash c (some 1) zeros 0 0 = bytes 32 ++ bytes 8 ++ bytes 9 ∧
    observe zeroHash c (some 1) zeros (input zeroHash c (some 1) zeros 0 0) 8 =
      [legitimate 8 0] ∧
    observe zeroHash c (some 1) zeros (input zeroHash c (some 1) zeros 0 0) 9 = [] := by decide

/-- A limit already reached at the start, a zero limit included: no violation. -/
theorem already_full :
    let c : Scenario 1 1 1 := { branches with checks := 4 }
    violation zeroHash c (some 3) zeros 0 0 = false ∧
    violation zeroHash c (some 4) zeros 0 0 = false ∧
    violation zeroHash branches (some 0) zeros 0 0 = false := by decide

/-- An early acceptance at 9 stays a violation when the limit changes the continuation. -/
theorem early_stays :
    let c := exampleCase (bytes 9 ++ bytes 8) (fun r => if r.isEmpty then bytes 15 else bytes 9)
    input zeroHash c (some 1) zeros 0 0 ≠ actual zeroHash c zeros 0 0 ∧
    violation zeroHash c (some 1) zeros 0 0 = true ∧
    violation zeroHash c none zeros 0 0 = true := by decide

/-- A rejected set of 9 and its repeat with limit 2: strict counting charges the repeat, which
finds no mask, so 8 is refused; loose counting does not, and 8 is accepted. -/
theorem repeated_nine :
    let c := exampleCase (bytes 9 ++ bytes 9 ++ bytes 8) (fun _ => [])
    let z : Scenario 1 1 1 := {c with strict := false}
    observe zeroHash c (some 2) pads8 (c.first 0) 8 = [] ∧
    observe zeroHash z (some 2) pads8 (z.first 0) 8 = [legitimate 8 0] := by decide

/-- A set of 8 across the boundary with a limit: with limit 2 both roots are accepted; with
limit 1 the set of 8 takes the check and 9 is refused; no violation. -/
theorem split_eight :
    let c := exampleCase ((bytes 8).take 1)
      (fun r => if r.isEmpty then (bytes 8).drop 1 ++ bytes 9 else [])
    input zeroHash c (some 2) zeros 0 0 = bytes 8 ++ bytes 9 ∧
    observe zeroHash c (some 2) zeros (input zeroHash c (some 2) zeros 0 0) 9 =
      [legitimate 9 0] ∧
    observe zeroHash c (some 1) zeros (input zeroHash c (some 1) zeros 0 0) 8 =
      [legitimate 8 0] ∧
    observe zeroHash c (some 1) zeros (input zeroHash c (some 1) zeros 0 0) 9 = [] ∧
    violation zeroHash c (some 1) zeros 0 0 = false := by decide

/-- Data of a sending with no route read. -/
def blind : DataFlight 1 1 1 :=
  ⟨.cons false (.cons false .nil), .cons 0 (.cons 0 .nil), .cons 0 .nil⟩

/-- Route 0 of 8 in the first segment; then route 0 of 9, the unread route 1 of 8 late, and
route 1 of 9. -/
def late : Scenario 1 1 1 :=
  mixed true lab 0 blind blind (fun _ => honestMoves 1 0)
    (fun _ _ _ => [.inr (.pass 0 (.shift 0) (.shift 0)), .inl (.pass 1 (.shift 0) (.shift 0)),
      .inr (.pass 1 (.shift 0) (.shift 0))])

/-- With interleaved frames of two unread sendings and limit 2, both roots are accepted. -/
theorem delayed_unread :
    observe zeroHash late (some 2) zeros (late.first 0) 8 = [] ∧
    observe zeroHash late (some 2) zeros (input zeroHash late (some 2) zeros 0 0) 8 =
      [legitimate 8 0] ∧
    observe zeroHash late (some 2) zeros (input zeroHash late (some 2) zeros 0 0) 9 =
      [legitimate 9 0] ∧
    violation zeroHash late (some 2) zeros 0 0 = false := by decide

end Examples
end Retry.PairLimit
