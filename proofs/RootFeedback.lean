import PairLimit

set_option autoImplicit false

/-!
# Feedback from every root decision at one point of adaptation (stage A3.3c)

The experiment of `RootPair` and `PairLimit` with a stronger observer. Alice still sends twice,
under 8 and then under 9, and the input still has two segments with one point of adaptation
between them. The second segment is a function of the honest tags of 8 and 9 and of the
receiver's `report` on the first segment: the ordered list of (name, decision) for every
completed set under a root name 8 to 15. It holds every refusal with its reason (`badTag`,
`noMask`, `limit`), every repeat, and every acceptance with the complete accepted material and
the formed confirmation frame. It gives no access to the receiver's store: no state, no counter,
no stored mask, no decision under a child name or under a name below 8, no timing. The accepted
material itself contains the derived child masks: this strong observer is used for authenticity
only and says nothing about what an interface may expose.

`breach` is the event of `RootPair.failure` and `PairLimit.violation` with this feedback.
`pilot3_feedback`: for every fixed limit, no limit included, either counting mode and any
starting counter, `2^64 · badCount ≤ 8 · total`, so the event has probability at most `8 / 2^64`
for `IC-PILOT-3`. `pilot3_views` gives the same for two flights in which the second segment may
pass frames of either sending (`flight_inputs`). `old_event`: a strategy that reads only the
acceptances at 8 from the report gives back `PairLimit.violation`.

The order of the argument matters.
* Limits first. `all_orders`, `cap_good`, `count_monotone`: the extended strategy at a limit is
  compared with the same strategy without a limit through `PairLimit.adaptive`, which allows any
  function of the decision rows; a breach at a limit implies a breach without a limit at the
  same draw. `halted`, `halted_stream`, `report_halts`: once the rows, or the reports, at two
  limits differ on a segment, the receiver at the tighter limit accepts nothing more, whatever
  follows.
* Reconstruction without a limit. `head_reply`, `reconstruct`: without a limit the report is a
  function of the complete sets and of the acceptances at each root. The first set under a root
  spends its mask and is `badTag` unless accepted; a repeat finds no mask; children never
  recreate a root mask. `recovery`: when nothing is accepted at 9 to 15 on the first segment,
  `predict` computes the report from the first segment and the actual answers at 8.
* Reduction. `proxy` is one strategy of `RootPair.Scenario`, fixed before the draw, that gives
  `predict` to the extended strategy. `proxy_good`: where the proxy's run has no failure, the
  extended run without a limit has no breach at the same draw. Where another root accepted
  early the prediction may be wrong; such a draw is already counted. `charge`, `root_bound`: the
  count is at most `RootPair.sampleCount` of the proxy, bounded by `RootPair.pair_bound`.

At a finite limit in loose counting the refusal codes are not a function of public data.
`charge_child`, `indirect`: one input, the same honest tags and root masks, two toy hashes; at
limit 3 the code at 9 is `limit` after an accepted child set and `badTag` after a rejected one.
Without a limit, and in strict counting in this example (`strict_same`), the codes agree.
`after_stop`, by separate computations for the two toy hashes: at limit 4 the code at 10
depends on the child decision, and where it differs from the run without a limit, that receiver
has reached its limit. `report_halts` compares two limits for one input, starting state, hash
and counting mode: if the reports differ, the tighter receiver accepts nothing more. It compares
no two hashes and does not show what caused a difference. These examples bound the reconstruction argument, not the theorem. They show no leak of an
`IC-PILOT-3` key, and nothing about whether such codes are visible on the network.

Not claimed: more than two sendings or more than one point of adaptation; a second value chosen
after the answer; adaptation within a segment; feedback from states, counters or child
decisions; child names; secrecy; availability; delivery of confirmations to Alice; restarts and
stored state; a whole session.
-/

namespace Retry.RootFeedback

open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Retry.PairLimit
open WC (tag)
variable {d w m : Nat} {K : Type}

/-- The ordered list of (name, decision) the strategy sees. -/
abbrev Report (d w : Nat) := List (Nat × Decision d w)

/-- The root names 8 to 15. -/
def root (i : Nat) : Bool := decide (8 ≤ i ∧ i < 16)

/-- The decisions under root names, in order, without the states; rows under other names are
dropped. -/
def report : Rows d w → Report d w
  | [] => []
  | (i,dec,_) :: rs => if root i then (i,dec) :: report rs else report rs

/-- Without a limit, a repeated root has no mask. A first root set
without an acceptance failed its tag. -/
def reply (present : Bool) (a : Answers d w) : Decision d w :=
  if present then
    match a with
    | [] => .badTag
    | (mat,ack) :: _ => .accepted mat ack
  else .noMask

/-- The report computed from the complete sets alone, given which root masks are present
(`live`) and the acceptances under each name on the remaining sets (`a`). -/
def showRoots (live : Nat → Bool) (a : Nat → Answers d w) : Tests d w m → Report d w
  | [] => []
  | (n,_) :: ts =>
    let tail := showRoots (fun i => if n = i then false else live i)
      (fun i => if n = i then [] else a i) ts
    if root n then (n,reply (live n) (a n)) :: tail else tail

variable (H : Hash d w) (strict : Bool)

/-- Without a limit, the decision on a set under a root is `reply` of whether its mask is
present and of the acceptances under that name from this set on. -/
theorem head_reply (s : State w) (n : Nat) (hn : n < 16) (t : Tuple d w m)
    (xs : Tests d w m) (low : ∀ i, i < 8 → maskOf s.masks i = none) :
    reply (maskOf s.masks n).isSome (seen H ⟨none,strict⟩ s ((n,t)::xs) n) =
      (decideRound (m := m) H ⟨none,strict⟩ s n t).1 := by
  have h := keep H strict n s _ ⟨rfl,low⟩ hn n t
  rw [ite_eq_left rfl] at h
  have e := root_rows H strict n _ none h hn xs
  unfold PairLimit.seen
  rw [runDecide,answers]
  dsimp only
  rw [e]
  cases hm : maskOf s.masks n with
  | none =>
    rw [decide_noMask H ⟨none,strict⟩ s n t (by omega) (by simp [atLimit]) hm]
    rfl
  | some p =>
    rw [decide_check H ⟨none,strict⟩ s n t (by omega) rfl p hm]
    cases Pilot.receiveVeiled H p (firsts t) (seconds t) <;> simp [reply,emit,checkOne]

/-- Without a limit, the report of a run is `showRoots` of its complete sets, the presence of
the root masks at the start and the acceptances under each root. -/
theorem reconstruct (s : State w) (ts : Tests d w m)
    (live : Nat → Bool) (a : Nat → Answers d w)
    (low : ∀ i, i < 8 → maskOf s.masks i = none)
    (pres : ∀ i, root i = true → live i = (maskOf s.masks i).isSome)
    (ans : ∀ i, root i = true → a i = seen H ⟨none,strict⟩ s ts i) :
    showRoots live a ts = report (runDecide (m := m) H ⟨none,strict⟩ s ts) := by
  induction ts generalizing s live a with
  | nil => rfl
  | cons x ts ih =>
    obtain ⟨n,t⟩ := x
    let next := (decideRound (m := m) H ⟨none,strict⟩ s n t).2
    have kept (i : Nat) (hi : i < 16) :
        Slot i (if n = i then none else maskOf s.masks i) next :=
      keep H strict i s _ ⟨rfl,low⟩ hi n t
    have later := ih next (fun i => if n = i then false else live i)
      (fun i => if n = i then [] else a i) (kept 8 (by decide)).2
    have tail := later (by
      intro i hi
      have b := (of_decide_eq_true hi : 8 ≤ i ∧ i < 16)
      rw [(kept i b.2).1]
      split
      · rfl
      · exact pres i hi) (by
      intro i hi
      have b := (of_decide_eq_true hi : 8 ≤ i ∧ i < 16)
      split
      next eq =>
        have h := kept i b.2
        rw [ite_eq_left eq] at h
        exact (root_rows H strict i next none h b.2 ts).symm
      next ne =>
        rw [ans i hi]
        unfold PairLimit.seen
        rw [runDecide,answers]
        dsimp only
        cases (decideRound (m := m) H ⟨none,strict⟩ s n t).1 <;> simp [emit,ne,next])
    rw [showRoots,runDecide,report]
    dsimp only
    rw [tail]
    by_cases hr : root n = true
    · have b := (of_decide_eq_true hr : 8 ≤ n ∧ n < 16)
      rw [ite_eq_left hr,ite_eq_left hr,pres n hr,ans n hr,head_reply H strict s n b.2 t ts low]
    · rw [ite_eq_right hr,ite_eq_right hr]

/-- The experiment, fixed before the draw. `x` and `y` are Alice's values under 8 and 9. The
first segment `first` is a function of the honest tag of 8; the second segment `next` is a
function of that tag, of the receiver's report on the first segment and of the honest tag of 9.
The functions may use both values and the parameters. The check limit is a parameter of the run,
not of the experiment. What the types forbid the strategy: states, counters and stored masks;
decisions under child names or names below 8; decisions within a segment; a second point of
adaptation; choosing `y` after the report. -/
structure Experiment (d w m : Nat) where
  label : Bytes
  strict : Bool
  checks : Nat
  x : Raw d w
  y : Raw d w
  first : Pad w → Inputs
  next : Pad w → Report d w → Pad w → Inputs

variable (C : Experiment d w m) (cap : Option Nat)

/-- The decision rows of the receiver with the limit `cap` on the inputs `xs`, from the masks
`ps` under 8 to 15. -/
def rows (ps : List (Pad w)) (xs : Inputs) : Rows d w :=
  decisions (stream m H ⟨cap,C.strict⟩ C.label ⟨numbered 8 ps,C.checks⟩ xs)

/-- The acceptances under the name `i` on the inputs `xs` at the limit `cap`. -/
def atName (ps : List (Pad w)) (xs : Inputs) (i : Nat) :=
  answers i (rows H C cap ps xs)

/-- The report the strategy gets: the root decisions on the first segment at the limit `cap`. -/
def received (ps : List (Pad w)) (u : Pad w) :=
  report (rows H C cap ps (C.first u))

/-- The whole input at the limit `cap`: the second segment is chosen from the actual report of
the receiver with that limit. -/
def joined (ps : List (Pad w)) (u v : Pad w) :=
  C.first u ++ C.next u (received H C cap ps u) v

/-- The four conditions of `RootPair.failure` with the report as feedback: at 8 something other
than Alice's result is accepted on the whole input; at 9 something is accepted on the first
segment; at 9 something other than Alice's result is accepted on the whole input; anything is
accepted at 10 to 15. Material and formed confirmation frame are compared. -/
def breach (ps : List (Pad w)) (u v : Pad w) : Bool :=
  let obs := atName H C cap ps (joined H C cap ps u v)
  mismatch 8 C.x (obs 8) || !(atName H C cap ps (C.first u) 9).isEmpty ||
    mismatch 9 C.y (obs 9) || (List.range 6).any (fun p => !(obs (10+p)).isEmpty)

/-- The report as computed from the first segment and the answers `r` at 8 alone, assuming that
no other root accepted on the first segment. -/
def predict (u : Pad w) (r : Answers d w) : Report d w :=
  showRoots (fun _ => true) (fun i => if i = 8 then r else [])
    (sets d w m C.label (C.first u))

/-- One strategy of `RootPair.Scenario`, fixed before the draw: the extended strategy given
`predict` of the answers at 8. -/
def proxy : Scenario d w m :=
  ⟨C.label,C.strict,C.checks,C.x,C.y,C.first,fun u r v => C.next u (predict C u r) v⟩

/-- Without a limit, when nothing is accepted at 9 to 15 on the first segment, the report is
`predict` of the actual answers at 8. -/
theorem recovery (ps : List (Pad w)) (len : ps.length = 8) (u : Pad w)
    (quiet : ∀ i, 9 ≤ i → i < 16 → atName H C none ps (C.first u) i = []) :
    received H C none ps u = predict C u (atName H C none ps (C.first u) 8) := by
  unfold received predict atName rows sets
  rw [stream_trace]
  symm
  apply reconstruct
  · intro i hi
    cases h : maskOf (numbered 8 ps) i with
    | none => rfl
    | some b =>
      have e := maskOf_numbered ps 8 i b h
      omega
  · intro i hi
    have b := (of_decide_eq_true hi : 8 ≤ i ∧ i < 16)
    let j := i-8
    have hj : j < 8 := by unfold j; omega
    have lt : j < ps.length := by omega
    have e := (agree_init ps len).1 j (.root j) (Devices.roots_at 8 j hj)
    rw [look_commonPool ps j ps[j] (List.getElem?_eq_getElem lt)] at e
    change maskOf (numbered 8 ps) (8+j) = some ps[j] at e
    rw [show 8+j = i by unfold j; omega] at e
    dsimp only
    rw [e]; rfl
  · intro i hi
    have b := (of_decide_eq_true hi : 8 ≤ i ∧ i < 16)
    split
    next eq => subst i; rfl
    next ne =>
      have e := quiet i (by omega) b.2
      unfold atName rows at e
      rw [stream_trace] at e
      exact e.symm

/-- Without a limit, where the proxy's run has no failure, the extended run has no breach at the
same draw: silence at 9 to 15 on the first segment follows, so the report was predicted exactly
and both strategies chose the same continuation. -/
theorem proxy_good (ps : List (Pad w)) (len : ps.length = 8) (u v : Pad w)
    (good : failure H (proxy C) ps u v = false) :
    breach H C none ps u v = false := by
  let whole := actual H (proxy C) ps u v
  change (mismatch 8 C.x (atName H C none ps whole 8) ||
    !(atName H C none ps (C.first u) 9).isEmpty ||
    mismatch 9 C.y (atName H C none ps whole 9) ||
    (List.range 6).any (fun p => !(atName H C none ps whole (10+p)).isEmpty)) = false at good
  have quiet : ∀ i, 9 ≤ i → i < 16 → atName H C none ps (C.first u) i = [] := by
    intro i lo hi
    simp at good
    by_cases eq : i = 9
    · subst i; exact good.1.1.2
    let j := i - 8
    have hj : j < ps.length := by unfold j; omega
    have pr : atName H C none ps (C.first u) (8+j) <+:
        atName H C none ps whole (8+j) :=
      reply_prefix H C.strict C.label C.checks m ps len j (by omega) ps[j]
        (List.getElem?_eq_getElem hj) (C.first u)
        ((proxy C).next u (atName H C none ps (C.first u) 8) v)
    rw [show 8+j = i by unfold j; omega] at pr
    apply nil_back pr
    have no := good.2 (i-10) (by omega)
    rw [show 10+(i-10) = i by omega] at no
    exact no
  have same : joined H C none ps u v = whole := by
    unfold joined
    rw [recovery H C ps len u quiet]
    rfl
  unfold breach
  rw [same]
  exact good

variable {lo hi : Option Nat} (ord : Tighter lo hi)

include ord in
/-- If the rows have diverged by the boundary, the tighter run cannot
add another acceptance at any name, whatever the remaining sets are. -/
theorem halted (s : State w) (xs ys : Tests d w m) (i : Nat)
    (ne : runDecide (m := m) H ⟨lo,strict⟩ s xs ≠ runDecide (m := m) H ⟨hi,strict⟩ s xs) :
    PairLimit.seen H ⟨lo,strict⟩ s (xs ++ ys) i = PairLimit.seen H ⟨lo,strict⟩ s xs i := by
  induction xs generalizing s with
  | nil => exact False.elim (ne rfl)
  | cons x xs ih =>
    cases hc : atLimit ⟨lo,strict⟩ s.checks with
    | true => rw [stopped H _ s _ _ hc,stopped H _ s _ _ hc]
    | false =>
      have step := same_step (m := m) H ord strict s x.1 x.2 hc
      have tail := ih (decideRound (m := m) H ⟨lo,strict⟩ s x.1 x.2).2 (by
        intro eq
        apply ne
        rw [runDecide,runDecide,← step,eq])
      unfold PairLimit.seen at tail ⊢
      rw [List.cons_append,runDecide,runDecide,answers,answers,tail]

include ord in
/-- `halted` on input bytes: if the decision rows of a segment differ between the two limits,
the tighter receiver accepts nothing more under any name, whatever input follows. -/
theorem halted_stream (s : State w) (label : Bytes) (xs ys : Inputs) (i : Nat)
    (ne : decisions (stream m H ⟨lo,strict⟩ label s xs) ≠
      decisions (stream m H ⟨hi,strict⟩ label s xs)) :
    answers i (decisions (stream m H ⟨lo,strict⟩ label s (xs ++ ys))) =
      answers i (decisions (stream m H ⟨lo,strict⟩ label s xs)) := by
  simp only [stream_trace] at ne ⊢
  obtain ⟨zs,eq⟩ := sets_prefix d w m label xs ys
  unfold sets at eq
  rw [← eq]
  exact halted (m := m) H strict ord s _ zs i ne

include ord in
/-- For one input, starting state, hash and counting mode: if the reports of a segment differ
between the two limits, the tighter receiver accepts nothing more under any name, whatever input
follows. Two hashes are not compared, and the cause of the difference is not shown. -/
theorem report_halts (s : State w) (label : Bytes) (xs ys : Inputs) (i : Nat)
    (ne : report (decisions (stream m H ⟨lo,strict⟩ label s xs)) ≠
      report (decisions (stream m H ⟨hi,strict⟩ label s xs))) :
    answers i (decisions (stream m H ⟨lo,strict⟩ label s (xs ++ ys))) =
      answers i (decisions (stream m H ⟨lo,strict⟩ label s xs)) :=
  halted_stream (m := m) H strict ord s label xs ys i (fun eq => ne (congrArg report eq))

include ord in
/-- With the report as feedback, each limit choosing its own continuation, the acceptances
under each name at the tighter limit are a prefix of those at the larger one. -/
theorem all_orders (ps : List (Pad w)) (u v : Pad w) (i : Nat) :
    atName H C lo ps (joined H C lo ps u v) i <+:
      atName H C hi ps (joined H C hi ps u v) i :=
  adaptive (m := m) H ord C.strict ⟨numbered 8 ps,C.checks⟩ C.label (C.first u)
    (fun rs => C.next u (report rs) v) i

include ord in
/-- A breach at the tighter limit implies a breach at the larger one, at every draw. -/
theorem cap_good (ps : List (Pad w)) (u v : Pad w)
    (good : breach H C hi ps u v = false) :
    breach H C lo ps u v = false := by
  simp [breach] at good ⊢
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := good
  exact ⟨⟨⟨mismatch_back _ _ (all_orders H C ord ps u v 8) a,
    nil_back (on_prefix H ord (proxy C) ps (C.first u) 9) b⟩,
    mismatch_back _ _ (all_orders H C ord ps u v 9) c⟩,
    fun p hp => nil_back (all_orders H C ord ps u v _) (e p hp)⟩

/-- The number of draws with a breach at the limit `cap`, over the same draw as
`RootPair.sampleCount`: the key, the masks of 8 and 9, and six further masks. -/
def badCount (ks : List K) (hash : K → Hash d w) :=
  avg2 ks fun k a b => padMass (8*w) 6 (fun ps =>
    flag (breach (hash k) C cap (a::b::ps) (tag (hash k) a C.x) (tag (hash k) b C.y)))

include ord in
/-- The count does not decrease as the limit grows. -/
theorem count_monotone (ks : List K) (hash : K → Hash d w) :
    badCount C lo ks hash ≤ badCount C hi ks hash := by
  apply le2
  intro k a b
  apply pad_mono
  intro ps _
  let u := tag (hash k) a C.x
  let v := tag (hash k) b C.y
  change flag (breach (hash k) C lo (a::b::ps) u v) ≤
    flag (breach (hash k) C hi (a::b::ps) u v)
  cases hh : breach (hash k) C hi (a::b::ps) u v with
  | false =>
    rw [cap_good (hash k) C ord _ u v hh]
    exact Nat.le_refl _
  | true => simp [flag]; split <;> decide

/-- At any limit, the count is at most the count of `RootPair.failure` for the proxy. -/
theorem charge (ks : List K) (hash : K → Hash d w) :
    badCount C cap ks hash ≤ sampleCount (proxy C) ks hash := by
  apply le2
  intro k a b
  apply pad_mono
  intro ps len
  let u := tag (hash k) a C.x
  let v := tag (hash k) b C.y
  change flag (breach (hash k) C cap (a::b::ps) u v) ≤
    flag (failure (hash k) (proxy C) (a::b::ps) u v)
  cases hh : failure (hash k) (proxy C) (a::b::ps) u v with
  | false =>
    have e := proxy_good (hash k) C (a::b::ps) (by simp [len]) u v hh
    rw [cap_good (hash k) C (PairLimit.top cap) _ u v e]
    exact Nat.le_refl _
  | true => simp [flag]; split <;> decide

/-- For an exact XOR-universal family and any fixed limit, the event has probability at most
`8 / 2^t`. -/
theorem root_bound {ks : List K} {share : Nat} {hash : K → Hash d w}
    (xu : AuthRound.ExactXU ks hash share) :
    2^(8*w) * badCount C cap ks hash ≤ 8 * RootPair.total w ks.length :=
  Nat.le_trans (Nat.mul_le_mul_left _ (charge C cap ks hash)) (pair_bound (proxy C) xu)

/-- `IC-PILOT-3` with the report as feedback, any fixed limit, counting mode and starting
counter: at most `8 / 2^64`. -/
theorem pilot3_feedback (B : Experiment 1024 8 2) :
    2^64 * badCount B cap (byteKeys 1064) pilot3Hash ≤
      8 * RootPair.total 8 (byteKeys 1064).length :=
  root_bound B cap pilot3_xu

/-- Recover the former answer-only observer by ignoring other names and refusals. -/
def onlyEight : Report d w → Answers d w
  | [] => []
  | (n,r) :: rs => emit 8 n (onlyEight rs) r

/-- The acceptances at 8 are a function of the report. -/
theorem projection (rs : Rows d w) : onlyEight (report rs) = answers 8 rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,r,s⟩ := x
    rw [report,answers]
    by_cases hr : root n = true
    · rw [ite_eq_left hr,onlyEight,ih]
    · have ne : n ≠ 8 := by intro eq; subst n; exact hr rfl
      rw [ite_eq_right hr,ih]
      cases r <;> simp [emit,ne]

/-- A scenario of `RootPair` as an experiment that reads only the acceptances at 8. -/
def extend (B : Scenario d w m) : Experiment d w m :=
  ⟨B.label,B.strict,B.checks,B.x,B.y,B.first,fun u rs v => B.next u (onlyEight rs) v⟩

/-- For a strategy that reads only the acceptances at 8, the breach is `PairLimit.violation` at
the same limit. -/
theorem old_event (B : Scenario d w m) (ps : List (Pad w)) (u v : Pad w) :
    breach H (extend B) cap ps u v = violation H B cap ps u v := by
  have same : joined H (extend B) cap ps u v = input H B cap ps u v := by
    simp only [joined,extend,received,projection]
    rfl
  unfold breach
  rw [same]
  rfl

variable (label : Bytes) (checks : Nat)

/-- The experiment of two flights, as `PairLimit.mixed`, with the report as feedback: each move
of the second segment refers to the sending under 8 or under 9. -/
def flights (D E : DataFlight d w m) (A : View d w m → List (Move d w))
    (B : View d w m → Report d w → View d w m → List (ChoiceOf d w)) : Experiment d w m :=
  ⟨label,strict,checks,Multipath.combine D.packets,Multipath.combine E.packets,
   fun u => inputsOf label 8 (asFlight D u) (A (viewOf (asFlight D u))),
   fun u reply v => interleave label (asFlight D u) (asFlight E v)
     (B (viewOf (asFlight D u)) reply (viewOf (asFlight E v)))⟩

/-- With the honest tags, both segments of `flights` are the inputs of the moves applied to the
two flights `flightOf` makes, each move to the sending it names. -/
theorem flight_inputs (D E : DataFlight d w m) (A : View d w m → List (Move d w))
    (B : View d w m → Report d w → View d w m → List (ChoiceOf d w))
    (a b : Pad w) (r : Report d w) :
    let F := flights strict label checks D E A B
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

/-- `IC-PILOT-3` with two flights, mixed moves, the report as feedback and any fixed limit: at
most `8 / 2^64`, for every pair of fixed value shares and tag-splitting masks. -/
theorem pilot3_views (D E : DataFlight 1024 8 2) (A : View 1024 8 2 → List (Move 1024 8))
    (B : View 1024 8 2 → Report 1024 8 → View 1024 8 2 → List (ChoiceOf 1024 8)) :
    2^64 * badCount (flights strict label checks D E A B) cap (byteKeys 1064) pilot3Hash ≤
      8 * RootPair.total 8 (byteKeys 1064).length :=
  pilot3_feedback cap _


section Examples

/-- A report as codes: 0 `noChildren`, 1 `limit`, 2 `noMask`, 3 `badTag`, 4 `accepted`. -/
def compact (xs : Report 1 1) : List (Nat × Nat) :=
  xs.map fun (i,r) => (i,match r with
    | .noChildren => 0
    | .limit => 1
    | .noMask => 2
    | .badTag => 3
    | .accepted _ _ => 4)

/-- An experiment with the first segment `xs`; the second is a set of 10 after the report
`9 badTag, 9 noMask, 8 accepted`, and empty otherwise. -/
def test (xs : Inputs) : Experiment 1 1 1 :=
  ⟨lab,false,0,0,0,fun _ => xs,fun _ rs _ =>
    if compact rs = [(9,3),(9,2),(8,4)] then bytes 10 else []⟩

/-- The refusal codes steer the continuation: without a limit the report leads to a set of 10,
which is accepted; with limit 1, 8 is refused for the limit and nothing follows. -/
theorem rejection_steers :
    let xs := bytes 9 ++ bytes 9 ++ bytes 8
    let c := test xs
    compact (received zeroHash c none pads8 0) = [(9,3),(9,2),(8,4)] ∧
    compact (received zeroHash c (some 1) pads8 0) = [(9,3),(9,2),(8,1)] ∧
    joined zeroHash c none pads8 0 1 = xs ++ bytes 10 ∧
    joined zeroHash c (some 1) pads8 0 1 = xs ∧
    breach zeroHash c none pads8 0 1 = true ∧
    breach zeroHash c (some 1) pads8 0 1 = false := by decide

/-- An early acceptance at 9: the prediction is wrong, and both the breach and the proxy's
failure occur. -/
theorem before_nine :
    let c := test (bytes 9 ++ bytes 8)
    compact (received zeroHash c none zeros 0) = [(9,4),(8,4)] ∧
    compact (predict c 0 [legitimate 8 0]) = [(9,3),(8,4)] ∧
    breach zeroHash c none zeros 0 0 = true ∧
    failure zeroHash (proxy c) zeros 0 0 = true := by decide

/-- Every root in the report, with a repeat that finds no mask. -/
theorem all_names :
    let c := test (bytes 15 ++ bytes 10 ++ bytes 11 ++ bytes 12 ++ bytes 13 ++
      bytes 14 ++ bytes 9 ++ bytes 8 ++ bytes 10)
    compact (received zeroHash c none zeros 0) =
      [(15,4),(10,4),(11,4),(12,4),(13,4),(14,4),(9,4),(8,4),(10,2)] ∧
    breach zeroHash c none zeros 0 0 = true := by decide

/-- `PairLimit.late` with the report: an empty report on the first segment, both roots accepted
on the whole input, no breach. -/
theorem delayed :
    let c := extend late
    compact (received zeroHash c (some 2) zeros 0) = [] ∧
    compact (report (rows zeroHash c (some 2) zeros (joined zeroHash c (some 2) zeros 0 0))) =
      [(8,4),(9,4)] ∧
    breach zeroHash c (some 2) zeros 0 0 = false := by decide

/-- A toy hash that differs from `zeroHash` only on nonzero values. -/
def variant : Hash 1 1 := fun x => if x = 0 then 0 else 1

/-- A set under the child name 16 with a nonzero value. -/
def childInput : Inputs :=
  [(0,encodeEnvelope 1 1 lab ⟨16,0,(1,0)⟩),(1,encodeEnvelope 1 1 lab ⟨16,1,(0,0)⟩)]

/-- Sets of 8, the child 16, 32 and 9, in loose counting. -/
def hidden : Experiment 1 1 1 := test (bytes 8 ++ childInput ++ bytes 32 ++ bytes 9)

/-- For testing only. This projection is deliberately NOT the feedback. -/
def diagnostic (h : Hash 1 1) (c : Experiment 1 1 1) :=
  compact ((rows h c (some 3) pads8 (c.first 0)).map (fun x => (x.1,x.2.1)))

/-- Same public inputs, tags and root masks. The check at 32 only costs
budget in loose mode if 16 was accepted. The observer sees no child rows. -/
theorem charge_child :
    tag zeroHash 0 hidden.x = tag variant 0 hidden.x ∧
    tag zeroHash 1 hidden.y = tag variant 1 hidden.y ∧
    diagnostic zeroHash hidden = [(8,4),(16,4),(32,4),(9,1)] ∧
    diagnostic variant hidden = [(8,4),(16,3),(32,2),(9,3)] := by decide

/-- At a finite cap the refusal code can depend indirectly on a hidden
child decision, even on a path with no breach. This toy example limits
the simulation argument, not the root authenticity theorem. -/
theorem indirect :
    compact (received zeroHash hidden none pads8 0) = [(8,4),(9,3)] ∧
    compact (received variant hidden none pads8 0) = [(8,4),(9,3)] ∧
    compact (received zeroHash hidden (some 3) pads8 0) = [(8,4),(9,1)] ∧
    compact (received variant hidden (some 3) pads8 0) = [(8,4),(9,3)] ∧
    breach zeroHash hidden (some 3) pads8 0 1 = false ∧
    breach variant hidden (some 3) pads8 0 1 = false := by decide

/-- In this example strict counting gives the same codes for both hashes at limit 3: it charges
the set of 32 with or without a mask. This is one example, not a theorem about strict counting. -/
theorem strict_same :
    let c : Experiment 1 1 1 := {hidden with strict := true}
    compact (received zeroHash c (some 3) pads8 0) = [(8,4),(9,1)] ∧
    compact (received variant c (some 3) pads8 0) = [(8,4),(9,1)] := by decide

/-- Root masks under which the sets `bytes 9` and `bytes 10` fail their tags. -/
def wide : List (Pad 1) := [0, 1, 1, 0, 0, 0, 0, 0]

/-- `hidden` followed by a set of 10. -/
def after : Experiment 1 1 1 := test (bytes 8 ++ childInput ++ bytes 32 ++ bytes 9 ++ bytes 10)

/-- Loose counting with limit 4: the code at 10 depends on the child decision. For `zeroHash`
it is `limit`, unlike the run without a limit, and that receiver has stopped; for `variant` it
is the code of the run without a limit. Strict counting gives the same codes for both. -/
theorem after_stop :
    let c : Experiment 1 1 1 := {after with strict := true}
    compact (received zeroHash after (some 4) wide 0) = [(8,4),(9,3),(10,1)] ∧
    compact (received variant after (some 4) wide 0) = [(8,4),(9,3),(10,3)] ∧
    compact (received zeroHash after none wide 0) = [(8,4),(9,3),(10,3)] ∧
    compact (received variant after none wide 0) = [(8,4),(9,3),(10,3)] ∧
    compact (received zeroHash c (some 4) wide 0) = [(8,4),(9,3),(10,1)] ∧
    compact (received variant c (some 4) wide 0) = [(8,4),(9,3),(10,1)] := by decide

end Examples
end Retry.RootFeedback
