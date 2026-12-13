import TripleBound

set_option autoImplicit false

/-! # Eight root sendings with seven points of adaptation

The count of `breachAt` over one secret hash key and eight root masks drawn independently and
uniformly (`countBad`), against a schedule fixed before the draw.

* Model. `Schedule`: a label, a counting mode, a starting counter, an order of names, Alice's
  value for each name and a strategy. Stage `n` (zero based) releases the tag of the name at
  position `n` of the order if it is a root seen for the first time (`visible`), and appends any
  list of envelopes chosen from the tags released so far, the input so far and every earlier
  report, newest first (`advance`, `path`). Reports cover the roots 8 to 15 only, with refusal
  reasons, accepted material and confirmation frames, computed from an empty buffer at the limit
  of the run (`actualAt`). A repeated name releases nothing, never a second tag for another
  value; a slot with a name outside 8 to 15, such as 0, is an extra boundary (`idle`). The order,
  the values and the strategy are fixed before the draw; the strategy knows the values.
* Event. `wrong`: a root accepts anything on the input made before the release of its tag, or
  anything other than exactly Alice's result (material and confirmation frame) on the whole
  input; a root absent from the order counts any acceptance. `breachAt`: some root is wrong.
  `eight_event` states it for the order 8 to 15 without a simulator. No child decision counts.
* Simulation without a limit. `model`, `simulatedAt`: the reports and the input computed from
  the released tags alone. `no_lookahead`: a tag not yet released changes nothing of the
  simulated run, its memory included. `chargeAt`: per root, an early complete set that passes,
  or else a later changed value that passes; a rejected early set spends the mask, so one root
  is never charged for both. `single`, `coupled`: with no charge the real run without a limit is
  the simulated one. `account`: the event indicator is at most the sum of the eight charges.
* Limits. `at_limit`, `limit_safe` (through `Boundaries.many_name`): the acceptances at a limit
  are a prefix of those without one, so every fixed limit is bounded by the same charges.
  `all_prefixes`: no event without a limit is equivalent to safety at every fixed limit, every
  boundary and every prefix of the input, for one strategy whose runs each adapt to their own
  reports; the limit stays fixed within a run.
* Probability. `leave_one`: for each key the masks of the other roots are replaced by their
  tags (a change of variables), absent roots included, whose tags are never released. `cost`
  applies `ThreeRoots.one_target` to one root; no uniformity of the key after an observation is
  assumed. `all_roots`: `2^t · countBad ≤ 8 · total` for any exactly XOR-universal family.
  `pilot3_schedule`, `pilot3_eight`, `pilot3_61`: `8 / 2^64 = 2^-61` for `IC-PILOT-3` at every
  fixed limit, counting mode and starting counter. The bound is a sum and is not shown to be
  tight.
* Consistency. `three_paths`, `three_event`, `three_count`: the experiment of `TripleBound` is
  the order 8, 9, 10 of this one, with equal counts.
* Flights. `flights`, `segment`, `pilot3_network`: a network strategy sees the views of the
  released flights and the reports, may pass frames of any released sending at any later stage
  (`late_eight`), and its moves on unreleased sendings are dropped (`dropped`). The packets, tag
  masks and read routes of every flight are fixed before the draw. `pause_feedback`: an extra
  boundary between two sendings.

Not claimed: values or an order chosen after a report; a limit that changes within a run; child
decisions, child names and their authenticity; secrecy; availability; delivery of confirmations
to Alice; restarts and stored state; a whole session.
-/

namespace Retry.Octet
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Retry.PairLimit Retry.RootFeedback
open Retry.Boundaries Retry.ThreeRoots Counting
open WC (mass words tag)

variable {d w m : Nat} {K : Type}

/-- A fixed order of root names. Stage n (zero based) sees the tags released
through n, its past inputs, and earlier cumulative reports, newest first.
The very first call has no report. Names and values are fixed before the draw. -/
structure Schedule (d w m : Nat) where
  label : Bytes
  strict : Bool
  checks : Nat
  order : List Nat
  value : Nat → Raw d w
  send : Nat → (Nat → Option (Pad w)) → Inputs → List (Report d w) → Inputs

variable (B : Schedule d w m) (H : Hash d w) (ps ts : List (Pad w))

/-- Adapter for the single-input lemmas. No callback of this adapter is run. -/
def base : ThreeRoots.Plan d w m :=
  ⟨B.label,B.strict,B.checks,B.value 8,B.value 9,B.value 10,
    fun _ => [],fun _ _ _ => [],fun _ _ _ _ _ => []⟩

/-- The tags released before stage `n`. The tag of a root `i` from 8 to 15 is visible once the
first occurrence of `i` in the order is below `n`; otherwise, and for any other name, the answer
is `none`. A name absent from the order is never released within the experiment. -/
def visible (n i : Nat) : Option (Pad w) :=
  if 8 ≤ i ∧ i < 16 ∧ B.order.idxOf i < n then ts[i-8]? else none

/-- The memory of a run: the root reports so far, newest first, and the input so far. -/
abbrev Memory (d w : Nat) := List (Report d w) × Inputs

/-- Stage `n`. The report `r` on the input so far joins the history, except at stage 0, which has
no report. The strategy appends envelopes chosen from the tags released through stage `n`, the
input so far and the whole history. -/
def advance (n : Nat) (z : Memory d w) (r : Report d w) : Memory d w :=
  let history := if n = 0 then [] else r :: z.1
  (history,z.2 ++ B.send n (visible B ts (n+1)) z.2 history)

/-- The memory after `n` stages when the report at each boundary is `see n xs`, `xs` being the
input so far. -/
def path (see : Nat → Inputs → Report d w) : Nat → Memory d w
  | 0 => ([],[])
  | n+1 =>
    let z := path see n
    advance B ts n z (see n z.2)

/-- The real input after `n` stages: every report is the receiver's root report at the limit
`cap`, computed on the input so far from the start state. -/
def actualAt (cap : Option Nat) (n : Nat) :=
  (path B ts (fun _ xs => report (readAt H (base B) cap ps xs)) n).2

/-- The real acceptances under the name `i` on the real input after `n` stages, at the limit
`cap`. -/
def observed (cap : Option Nat) (n i : Nat) :=
  checkpoint H (base B) cap ps (actualAt B H ps ts cap n) i

/-- For an absent name the early horizon is the whole experiment. -/
def wrong (cap : Option Nat) (i : Nat) :=
  !(observed B H ps ts cap (B.order.idxOf i) i).isEmpty ||
    mismatch i (B.value i) (observed B H ps ts cap B.order.length i)

/-- The event: some root from 8 to 15 is `wrong`. -/
def breachAt (cap : Option Nat) :=
  (List.range 8).any fun j => wrong B H ps ts cap (8+j)

/-- The simulated acceptances under `i` at the boundary before stage `n`: Alice's result when the
tag of `i` is released and the first complete set under `i` is her value with that tag, nothing
otherwise. -/
def modelAnswer (n : Nat) (xs : Inputs) (i : Nat) : Answers d w :=
  match visible B ts n i with
  | none => []
  | some u => authentic (base B) i (B.value i) u xs

/-- The simulated root report on `xs`, computed from the released tags and the complete sets of
`xs` alone, every root deciding as `modelAnswer` says. -/
def model (n : Nat) (xs : Inputs) :=
  showRoots (fun _ => true) (modelAnswer B ts n xs) (sets d w m B.label xs)

/-- The simulated input after `n` stages: each report is `model` instead of the receiver's. -/
def simulatedAt (n : Nat) := (path B ts (model B ts) n).2

/-- The charge of the root `8+j` with its mask, on the simulated input: a complete set before the
release of its tag that passes, whatever its value; or, if there is none, a first complete set on
the whole simulated input with a changed value that passes (`ThreeRoots.danger`). -/
def chargeAt (j : Nat) :=
  let i := 8+j
  danger H (ps[j]?.getD 0) (B.value i)
    (found (base B) (simulatedAt B ts (B.order.idxOf i)) i)
    (found (base B) (simulatedAt B ts B.order.length) i)

/-- The tags of a list of masks for the values `X 0`, `X 1` and so on. -/
def encode (X : Nat → Raw d w) : List (Pad w) → List (Pad w)
  | [] => []
  | a::rest => tag H a (X 0) :: encode (fun i => X (i+1)) rest

/-- The honest tags of the eight masks under 8 to 15. A root absent from the order gets a tag too;
it serves the count only and is never released. -/
def tags := encode H (fun j => B.value (8+j)) ps

/-- The number of draws of a key from `ks` and eight masks on which the event holds at the limit
`cap`. -/
def countBad (cap : Option Nat) (ks : List K) (h : K → Hash d w) :=
  mass ks fun k => padMass (8*w) 8 fun pads =>
    flag (breachAt B (h k) pads (tags B (h k) pads) cap)

/-- Stage `n` as a step of `Boundaries.follow`; the state is the report history. -/
def step (n : Nat) : Step d w (List (Report d w)) :=
  fun hist xs rs =>
    let history := if n = 0 then [] else report rs :: hist
    (history,B.send n (visible B ts (n+1)) xs history)

section Examples

/-- A toy schedule: one-byte values all zero, strict counting from 0, and the input of each stage
fixed in advance. -/
def simple (order : List Nat) (f : Nat → Inputs) : Schedule 1 1 1 :=
  ⟨lab,true,0,order,fun _ => 0, fun n _ _ _ => f n⟩

/-- The order 8, 9 and so on to 15. -/
def up := [8,9,10,11,12,13,14,15]
/-- The honest frames of 8 to 15, one root per stage. -/
def honest8 := simple up (fun n => bytes (8+n))
/-- The honest frames of 15 at stage 6, before the release of its tag at stage 7. -/
def premature := simple up (fun n => if n = 6 then bytes 15 else [])
/-- The order 15 down to 8, with the honest frames in that order. -/
def reversed := simple up.reverse (fun n => bytes (15-n))

/-- The tag of 15 is released at stage 7 in the order 8 to 15 and at stage 0 in the reversed
order. -/
theorem visibility_check : visible honest8 zeros 7 15 = none ∧
    visible honest8 zeros 8 15 = some 0 ∧
    visible reversed zeros 1 15 = some 0 ∧ visible reversed zeros 1 8 = none := by decide
/-- Alice's own frames of 15 before its release are an event without a limit; at the limit 0
nothing is accepted. -/
theorem cutoff_check : breachAt premature zeroHash zeros zeros none = true ∧
    breachAt premature zeroHash zeros zeros (some 0) = false := by decide
/-- Any acceptance under a root absent from the order is an event. -/
theorem absent_check :
    breachAt (simple [8,9] (fun _ => bytes 15)) zeroHash zeros zeros none = true := by decide

end Examples

/-- The real run is a run of `Boundaries.follow` with the steps `step`, followed by any further
steps. -/
theorem follow_path (cap : Option Nat) (n : Nat)
    (fs : List (Step d w (List (Report d w)))) :
    let z := path B ts (fun _ xs => report (readAt H (base B) cap ps xs)) n
    follow H B.strict m B.label (startState (base B) ps) cap
      (((List.range n).map (step B ts)) ++ fs) [] [] =
    follow H B.strict m B.label (startState (base B) ps) cap fs z.1 z.2 := by
  induction n generalizing fs with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.append_assoc,ih]
    rfl

/-- The real input after `n` stages is that of `Boundaries.follow`. -/
theorem as_follow (cap : Option Nat) (n : Nat) :
    actualAt B H ps ts cap n = follow H B.strict m B.label (startState (base B) ps) cap
      ((List.range n).map (step B ts)) [] [] := by
  have e := follow_path B H ps ts cap n []
  rw [List.append_nil] at e
  exact e.symm

/-- At every boundary the real acceptances under `i` at a limit are a prefix of those without a
limit. Each run adapts to its own reports (`Boundaries.many_name`). -/
theorem at_limit (cap : Option Nat) (n i : Nat) :
    observed B H ps ts cap n i <+: observed B H ps ts none n i := by
  unfold observed
  rw [as_follow,as_follow]
  exact many_name H B.strict (PairLimit.top cap) m B.label (startState (base B) ps)
    ((List.range n).map (step B ts)) [] [] i

/-- A root that is not `wrong` without a limit is not `wrong` at any limit. -/
theorem limit_safe (cap : Option Nat) (i : Nat)
    (ok : wrong B H ps ts none i = false) : wrong B H ps ts cap i = false := by
  simp [wrong] at ok ⊢
  exact ⟨nil_back (at_limit B H ps ts cap _ i) ok.1,
    mismatch_back _ _ (at_limit B H ps ts cap _ i) ok.2⟩

/-- The simulated input only grows from stage to stage. -/
theorem grows {a b : Nat} (ab : a ≤ b) :
    simulatedAt B ts a <+: simulatedAt B ts b := by
  induction b with
  | zero => have e : a = 0 := by omega
            subst a; exact List.prefix_refl _
  | succ b ih =>
    by_cases eq : a = b+1
    · rw [eq]; exact List.prefix_refl _
    apply (ih (by omega)).trans
    unfold simulatedAt
    simp only [path,advance]
    exact List.prefix_append _ _

/-- Changing the tag of `8+j` changes no visible tag before its release. -/
theorem hidden_tag (j n : Nat) (h : n ≤ B.order.idxOf (8+j)) (u : Pad w) :
    visible B (ts.set j u) n = visible B ts n := by
  funext i
  unfold visible
  split
  next hi =>
    have ne : j ≠ i-8 := by
      intro e
      have eq : i = 8+j := by omega
      rw [eq] at hi
      omega
    exact List.getElem?_set_ne ne
  next => rfl

/-- Until the release of `8+j` the simulated run, its report history included, does not depend on
the tag of `8+j`. -/
theorem no_lookahead (j n : Nat) (h : n ≤ B.order.idxOf (8+j)) (u : Pad w) :
    path B (ts.set j u) (model B (ts.set j u)) n = path B ts (model B ts) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [path,ih (by omega)]
    have e : modelAnswer B (ts.set j u) n = modelAnswer B ts n := by
      funext xs i
      unfold modelAnswer
      rw [hidden_tag B ts j n (by omega) u]
    simp only [advance,model,e,hidden_tag B ts j _ h u]

/-- The `j`-th tag is the tag of the `j`-th mask. -/
theorem encoded_at (X : Nat → Raw d w) (j : Nat) (a : Pad w) (pa : ps[j]? = some a) :
    (encode H X ps)[j]? = some (tag H a (X j)) := by
  induction ps generalizing X j with
  | nil => simp at pa
  | cons b ps ih =>
    cases j with
    | zero => simp at pa; subst a; rfl
    | succ j => exact ih (fun l => X (l+1)) j (by simpa using pa)

/-- Without the charge of `8+j`: no acceptance under it on the simulated input before its release,
no mismatch on the whole simulated input, and at every boundary its acceptances without a limit
are the simulated ones. -/
theorem single (len : ps.length = 8) (j : Nat) (hj : j < 8)
    (ok : chargeAt B H ps (tags B H ps) j = false) :
    let i := 8+j
    let t := tags B H ps
    let atN := fun n => checkpoint H (base B) none ps (simulatedAt B t n) i
    atN (B.order.idxOf i) = [] ∧
    mismatch i (B.value i) (atN B.order.length) = false ∧
    ∀ n, n ≤ B.order.length →
      atN n = modelAnswer B t n (simulatedAt B t n) i := by
  intro i t atN
  have lt : j < ps.length := by omega
  have pa := List.getElem?_eq_getElem lt
  have pt : t[j]? = some (tag H ps[j] (B.value i)) :=
    encoded_at H ps (fun k => B.value (8+k)) j _ pa
  unfold chargeAt at ok
  rw [pa] at ok
  obtain ⟨early,cleanEnd⟩ := distinct_cases H (base B) ps len i j rfl hj _ pa
    (B.value i) (grows B t List.idxOf_le_length) ok
  refine ⟨early,?_,?_⟩
  · unfold atN
    rw [root_eq H (base B) ps len i j rfl hj _ pa]
    exact safe_mismatch H i _ _ _ cleanEnd
  · intro n hn
    have lo : 8 ≤ i := by unfold i; omega
    have hi : i < 16 := by unfold i; omega
    unfold modelAnswer visible
    by_cases shown : B.order.idxOf i < n
    · rw [ite_eq_left ⟨lo,hi,shown⟩,show i-8 = j by unfold i; omega,pt]
      exact exact_prior H (base B) ps len i j rfl hj _ pa (B.value i) (grows B t hn) cleanEnd
    · rw [ite_eq_right (fun h => shown h.2.2)]
      exact before_empty H (base B) ps len (grows B t (Nat.le_of_not_gt shown)) i lo hi early


/-- Without any charge the real run without a limit equals the simulated run at every boundary. -/
theorem coupled (len : ps.length = 8)
    (ok : ∀ j, j < 8 → chargeAt B H ps (tags B H ps) j = false)
    (n : Nat) (hn : n ≤ B.order.length) :
    actualAt B H ps (tags B H ps) none n = simulatedAt B (tags B H ps) n := by
  let t := tags B H ps
  suffices e : path B t (fun _ xs => report (readAt H (base B) none ps xs)) n =
      path B t (model B t) n from congrArg Prod.snd e
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : report (readAt H (base B) none ps (simulatedAt B t n)) =
        model B t n (simulatedAt B t n) := by
      apply rebuild H (base B) ps len
      intro i lo hi
      let j := i-8
      have hj : j < 8 := by unfold j; omega
      rw [show i = 8+j by unfold j; omega]
      exact ((single B H ps len j hj (ok j hj)).2.2 n (by omega)).symm
    unfold simulatedAt at e
    simp only [path,ih (by omega),e]

/-- Without any charge there is no event, at any limit. -/
theorem no_breach (len : ps.length = 8)
    (ok : ∀ j, j < 8 → chargeAt B H ps (tags B H ps) j = false) (cap : Option Nat) :
    breachAt B H ps (tags B H ps) cap = false := by
  apply List.any_eq_false.mpr
  intro j mem
  have hj := List.mem_range.mp mem
  have z := single B H ps len j hj (ok j hj)
  dsimp only at z
  have e : wrong B H ps (tags B H ps) none (8+j) = false := by
    unfold wrong observed
    rw [coupled B H ps len ok _ List.idxOf_le_length,coupled B H ps len ok _ (Nat.le_refl _),
      z.1,z.2.1]
    rfl
  rw [limit_safe B H ps (tags B H ps) cap _ e]
  decide

/-- At every draw the event indicator is at most the sum of the eight charges. -/
theorem account (len : ps.length = 8) (cap : Option Nat) :
    flag (breachAt B H ps (tags B H ps) cap) ≤
      mass (List.range 8) (fun j => flag (chargeAt B H ps (tags B H ps) j)) := by
  by_cases ok : ∀ j, j < 8 → chargeAt B H ps (tags B H ps) j = false
  · rw [no_breach B H ps len ok cap]
    exact Nat.zero_le _
  · have hit : ∃ j, j < 8 ∧ chargeAt B H ps (tags B H ps) j = true := by
      apply Classical.byContradiction
      intro h
      apply ok
      intro j hj
      cases e : chargeAt B H ps (tags B H ps) j with
      | true => exact False.elim (h ⟨j,hj,e⟩)
      | false => rfl
    obtain ⟨j,hj,yes⟩ := hit
    have ub : flag (breachAt B H ps (tags B H ps) cap) ≤ 1 := by unfold flag; split <;> omega
    apply Nat.le_trans ub
    exact mass_witness _ _ j (List.mem_range.mpr hj) (by rw [yes]; rfl)

/-- For a fixed hash, replacing every mask by its tag is a change of variables in the sum over
masks. -/
theorem mask_shift (X : Nat → Raw d w) (n : Nat) (F : List (Pad w) → Nat) :
    padMass (8*w) n (fun pads => F (encode H X pads)) = padMass (8*w) n F := by
  induction n generalizing X F with
  | zero => rfl
  | succ n ih =>
    rw [padMass,padMass]
    simp only [encode]
    have e := fun a : Pad w => ih (fun i => X (i+1)) (fun us => F (tag H a (X 0)::us))
    rw [mass_congr _ e]
    exact xor_mass (H (X 0)) (fun u => padMass (8*w) n (fun us => F (u::us)))

/-- Replace all masks other than j by their tags, keeping the target mask
inside the key average. The hypothesis applies to any frozen other tags. -/
theorem leave_one (ks : List K) (h : K → Hash d w) (X : Nat → Raw d w)
    (n j : Nat) (lt : j < n) (F : K → Pad w → List (Pad w) → Nat)
    (one : ∀ us : List (Pad w), 2^(8*w) * mass ks (fun k =>
        mass (words (8*w)) (fun a => F k a (us.set j (tag (h k) a (X j))))) ≤
        ks.length * 2^(8*w)) :
    2^(8*w) * mass ks (fun k => padMass (8*w) n (fun pads =>
      F k (pads[j]?.getD 0) (encode (h k) X pads))) ≤ ks.length * (2^(8*w))^n := by
  induction n generalizing j X F with
  | zero => omega
  | succ n ih =>
    simp only [padMass]
    cases j with
    | zero =>
      let G := fun (us : List (Pad w)) k (a : Pad w) => F k a (tag (h k) a (X 0) :: us)
      have shift : ∀ k, mass (words (8*w)) (fun a => padMass (8*w) n (fun pads =>
          F k a (encode (h k) X (a::pads)))) =
          padMass (8*w) n (fun us => mass (words (8*w)) (G us k)) := by
        intro k
        rw [pad_swap]
        apply mass_congr
        intro a
        exact mask_shift (h k) (fun i => X (i+1)) n (fun us => G us k a)
      simp only [List.getElem?_cons_zero,Option.getD_some]
      rw [mass_congr ks shift,← pad_swap,← pad_scale]
      have e := pad_mono (8*w) n
        (fun us => 2^(8*w) * mass ks (fun k => mass (words (8*w)) (G us k)))
        (fun _ => ks.length * 2^(8*w)) (fun us _ => one (0::us))
      rw [pad_const,Nat.mul_left_comm,← Nat.pow_succ] at e
      exact e
    | succ j =>
      let G := fun k u => padMass (8*w) n (fun pads =>
        F k (pads[j]?.getD 0) (u::encode (h k) (fun i => X (i+1)) pads))
      have shift : ∀ k, mass (words (8*w)) (fun a => padMass (8*w) n (fun pads =>
          F k ((a::pads)[j+1]?.getD 0) (encode (h k) X (a::pads)))) =
          mass (words (8*w)) (G k) := fun k => xor_mass (h k (X 0)) (G k)
      rw [mass_congr ks shift,mass_swap ks _ G,← mass_scale_left]
      have aux : ∀ u, 2^(8*w) * mass ks (fun k => G k u) ≤ ks.length * (2^(8*w))^n := by
        intro u
        apply ih (fun i => X (i+1)) j (by omega) (fun k a us => F k a (u::us))
        intro us
        exact one (u::us)
      have e := mass_mono (words (8*w)) aux
      rw [mass_const,WC.words_length,Nat.mul_left_comm,← Nat.pow_succ'] at e
      exact e

variable {keys : List K} {share : Nat} {hash : K → Hash d w}
  (xu : AuthRound.ExactXU keys hash share)

include xu in
/-- Each root costs at most one term `1 / 2^t` for an exactly XOR-universal family: a blind guess
when its set came before its tag, a forgery otherwise (`ThreeRoots.one_target`). -/
theorem cost (j : Nat) (hj : j < 8) :
    2^(8*w) * mass keys (fun k => padMass (8*w) 8 (fun pads =>
      flag (chargeAt B (hash k) pads (tags B (hash k) pads) j))) ≤
      RootPair.total w keys.length := by
  let i := 8+j
  let scanAt := fun (us : List (Pad w)) n => found (base B) (simulatedAt B us n) i
  let F := fun k (a : Pad w) us => flag (danger (hash k) a (B.value i)
    (scanAt us (B.order.idxOf i)) (scanAt us B.order.length))
  apply leave_one keys hash (fun l => B.value (8+l)) 8 j hj F
  intro us
  have e : ∀ u, scanAt (us.set j u) (B.order.idxOf i) = scanAt us (B.order.idxOf i) := by
    intro u
    unfold scanAt simulatedAt
    rw [no_lookahead B us j _ (Nat.le_refl _) u]
  simp only [F,e]
  exact one_target xu (B.value i) (scanAt us (B.order.idxOf i))
    (fun u => scanAt (us.set j u) B.order.length)

include xu in
/-- For an exactly XOR-universal family, every schedule and every fixed limit:
`2^t · countBad ≤ 8 · total`. -/
theorem all_roots (cap : Option Nat) :
    2^(8*w) * countBad B cap keys hash ≤ 8 * RootPair.total w keys.length := by
  let C := fun k pads j => flag (chargeAt B (hash k) pads (tags B (hash k) pads) j)
  have book : countBad B cap keys hash ≤ mass keys (fun k => padMass (8*w) 8 fun pads =>
      mass (List.range 8) (C k pads)) := by
    apply mass_mono
    intro k
    apply pad_mono
    intro pads len
    exact account B (hash k) pads len cap
  simp only [pad_swap] at book
  rw [mass_swap keys _ (fun k j => padMass (8*w) 8 (fun pads => C k pads j))] at book
  apply Nat.le_trans (Nat.mul_le_mul_left _ book)
  rw [← mass_scale_left]
  have ub : ∀ j ∈ List.range 8, 2^(8*w) * mass keys (fun k =>
      padMass (8*w) 8 fun pads => C k pads j) ≤ RootPair.total w keys.length :=
    fun j mem => cost B xu j (List.mem_range.mp mem)
  have e := Ticket.mass_mono_mem _ ub
  rw [mass_const,List.length_range] at e
  exact e

/-- `IC-PILOT-3`: at most `8 / 2^64` for every schedule and every fixed limit, counting mode and
starting counter. -/
theorem pilot3_schedule (Q : Schedule 1024 8 2) (cap : Option Nat) :
    2^64 * countBad Q cap (byteKeys 1064) pilot3Hash ≤
      8 * RootPair.total 8 (byteKeys 1064).length :=
  all_roots Q pilot3_xu cap

/-- The schedule with the order 8 to 15. -/
def eight (label : Bytes) (strict : Bool) (c : Nat) (X : Nat → Raw d w)
    (A : Nat → (Nat → Option (Pad w)) → Inputs → List (Report d w) → Inputs) :
    Schedule d w m := ⟨label,strict,c,up,X,A⟩

/-- Eight root sendings in the order 8 to 15 with seven points of adaptation: at most `8 / 2^64`
in `IC-PILOT-3` at every fixed limit. -/
theorem pilot3_eight (label : Bytes) (strict : Bool) (c : Nat) (X : Nat → Raw 1024 8)
    (A : Nat → (Nat → Option (Pad 8)) → Inputs → List (Report 1024 8) → Inputs)
    (cap : Option Nat) :
    2^64 * countBad (eight (m := 2) label strict c X A) cap (byteKeys 1064) pilot3Hash ≤
      8 * RootPair.total 8 (byteKeys 1064).length :=
  pilot3_schedule _ cap

section Triple

variable (P : ThreeRoots.Plan d w m)

/-- Embed the earlier three-send experiment; the second report is first
in the history at the third call. -/
def liftThree : Schedule d w m :=
  ⟨P.label,P.strict,P.checks,[8,9,10],
   fun i => if i = 8 then P.x else if i = 9 then P.y else P.z,
   fun n u _ rs => match n with
     | 0 => P.first ((u 8).getD 0)
     | 1 => P.second ((u 8).getD 0) (rs[0]?.getD []) ((u 9).getD 0)
     | _ => P.third ((u 8).getD 0) (rs[1]?.getD []) ((u 9).getD 0)
         (rs[0]?.getD []) ((u 10).getD 0)⟩

variable (cap : Option Nat) (u v t : Pad w) (tail : List (Pad w))

/-- The three inputs of the embedded experiment are those of `TripleBound`. -/
theorem three_paths :
    actualAt (liftThree P) H ps (u::v::t::tail) cap 1 = P.first u ∧
    actualAt (liftThree P) H ps (u::v::t::tail) cap 2 = two H P cap ps u v ∧
    actualAt (liftThree P) H ps (u::v::t::tail) cap 3 = three H P cap ps u v t :=
  ⟨rfl,rfl,rfl⟩

/-- The eight disjuncts rearranged into the order of `ThreeRoots.fault`. -/
theorem reorder (f : Nat → Bool) (a b c x y : Bool) (g : Nat → Bool)
    (p : f 8 = a) (q : f 9 = (x || b)) (r : f 10 = (y || c))
    (rest : ∀ i, 11 ≤ i → f i = g i) :
    ((List.range 8).any fun j => f (8+j)) =
      (a || b || c || x || y || (List.range 5).any (fun j => g (11+j))) := by
  change (f 8 || (f 9 || (f 10 || (f 11 || (f 12 || (f 13 || (f 14 || (f 15 || false)))))))) =
    (a || b || c || x || y ||
    (g 11 || (g 12 || (g 13 || (g 14 || (g 15 || false))))))
  rw [p,q,r,rest 11 (by decide),rest 12 (by decide),rest 13 (by decide),
    rest 14 (by decide),rest 15 (by decide)]
  simp only [Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

/-- On the embedded experiment the event is `ThreeRoots.fault`. -/
theorem three_event :
    breachAt (liftThree P) H ps (u::v::t::tail) cap = fault H P cap ps u v t := by
  let O := checkpoint H P cap ps (three H P cap ps u v t)
  let U := wrong (liftThree P) H ps (u::v::t::tail) cap
  have p : U 8 = mismatch 8 P.x (O 8) := rfl
  have q : U 9 = (!(checkpoint H P cap ps (P.first u) 9).isEmpty ||
      mismatch 9 P.y (O 9)) := rfl
  have r : U 10 = (!(checkpoint H P cap ps (two H P cap ps u v) 10).isEmpty ||
      mismatch 10 P.z (O 10)) := rfl
  have rest (i : Nat) (hi : 11 ≤ i) : U i = !(O i).isEmpty := by
    have absent : i ∉ (liftThree P).order := by
      change i ∉ [8,9,10]
      simp; omega
    unfold U wrong
    rw [List.idxOf_eq_length absent]
    change (!(O i).isEmpty || mismatch i _ (O i)) = _
    cases O i <;> simp [mismatch]
  exact reorder U (mismatch 8 P.x (O 8)) (mismatch 9 P.y (O 9)) (mismatch 10 P.z (O 10))
    (!(checkpoint H P cap ps (P.first u) 9).isEmpty)
    (!(checkpoint H P cap ps (two H P cap ps u v) 10).isEmpty)
    (fun i => !(O i).isEmpty) p q r rest

/-- The counts are equal for every family of hashes: the experiment of `TripleBound` is a case of
this one. -/
theorem three_count (ks : List K) (h : K → Hash d w) :
    countBad (liftThree P) cap ks h = triples P cap ks h := by
  apply mass_congr
  intro k
  apply mass_congr
  intro a
  apply mass_congr
  intro b
  apply mass_congr
  intro c
  apply Nat.le_antisymm
  · apply pad_mono
    intro ls _
    exact Nat.le_of_eq (congrArg flag (three_event (h k) (a::b::c::ls) P cap
      (tag (h k) a P.x) (tag (h k) b P.y) (tag (h k) c P.z)
      (encode (h k) (fun i => (liftThree P).value (8+(i+3))) ls)))
  · apply pad_mono
    intro ls _
    exact Nat.le_of_eq (congrArg flag (three_event (h k) (a::b::c::ls) P cap
      (tag (h k) a P.x) (tag (h k) b P.y) (tag (h k) c P.z)
      (encode (h k) (fun i => (liftThree P).value (8+(i+3))) ls))).symm

end Triple

section Flights

/-- A network strategy: at stage `n` it sees the views of the released flights and the report
history and chooses moves, each with the name of the sending it applies to. -/
abbrev Network (d w m : Nat) :=
  Nat → (Nat → Option (View d w m)) → List (Report d w) → List (Nat × Move d w)

variable (label : Bytes) (strict : Bool) (c : Nat) (order : List Nat)
  (D : Nat → DataFlight d w m) (A : Network d w m)

/-- A mixed list may refer to any earlier sending. Ignore moves whose
source has not been released. -/
def deliver (F : Nat → Option (Flight d w m)) (moves : List (Nat × Move d w)) : Inputs :=
  moves.filterMap fun p => (F p.1).bind fun f => realize label p.1 f p.2

/-- The callback sees views only. A pass can forward an unread frame. -/
def flights : Schedule d w m :=
  ⟨label,strict,c,order,fun i => Multipath.combine (D i).packets,
   fun n u _ history =>
     let F := fun i => (u i).map (asFlight (D i))
     deliver label F (A n (fun i => (F i).map viewOf) history)⟩

/-- The flights released before stage `n`, as `Attempt.flightOf` makes them from the masks. -/
def original (n i : Nat) : Option (Flight d w m) :=
  if 8 ≤ i ∧ i < 16 ∧ order.idxOf i < n then
    ps[i-8]?.map fun a => flightOf (fun _ : Unit => H) () a (D i).taps (D i).packets (D i).masks
  else none

/-- Each stage of `flights` is the moves of the strategy applied to the flights of
`Attempt.flightOf`; the strategy sees their views only. -/
theorem segment (n : Nat) (xs : Inputs) (history : List (Report d w)) :
    let Q := flights label strict c order D A
    let F := original H ps order D (n+1)
    Q.send n (visible Q (tags Q H ps) (n+1)) xs history =
      deliver label F (A n (fun i => (F i).map viewOf) history) := by
  intro Q F
  let G := fun i => (visible Q (tags Q H ps) (n+1) i).map (asFlight (D i))
  have e (i : Nat) :
      (G i).map viewOf = (F i).map viewOf ∧
      ∀ mv, ((G i).bind fun f => realize label i f mv) =
        ((F i).bind fun f => realize label i f mv) := by
    unfold G F visible original
    change ((if 8 ≤ i ∧ i < 16 ∧ order.idxOf i < n+1 then
        (tags Q H ps)[i-8]? else none).map (asFlight (D i))).map viewOf = _ ∧ _
    by_cases hi : 8 ≤ i ∧ i < 16 ∧ order.idxOf i < n+1
    · have hi' : 8 ≤ i ∧ i < 16 ∧ Q.order.idxOf i < n+1 := hi
      rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi']
      cases pa : ps[i-8]? with
      | none =>
        have absent (X : Nat → Raw d w) (pads : List (Pad w)) (j : Nat)
            (h : pads[j]? = none) : (encode H X pads)[j]? = none := by
          induction pads generalizing j X with
          | nil => simp [encode]
          | cons a ls ih =>
            cases j with
            | zero => simp at h
            | succ j => exact ih (fun l => X (l+1)) j (by simpa using h)
        unfold tags
        rw [absent _ _ _ pa]
        exact ⟨rfl,fun _ => rfl⟩
      | some a =>
        have pt : (tags Q H ps)[i-8]? = some (tag H a (Q.value i)) := by
          unfold tags
          rw [encoded_at H ps _ _ _ pa,show 8+(i-8) = i by omega]
        rw [pt]
        exact ⟨rfl,fun mv => by cases mv <;> rfl⟩
    · have hi' : ¬(8 ≤ i ∧ i < 16 ∧ Q.order.idxOf i < n+1) := hi
      rw [ite_eq_right hi,ite_eq_right hi,ite_eq_right hi']
      exact ⟨rfl,fun _ => rfl⟩
  change deliver label G (A n (fun i => (G i).map viewOf) history) = _
  have v := funext (fun i => (e i).1)
  rw [v]
  have moves : (fun p : Nat × Move d w => (G p.1).bind fun f => realize label p.1 f p.2) =
      (fun p => (F p.1).bind fun f => realize label p.1 f p.2) :=
    funext fun p => (e p.1).2 p.2
  unfold deliver
  rw [moves]

/-- The bound `8 / 2^64` for network strategies over flights. -/
theorem pilot3_network (data : Nat → DataFlight 1024 8 2) (network : Network 1024 8 2)
    (cap : Option Nat) :
    2^64 * countBad (flights label strict c order data network) cap (byteKeys 1064) pilot3Hash ≤
      8 * RootPair.total 8 (byteKeys 1064).length :=
  pilot3_schedule _ cap

end Flights

/-- Safety simultaneously over all limits of this same strategy, every
report horizon and every prefix of the input up to that horizon. -/
def SafeEverywhere : Prop :=
  ∀ (cap : Option Nat) (n : Nat), n ≤ B.order.length →
    ∀ i, 8 ≤ i → i < 16 → ∀ xs, xs <+: actualAt B H ps ts cap n →
      let got := checkpoint H (base B) cap ps xs i
      got = [] ∨ (B.order.idxOf i < n ∧ got = [legitimate i (B.value i)])

/-- The real input only grows from stage to stage. -/
theorem actual_grows (cap : Option Nat) {a b : Nat} (ab : a ≤ b) :
    actualAt B H ps ts cap a <+: actualAt B H ps ts cap b := by
  induction b with
  | zero => have e : a = 0 := by omega
            subst a; exact List.prefix_refl _
  | succ b ih =>
    by_cases eq : a = b+1
    · rw [eq]; exact List.prefix_refl _
    apply (ih (by omega)).trans
    simp only [actualAt,path,advance]
    exact List.prefix_append _ _

/-- The acceptances on a prefix of the rows are a prefix. -/
theorem answers_pre (i : Nat) {xs ys : Rows d w} (pr : xs <+: ys) :
    answers i xs <+: answers i ys := by
  obtain ⟨zs,rfl⟩ := pr
  induction xs with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    obtain ⟨j,r,s⟩ := x
    exact emit_pre i j r ih

/-- The acceptances at a limit on any prefix of the real input after `n` stages are a prefix of
the acceptances without a limit after `n` stages. -/
theorem subrun (cap : Option Nat) (n i : Nat) (xs : Inputs)
    (pr : xs <+: actualAt B H ps ts cap n) :
    checkpoint H (base B) cap ps xs i <+: observed B H ps ts none n i := by
  apply List.IsPrefix.trans _ (at_limit B H ps ts cap n i)
  unfold observed
  obtain ⟨ys,eq⟩ := pr
  rw [← eq]
  exact answers_pre i (decisions_prefix (m := m) H ⟨cap,B.strict⟩
    (startState (base B) ps) B.label xs ys)

/-- No event without a limit is equivalent to `SafeEverywhere`: for the same strategy at every
fixed limit, every boundary and every prefix of the input, each root has accepted nothing or, only
after its release, exactly Alice's result. -/
theorem all_prefixes :
    breachAt B H ps ts none = false ↔ SafeEverywhere B H ps ts := by
  constructor
  · intro h cap n hn i lo hi xs pr
    have e : wrong B H ps ts none i = false := by
      have no := List.any_eq_false.mp h (i-8) (List.mem_range.mpr (by omega))
      rw [show 8+(i-8) = i by omega] at no
      exact Bool.eq_false_iff.mpr no
    simp [wrong] at e
    by_cases early : n ≤ B.order.idxOf i
    · exact .inl (nil_back (subrun B H ps ts cap _ i xs
        (pr.trans (actual_grows B H ps ts cap early))) e.1)
    · have ok := mismatch_back _ _ (subrun B H ps ts cap _ i xs
        (pr.trans (actual_grows B H ps ts cap hn))) e.2
      dsimp only
      by_cases emp : checkpoint H (base B) cap ps xs i = []
      · exact .inl emp
      · simp [mismatch,emp] at ok
        exact .inr ⟨by omega,ok⟩
  · intro h
    apply List.any_eq_false.mpr
    intro j mem
    have lt := List.mem_range.mp mem
    let i := 8+j
    have one := h none (B.order.idxOf i) List.idxOf_le_length i (by unfold i; omega)
      (by unfold i; omega) _ (List.prefix_refl _)
    have two := h none B.order.length (Nat.le_refl _) i (by unfold i; omega)
      (by unfold i; omega) _ (List.prefix_refl _)
    have early : observed B H ps ts none (B.order.idxOf i) i = [] :=
      one.resolve_right (fun x => Nat.lt_irrefl _ x.1)
    change ¬wrong B H ps ts none i = true
    unfold wrong
    rw [early]
    change observed B H ps ts none B.order.length i = [] ∨
      (_ ∧ observed B H ps ts none B.order.length i = _) at two
    rcases two with z | ⟨_,z⟩ <;> simp [z,mismatch]

/-- A slot with name 0 is an extra report boundary. Repetitions of a
root also release no new tag: idxOf uses its first occurrence only. -/
theorem idle (n : Nat) (slot : B.order[n]? = some 0) :
    visible B ts (n+1) = visible B ts n := by
  funext i
  unfold visible
  by_cases hi : 8 ≤ i ∧ i < 16
  · have ne : B.order.idxOf i ≠ n := by
      intro e
      have lt : n < B.order.length := by
        apply Nat.lt_of_not_ge
        intro h
        rw [List.getElem?_eq_none h] at slot
        contradiction
      have e' : B.order[B.order.idxOf i]? = some i := by
        have h : B.order.idxOf i < B.order.length := by omega
        rw [List.getElem?_eq_getElem h,List.getElem_idxOf h]
      rw [e,slot] at e'
      simp at e'
      omega
    simp only [show (B.order.idxOf i < n+1) = (B.order.idxOf i < n) by apply propext; omega]
  · by_cases l : 8 ≤ i
    · have ge : ¬ i < 16 := by omega
      simp [ge]
    · simp [l]

/-- The position of `8+j` in the order 8 to 15 is `j`. -/
theorem up_index (j : Nat) (hj : j < 8) : up.idxOf (8+j) = j := by
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases e with h|h|h|h|h|h|h|h <;> subst j <;> decide

/-- The event for the canonical order, stated without idxOf, scan or a simulator. -/
theorem eight_event (ord : B.order = up) (cap : Option Nat) :
    breachAt B H ps ts cap = true ↔
      ∃ j, j < 8 ∧
        (observed B H ps ts cap j (8+j) ≠ [] ∨
          (observed B H ps ts cap 8 (8+j) ≠ [] ∧
           observed B H ps ts cap 8 (8+j) ≠ [legitimate (8+j) (B.value (8+j))])) := by
  rw [breachAt,List.any_eq_true]
  constructor <;> intro h
  · obtain ⟨j,mem,bad⟩ := h
    have lt := List.mem_range.mp mem
    refine ⟨j,lt,?_⟩
    simpa [wrong,ord,up_index j lt,show up.length = 8 by rfl,mismatch] using bad
  · obtain ⟨j,lt,bad⟩ := h
    refine ⟨j,List.mem_range.mpr lt,?_⟩
    simpa [wrong,ord,up_index j lt,show up.length = 8 by rfl,mismatch] using bad

/-- `IC-PILOT-3`: the equivalence of `all_prefixes` at every draw, and the bound `8 / 2^64`
without a limit. -/
theorem uniform_pilot (Q : Schedule 1024 8 2) :
    (∀ k pads, let u := tags Q (pilot3Hash k) pads
               breachAt Q (pilot3Hash k) pads u none = false ↔
                 SafeEverywhere Q (pilot3Hash k) pads u) ∧
    2^64 * countBad Q none (byteKeys 1064) pilot3Hash ≤
      8 * RootPair.total 8 (byteKeys 1064).length :=
  ⟨fun _ _ => all_prefixes ..,pilot3_schedule _ _⟩

section Sanity

/-- The compact root report on the whole real input of a toy schedule. -/
def toyLog (Q : Schedule 1 1 1) (cap : Option Nat) :=
  compact (report (readAt zeroHash (base Q) cap zeros
    (actualAt Q zeroHash zeros (tags Q zeroHash zeros) cap Q.order.length)))

/-- After each report the next input depends on the latest result and
the number of saved reports. A missing acceptance switches to root 8. -/
def feedback8 : Schedule 1 1 1 :=
  let choose := fun (n : Nat) (u : Nat → Option (Pad 1)) (_ : Inputs)
      (history : List (Report 1 1)) =>
    let last := (compact (history[0]?.getD [])).getLast?
    if (u (8+n)).isSome && history.length == n && (n == 0 || last == some (7+n,4))
      then bytes (8+n) else bytes 8
  { honest8 with send := choose }

/-- With `feedback8` and no limit all eight roots are accepted in order. -/
theorem all_eight_accepted :
    toyLog feedback8 none = [(8,4),(9,4),(10,4),(11,4),(12,4),(13,4),(14,4),(15,4)] := by
  decide

/-- At the limit 6 the seventh root is refused and the last choice switches to 8. -/
theorem last_choice_changes :
    toyLog feedback8 (some 6) = [(8,4),(9,4),(10,4),(11,4),(12,4),(13,4),(14,1),(8,1)] := by
  decide

/-- The reversed order accepts 15 down to 8. -/
theorem reverse_accepts :
    toyLog reversed none = [(15,4),(14,4),(13,4),(12,4),(11,4),(10,4),(9,4),(8,4)] := by
  decide

/-- An acceptance before the release counts even when it is exactly Alice's result. -/
theorem early_even_if_exact :
    observed premature zeroHash zeros zeros none 7 15 = [legitimate 15 (premature.value 15)] ∧
      breachAt premature zeroHash zeros zeros none = true := by decide

end Sanity

/-- The number of all draws is `RootPair.total`. -/
theorem sample_size (ks : List K) (width : Nat) :
    mass ks (fun _ => padMass (8*width) 8 (fun _ => 1)) = RootPair.total width ks.length := by
  rw [mass_const,pad_const,Nat.mul_one]; rfl

/-- The number of all draws in `IC-PILOT-3` is positive. -/
theorem positive_total : 0 < RootPair.total 8 (byteKeys 1064).length :=
  RootPair.pilot3_positive

/-- Cancelling the factor 8 of `2^64 = 8 · 2^61`. -/
theorem cancel_eight (a b : Nat) (le : 2^64 * a ≤ 8 * b) : 2^61 * a ≤ b := by
  rw [show (2:Nat)^64 = 8 * 2^61 by decide,Nat.mul_assoc] at le
  exact Nat.le_of_mul_le_mul_left le (by decide)

/-- The same count bound with the factor of eight cancelled exactly. -/
theorem pilot3_61 (Q : Schedule 1024 8 2) (cap : Option Nat) :
    2^61 * countBad Q cap (byteKeys 1064) pilot3Hash ≤
      RootPair.total 8 (byteKeys 1064).length :=
  cancel_eight _ _ (pilot3_schedule Q cap)

section Network

/-- A move of a network strategy that names a sending it does not have yet adds nothing. -/
theorem dropped (label : Bytes) (F : Nat → Option (Flight d w m)) (i : Nat) (mv : Move d w)
    (gone : F i = none) : deliver label F [(i,mv)] = [] := by
  simp [deliver,gone]

/-- The unchanged frame on route `r` of the sending under `i`. -/
def route (i r : Nat) : Nat × Move 1 1 := (i, .pass r (.shift 0) (.shift 0))

/-- Route 0 of 8 at stage 0 and both routes of 9 to 14 at stages 1 to 6. At stage 7 the strategy
sees that 15 is released, that it holds seven reports and that the newest has no decision under
8; it then sends route 0 of 15, the unread route 1 of 8 and route 1 of 15, in that order. -/
def lateNet : Network 1 1 1 := fun n views history =>
  if n = 0 then [route 8 0]
  else if n < 7 then [route (8+n) 0, route (8+n) 1]
  else if (views 15).isSome && history.length == 7 &&
      !((history[0]?.getD []).any fun r => r.1 == 8) then [route 15 0, route 8 1, route 15 1]
  else [route 15 0, route 15 1]

/-- The flights of `lateNet` with no route read and all data zero. -/
def lateEight : Schedule 1 1 1 := flights lab true 0 up (fun _ => blind) lateNet

/-- The first sending completes at the last stage, between the two frames of the eighth: 8 is
decided after 14 and before 15, all eight are Alice's results and there is no event. -/
theorem late_eight :
    toyLog lateEight none = [(9,4),(10,4),(11,4),(12,4),(13,4),(14,4),(8,4),(15,4)] ∧
    breachAt lateEight zeroHash zeros (tags lateEight zeroHash zeros) none = false := by
  decide

/-- The order 8, 0, 9: the slot 0 is an extra boundary between the sendings of 8 and 9 and
releases no tag. Route 0 of 8 at stage 0. At stage 1, if the only report has no decision and 9
is not released, route 1 of 8. At stage 2, if two reports are held and the newest accepts 8,
both routes of 9; otherwise nothing. -/
def pauseNet : Network 1 1 1 := fun n views history =>
  match n with
  | 0 => [route 8 0]
  | 1 => if history.length == 1 && (history[0]?.getD []).isEmpty && (views 9).isNone
         then [route 8 1] else []
  | _ => if history.length == 2 && compact (history[0]?.getD []) == [(8,4)]
         then [route 9 0, route 9 1] else []

/-- The flights of `pauseNet` with no route read and all data zero. -/
def pause : Schedule 1 1 1 := flights lab true 0 [8,0,9] (fun _ => blind) pauseNet

/-- Without a limit both roots are accepted with no event; at the limit 0 the set of 8 is
refused for the limit and the report after the extra boundary stops the sending of 9; the slot 0
releases no tag. -/
theorem pause_feedback :
    toyLog pause none = [(8,4),(9,4)] ∧ toyLog pause (some 0) = [(8,1)] ∧
    breachAt pause zeroHash zeros (tags pause zeroHash zeros) none = false ∧
    visible pause (tags pause zeroHash zeros) 2 = visible pause (tags pause zeroHash zeros) 1 :=
  ⟨by decide, by decide, by decide, idle pause _ 1 rfl⟩

end Network

end Retry.Octet
