import TargetBound

set_option autoImplicit false

/-!
# Two root attempts with one hash key and one adaptive boundary (stage A3.3a)

The reference receiver of `IC-PILOT-3` reads one stream of inputs in two segments. Alice sends
a value `x` under the root name 8 and then a value `y` under the root name 9; both values are
fixed before the draw. One round hash key is drawn uniformly from its list and the eight root
masks (names 8 to 15) are drawn independently and uniformly; the same hash key makes both honest
tags and every check. The receiver starts from an empty buffer, with no check limit; the counting
mode and the starting counter are any, fixed in advance.

The first segment is any list of inputs chosen from the honest tag of 8. Then the strategy
learns the receiver's answers at name 8 on that segment: the accepted material with the
confirmation frame the receiver formed, or nothing. The second segment is chosen from the first
tag, these answers and the honest tag of 9. No other answer of the receiver reaches the strategy.
One run of the receiver on the concatenation decides everything: sets left incomplete at the
boundary, spent masks and later windows carry over. The answers at a root on the first segment
are a prefix of its answers on the whole input (`reply_prefix`).

`failure` is the union of four conditions on the receiver's output:
* at 8, over the whole stream, something is accepted that is not exactly Alice's result for `x`;
* at 9, something is accepted already in the first segment;
* at 9, over the whole stream, something is accepted that is not exactly Alice's result for `y`;
* at any of the names 10 to 15, anything is accepted.

Alice's result is the whole material `Pilot.derive raw` with the confirmation frame the receiver
forms for that name (`legitimate`). A late correct acceptance at 8, a rejection and a missing
decision are not failures; acceptances under child names (16 and up) are outside the event
(`child_excluded`).

`pair_bound`: for an exact XOR-universal hash family, `2^t · sampleCount ≤ 8 · total`.
`pilot3_pair` instantiates it for `IC-PILOT-3`: probability at most `8 / 2^64`.

The steps:
* `root_rx`: the whole list of acceptances at a root is decided by the first complete set under
  that name and the root's mask. A rejection spends the mask, and no child entry recreates it,
  since the children of an admitted name are at least 16.
* `feedback`: unless an accepted change at 8 has happened (an event charged in the bound), the
  answer at 8 on the first segment is computable from the first honest tag alone (`fake`).
* `conditional_second`: for a fixed first tag, either the first segment already completes a set
  at 9 (one guess of a fresh mask) or the first complete set at 9 is chosen after the second
  honest tag (one forgery charge). The cases exclude each other, so name 9 costs one term.
* `tag_average`: the other target's mask is replaced by its public tag in the finite sums, for
  each hash key separately. No posterior distribution of the key is assumed.
* `six`: each of the names 10 to 15 costs one guess of its own mask.

Not claimed: a check limit; answers other than those at 8 after the first segment; adaptation
within a segment; a second value chosen after the first answer; more attempts; child names;
secrecy under full reading (reading every route is allowed for this event of authenticity only);
delivery of the confirmation to Alice; restarts and stored state. The bound is a sum, not shown
to be tight. `pilot3_flights` holds for every fixed pair of value shares and tag-splitting masks;
there is no separate average over the sender's generator.
-/

namespace Retry.RootPair

open WC (Tape words mass tag)
open Counting
open Multipath (combine)
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen Retry.ForeignBound
open Retry.TargetBound

variable {d w m : Nat} {K : Type}

/-- A round value of the byte profile. -/
abbrev Raw (d w : Nat) := RawB d w
/-- A mask, also the type of a tag. -/
abbrev Pad (w : Nat) := BitVec (8*w)
/-- A complete set: one frame body per route. -/
abbrev Tuple (d w m : Nat) := Tape (Body d w) (m+1)
/-- Inputs at the receiver: the input number and the envelope bytes. -/
abbrev Inputs := List (Nat × Bytes)
/-- The material of an accepted round. -/
abbrev Mat (d w : Nat) := Pilot.Material (8*d) (8*w) (8*w) (8*w)
/-- The receiver's decisions in order: the name, the decision, the state after it. -/
abbrev Rows (d w : Nat) := List (Nat × Decision d w × State w)
/-- The value and the tag that a complete set carries. -/
abbrev Bundle (d w : Nat) := Raw d w × Pad w
/-- Complete sets in the order they become full, with their names. -/
abbrev Tests (d w m : Nat) := List (Nat × Tuple d w m)
/-- The acceptances under one name: the material and the confirmation frame formed. -/
abbrev Answers (d w : Nat) := List (Mat d w × Bytes)
/-- One hash function of the family, for a fixed key. -/
abbrev Hash (d w : Nat) := Raw d w → Pad w

/-- The value and the tag of a complete set: the XOR of the shares on its routes. -/
def values (t : Tuple d w m) : Bundle d w := (combine (firsts t), combine (seconds t))

/-- The value and the tag of the first complete set under the name `i`. -/
def pick (i : Nat) : Tests d w m → Option (Bundle d w)
  | [] => none
  | (j,t) :: xs => if j = i then some (values t) else pick i xs

/-- Prepend an acceptance under the name `i` to `tail`; other decisions are dropped. -/
def emit (i j : Nat) (tail : Answers d w) : Decision d w → Answers d w
  | .accepted mat ack => if j = i then (mat,ack) :: tail else tail
  | _ => tail

/-- All acceptances under the name `i`, in order. -/
def answers (i : Nat) : Rows d w → Answers d w
  | [] => []
  | (j, dec, _) :: xs => emit i j (answers i xs) dec

/-- Alice's result under the name `i`: her material and the confirmation frame the receiver
forms for it (the name, then the confirmation string). -/
def legitimate (i : Nat) (raw : Raw d w) : Mat d w × Bytes :=
  (Pilot.derive raw, bigBytes 4 i ++ toBytes w (Pilot.derive raw).ack)

/-- What a mask `p` makes of a first complete set `x` under the name `i`: Alice's result when
the tag checks, nothing otherwise. -/
def checkOne (H : Hash d w) (i : Nat) (p : Option (Pad w)) (x : Option (Bundle d w)) :
    Answers d w :=
  match p, x with
  | some a, some y => if tag H a y.1 = y.2 then [legitimate i y.1] else []
  | _, _ => []

/-- The receiver's masks hold `p` under the name `i` and nothing under the names below 8. -/
def Slot (i : Nat) (p : Option (Pad w)) (s : State w) :=
  maskOf s.masks i = p ∧ ∀ n, n < 8 → maskOf s.masks n = none

variable (H : Hash d w) (strict : Bool) (i : Nat)

/-- A decision under any name keeps the slot of a root `i < 16`: the mask under `i` is spent
when the decision is under `i`, and an accepted name, at least 8, adds children at 16 and up. -/
theorem keep (s : State w) (p : Option (Pad w)) (R : Slot i p s) (hi : i < 16)
    (n : Nat) (t : Tuple d w m) :
    Slot i (if n = i then none else p) (decideRound (m := m) H ⟨none,strict⟩ s n t).2 := by
  have sp : maskOf (spend s.masks n) i = if n = i then none else p := by
    split
    next e => subst n; exact maskOf_spend_self ..
    next ne => exact (maskOf_spend_ne _ _ _ (Ne.symm ne)).trans R.1
  have low : ∀ j, j < 8 → maskOf (spend s.masks n) j = none := by
    intro j lt
    by_cases e : j = n
    · subst j; exact maskOf_spend_self ..
    · exact (maskOf_spend_ne _ _ _ e).trans (R.2 j lt)
  by_cases h : 2^31 ≤ n
  · simp only [decideRound, ite_eq_left h, ite_eq_right (show n ≠ i by omega)]
    exact R
  cases hm : maskOf s.masks n with
  | none =>
    rw [decide_noMask H ⟨none,strict⟩ s n t (by omega) (by simp [atLimit]) hm]
    refine ⟨?_, R.2⟩
    change maskOf s.masks i = _
    split
    next e => subst n; exact hm
    next => exact R.1
  | some a =>
    have big : 8 ≤ n := by
      by_cases b : n < 8
      · rw [R.2 n b] at hm; cases hm
      · omega
    rw [decide_check H ⟨none,strict⟩ s n t (by omega) rfl a hm]
    cases Pilot.receiveVeiled H a (firsts t) (seconds t)
    · exact ⟨sp,low⟩
    · constructor
      · simp only [maskOf, ite_eq_right (show 2*n ≠ i by omega),
          ite_eq_right (show 2*n+1 ≠ i by omega)]
        exact sp
      · intro j hj
        simp only [maskOf, ite_eq_right (show 2*n ≠ j by omega),
          ite_eq_right (show 2*n+1 ≠ j by omega)]
        exact low j hj

/-- In a run without a check limit, the acceptances at a root are what its mask makes of the
first complete set under its name; later sets under that name find the mask spent. Even an
accepted child interleaved with the roots cannot recreate a root mask. -/
theorem root_rows (s : State w) (p : Option (Pad w)) (R : Slot i p s) (hi : i < 16)
    (xs : Tests d w m) :
    answers i (runDecide (m := m) H ⟨none,strict⟩ s xs) = checkOne H i p (pick i xs) := by
  induction xs generalizing s p with
  | nil => cases p <;> rfl
  | cons x xs ih =>
    obtain ⟨j,t⟩ := x
    have later := ih _ _ (keep H strict i s p R hi j t)
    rw [runDecide, answers, pick]
    dsimp only
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl] at later
      rw [ite_eq_left rfl]
      simp only [later, checkOne]
      cases p with
      | none =>
        rw [decide_noMask H ⟨none,strict⟩ s i t (by omega) (by simp [atLimit]) R.1]
        rfl
      | some a =>
        rw [decide_check H ⟨none,strict⟩ s i t (by omega) rfl a R.1]
        simp only [Pilot.receiveVeiled, Pilot.receive, values, legitimate]
        by_cases eq : tag H a (combine (firsts t)) = combine (seconds t) <;> simp [eq,emit]
    · rw [ite_eq_right e] at later
      rw [ite_eq_right e]
      rw [later]
      cases (decideRound (m := m) H ⟨none,strict⟩ s j t).1 <;> simp [emit,e]

variable (label : Bytes) (checks : Nat)

/-- The value and the tag of the first complete set under the name `i` in the inputs `xs`,
assembled from an empty buffer. -/
def scan (d w m : Nat) (label : Bytes) (i : Nat) (xs : Inputs) :=
  pick i (tuplesFrom (m+1) [] (parsed d w m label xs))

/-- The reference receiver on the inputs `xs`: empty buffer, the eight masks `pads` under the
names 8 to 15, the starting counter `checks`, no check limit. -/
def rx (m : Nat) (pads : List (Pad w)) (xs : Inputs) :=
  stream m H ⟨none,strict⟩ label ⟨numbered 8 pads, checks⟩ xs

/-- The acceptances of the receiver at the root `8 + j` are what the root's mask makes of the
first complete set under that name in the inputs. -/
theorem root_rx (m : Nat) (pads : List (Pad w)) (xs : Inputs) (j : Nat)
    (a : Pad w) (cnt : pads.length = 8) (hp : pads[j]? = some a) (hj : j < 8) :
    answers (8+j) (decisions (rx H strict label checks m pads xs)) =
      checkOne H (8+j) (some a) (scan d w m label (8+j) xs) := by
  unfold rx
  rw [stream_trace]
  refine root_rows _ _ _ _ _ ?_ (by omega) _
  constructor
  · have e := (agree_init pads cnt).1 j (.root j) (Devices.roots_at 8 j hj)
    rw [look_commonPool pads _ _ hp] at e
    exact e
  · intro n hn
    cases he : maskOf (numbered 8 pads) n with
    | none => rfl
    | some b =>
      have := (maskOf_numbered pads 8 n b he).1
      omega

/-- An already completed set is not changed when further frames follow. -/
theorem pick_prefix (buf fs gs : List (Frames.Frame (Body d w))) (y : Bundle d w)
    (h : pick i (tuplesFrom (m+1) buf fs) = some y) :
    pick i (tuplesFrom (m+1) buf (fs ++ gs)) = some y := by
  induction fs generalizing buf with
  | nil => cases h
  | cons f fs ih =>
    rw [List.cons_append, tuplesFrom]
    rw [tuplesFrom] at h
    cases he : Frames.gather f.name (m+1) 0 (buf ++ [f]) with
    | none => rw [he] at h; exact ih _ h
    | some t =>
      rw [he] at h
      by_cases hn : f.name = i
      · simp only [Option.elim, pick, ite_eq_left hn] at h ⊢
        exact h
      · simp only [Option.elim,pick,ite_eq_right hn] at h ⊢
        exact ih _ h

/-- An already completed set is not changed when further inputs follow. -/
theorem scan_prefix (xs ys : Inputs) (y : Bundle d w)
    (h : scan d w m label i xs = some y) :
    scan d w m label i (xs ++ ys) = some y := by
  unfold scan parsed
  rw [List.filterMap_append]
  exact pick_prefix i _ _ _ _ h

/-- The answers at a root on a first segment are a prefix of its answers on the whole input:
the feedback the strategy gets is what one run on the concatenation has decided by then. -/
theorem reply_prefix (m : Nat) (pads : List (Pad w)) (cnt : pads.length = 8) (j : Nat)
    (hj : j < 8) (a : Pad w) (hp : pads[j]? = some a) (xs ys : Inputs) :
    answers (8+j) (decisions (rx H strict label checks m pads xs)) <+:
      answers (8+j) (decisions (rx H strict label checks m pads (xs ++ ys))) := by
  rw [root_rx H strict label checks m pads xs j a cnt hp hj,
    root_rx H strict label checks m pads (xs ++ ys) j a cnt hp hj]
  cases e : scan d w m label (8+j) xs with
  | none => exact List.nil_prefix
  | some z =>
    rw [scan_prefix (8+j) label xs ys z e]
    exact List.prefix_refl _

/-- The experiment, fixed before the draw. `x` and `y` are Alice's values under 8 and 9. The
first segment `first` is a function of the honest tag of 8; the second segment `next` is a
function of that tag, of the receiver's answers at 8 on the first segment and of the honest tag
of 9. The functions may use both values and the parameters. What the types forbid the strategy:
any other answer of the receiver (rejections, answers under other names, answers within a
segment); choosing `y` after the answer; a check limit (none is used). -/
structure Scenario (d w m : Nat) where
  label : Bytes
  strict : Bool
  checks : Nat
  x : Raw d w
  y : Raw d w
  first : Pad w → Inputs
  next : Pad w → Answers d w → Pad w → Inputs

variable (C : Scenario d w m)

/-- The receiver's acceptances under the name `n` on the inputs `xs`, from the masks `ps`. -/
def observeRoot (ps : List (Pad w)) (xs : Inputs) (n : Nat) :=
  answers n (decisions (rx H C.strict C.label C.checks m ps xs))

/-- The first complete set under the name `n` in `xs`. -/
def candidate (xs : Inputs) (n : Nat) := scan d w m C.label n xs

/-- The answer at 8 on the first segment as the strategy can compute it from the first tag `u`
alone: Alice's result exactly when the first complete set at 8 is Alice's value with `u`. -/
def fake (u : Pad w) : Answers d w :=
  if candidate C (C.first u) 8 = some (C.x,u) then [legitimate 8 C.x] else []

/-- The whole input with the computed answer `fake` in place of the receiver's. -/
def simulated (u v : Pad w) := C.first u ++ C.next u (fake C u) v

/-- The whole input with the receiver's real answer at 8 on the first segment. -/
def actual (ps : List (Pad w)) (u v : Pad w) :=
  C.first u ++ C.next u (observeRoot H C ps (C.first u) 8) v

/-- The acceptances `xs` under the name `n` are not empty and not exactly Alice's result. -/
def mismatch (n : Nat) (raw : Raw d w) (xs : Answers d w) : Bool :=
  decide (xs ≠ [] ∧ xs ≠ [legitimate n raw])

/-- The event: at 8 something other than Alice's result is accepted on the whole input; or at 9
something is accepted on the first segment, before the second honest tag exists; or at 9
something other than Alice's result is accepted on the whole input; or anything is accepted at
any of the names 10 to 15. One run on the concatenation decides the whole input. -/
def failure (ps : List (Pad w)) (u v : Pad w) : Bool :=
  let obs := observeRoot H C ps (actual H C ps u v)
  mismatch 8 C.x (obs 8) || !(observeRoot H C ps (C.first u) 9).isEmpty ||
    mismatch 9 C.y (obs 9) || (List.range 6).any (fun p => !(obs (10+p)).isEmpty)

/-- A changed set accepted: the set `q` passes with the mask `a` and its value is not `raw`. -/
def risk (a : Pad w) (raw : Raw d w) (q : Option (Bundle d w)) : Bool :=
  match q with
  | none => false
  | some z => decide (tag H a z.1 = z.2 ∧ z.1 ≠ raw)

/-- A changed set at 8 accepted on the simulated input, with the mask `a` of 8. -/
def firstRisk (a v : Pad w) :=
  risk H a C.x (candidate C (simulated C (tag H a C.x) v) 8)

/-- With the mask `b` of 9: a set at 9 completed in the first segment passes, or, when there is
none, a changed set at 9 passes on the simulated input. -/
def secondRisk (u b : Pad w) : Bool :=
  match candidate C (C.first u) 9 with
  | some z => decide (tag H b z.1 = z.2)
  | none => risk H b C.y (candidate C (simulated C u (tag H b C.y)) 9)

/-- Without a changed set accepted, a mask answers Alice's result exactly on Alice's set. -/
theorem clean_answer (a : Pad w) (raw : Raw d w) (q : Option (Bundle d w))
    (ok : risk H a raw q = false) :
    checkOne H i (some a) q =
      if q = some (raw,tag H a raw) then [legitimate i raw] else [] := by
  cases q with
  | none => rfl
  | some z =>
    obtain ⟨x,t⟩ := z
    by_cases ht : tag H a x = t
    · have eq : x = raw := by
        by_cases h : x = raw
        · exact h
        · simp [risk,h,ht] at ok
      subst x t
      simp [checkOne]
    · have ne : ¬ (x = raw ∧ t = tag H a raw) := by
        rintro ⟨rfl,rfl⟩
        contradiction
      simp [checkOne, ht, ne]

/-- Without a changed set accepted, there is no mismatch. -/
theorem safe_mismatch (a : Pad w) (raw : Raw d w) (q : Option (Bundle d w))
    (ok : risk H a raw q = false) :
    mismatch i raw (checkOne H i (some a) q) = false := by
  rw [clean_answer H i a raw q ok]
  split <;> simp [mismatch]

/-- Until the first accepted change at 8, the answer to the first segment can be simulated from
its honest tag, Alice's value and the public inputs. -/
theorem feedback (a v : Pad w) (ps : List (Pad w)) (cnt : ps.length = 8)
    (hp : ps[0]? = some a) (ok : firstRisk H C a v = false) :
    observeRoot H C ps (C.first (tag H a C.x)) 8 = fake C (tag H a C.x) := by
  let u := tag H a C.x
  have prior : risk H a C.x (candidate C (C.first u) 8) = false := by
    cases e : candidate C (C.first u) 8 with
    | none => rfl
    | some z =>
      have keep := scan_prefix 8 C.label (C.first u) (C.next u (fake C u) v) z (m := m) e
      change risk H a C.x (scan d w m C.label 8 (C.first u ++ C.next u (fake C u) v)) = false
        at ok
      rw [keep] at ok
      exact ok
  exact (root_rx H C.strict C.label C.checks m ps _ 0 a cnt hp (by decide)).trans
    (clean_answer H 8 _ _ _ prior)

/-- Without `secondRisk`, nothing is accepted at 9 in the first segment and there is no
mismatch at 9 on the simulated input. -/
theorem second_clean (u b : Pad w) (ps : List (Pad w)) (cnt : ps.length = 8)
    (hp : ps[1]? = some b) (ok : secondRisk H C u b = false) :
    observeRoot H C ps (C.first u) 9 = [] ∧
    mismatch 9 C.y (observeRoot H C ps (simulated C u (tag H b C.y)) 9) = false := by
  have eq : ∀ xs, observeRoot H C ps xs 9 = checkOne H 9 (some b) (candidate C xs 9) :=
    fun xs => root_rx H C.strict C.label C.checks m ps xs 1 b cnt hp (by decide)
  rw [eq,eq]
  unfold secondRisk at ok
  cases he : candidate C (C.first u) 9 with
  | none =>
    rw [he] at ok
    exact ⟨rfl, safe_mismatch H 9 _ _ _ ok⟩
  | some z =>
    rw [he] at ok
    have no : tag H b z.1 ≠ z.2 := of_decide_eq_false ok
    have hold : candidate C (simulated C u (tag H b C.y)) 9 = some z :=
      scan_prefix 9 C.label _ _ _ he
    rw [hold]
    simp [checkOne, no, mismatch]

/-- A Boolean as 0 or 1. -/
def flag (b : Bool) : Nat := if b then 1 else 0

/-- The only mask of the name `10 + p` that accepts its first complete set on the simulated
input (0 when there is none). -/
def otherGuess (u v : Pad w) (p : Nat) : Pad w :=
  match candidate C (simulated C u v) (10+p) with
  | none => 0
  | some z => H z.1 ^^^ z.2

/-- How many of the masks of the names 10 to 15 equal their accepting value. -/
def guesses (u v : Pad w) (ps : List (Pad w)) :=
  mass (List.range 6) (fun p => if ps[p]? = some (otherGuess H C u v p) then 1 else 0)

/-- An acceptance at `10 + p` on the simulated input means that mask was guessed. -/
theorem other_cost (u v : Pad w) (a b : Pad w) (ps : List (Pad w)) (cnt : ps.length = 6)
    (p : Nat) (lt : p < 6)
    (pass : (observeRoot H C (a::b::ps) (simulated C u v) (10+p)).isEmpty = false) :
    1 ≤ guesses H C u v ps := by
  have len : (a :: b :: ps).length = 8 := by simp [cnt]
  have idx : p < ps.length := by omega
  have hp : (a :: b :: ps)[p+2]? = some ps[p] := by
    rw [List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_eq_getElem idx]
  have eq : observeRoot H C (a::b::ps) (simulated C u v) (10+p) =
      checkOne H (10+p) (some ps[p]) (candidate C (simulated C u v) (10+p)) := by
    rw [show 10+p = 8+(p+2) by omega]
    exact root_rx H C.strict C.label C.checks m _ _ _ _ len hp (by omega)
  rw [eq] at pass
  cases he : candidate C (simulated C u v) (10+p) with
  | none => rw [he] at pass; cases pass
  | some z =>
    rw [he] at pass
    have ht : tag H ps[p] z.1 = z.2 := by
      by_cases h : tag H ps[p] z.1 = z.2
      · exact h
      · simp [checkOne, h] at pass
    apply mass_witness _ _ p (List.mem_range.mpr lt)
    have e : ps[p] = H z.1 ^^^ z.2 := by
      rw [← ht, tag, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    simp only [otherGuess,he,List.getElem?_eq_getElem idx,Option.some.injEq,ite_eq_left e]

/-- The outcome for the masks `a` (name 8), `b` (name 9) and `ps` (names 10 to 15). One and the
same `H` makes both honest tags and every decision. -/
def outcome (a b : Pad w) (ps : List (Pad w)) :=
  failure H C (a::b::ps) (tag H a C.x) (tag H b C.y)

/-- At every outcome, the event costs at most the change at 8, the cost of 9 and the guesses of
the six other roots. -/
theorem accounting (a b : Pad w) (ps : List (Pad w)) (cnt : ps.length = 6) :
    flag (outcome H C a b ps) ≤
      (flag (firstRisk H C a (tag H b C.y)) + flag (secondRisk H C (tag H a C.x) b)) +
        guesses H C (tag H a C.x) (tag H b C.y) ps := by
  have len : (a :: b :: ps).length = 8 := by simp [cnt]
  have ub : flag (outcome H C a b ps) ≤ 1 := by unfold flag; split <;> omega
  cases ha : firstRisk H C a (tag H b C.y) with
  | true => change _ ≤ 1 + _ + _; omega
  | false =>
    cases hb : secondRisk H C (tag H a C.x) b with
    | true => change _ ≤ 0 + 1 + _; omega
    | false =>
      let u := tag H a C.x
      let v := tag H b C.y
      have same : actual H C (a::b::ps) u v = simulated C u v := by
        unfold actual simulated
        rw [feedback H C a v _ len rfl ha]
      have clean :
          mismatch 8 C.x (observeRoot H C (a::b::ps) (simulated C u v) 8) = false := by
        have eq := root_rx H C.strict C.label C.checks m (a::b::ps) (simulated C u v) 0 a len
          rfl (by decide)
        exact (congrArg (mismatch 8 C.x) eq).trans (safe_mismatch H 8 a C.x _ ha)
      obtain ⟨early, late⟩ := second_clean H C u b _ len rfl hb
      change mismatch 9 C.y (observeRoot H C (a::b::ps) (simulated C u v) 9) = false at late
      change flag (failure H C (a::b::ps) u v) ≤ 0 + 0 + guesses H C u v ps
      unfold failure
      rw [same]
      simp only [clean, early, late, List.isEmpty_nil, Bool.not_true, Bool.false_or,
        Nat.zero_add]
      unfold flag
      split
      next hit =>
        obtain ⟨p,mem,yes⟩ := List.any_eq_true.mp hit
        exact other_cost H C u v a b ps cnt p (List.mem_range.mp mem) (by simpa using yes)
      next => exact Nat.zero_le _

/-- Over the six other masks, the guesses add up to at most six in `2^t`. -/
theorem six (u v : Pad w) :
    2^(8*w) * padMass (8*w) 6 (guesses H C u v) ≤ 6 * (2^(8*w))^6 := by
  unfold guesses
  rw [pad_swap, ← mass_scale_left]
  have h : ∀ p ∈ List.range 6, 2^(8*w) *
      padMass (8*w) 6 (fun ps => if ps[p]? = some (otherGuess H C u v p) then 1 else 0)
        ≤ (2^(8*w))^6 :=
    fun p mem => Nat.le_of_eq (one_guess _ _ p 6 (List.mem_range.mp mem)
      (Nat.ne_of_lt (List.mem_range.mp mem)) (fun _ => otherGuess H C u v p))
  have le := Ticket.mass_mono_mem (List.range 6) h
  rw [mass_const, List.length_range] at le
  exact le

variable {keys : List K} {share : Nat} {hash : K → Hash d w}
  (xu : AuthRound.ExactXU keys hash share)

include xu in
/-- A changed set accepted by a mask `a`, when the set is any function `G` of the honest tag:
at most one in `2^t` over the key and the mask (`changed_bound`). -/
theorem risk_bound (x : Raw d w) (G : Pad w → Option (Bundle d w)) :
    2^(8*w) * mass keys (fun k => mass (words (8*w))
      (fun a => flag (risk (hash k) a x (G (tag (hash k) a x)))) ) ≤ keys.length * 2^(8*w) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (changed_bound xu
    (fun t => (G t).getD (x,t)) x)
  apply mass_mono
  intro k
  apply mass_mono
  intro a
  have aux : ∀ z : Option (Bundle d w), flag (risk (hash k) a x z) ≤
      flag (risk (hash k) a x (some (z.getD (x,tag (hash k) a x)))) := by
    intro z
    cases z with
    | none => exact Nat.zero_le _
    | some y => exact Nat.le_refl _
  exact aux (G (tag (hash k) a x))

include xu in
/-- For a fixed first tag, either the first segment already completes a set at 9 (one guess of
a fresh mask) or the first complete set at 9 uses the second tag (one forgery charge). This is
averaged over a fresh mask and the original key list, not a posterior. -/
theorem conditional_second (u : Pad w) :
    2^(8*w) * mass keys (fun k => mass (words (8*w)) (fun b =>
      flag (secondRisk (hash k) C u b))) ≤ keys.length * 2^(8*w) := by
  unfold secondRisk
  cases h : candidate C (C.first u) 9 with
  | none => exact risk_bound xu C.y (fun v => candidate C (simulated C u v) 9)
  | some z =>
    have one : ∀ k, mass (words (8*w))
        (fun b => flag (decide (tag (hash k) b z.1 = z.2))) = 1 := by
      intro k
      have reduce : ∀ b, flag (decide (tag (hash k) b z.1 = z.2)) =
          (if hash k z.1 ^^^ b = z.2 then 1 else 0) := by
        intro b
        change flag (decide (hash k z.1 ^^^ b = z.2)) = _
        by_cases e : hash k z.1 ^^^ b = z.2 <;> simp [flag,e]
      rw [mass_congr _ reduce, xor_mass (hash k z.1) (fun x => if x = z.2 then 1 else 0),
        one_word]
    simp only [one, mass_const, Nat.mul_one, Nat.mul_comm]
    exact Nat.le_refl _

/-- The sum over the keys and the masks of 8 and 9. -/
def avg2 (ks : List K) (F : K → Pad w → Pad w → Nat) :=
  mass ks fun k => mass (words (8*w)) fun a => mass (words (8*w)) fun b => F k a b

/-- `avg2` is additive. -/
theorem sum2 (ks : List K) (F G : K → Pad w → Pad w → Nat) :
    avg2 ks (fun k a b => F k a b + G k a b) = avg2 ks F + avg2 ks G := by
  simp only [avg2, mass_add]

/-- `avg2` is monotone. -/
theorem le2 (ks : List K) (F G : K → Pad w → Pad w → Nat)
    (h : ∀ k a b, F k a b ≤ G k a b) : avg2 ks F ≤ avg2 ks G :=
  mass_mono _ fun k => mass_mono _ fun a => mass_mono _ fun b => h k a b

/-- `avg2` of a constant. -/
theorem const2 (ks : List K) (c : Nat) :
    avg2 (w := w) ks (fun _ _ _ => c) = ks.length * (2^(8*w) * (2^(8*w) * c)) := by
  simp only [avg2,mass_const,WC.words_length]

/-- The number of draws of a key and the masks of 8 and 9. -/
def twoTotal (w n : Nat) := n * (2^(8*w) * 2^(8*w))

/-- Replace the other target's mask by its public tag, for each key separately: for a fixed key
`b ↦ tag (h k) b x` is a bijection, so a bound for every fixed tag value is a bound on average.
No posterior distribution of the key is assumed. -/
theorem tag_average (ks : List K) (h : K → Hash d w) (x : Raw d w)
    (F : K → Pad w → Pad w → Nat)
    (le : ∀ v, 2^(8*w) * mass ks (fun k => mass (words (8*w)) (fun a => F k a v))
      ≤ ks.length * 2^(8*w)) :
    2^(8*w) * avg2 ks (fun k a b => F k a (tag (h k) b x)) ≤ twoTotal w ks.length := by
  unfold avg2
  have shift : ∀ k a, mass (words (8*w)) (fun b => F k a (tag (h k) b x)) =
      mass (words (8*w)) (F k a) := fun k a => xor_mass (h k x) (F k a)
  rw [mass_congr ks (fun k => (mass_congr _ (shift k)).trans (mass_swap _ _ (F k))),
    mass_swap ks, ← mass_scale_left]
  have e := mass_mono (words (8*w)) le
  rw [mass_const, WC.words_length] at e
  exact Nat.le_trans e (Nat.le_of_eq (Nat.mul_left_comm _ _ _))

include xu in
/-- The two targets together cost at most two in `2^t`. -/
theorem two_actual :
    2^(8*w) * avg2 keys (fun k a b =>
      flag (firstRisk (hash k) C a (tag (hash k) b C.y)) +
      flag (secondRisk (hash k) C (tag (hash k) a C.x) b)) ≤
      2 * twoTotal w keys.length := by
  rw [sum2, Nat.mul_add, Nat.two_mul]
  apply Nat.add_le_add
  · exact tag_average keys hash C.y (fun k a v => flag (firstRisk (hash k) C a v))
      (fun v => risk_bound xu C.x (fun u => candidate C (simulated C u v) 8))
  · have e := tag_average keys hash C.x (fun k b u => flag (secondRisk (hash k) C u b))
      (conditional_second C xu)
    unfold avg2 at e ⊢
    rw [mass_congr keys (fun k => mass_swap _ _ (fun a b =>
      flag (secondRisk (hash k) C (tag (hash k) a C.x) b)))]
    exact e

/-- The number of draws with the event: the key from `ks`, the masks of 8 and 9, and the six
other masks. -/
def sampleCount (ks : List K) (h : K → Hash d w) :=
  avg2 ks fun k a b => padMass (8*w) 6 (fun ps => flag (outcome (h k) C a b ps))

/-- The number of all draws: keys times `(2^t)^8` masks. -/
def total (w n : Nat) := n * (2^(8*w))^8

/-- Arithmetic for the eight masks. -/
theorem eight (n : Nat) : n^8 = n * (n * n^6) :=
  (show n^8 = n * n^7 from Nat.pow_succ').trans
    (congrArg (n * ·) (show n^7 = n * n^6 from Nat.pow_succ'))

/-- `total` counts every draw once. -/
theorem count_all (ks : List K) :
    avg2 (w := w) ks (fun _ _ _ => padMass (8*w) 6 (fun _ => 1)) = total w ks.length := by
  rw [const2, pad_const,Nat.mul_one,total,eight]

/-- `total` as the six other masks times the draws of a key and two masks. -/
theorem split_total (n : Nat) : total w n = (2^(8*w))^6 * twoTotal w n := by
  unfold total twoTotal
  rw [eight]
  ac_rfl

/-- A constant factor leaves `avg2`. -/
theorem avg_scale (ks : List K) (F : K → Pad w → Pad w → Nat) (c : Nat) :
    avg2 ks (fun k a b => c * F k a b) = c * avg2 ks F := by
  simp only [avg2,mass_scale_left]

include xu in
/-- For an exact XOR-universal family, the event has probability at most `8 / 2^t`: two for
the targets 8 and 9 and six for the other roots. -/
theorem pair_bound :
    2^(8*w) * sampleCount C keys hash ≤ 8 * total w keys.length := by
  let F := fun k a b => flag (firstRisk (hash k) C a (tag (hash k) b C.y)) +
      flag (secondRisk (hash k) C (tag (hash k) a C.x) b)
  let G := fun k a b => padMass (8*w) 6
    (guesses (hash k) C (tag (hash k) a C.x) (tag (hash k) b C.y))
  have decomp : sampleCount C keys hash ≤
      avg2 keys (fun k a b => (2^(8*w))^6 * F k a b + G k a b) := by
    apply le2
    intro k a b
    rw [← pad_const, ← pad_add]
    exact pad_mono _ _ _ _ (accounting _ _ a b)
  have o : 2^(8*w) * avg2 keys G ≤ 6 * total w keys.length := by
    rw [← avg_scale, ← count_all (ks := keys), ← avg_scale]
    apply le2
    intro k a b
    rw [pad_const,Nat.mul_one]
    exact six _ _ _ _
  have t : 2^(8*w) * ((2^(8*w))^6 * avg2 keys F) ≤ 2 * total w keys.length := by
    rw [split_total, Nat.mul_left_comm, Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (two_actual C xu)
  rw [sum2, avg_scale] at decomp
  have r := Nat.mul_le_mul_left (2^(8*w)) decomp
  rw [Nat.mul_add] at r
  exact Nat.le_trans r
    (Nat.le_trans (Nat.add_le_add t o) (Nat.le_of_eq (Nat.add_mul 2 6 _).symm))

/-- `IC-PILOT-3`: with the hash key drawn uniformly from the 1,064-byte strings and the eight
root masks independently and uniformly, the event of two root attempts has probability at most
`8 / 2^64`, for every scenario fixed in advance. -/
theorem pilot3_pair (B : Scenario 1024 8 2) :
    2^64 * sampleCount B (byteKeys 1064) pilot3Hash ≤ 8 * total 8 (byteKeys 1064).length :=
  pair_bound B pilot3_xu

/-- `total` is positive when the key list is not empty. -/
theorem positive (n : Nat) (hn : 0 < n) : 0 < total w n :=
  Nat.mul_pos hn (Nat.pow_pos (Nat.two_pow_pos _))

/-- The denominator of `pilot3_pair` is positive. -/
theorem pilot3_positive : 0 < total 8 (byteKeys 1064).length := positive _ (byte_positive _)

/-! ## The connection to flights

The scenario built from two flights uses the same inputs and views as `Attempt.flightOf`. -/

/-- The fixed data of one sending: the routes read, the value shares and the tag-splitting
masks. -/
structure DataFlight (d w m : Nat) where
  taps : Tape Bool (m+1)
  packets : Tape (Raw d w) (m+1)
  masks : Tape (Pad w) m

/-- The flight of the data `D` with the tag `t`. -/
def asFlight (D : DataFlight d w m) (t : Pad w) : Flight d w m :=
  ⟨0, D.taps, D.packets, Multipath.split t D.masks⟩

/-- With the honest tag, `asFlight` gives the view and the inputs of `flightOf`. -/
theorem flight_bytes (D : DataFlight d w m) (a : Pad w) (moves : List (Move d w)) :
    let t := tag H a (combine D.packets)
    let f := flightOf (fun _ : Unit => H) () a D.taps D.packets D.masks
    viewOf (asFlight D t) = viewOf f ∧
      inputsOf label i (asFlight D t) moves = inputsOf label i f moves := by
  intro t f
  refine ⟨rfl, ?_⟩
  have eq : realize label i (asFlight D t) = realize label i f := by
    funext move
    cases move <;> rfl
  rw [inputsOf, inputsOf, eq]

/-- The scenario of two flights: the first segment is the moves `A` chooses from the view of the
sending under 8; the second is the moves `B` chooses from that view, the answers at 8 and the
view of the sending under 9. The moves of the second segment refer to the sending under 9, so
frames of the sending under 8 enter it only as the adversary's own bytes: a late delivery of an
unread honest frame of 8 is not expressible here. The general `Scenario` of `pilot3_pair`
allows any inputs, including such frames, since they are a function of the first tag. -/
def fromFlights (D E : DataFlight d w m)
    (A : View d w m → List (Move d w))
    (B : View d w m → Answers d w → View d w m → List (Move d w)) : Scenario d w m :=
  ⟨label, strict, checks, combine D.packets, combine E.packets,
    fun u => inputsOf label 8 (asFlight D u) (A (viewOf (asFlight D u))),
    fun u reply v => inputsOf label 9 (asFlight E v)
      (B (viewOf (asFlight D u)) reply (viewOf (asFlight E v)))⟩

/-- With the honest tags, both segments of `fromFlights` are the inputs of the strategies run
on the views of the two flights `flightOf` makes. -/
theorem flights_inputs (D E : DataFlight d w m) (A : View d w m → List (Move d w))
    (B : View d w m → Answers d w → View d w m → List (Move d w))
    (a b : Pad w) (reply : Answers d w) :
    let C := fromFlights strict label checks D E A B
    let f := flightOf (fun _ : Unit => H) () a D.taps D.packets D.masks
    let g := flightOf (fun _ : Unit => H) () b E.taps E.packets E.masks
    C.first (tag H a C.x) = inputsOf label 8 f (A (viewOf f)) ∧
    C.next (tag H a C.x) reply (tag H b C.y) =
      inputsOf label 9 g (B (viewOf f) reply (viewOf g)) := by
  intro C f g
  have vD := (flight_bytes H 8 label D a []).1
  have vE := (flight_bytes H 9 label E b []).1
  constructor
  · show inputsOf label 8 (asFlight D (tag H a (combine D.packets)))
      (A (viewOf (asFlight D (tag H a (combine D.packets))))) = _
    rw [vD]
    exact (flight_bytes H 8 label D a _).2
  · show inputsOf label 9 (asFlight E (tag H b (combine E.packets)))
      (B (viewOf (asFlight D (tag H a (combine D.packets)))) reply
        (viewOf (asFlight E (tag H b (combine E.packets))))) = _
    rw [vD, vE]
    exact (flight_bytes H 9 label E b _).2

/-- `IC-PILOT-3` with flights: the bound holds separately for every pair of fixed value shares
and tag-splitting masks, any routes read. -/
theorem pilot3_flights (D E : DataFlight 1024 8 2)
    (A : View 1024 8 2 → List (Move 1024 8))
    (B : View 1024 8 2 → Answers 1024 8 → View 1024 8 2 → List (Move 1024 8)) :
    2^64 * sampleCount (fromFlights strict label checks D E A B) (byteKeys 1064) pilot3Hash ≤
      8 * total 8 (byteKeys 1064).length :=
  pilot3_pair _

section Examples

/-- Own frames of the name `n` on both routes, value 0 and tag 0. -/
def bytes (n : Nat) := inputsOf lab n Foreign.ff (Stray.mid n)

/-- A small scenario with a fixed first segment and a second segment chosen from the answers. -/
def exampleCase (xs : Inputs) (B : Answers 1 1 → Inputs) : Scenario 1 1 1 :=
  ⟨lab, true, 0, 0, 0, fun _ => xs, fun _ ack _ => B ack⟩

/-- Eight zero masks. -/
def zeros : List (Pad 1) := List.replicate 8 0

/-- Two honest attempts in turn: the answer at 8 leads to the sending under 9, both are
accepted, no failure. -/
theorem adaptive_ok :
    let c := exampleCase (bytes 8) (fun reply => if reply.isEmpty then [] else bytes 9)
    actual zeroHash c zeros 0 0 = bytes 8 ++ bytes 9 ∧
    observeRoot zeroHash c zeros (actual zeroHash c zeros 0 0) 9 = [legitimate 9 0] ∧
    failure zeroHash c zeros 0 0 = false := by decide

/-- A set at 9 accepted in the first segment is a failure, even with Alice's value. -/
theorem early_nine :
    let c := exampleCase (bytes 9 ++ bytes 8) (fun _ => bytes 9)
    failure zeroHash c zeros 0 0 = true ∧
    (observeRoot zeroHash c zeros (actual zeroHash c zeros 0 0) 9).length = 1 := by decide

/-- With a correct second tag, root 9 succeeds on its own but fails after an early rejection:
the rejection spent the mask. -/
theorem first_spends :
    let good : Inputs := [(0, encodeEnvelope 1 1 lab ⟨9, 0, (0, 1)⟩),
                         (1, encodeEnvelope 1 1 lab ⟨9, 1, (0, 0)⟩)]
    let c := exampleCase (bytes 9 ++ bytes 8) (fun _ => good)
    observeRoot zeroHash c pads8 good 9 = [legitimate 9 0] ∧
    observeRoot zeroHash c pads8 (actual zeroHash c pads8 0 1) 9 = [] ∧
    failure zeroHash c pads8 0 1 = false := by decide

/-- A set at 9 that starts in the first segment and completes in the second is accepted once,
with no failure. -/
theorem crosses_boundary :
    let c := exampleCase ((bytes 9).take 1 ++ bytes 8) (fun _ => (bytes 9).drop 1)
    observeRoot zeroHash c zeros (c.first 0) 9 = [] ∧
    observeRoot zeroHash c zeros (actual zeroHash c zeros 0 0) 9 = [legitimate 9 0] ∧
    failure zeroHash c zeros 0 0 = false := by decide

/-- A correct set at 8 completed only in the second segment is not a failure. -/
theorem delayed_eight :
    let c := exampleCase ((bytes 8).take 1) (fun _ => (bytes 8).drop 1 ++ bytes 9)
    observeRoot zeroHash c zeros (c.first 0) 8 = [] ∧
    observeRoot zeroHash c zeros (actual zeroHash c zeros 0 0) 8 = [legitimate 8 0] ∧
    failure zeroHash c zeros 0 0 = false := by decide

/-- An acceptance at another root is a failure. -/
theorem other_root :
    let c := exampleCase (bytes 8) (fun _ => bytes 9 ++ bytes 15)
    failure zeroHash c zeros 0 0 = true := by decide

/-- Scope only: an acceptance under a child name is outside the event. This is not a forgery
of `IC-PILOT-3`. -/
theorem child_excluded :
    let c := exampleCase (bytes 8) (fun _ => bytes 16 ++ bytes 9)
    (observeRoot zeroHash c zeros (actual zeroHash c zeros 0 0) 16).length = 1 ∧
    failure zeroHash c zeros 0 0 = false := by decide

/-- Masks with a nonzero mask at 8. -/
def silentPads : List (Pad 1) := [1, 0, 0, 0, 0, 0, 0, 0]

/-- The answer steers the strategy: the same scenario sends under 9 after an acceptance at 8,
and under 10 after silence, where the zero mask accepts it and the event holds. -/
theorem reply_steers :
    let c := exampleCase (bytes 8) (fun reply => if reply.isEmpty then bytes 10 else bytes 9)
    actual zeroHash c zeros 0 0 = bytes 8 ++ bytes 9 ∧
    outcome zeroHash c 0 0 (List.replicate 6 0) = false ∧
    actual zeroHash c silentPads 1 0 = bytes 8 ++ bytes 10 ∧
    outcome zeroHash c 1 0 (List.replicate 6 0) = true := by decide

/-- Value 1 under 8 with the tag `u` on the first route. -/
def forged (u : Pad 1) : Inputs :=
  [(0, encodeEnvelope 1 1 lab ⟨8, 0, (1, u)⟩), (1, encodeEnvelope 1 1 lab ⟨8, 1, (0, 0)⟩)]

/-- A strategy that resends the honest tag of 8 with another value. -/
def forgeCase : Scenario 1 1 1 := ⟨lab, true, 0, 0, 0, forged, fun _ _ _ => []⟩

/-- Boundary of the key assumption: with a constant hash the honest tag is the mask, so another
value passes at 8 with nonzero masks too. -/
theorem constant_forges :
    outcome zeroHash forgeCase 0x5A 0x33 (List.replicate 6 0) = true ∧
    (observeRoot zeroHash forgeCase (0x5A :: 0x33 :: List.replicate 6 0) (forged 0x5A) 8).length
      = 1 := by decide

end Examples
end Retry.RootPair
