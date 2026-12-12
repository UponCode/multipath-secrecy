import Trace

set_option autoImplicit false

/-!
# Own windows before the first decision on the attempt, against one plan (stage A3.2b.1)

`Trace.lean` describes any finite number of windows of the reference receiver. Here those windows,
before the first decision on the first root attempt of a session, are related to one plan of the
game `Veil.veilX` with a budget fixed before the view. The setting: eight shared masks, one attempt
in flight, an empty initial buffer, no check limit (`cfg.limit = none`), and a strategy `S` that
chooses its moves from the view.

## The foreign tuples, from the moves

`foreignOf m label i moves` takes the entries of `Trace.viewTuples` before the first entry of the
attempt's name `i`, with their tuples. It reads the moves and the public parameters only: no
secret state, no decision and no count of windows.

* `foreign_before` — when the target is decided, the windows before the decision are Bob's
  decisions, one after another from his state at the start, on `foreignOf` of the moves.
* `foreign_miss` — when it is not, the decisions of the whole stream are Bob's decisions on the
  same function of the moves.

Bob's decisions themselves need his state: the adversary computes the tuples, not the outcomes of
the checks.

## A budget for all views

* `budget_exists` — for every strategy there is a number `B`, fixed before any view, that bounds
  the number of moves, hence the number of foreign tuples, for every view. The views of a profile
  form a finite set; the proof does not compute `B`, and `B` has no useful size.
* `budget_not_uniform` — no one number bounds the moves of every strategy.

## The plan

`soloFor names p` is the game's own sending for a foreign tuple: at the place of its name in the
dictionary (`Stray.placeOf`), with the sum of the value shares and the sum of the tag shares, for a
number below `2^31`; nothing for a number from `2^31` or a name that no place has. A known place
whose mask Bob no longer holds (a repeated name) gets an own sending, which passes no check.
`soloList` collects them for the moves; `chain` puts them one after another before a tail, each
using one unit of the budget; `foreignNode` puts them before `Attempt.afterStart`, and
`foreignPlan` starts the attempt first, with the budget `B` fixed before the view.

* `foreignPlan_incomplete` — the plan reads at most `m` routes when the taps do and the
  continuations do.

## The game along the own sendings

`Agree` is the agreement of Bob's masks with Bob's halves of the pool through the dictionary
(`Attempt.Agree`); `Distinct` says that the numbers of the names are distinct.

* `chain_rejects` — when Bob rejects every foreign tuple (none of the target's name) and the budget
  is enough, the count of the game for the own sendings and a tail is the count of the tail with
  the budget left, from a ledger where only Bob's side changed and a pool where Bob's half was
  taken at each place of a rejected tuple. The masks agree with Bob's state after the tuples, the
  target's cell and its flight are as before, and the attempt is still in flight.
* `chain_stops` — when Bob accepts some foreign tuple, the count is, for some ledger, the verdict on
  the state marked forged times the variants of the remaining sendings: the value of a stop at an
  own sending that passes, before the tail. The theorem gives this count only, not which tuple the
  stop is at; no invariant is claimed after the stop.

## The first root attempt of a session

* `foreign_delivered` — the target is decided after the windows `pre`. Those windows are Bob's
  decisions on `foreignOf`. If Bob accepts one of them, the count at the node is the value of a stop
  with the forgery flag set, for some ledger, before `land`. If he accepts none, the count at the
  node after the start is that of `afterStart` after the own sendings, which is `land` at the
  attempt's place with the attempt in flight; Bob's decision on the target is the answer of `land`
  with Alice's mask and the edits chosen from the moves; and after `land` the masks agree for the
  dictionary with the children of the root. The node is the one after the start, with the flight
  `flightOf` given; the start itself is not unfolded here.
* `foreign_missed`, `foreign_missed_done` — `ready` fails. The whole stream is Bob's decisions on
  `foreignOf`. If Bob accepts one, the count at the node is the value of a stop with the forgery
  flag set, for some ledger, before `quiet`. Otherwise the count at the node is that of `quiet`
  after the own sendings, with the masks in agreement with Bob's state after his decisions
  (`stateRun`). With quiet fixed to .done, the verdict uses the incoming data state. This branch
  leaves the forgery flag unchanged. A free `quiet` may do anything. The flight here is that of any
  mask `a`, a generalization; the start with the shared mask is not unfolded here.

## Examples

The own sendings for 9 → 9 → 8 (twice at the place 1) and 32 → 9 → 8 (once). `accepted_undelivered`:
a set of 10 accepted while the attempt is not delivered stops the game; with a verdict that reads
the forgery flag the count at the node is one. `repeat_delivered_agrees`: 9 → 9 → 8 delivered, both
sets of 9 rejected, the masks agree after `land`.

## What is not here

* A shorter plan with only the first appearance of each root (stage A3.2b.2); the number of own
  sendings here grows with the number of foreign tuples, within the budget.
* Windows after the decision on the attempt, between attempts, more than one attempt in flight,
  the check limit, confirmations, restarts and Alice's masks.
* The transfer of the game's bounds to the executions of the devices: the budget `B` exists for
  each strategy but has no useful size, and the bounds of the game grow with it.
-/

namespace Retry
namespace Foreign

open WC (Tape tag tapes words mass)
open AuthRound (Edit)
open Multipath (combine)
open Retry.Veil (VFlight VFlights VPlan vAcc vTheir veilX veilSize)
open Retry.Receiver
open Retry.Landing
open Retry.Attempt
open Retry.Stray (placeOf placeOf_some placeOf_none soloHits solo_step veil_solo_hit
  veil_solo_miss inAir_stray decide_without_mask afterStart_incomplete land_after uniq_init
  placeOf_root)
open Retry.Trace
open Retry.Frames (Frame gather)
open Confirm.Loss (getAt)

/-! ## The foreign tuples, from the moves -/

section Inputs

variable {dB wB m : Nat}

/-- The adversary's foreign tuples, from its moves: the entries of `viewTuples` before the first
entry of the attempt's name `i`, with their tuples. It reads the moves and the public parameters
only: no secret, no decision, no count of windows. -/
def foreignOf (m : Nat) (label : Bytes) (i : Nat) (moves : List (Move dB wB)) :
    List (Nat × Tape (Body dB wB) (m + 1)) :=
  ((viewTuples m label i moves).takeWhile (fun p => p.1 != i)).filterMap
    (fun p => p.2.map (fun t => (p.1, t)))

theorem unwrap {X : Type} (xs : List (Nat × X)) :
    (xs.map (fun p => (p.1, some p.2))).filterMap (fun p => p.2.map (fun t => (p.1, t))) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (a :: ·) ih

theorem cut_at {X : Type} {n : Nat} (i : Nat) (t : Tape X n) (back : List (Nat × Tape X n)) :
    ∀ front : List (Nat × Tape X n), (∀ p ∈ front, p.1 ≠ i) →
      ((front ++ (i, t) :: back).map (hide i)).takeWhile (fun p => p.1 != i) =
        front.map (fun p => (p.1, some p.2))
  | [], _ => by simp [hide]
  | a :: front, h => by
    have ha := h a (List.mem_cons_self ..)
    rw [List.cons_append, List.map_cons, List.takeWhile_cons_of_pos (by simp [hide, ha]),
      cut_at i t back front (fun p hp => h p (List.mem_cons_of_mem a hp)), List.map_cons]
    simp [hide, ha]

theorem take_all {X : Type} {n : Nat} (i : Nat) : ∀ xs : List (Nat × Tape X n),
    (∀ p ∈ xs, p.1 ≠ i) →
      (xs.map (fun p => (p.1, some p.2))).takeWhile (fun p => p.1 != i) =
        xs.map (fun p => (p.1, some p.2))
  | [], _ => rfl
  | a :: xs, h => by
    have ha := h a (List.mem_cons_self ..)
    rw [List.map_cons, List.takeWhile_cons_of_pos (by simp [ha]),
      take_all i xs (fun p hp => h p (List.mem_cons_of_mem _ hp))]

/-- **The windows before the decision on the attempt, from the moves.** In the situation of
`Trace.before_target`, the windows before the first decision on the attempt are Bob's decisions,
one after another from his state at the start, on `foreignOf` of the moves. -/
theorem foreign_before {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (label : Bytes) (hl : label.length = 8) (routes : m + 1 ≤ 256)
    (st : State wB) (i : Nat) (lo : 8 ≤ i) (hi : i < 2 ^ 32)
    (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m)
    (pre post : List (Result dB wB)) (r : Result dB wB) (d : Decision dB wB)
    (hs : stream m (hash k) cfg label st (inputsOf label i f (S (viewOf f))) = pre ++ r :: post)
    (first : ∀ q ∈ pre, ∀ d', q.outcome ≠ .complete i d') (ho : r.outcome = .complete i d) :
    decisions pre = runDecide (m := m) (hash k) cfg st (foreignOf m label i (S (viewOf f))) ∧
    (∀ p ∈ foreignOf m label i (S (viewOf f)), p.1 ≠ i) := by
  obtain ⟨front, t, back, split, -, eq, other, -⟩ :=
    before_target hash k cfg label hl routes st i lo hi S f pre post r d hs first ho
  have e : foreignOf m label i (S (viewOf f)) = front := by
    unfold foreignOf
    rw [← tuples_from_view label i hl lo hi routes f, split, cut_at i t back front other, unwrap]
  rw [e]
  exact ⟨eq, other⟩

/-- **The attempt not delivered, from the moves.** When `ready` fails, the decisions of the whole
stream are Bob's decisions on `foreignOf` of the moves, the same function as before a delivery. -/
theorem foreign_miss {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (label : Bytes) (hl : label.length = 8) (routes : m + 1 ≤ 256)
    (st : State wB) (i : Nat) (lo : 8 ≤ i) (hi : i < 2 ^ 32)
    (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m)
    (miss : ready m label i (S (viewOf f)) (m + 1) 0 = false) :
    decisions (stream m (hash k) cfg label st (inputsOf label i f (S (viewOf f)))) =
      runDecide (m := m) (hash k) cfg st (foreignOf m label i (S (viewOf f))) ∧
    (∀ p ∈ foreignOf m label i (S (viewOf f)), p.1 ≠ i) := by
  obtain ⟨eq, other, vs⟩ := no_target hash k cfg label hl routes st i lo hi S f miss
  have e : foreignOf m label i (S (viewOf f)) =
      tuplesFrom (m + 1) [] (parsed dB wB m label (inputsOf label i f (S (viewOf f)))) := by
    unfold foreignOf
    rw [vs, take_all i _ other, unwrap]
  rw [e]
  exact ⟨eq, other⟩

end Inputs

/-! ## A budget for all views -/

section Budget

/-- Every value of an optional word of width `w`. -/
def options (w : Nat) : List (Option (BitVec w)) := none :: (words w).map some

theorem options_cover {w : Nat} (a : Option (BitVec w)) : a ∈ options w := by
  cases a with
  | none => exact List.mem_cons_self ..
  | some x => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (Counting.words_mem x))

theorem tapes_cover {w : Nat} : ∀ {n : Nat} (t : Tape (Option (BitVec w)) n),
    t ∈ tapes (options w) n
  | 0, .nil => List.mem_cons_self ..
  | _ + 1, .cons a t =>
    List.mem_flatMap.mpr ⟨a, options_cover a, List.mem_map_of_mem (tapes_cover t)⟩

/-- Every view, reachable or not, for the existence argument below. It is not meant to be
computed. -/
def allViews (dB wB m : Nat) : List (View dB wB m) :=
  (tapes (options (Wd dB wB)) (m + 1)).flatMap fun packets =>
    (tapes (options (8 * wB)) (m + 1)).map fun tags => (packets, tags)

theorem views_cover {dB wB m : Nat} (v : View dB wB m) : v ∈ allViews dB wB m :=
  List.mem_flatMap.mpr ⟨v.1, tapes_cover v.1, List.mem_map.mpr ⟨v.2, tapes_cover v.2, rfl⟩⟩

theorem bounded_on {X : Type} (g : X → Nat) (xs : List X) : ∃ b, ∀ x ∈ xs, g x ≤ b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨b, h⟩ := ih
    refine ⟨max (g a) b, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (h _ hmem) (Nat.le_max_right ..)

theorem scan_length {X : Type} (n : Nat) :
    ∀ (fs kept : List (Frame X)), (tuplesFrom n kept fs).length ≤ fs.length
  | [], _ => Nat.le_refl _
  | g :: fs, kept => by
    rw [tuplesFrom]
    cases gather g.name n 0 (kept ++ [g]) with
    | none => exact Nat.le_succ_of_le (scan_length n fs _)
    | some t => exact Nat.succ_le_succ (scan_length n fs _)

theorem foreign_length {dB wB : Nat} (m : Nat) (label : Bytes) (i : Nat)
    (moves : List (Move dB wB)) : (foreignOf m label i moves).length ≤ moves.length := by
  unfold foreignOf viewTuples
  refine Nat.le_trans (List.length_filterMap_le _ _)
    (Nat.le_trans (List.takeWhile_sublist _).length_le ?_)
  rw [List.length_map]
  exact Nat.le_trans (scan_length _ _ _)
    (Nat.le_trans (List.length_filterMap_le _ _) (List.length_filterMap_le _ _))

/-- **A budget for all views.** For every strategy there is one number, fixed before any view,
that bounds the number of moves, hence the number of foreign tuples, for every view. The views of
a profile form a finite set; the number is not computed and has no useful size. One number for all
strategies does not exist (`budget_not_uniform`). -/
theorem budget_exists {dB wB m : Nat} (S : View dB wB m → List (Move dB wB)) :
    ∃ B : Nat, ∀ v : View dB wB m, (S v).length ≤ B ∧
      ∀ (label : Bytes) (i : Nat), (foreignOf m label i (S v)).length ≤ B := by
  obtain ⟨B, h⟩ := bounded_on (fun v => (S v).length) (allViews dB wB m)
  exact ⟨B, fun v => ⟨h v (views_cover v), fun label i =>
    Nat.le_trans (foreign_length m label i (S v)) (h v (views_cover v))⟩⟩

/-- No one number bounds the moves of every strategy, even for one small profile. -/
theorem budget_not_uniform (B : Nat) :
    ∃ S : View 1 1 1 → List (Move 1 1), ∀ v, B < (S v).length :=
  ⟨fun _ => List.replicate (B + 1) (.own (0, [])), by simp⟩

end Budget

/-! ## The plan: own sendings for the foreign tuples, then the attempt -/

section Plan

variable {dB wB m : Nat}

/-- The game's own sending for a foreign tuple: at the place of its name in the dictionary, with
the sum of the value shares and the sum of the tag shares, for a number below `2^31`; nothing for
a number from `2^31` or a name that no place has. -/
def soloFor (names : List Devices.Name) (p : Nat × Tape (Body dB wB) (m + 1)) :
    Option (Nat × RawB dB wB × BitVec (8 * wB)) :=
  if p.1 < 2 ^ 31 then
    (placeOf names p.1).map fun q => (q, combine (firsts p.2), combine (seconds p.2))
  else none

theorem soloFor_some (names : List Devices.Name) (p : Nat × Tape (Body dB wB) (m + 1))
    (z : Nat × RawB dB wB × BitVec (8 * wB)) (h : soloFor names p = some z) :
    p.1 < 2 ^ 31 ∧ ∃ q, placeOf names p.1 = some q ∧
      z = (q, combine (firsts p.2), combine (seconds p.2)) := by
  unfold soloFor at h
  by_cases h31 : p.1 < 2 ^ 31
  · rw [ite_eq_left h31] at h
    cases hq : placeOf names p.1 with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq] at h
      cases h
      exact ⟨h31, q, rfl, rfl⟩
  · rw [ite_eq_right h31] at h; cases h

theorem soloFor_none (names : List Devices.Name) (p : Nat × Tape (Body dB wB) (m + 1))
    (h : soloFor names p = none) : 2 ^ 31 ≤ p.1 ∨ placeOf names p.1 = none := by
  unfold soloFor at h
  by_cases h31 : p.1 < 2 ^ 31
  · rw [ite_eq_left h31] at h
    right
    cases hq : placeOf names p.1 with
    | none => rfl
    | some q => rw [hq] at h; cases h
  · left; omega

/-- The own sendings of the plan for the moves: one for each foreign tuple whose name has a place,
in order. -/
def soloList (m : Nat) (label : Bytes) (names : List Devices.Name) (wire : Nat)
    (moves : List (Move dB wB)) : List (Nat × RawB dB wB × BitVec (8 * wB)) :=
  (foreignOf m label wire moves).filterMap (soloFor names)

/-- The own sendings one after another, then `tail`; the budget `r` of further steps decreases
with each. When the budget is spent the remaining sendings are dropped. -/
def chain {e q : Nat} (tail : (r : Nat) → VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q) :
    (r : Nat) → List (Nat × RawB dB wB × BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q
  | r, [] => tail r
  | 0, _ :: _ => tail 0
  | r + 1, x :: rest => .solo x.1 x.2.1 x.2.2 (chain tail r rest)

/-- What the plan does after the start, given the view `v`: the own sendings of `soloList`, then
`Attempt.afterStart`. The continuations after `land` are given for every remaining budget. -/
def foreignNode {e r q : Nat} (label : Bytes) (names : List Devices.Name) (wire place : Nat)
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (v : View dB wB m) : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q :=
  chain (fun r' => afterStart label wire place S echo (next r') (absent r') (quiet r') v) r
    (soloList m label names wire (S v))

/-- The plan of one attempt with the adversary's own windows before its delivery: start at the
place `place` reading `taps`, then `foreignNode`, with the budget `r` fixed before the view. -/
def foreignPlan {e r q : Nat} (label : Bytes) (names : List Devices.Name) (wire place : Nat)
    (taps : Tape Bool (m + 1)) (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (refused : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q) :
    VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q :=
  .start place taps
    (fun po to => foreignNode (r := r) label names wire place S echo next absent quiet (po, to))
    refused

theorem chain_incomplete {e q : Nat}
    (tail : (r : Nat) → VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (ht : ∀ r, (tail r).Incomplete) :
    ∀ (r : Nat) (xs : List (Nat × RawB dB wB × BitVec (8 * wB))), (chain tail r xs).Incomplete
  | r, [] => by rw [chain]; exact ht r
  | 0, _ :: _ => ht 0
  | r + 1, _ :: rest => chain_incomplete tail ht r rest

/-- The plan reads at most `m` routes when the taps do and the continuations do. -/
theorem foreignPlan_incomplete {e r q : Nat} (label : Bytes) (names : List Devices.Name)
    (wire place : Nat) (taps : Tape Bool (m + 1)) (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (refused : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q)
    (ht : Multipath.tapped taps ≤ m) (hn : ∀ r' v acc rp, (next r' v acc rp).Incomplete)
    (ha : ∀ r' v, (absent r' v).Incomplete) (hq : ∀ r' v, (quiet r' v).Incomplete)
    (hr : refused.Incomplete) :
    (foreignPlan label names wire place taps S echo next absent quiet refused).Incomplete :=
  ⟨ht, fun _ _ => chain_incomplete _
    (fun r' => afterStart_incomplete label wire place S echo _ _ _ _ (hn r' _) (ha r' _)
      (hq r' _)) _ _, hr⟩

/-- Bob's state after his decisions on the tuples one after another. -/
def stateRun (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) :
    State wB → List (Nat × Tape (Body dB wB) (m + 1)) → State wB
  | st, [] => st
  | st, p :: rest => stateRun hash cfg (decideRound (m := m) hash cfg st p.1 p.2).2 rest

/-- When the completed windows `pre` are Bob's decisions on the tuples `F`, Bob's state after
`pre` is his state after `F`. -/
theorem stateAfter_run (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) :
    ∀ (pre : List (Result dB wB)) (st : State wB) (F : List (Nat × Tape (Body dB wB) (m + 1))),
      (∀ q ∈ pre, ∃ n d, q.outcome = .complete n d) →
      decisions pre = runDecide (m := m) hash cfg st F →
      stateAfter st pre = stateRun (m := m) hash cfg st F
  | [], st, F, _, h => by
    have : F.length = 0 := by
      rw [← runDecide_length hash cfg st F, ← h]; rfl
    rw [List.length_eq_zero_iff] at this
    subst this
    rfl
  | q :: pre, st, F, all, h => by
    obtain ⟨n, d, ho⟩ := all q (List.mem_cons_self ..)
    rw [decisions_complete q pre n d ho] at h
    cases F with
    | nil => simp [runDecide] at h
    | cons p F =>
      simp only [runDecide, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, -, hs⟩, rest⟩ := h
      show stateAfter q.state pre = stateRun hash cfg (decideRound (m := m) hash cfg st p.1 p.2).2 F
      rw [hs]
      exact stateAfter_run hash cfg pre _ F (fun q' h' => all q' (List.mem_cons_of_mem _ h')) rest

end Plan

/-! ## The game along the own sendings -/

section Run

variable {dB wB m : Nat}

/-- The numbers of the names of the dictionary are distinct. -/
def Distinct (names : List Devices.Name) : Prop :=
  ∀ p q x y, getAt p names = some x → getAt q names = some y → Pilot.rank x = Pilot.rank y → p = q

/-- Bob accepts only a name below `2^31` under which he holds a mask. -/
theorem accepts_decide (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (st : State wB)
    (n : Nat) (t : Tape (Body dB wB) (m + 1))
    (h : accepts (decideRound (m := m) hash cfg st n t).1 = true) :
    n < 2 ^ 31 ∧ (maskOf st.masks n).isSome = true := by
  by_cases h31 : 2 ^ 31 ≤ n
  · rw [decide_noChildren hash cfg st n t h31] at h; cases h
  · refine ⟨by omega, ?_⟩
    cases hm : maskOf st.masks n with
    | some _ => rfl
    | none =>
      rcases (decide_without_mask (m := m) hash cfg st n t hm).1 with e | e | e <;> rw [e] at h <;>
        cases h

/-- A rejected or skipped foreign tuple keeps the masks in agreement with the pool after the
plan's step for it. -/
theorem skip_agree (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (names : List Devices.Name) (P : List (MCell (8 * wB))) (st : State wB)
    (A : Agree names P st.masks) (x : Nat × Tape (Body dB wB) (m + 1))
    (hs : soloFor names x = none) :
    Agree names P (decideRound (m := m) hash cfg st x.1 x.2).2.masks := by
  rcases soloFor_none names x hs with h31 | pl
  · rw [decide_noChildren hash cfg st x.1 x.2 h31]; exact A
  · exact (Stray.window_unnamed (m := m) hash cfg names P st A x.1 (placeOf_none _ _ pl) x.2).2.2

variable {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K) (cfg : Config)
  (nolimit : cfg.limit = none)
  (h : BitVec (8 * dB) → BitVec (8 * wB)) (codes : List (BitVec (8 * dB)))
  (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch →
    Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m → List (BitVec (8 * dB)) → Bool)
  (mm : Resume.Memo) (air lost : List Nat) (g : Fidelity.Watch)
  (st : Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m) (hist : List (BitVec (8 * dB)))
  {e q : Nat} (tail : (r : Nat) → VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
  (fl : VFlights (Wd dB wB) (8 * wB) m) (names : List Devices.Name) (dist : Distinct names)

include nolimit dist in
/-- **All foreign tuples rejected.** With the masks in agreement and the budget enough for the
own sendings, when Bob rejects every foreign tuple (none of the name `wire`), the count of the game
for the own sendings and then `tail` is the count of `tail` with the budget left, from a ledger
where only Bob's side changed and a pool where Bob's half was taken at each place of a rejected
tuple; the masks agree with Bob's state after the tuples, and the cell at the place `j` of `wire`
and the flight there are as before; the pool keeps its length. -/
theorem chain_rejects (j : Nat) (yj : Devices.Name) (hj : getAt j names = some yj)
    (wire : Nat) (hjr : Pilot.rank yj = wire) :
    ∀ (L : List (Nat × Tape (Body dB wB) (m + 1))) (r : Nat) (s : Resume.Sys)
      (P : List (MCell (8 * wB))) (bst : State wB),
      (L.filterMap (soloFor names)).length ≤ r → Agree names P bst.masks →
      (∀ p ∈ L, p.1 ≠ wire) →
      (∀ x ∈ runDecide (m := m) (hash k) cfg bst L, accepts x.2.1 = false) →
      ∃ (s' : Resume.Sys) (P' : List (MCell (8 * wB))),
        veilX hash h codes W k s mm air lost g st hist (chain tail r (L.filterMap (soloFor names)))
            P fl =
          veilX hash h codes W k s' mm air lost g st hist
            (tail (r - (L.filterMap (soloFor names)).length)) P' fl ∧
        Agree names P' (stateRun (m := m) (hash k) cfg bst L).masks ∧
        Resume.look (none, none) j P' = Resume.look (none, none) j P ∧
        Await.inAir s' air j = Await.inAir s air j ∧ P'.length = P.length
  | [], r, s, P, bst, _, A, _, _ => ⟨s, P, by simp [chain], A, rfl, rfl, rfl⟩
  | x :: L, r, s, P, bst, len, A, other, rej => by
    have room : atLimit cfg bst.checks = false := by simp [atLimit, nolimit]
    have rx : accepts (decideRound (m := m) (hash k) cfg bst x.1 x.2).1 = false :=
      rej _ (List.mem_cons_self ..)
    have rL : ∀ y ∈ runDecide (m := m) (hash k) cfg
        (decideRound (m := m) (hash k) cfg bst x.1 x.2).2 L, accepts y.2.1 = false :=
      fun y hy => rej y (List.mem_cons_of_mem _ hy)
    have oL : ∀ p ∈ L, p.1 ≠ wire := fun p hp => other p (List.mem_cons_of_mem _ hp)
    cases hs : soloFor names x with
    | none =>
      have fm : (x :: L).filterMap (soloFor names) = L.filterMap (soloFor names) := by
        simp [hs]
      rw [fm] at len ⊢
      exact chain_rejects j yj hj wire hjr L r s P _ len
        (skip_agree (hash k) cfg names P bst A x hs) oL rL
    | some z =>
      obtain ⟨h31, p, pl, rfl⟩ := soloFor_some names x z hs
      have fm : (x :: L).filterMap (soloFor names) =
          (p, combine (firsts x.2), combine (seconds x.2)) :: L.filterMap (soloFor names) := by
        simp [hs]
      rw [fm] at len ⊢
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at len; omega⟩
      obtain ⟨y, hy, hr⟩ := placeOf_some names x.1 p pl
      have uniq : ∀ q' y', getAt q' names = some y' → Pilot.rank y' = Pilot.rank y → q' = p :=
        fun q' y' hq hr' => dist q' p y' y hq hy hr'
      have step := solo_step (m := m) (hash k) cfg names P bst A p y hy uniq (by omega) room x.2
      rw [hr] at step
      have miss := step.1.symm.trans rx
      have A1 := step.2 miss
      have pj : p ≠ j := by
        intro e; subst e
        obtain rfl : y = yj := Option.some.inj (hy.symm.trans hj)
        exact other x (List.mem_cons_self ..) (hr.symm.trans hjr)
      obtain ⟨s', P', ev, A', lk, air', pl'⟩ := chain_rejects j yj hj wire hjr L r'
        (Resume.step s (.stray p)) _ _ (by simp at len; omega) A1 oL rL
      refine ⟨s', P', ?_, A', ?_, ?_, by rw [pl', Resume.upd_length]⟩
      · show veilX hash h codes W k s mm air lost g st hist
          (.solo p _ _ (chain tail r' (L.filterMap (soloFor names)))) P fl = _
        rw [veil_solo_miss hash h codes W k s mm air lost g st hist p _ _ _ P fl miss, ev,
          List.length_cons, Nat.add_sub_add_right]
      · rw [lk, Resume.look_upd (none, none) _ rfl, ite_eq_right (Ne.symm pj)]
      · rw [air', inAir_stray]

include nolimit dist in
/-- **The first accepted foreign tuple stops the game.** With the masks in agreement and the
budget enough for the own sendings, when Bob accepts some foreign tuple, the count of the game for
the own sendings and then `tail` is, for some ledger, the verdict on the state marked forged times
the variants of the remaining sendings: the value of a stop at an own sending that passes, before
`tail`. Which tuple the stop is at is not part of the statement. -/
theorem chain_stops :
    ∀ (L : List (Nat × Tape (Body dB wB) (m + 1))) (r : Nat) (s : Resume.Sys)
      (P : List (MCell (8 * wB))) (bst : State wB),
      (L.filterMap (soloFor names)).length ≤ r → Agree names P bst.masks →
      (∃ x ∈ runDecide (m := m) (hash k) cfg bst L, accepts x.2.1 = true) →
      ∃ s' : Resume.Sys,
        veilX hash h codes W k s mm air lost g st hist (chain tail r (L.filterMap (soloFor names)))
            P fl =
          (if W s' air lost g ⟨st.cells, true, st.log⟩ hist then 1 else 0) *
            veilSize (Wd dB wB) (8 * wB) m ^ e
  | [], _, _, _, _, _, _, hx => by simp [runDecide] at hx
  | x :: L, r, s, P, bst, len, A, hx => by
    have room : atLimit cfg bst.checks = false := by simp [atLimit, nolimit]
    by_cases acc : accepts (decideRound (m := m) (hash k) cfg bst x.1 x.2).1 = true
    · obtain ⟨h31, hm⟩ := accepts_decide (hash k) cfg bst x.1 x.2 acc
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hm
      obtain ⟨p0, y0, hy0, hr0⟩ := A.2 x.1 b hb
      cases pl : placeOf names x.1 with
      | none => exact absurd hr0 (placeOf_none _ _ pl p0 y0 hy0)
      | some p =>
        have hs : soloFor names x = some (p, combine (firsts x.2), combine (seconds x.2)) := by
          simp [soloFor, h31, pl]
        have fm : (x :: L).filterMap (soloFor names) =
            (p, combine (firsts x.2), combine (seconds x.2)) :: L.filterMap (soloFor names) := by
          simp [hs]
        rw [fm] at len ⊢
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at len; omega⟩
        obtain ⟨y, hy, hr⟩ := placeOf_some names x.1 p pl
        have uniq : ∀ q' y', getAt q' names = some y' → Pilot.rank y' = Pilot.rank y → q' = p :=
          fun q' y' hq hr' => dist q' p y' y hq hy hr'
        have step := solo_step (m := m) (hash k) cfg names P bst A p y hy uniq (by omega) room x.2
        rw [hr] at step
        refine ⟨s, ?_⟩
        exact veil_solo_hit hash h codes W k s mm air lost g st hist p _ _ _ P fl
          (step.1.symm.trans acc)
    · have rx : accepts (decideRound (m := m) (hash k) cfg bst x.1 x.2).1 = false := by
        simpa using acc
      have hL : ∃ y ∈ runDecide (m := m) (hash k) cfg
          (decideRound (m := m) (hash k) cfg bst x.1 x.2).2 L, accepts y.2.1 = true := by
        obtain ⟨y, hy, ya⟩ := hx
        simp only [runDecide, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact absurd ya (by simp [rx])
        · exact ⟨y, hy, ya⟩
      cases hs : soloFor names x with
      | none =>
        have fm : (x :: L).filterMap (soloFor names) = L.filterMap (soloFor names) := by
          simp [hs]
        rw [fm] at len ⊢
        exact chain_stops L r s P _ len (skip_agree (hash k) cfg names P bst A x hs) hL
      | some z =>
        obtain ⟨h31, p, pl, rfl⟩ := soloFor_some names x z hs
        have fm : (x :: L).filterMap (soloFor names) =
            (p, combine (firsts x.2), combine (seconds x.2)) :: L.filterMap (soloFor names) := by
          simp [hs]
        rw [fm] at len ⊢
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at len; omega⟩
        obtain ⟨y, hy, hr⟩ := placeOf_some names x.1 p pl
        have uniq : ∀ q' y', getAt q' names = some y' → Pilot.rank y' = Pilot.rank y → q' = p :=
          fun q' y' hq hr' => dist q' p y' y hq hy hr'
        have step := solo_step (m := m) (hash k) cfg names P bst A p y hy uniq (by omega) room x.2
        rw [hr] at step
        have miss := step.1.symm.trans rx
        obtain ⟨s', ev⟩ := chain_stops L r' (Resume.step s (.stray p)) _ _
          (by simp at len; omega) (step.2 miss) hL
        refine ⟨s', ?_⟩
        show veilX hash h codes W k s mm air lost g st hist
          (.solo p _ _ (chain tail r' (L.filterMap (soloFor names)))) P fl = _
        rw [veil_solo_miss hash h codes W k s mm air lost g st hist p _ _ _ P fl miss, ev]

end Run

/-! ## Own windows before the first root attempt's decision, against the plan -/

section Session

variable {dB wB m : Nat}

/-- Numbers of the initial dictionary are distinct. -/
theorem distinct_init : Distinct (Devices.winit 8).names := by
  intro p q x y hx hy hr
  obtain ⟨_, rfl⟩ := getAt_roots 8 p x hx
  obtain ⟨_, rfl⟩ := getAt_roots 8 q y hy
  change 8 + p = 8 + q at hr
  omega

/-- The budget fixed for all views bounds the plan's own sendings. -/
theorem soloList_length (label : Bytes) (names : List Devices.Name) (wire : Nat)
    (moves : List (Move dB wB)) :
    (soloList m label names wire moves).length ≤ moves.length :=
  Nat.le_trans (List.length_filterMap_le _ _) (foreign_length m label wire moves)

/-- **Own windows, then the attempt delivered.** From the start of a session without a check
limit: the attempt is started at the root place `j` of its name `wire` with the flight the game
creates; the plan `foreignNode` has a budget `B` fixed before the view and bounding the moves of
`S` for every view (`budget_exists`). In the device's stream from an empty buffer, the windows
`pre` decide on other names and the window `r` decides first on `wire`. Then:

* the windows of `pre` are Bob's decisions on `foreignOf` of the moves, which the adversary
  computes from its moves;
* if Bob accepts one of them, the count of the game at the node after the start is, for some
  ledger, the verdict on the state marked forged times the variants of the remaining sendings:
  the value of a stop at an own sending that passes, before `land`;
* if Bob accepts none, the count at the node is the count of `afterStart` after the own sendings,
  from a ledger where the attempt is still in flight and a pool where Bob's halves were taken at
  the places of the rejected tuples; `afterStart` is `land` at `j`; Bob's decision on `wire` is the
  answer of `land` with Alice's mask `a` and the edits chosen from the moves; and after the game's
  `land` the masks agree for the dictionary with the children of `root j`, for either answer to
  Alice.

Repeated names, names no place has and names from `2^31` are among the foreign tuples. -/
theorem foreign_delivered {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (nolimit : cfg.limit = none) (label : Bytes) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (pads : List (BitVec (8 * wB))) (count : pads.length = 8)
    (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB))
    (hp : pads[j]? = some a) (checks : Nat) (taps : Tape Bool (m + 1))
    (P : Tape (BitVec (Wd dB wB)) (m + 1)) (sm : Tape (BitVec (8 * wB)) m)
    (S : View dB wB m → List (Move dB wB)) (B : Nat) (budget : ∀ v, (S v).length ≤ B)
    (pre post : List (Result dB wB)) (r : Result dB wB) (d : Decision dB wB)
    (hs : stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
      (inputsOf label wire (flightOf hash k a taps P sm)
        (S (viewOf (flightOf hash k a taps P sm)))) = pre ++ r :: post)
    (first : ∀ q ∈ pre, ∀ d', q.outcome ≠ .complete wire d')
    (ho : r.outcome = .complete wire d)
    (h : BitVec (8 * dB) → BitVec (8 * wB)) (codes : List (BitVec (8 * dB)))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch →
      Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m → List (BitVec (8 * dB)) → Bool)
    (mm : Resume.Memo) (lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m) (hist : List (BitVec (8 * dB)))
    {e q : Nat}
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (fl : VFlights (Wd dB wB) (8 * wB) m) :
    decisions pre = runDecide (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩
      (foreignOf m label wire (S (viewOf (flightOf hash k a taps P sm)))) ∧
    ((∃ x ∈ decisions pre, accepts x.2.1 = true) →
      ∃ s' : Resume.Sys,
        veilX hash h codes W k (Resume.init 8) mm [j] lost g st hist
            (foreignNode (r := B) label (Devices.winit 8).names wire j S echo next absent quiet
              (viewOf (flightOf hash k a taps P sm)))
            (startPool j (commonPool pads)) (Defer.upd fl j (some (flightOf hash k a taps P sm))) =
          (if W s' [j] lost g ⟨st.cells, true, st.log⟩ hist then 1 else 0) *
            veilSize (Wd dB wB) (8 * wB) m ^ e) ∧
    ((∀ x ∈ decisions pre, accepts x.2.1 = false) →
      ∃ (s' : Resume.Sys) (P' : List (MCell (8 * wB))),
        veilX hash h codes W k (Resume.init 8) mm [j] lost g st hist
            (foreignNode (r := B) label (Devices.winit 8).names wire j S echo next absent quiet
              (viewOf (flightOf hash k a taps P sm)))
            (startPool j (commonPool pads)) (Defer.upd fl j (some (flightOf hash k a taps P sm))) =
          veilX hash h codes W k s' mm [j] lost g st hist
            (afterStart label wire j S echo
              (next (B - (soloList m label (Devices.winit 8).names wire
                (S (viewOf (flightOf hash k a taps P sm)))).length))
              (absent (B - (soloList m label (Devices.winit 8).names wire
                (S (viewOf (flightOf hash k a taps P sm)))).length))
              (quiet (B - (soloList m label (Devices.winit 8).names wire
                (S (viewOf (flightOf hash k a taps P sm)))).length))
              (viewOf (flightOf hash k a taps P sm)))
            P' (Defer.upd fl j (some (flightOf hash k a taps P sm))) ∧
        Await.inAir s' [j] j = true ∧
        landsAt j (afterStart label wire j S echo
              (next (B - (soloList m label (Devices.winit 8).names wire
                (S (viewOf (flightOf hash k a taps P sm)))).length))
              (absent (B - (soloList m label (Devices.winit 8).names wire
                (S (viewOf (flightOf hash k a taps P sm)))).length))
              (quiet (B - (soloList m label (Devices.winit 8).names wire
                (S (viewOf (flightOf hash k a taps P sm)))).length))
              (viewOf (flightOf hash k a taps P sm))) = true ∧
        d = landAnswer hash k (some a) (flightOf hash k a taps P sm)
          (chooseEdits m label wire (S (viewOf (flightOf hash k a taps P sm)))).1
          (chooseEdits m label wire (S (viewOf (flightOf hash k a taps P sm)))).2 wire ∧
        ∀ ack, Agree ((Devices.winit 8).names ++ [.kid (.root j) false, .kid (.root j) true])
          (landPool hash k P' j (flightOf hash k a taps P sm)
            (chooseEdits m label wire (S (viewOf (flightOf hash k a taps P sm)))).1
            (chooseEdits m label wire (S (viewOf (flightOf hash k a taps P sm)))).2 ack)
          r.state.masks) := by
  obtain ⟨hj, rfl⟩ := binds_init j wire bind
  obtain ⟨dec, other⟩ := foreign_before hash k cfg label hl routes ⟨numbered 8 pads, checks⟩
    (8 + j) (by omega) (by omega) S _ pre post r d hs first ho
  obtain ⟨-, -, -, -, -, -, -, -, rdy, hd2⟩ := before_target hash k cfg label hl routes
    ⟨numbered 8 pads, checks⟩ (8 + j) (by omega) (by omega) S _ pre post r d hs first ho
  have A0 := agree_start _ _ _ (agree_init pads count) j
  have len : ((foreignOf m label (8 + j) (S (viewOf (flightOf hash k a taps P sm)))).filterMap
      (soloFor (Devices.winit 8).names)).length ≤ B :=
    Nat.le_trans (soloList_length label _ _ _) (budget _)
  refine ⟨dec, fun acc => ?_, fun rej => ?_⟩
  · rw [dec] at acc
    exact chain_stops (hash := hash) (k := k) (cfg := cfg) (nolimit := nolimit) (h := h)
      (codes := codes) (W := W) (mm := mm) (air := [j]) (lost := lost) (g := g) (st := st)
      (hist := hist) (tail := fun r' => afterStart label (8 + j) j S echo (next r') (absent r')
        (quiet r') (viewOf (flightOf hash k a taps P sm)))
      (fl := Defer.upd fl j (some (flightOf hash k a taps P sm)))
      (names := (Devices.winit 8).names) (dist := distinct_init) _ B (Resume.init 8) _ _ len A0
      acc
  · rw [dec] at rej
    obtain ⟨s', P', ev, A', lk, air', pl'⟩ := chain_rejects (hash := hash) (k := k) (cfg := cfg)
      (nolimit := nolimit) (h := h) (codes := codes) (W := W) (mm := mm) (air := [j])
      (lost := lost) (g := g) (st := st) (hist := hist)
      (tail := fun r' => afterStart label (8 + j) j S echo (next r') (absent r') (quiet r')
        (viewOf (flightOf hash k a taps P sm)))
      (fl := Defer.upd fl j (some (flightOf hash k a taps P sm)))
      (names := (Devices.winit 8).names) (dist := distinct_init) j (.root j)
      (Devices.roots_at 8 j hj) (8 + j) rfl _ B (Resume.init 8) _ _ len A0 other rej
    have all := windows_decide_before (hash k) cfg label _ [] _ _ pre post r hs
    have sa := stateAfter_run (hash k) cfg pre ⟨numbered 8 pads, checks⟩ _ all dec
    rw [sa] at hd2
    have keep : maskOf (stateRun (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩
        (foreignOf m label (8 + j) (S (viewOf (flightOf hash k a taps P sm))))).masks (8 + j) =
        maskOf (numbered 8 pads) (8 + j) := by
      have e1 : maskOf (stateRun (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩
          (foreignOf m label (8 + j) (S (viewOf (flightOf hash k a taps P sm))))).masks (8 + j) =
          (Resume.look (none, none) j P').2 := A'.1 j (.root j) (Devices.roots_at 8 j hj)
      have e0 : maskOf (numbered 8 pads) (8 + j) =
          (Resume.look (none, none) j (startPool j (commonPool pads))).2 :=
        A0.1 j (.root j) (Devices.roots_at 8 j hj)
      rw [e1, lk, ← e0]
    have plen : P'.length = 8 := by
      rw [pl', startPool, Resume.upd_length, commonPool_length, count]
    obtain ⟨dd, agr⟩ := land_after hash k cfg nolimit pads j hj a hp P' plen _ A' keep _ _ _ d
      r.state hd2
    refine ⟨s', P', ev, ?_, ?_, dd, agr⟩
    · rw [air']; exact inAir_first j hj
    · unfold afterStart
      rw [rdy]
      simp [landsAt]

/-- **Own windows, the attempt not delivered.** In the same setting, when `ready` fails for the
moves: the decisions of the whole stream are Bob's decisions on `foreignOf` of the moves; if Bob
accepts one of them, the count at the node is, for some ledger, the value of a stop with the
forgery flag set, before `quiet`; if he accepts none, the count at the node is the count of
`quiet` after the own sendings, from a ledger where the attempt is still in flight and a pool that
agrees with Bob's masks after his decisions (`stateRun`). With `quiet` fixed to `.done`, the
verdict uses the incoming data state; this branch leaves the forgery flag unchanged
(`foreign_missed_done`). The mask `a` of the flight is any; the start is not unfolded here. -/
theorem foreign_missed {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (nolimit : cfg.limit = none) (label : Bytes) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (pads : List (BitVec (8 * wB))) (count : pads.length = 8)
    (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB))
    (checks : Nat) (taps : Tape Bool (m + 1))
    (P : Tape (BitVec (Wd dB wB)) (m + 1)) (sm : Tape (BitVec (8 * wB)) m)
    (S : View dB wB m → List (Move dB wB)) (B : Nat) (budget : ∀ v, (S v).length ≤ B)
    (miss : ready m label wire (S (viewOf (flightOf hash k a taps P sm))) (m + 1) 0 = false)
    (h : BitVec (8 * dB) → BitVec (8 * wB)) (codes : List (BitVec (8 * dB)))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch →
      Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m → List (BitVec (8 * dB)) → Bool)
    (mm : Resume.Memo) (lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m) (hist : List (BitVec (8 * dB)))
    {e q : Nat}
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (fl : VFlights (Wd dB wB) (8 * wB) m) :
    decisions (stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
        (inputsOf label wire (flightOf hash k a taps P sm)
          (S (viewOf (flightOf hash k a taps P sm))))) =
      runDecide (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩
        (foreignOf m label wire (S (viewOf (flightOf hash k a taps P sm)))) ∧
    ((∃ x ∈ runDecide (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩
        (foreignOf m label wire (S (viewOf (flightOf hash k a taps P sm)))),
        accepts x.2.1 = true) →
      ∃ s' : Resume.Sys,
        veilX hash h codes W k (Resume.init 8) mm [j] lost g st hist
            (foreignNode (r := B) label (Devices.winit 8).names wire j S echo next absent quiet
              (viewOf (flightOf hash k a taps P sm)))
            (startPool j (commonPool pads)) (Defer.upd fl j (some (flightOf hash k a taps P sm))) =
          (if W s' [j] lost g ⟨st.cells, true, st.log⟩ hist then 1 else 0) *
            veilSize (Wd dB wB) (8 * wB) m ^ e) ∧
    ((∀ x ∈ runDecide (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩
        (foreignOf m label wire (S (viewOf (flightOf hash k a taps P sm)))),
        accepts x.2.1 = false) →
      ∃ (s' : Resume.Sys) (P' : List (MCell (8 * wB))),
        veilX hash h codes W k (Resume.init 8) mm [j] lost g st hist
            (foreignNode (r := B) label (Devices.winit 8).names wire j S echo next absent quiet
              (viewOf (flightOf hash k a taps P sm)))
            (startPool j (commonPool pads)) (Defer.upd fl j (some (flightOf hash k a taps P sm))) =
          veilX hash h codes W k s' mm [j] lost g st hist
            (quiet (B - (soloList m label (Devices.winit 8).names wire
                (S (viewOf (flightOf hash k a taps P sm)))).length)
              (viewOf (flightOf hash k a taps P sm)))
            P' (Defer.upd fl j (some (flightOf hash k a taps P sm))) ∧
        Await.inAir s' [j] j = true ∧
        Agree (Devices.winit 8).names P'
          (stateRun (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩
            (foreignOf m label wire (S (viewOf (flightOf hash k a taps P sm))))).masks) := by
  obtain ⟨hj, rfl⟩ := binds_init j wire bind
  obtain ⟨dec, other⟩ := foreign_miss hash k cfg label hl routes ⟨numbered 8 pads, checks⟩
    (8 + j) (by omega) (by omega) S _ miss
  have A0 := agree_start _ _ _ (agree_init pads count) j
  have len : ((foreignOf m label (8 + j) (S (viewOf (flightOf hash k a taps P sm)))).filterMap
      (soloFor (Devices.winit 8).names)).length ≤ B :=
    Nat.le_trans (soloList_length label _ _ _) (budget _)
  refine ⟨dec, fun acc => ?_, fun rej => ?_⟩
  · exact chain_stops (hash := hash) (k := k) (cfg := cfg) (nolimit := nolimit) (h := h)
      (codes := codes) (W := W) (mm := mm) (air := [j]) (lost := lost) (g := g) (st := st)
      (hist := hist) (tail := fun r' => afterStart label (8 + j) j S echo (next r') (absent r')
        (quiet r') (viewOf (flightOf hash k a taps P sm)))
      (fl := Defer.upd fl j (some (flightOf hash k a taps P sm)))
      (names := (Devices.winit 8).names) (dist := distinct_init) _ B (Resume.init 8) _ _ len A0
      acc
  · obtain ⟨s', P', ev, A', -, air', -⟩ := chain_rejects (hash := hash) (k := k) (cfg := cfg)
      (nolimit := nolimit) (h := h) (codes := codes) (W := W) (mm := mm) (air := [j])
      (lost := lost) (g := g) (st := st) (hist := hist)
      (tail := fun r' => afterStart label (8 + j) j S echo (next r') (absent r') (quiet r')
        (viewOf (flightOf hash k a taps P sm)))
      (fl := Defer.upd fl j (some (flightOf hash k a taps P sm)))
      (names := (Devices.winit 8).names) (dist := distinct_init) j (.root j)
      (Devices.roots_at 8 j hj) (8 + j) rfl _ B (Resume.init 8) _ _ len A0 other rej
    refine ⟨s', P', ?_, by rw [air']; exact inAir_first j hj, A'⟩
    rw [← no_target_quiet label (8 + j) j S echo (next _) (absent _) (quiet _) _ miss]
    exact ev

/-- With `quiet` fixed to `.done` and every foreign tuple rejected, the plan ends after the own
sendings: the count at `.done` is the verdict on the incoming data state, with the forgery flag
unchanged, times `veilSize ^ e`. -/
theorem foreign_missed_done {e : Nat} (h' : BitVec (8 * dB) → BitVec (8 * wB)) {K : Type}
    (hash : K → RawB dB wB → BitVec (8 * wB)) (codes : List (BitVec (8 * dB)))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch →
      Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m → List (BitVec (8 * dB)) → Bool)
    (k : K) (s : Resume.Sys) (mm : Resume.Memo) (air lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m) (hist : List (BitVec (8 * dB)))
    {r q : Nat} (pool : List (MCell (8 * wB))) (fl : VFlights (Wd dB wB) (8 * wB) m) :
    veilX hash h' codes W k s mm air lost g st hist
        (.done : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q) pool fl =
      (if W s air lost g st hist then 1 else 0) * veilSize (Wd dB wB) (8 * wB) m ^ e := rfl

end Session

/-! ## Examples -/

section Examples

open Retry.Stray (mid code_outcome)
open Retry.Trace (h0)

/-- The flight the game's `start` creates at the place 0 of `pads8` for the small examples. -/
def ff : Flight 1 1 1 :=
  flightOf (fun _ : Unit => zeroHash) () 0 toy.taps toy.packets (.cons 0 .nil)

/-- A verdict that reads the forgery flag. -/
def verdict (_ : Resume.Sys) (_ _ : List Nat) (_ : Fidelity.Watch) (s : Data.State 8 8 8 8 1)
    (_ : List (BitVec 8)) : Bool := s.bad

-- The plan's own sendings: one at the place 1 for each set of 9, none for 32.
example : (soloList 1 lab (Devices.winit 8).names 8 (mid 9 ++ mid 9 ++ honestMoves 2 0)).map
    (·.1) = [1, 1] := by decide
example : (soloList 1 lab (Devices.winit 8).names 8 (mid 32 ++ mid 9 ++ honestMoves 2 0)).map
    (·.1) = [1] := by decide
example : (foreignOf 1 lab 8 (mid 32 ++ mid 9 ++ honestMoves 2 0)).map (·.1) = [32, 9] := by
  decide

/-- **An own set accepted, the attempt not delivered.** The set of the name 10 passes with the
zero mask of the place 2; the attempt 8 has one route only. The game stops at the own sending at
the place 2, before `quiet`: with the verdict reading the forgery flag, the count at the node is
one. -/
theorem accepted_undelivered :
    veilX (fun _ : Unit => zeroHash) (fun _ => 0) [] verdict () (Resume.init 8) [] [0] []
        Fidelity.Watch.start ⟨[], false, []⟩ []
        (foreignNode (e := 0) (r := 3) (q := 0) lab (Devices.winit 8).names 8 0
          (fun _ => mid 10 ++ h0) (fun _ _ z => z) (fun _ _ _ _ => .done) (fun _ _ => .done)
          (fun _ _ => .done) (viewOf ff))
        (startPool 0 (commonPool pads8)) (Defer.upd (fun _ => none) 0 (some ff)) = 1 := by
  obtain ⟨-, stop, -⟩ := foreign_missed (fun _ : Unit => zeroHash) () ⟨none, true⟩ rfl lab rfl
    (by decide) pads8 rfl 0 8 (binds_root 0 (by decide)) 0 0 toy.taps toy.packets (.cons 0 .nil)
    (fun _ => mid 10 ++ h0) 3 (fun _ => by decide) (by decide) (fun _ => 0) [] verdict [] []
    Fidelity.Watch.start ⟨[], false, []⟩ [] (e := 0) (q := 0) (fun _ _ z => z)
    (fun _ _ _ _ => .done) (fun _ _ => .done) (fun _ _ => .done) (fun _ => none)
  have any : (runDecide (m := 1) zeroHash ⟨none, true⟩ ⟨numbered 8 pads8, 0⟩
      (foreignOf 1 lab 8 (mid 10 ++ h0))).any (fun x => accepts x.2.1) = true := by decide
  obtain ⟨s', ev⟩ := stop (by simpa using any)
  refine ev.trans ?_
  simp [verdict]

/-- **9 → 9 → 8 delivered, against the plan.** Two sets of 9 before the attempt 8, both rejected
(the first with a wrong tag, the second without a mask): after the plan's two own sendings at the
place 1 and the game's `land` at the place 0, the masks agree with the device's after its three
decisions. -/
theorem repeat_delivered_agrees : ∃ P' : List (MCell 8),
    Agree ((Devices.winit 8).names ++ [.kid (.root 0) false, .kid (.root 0) true])
      (landPool (fun _ : Unit => zeroHash) () P' 0 ff
        (chooseEdits 1 lab 8 (mid 9 ++ mid 9 ++ honestMoves 2 0)).1
        (chooseEdits 1 lab 8 (mid 9 ++ mid 9 ++ honestMoves 2 0)).2 true)
      (stateAfter ⟨numbered 8 pads8, 0⟩ (stream 1 zeroHash ⟨none, true⟩ lab
        ⟨numbered 8 pads8, 0⟩ (inputsOf lab 8 ff (mid 9 ++ mid 9 ++ honestMoves 2 0)))).masks := by
  have hc : (stream 1 zeroHash ⟨none, true⟩ lab ⟨numbered 8 pads8, 0⟩
      (inputsOf lab 8 ff (mid 9 ++ mid 9 ++ honestMoves 2 0))).map code =
      [(9, 3), (9, 2), (8, 4)] := by decide
  obtain ⟨r1, r2, r3, hs, c1, c2, c3⟩ : ∃ r1 r2 r3, stream 1 zeroHash ⟨none, true⟩ lab
      ⟨numbered 8 pads8, 0⟩ (inputsOf lab 8 ff (mid 9 ++ mid 9 ++ honestMoves 2 0)) =
      [r1, r2, r3] ∧ code r1 = (9, 3) ∧ code r2 = (9, 2) ∧ code r3 = (8, 4) := by
    generalize stream 1 zeroHash ⟨none, true⟩ lab ⟨numbered 8 pads8, 0⟩
      (inputsOf lab 8 ff (mid 9 ++ mid 9 ++ honestMoves 2 0)) = xs at hc
    rcases xs with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, rest⟩⟩⟩⟩ <;> simp at hc
    exact ⟨r1, r2, r3, rfl, hc.1, hc.2.1, hc.2.2⟩
  obtain ⟨d3, h3⟩ := (code_outcome r3 8).2.2 c3
  have o1 := (code_outcome r1 9).2.1 c1
  have o2 := (code_outcome r2 9).1 c2
  obtain ⟨-, -, rej⟩ := foreign_delivered (fun _ : Unit => zeroHash) () ⟨none, true⟩ rfl lab rfl
    (by decide) pads8 rfl 0 8 (binds_root 0 (by decide)) 0 rfl 0 toy.taps toy.packets
    (.cons 0 .nil) (fun _ => mid 9 ++ mid 9 ++ honestMoves 2 0) 6 (fun _ => by decide)
    [r1, r2] [] r3 d3 hs
    (by
      intro q hq d' e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [o1] at e; cases e
      · rw [o2] at e; cases e)
    h3 (fun _ => 0) [] verdict [] [] Fidelity.Watch.start ⟨[], false, []⟩ [] (e := 0) (q := 0)
    (fun _ _ z => z) (fun _ _ _ _ => .done) (fun _ _ => .done) (fun _ _ => .done) (fun _ => none)
  obtain ⟨_, P', -, -, -, -, agr⟩ := rej (by
    rw [decisions_complete r1 _ 9 _ o1, decisions_complete r2 _ 9 _ o2]
    intro x hx
    simp only [decisions, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl)
  refine ⟨P', ?_⟩
  rw [hs]
  exact agr true

end Examples

end Foreign
end Retry
