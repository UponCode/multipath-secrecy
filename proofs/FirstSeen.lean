import Foreign

set_option autoImplicit false

/-!
# First appearances only: seven own sendings before the target decision (stage A3.2b.2)

`Foreign.lean` relates any finite number of the adversary's own windows, before the first decision
on the first root attempt of a session, to a plan that puts one own sending for each foreign tuple
whose name has a place; its budget exists for each strategy but has no useful size. Here the plan
keeps only the first own sending at each of the seven other root places, and its budget is fixed:
seven own sendings, one step for `land`, and the `start` before them. The setting is the same:
eight shared masks, one attempt in flight, an empty initial buffer, a label of 8 bytes, at most 256
routes, no check limit. The plan reads the moves and the public dictionary only; the secret state
is used to analyse the result, never to choose the plan.

## The shorter list

`thin av xs` keeps the first sending at each place of `av` and drops later ones; `available j` is
the root places other than the target's `j`; `short` is `thin (available j)` of
`Foreign.soloList` for the moves.

* `eligible` — every own sending of `soloList` is at a place of `available j`.
* `seven` — the shorter list has at most seven sendings, for any moves.

## Repeats after a rejection change nothing

`Dead p s P`: Bob's half of the cell at `p` is empty and Bob's slot at `p` in the ledger is fixed by
`burn`. `walk` follows own sendings in order and returns the first one that passes (with its key
and tag), and the ledger and pool there, or the ledger and pool after all of them.

* `dead_step`, `dead_after` — at a dead place the own sending leaves the whole ledger `Resume.Sys`
  and the pool unchanged, and after a rejection the place is dead and stays dead through later
  rejections.
* `walk_thin`, `walk_short` — dropping the repeats does not change the result of `walk`.

## The game along the shorter list

* `chain_eval` — for any tail, the count of the game for own sendings and then the tail is
  `finish` of the tail with the exact budget left and the result of `walk`: the value of a stop
  with the forgery flag set at the first passing sending, or the count of the tail from the ledger
  and pool after all of them.
* `short_eval` — the same for the shorter list with the budget seven, in terms of `walk` of the
  full list.
* `shortPlan`, `short_incomplete` — the plan with `start`, the shorter list and the closed tail
  (`quiet` and every continuation after `land` is `.done`) has the type with budget eight and reads
  at most `m` routes when the taps do.
* `plan_eq`, `plan_eq_exists` — with closed continuations, the count of the shorter plan equals the
  count of `Foreign.foreignPlan` with any budget `B` bounding the moves of the strategy, from a
  state where the start is allowed and Alice holds a mask at `j`, including the start and both sums
  over the randomness; for every strategy such a `B` exists. With a tail that reads the budget left
  the counts can differ (`tail_matters`).
* `session_eval` — from the start of a session, the count of the shorter plan is the sum over the
  randomness of the attempt of `finish` of the closed tail and `walk` of the shorter list, with the
  shared mask at `j`. No strategy-dependent budget appears.

## The receiver

`firstAccepted` is the name of the first accepted decision; `named` is the name of the place of
the first passing sending.

* `receiver_walk`, `receiver_short` — the receiver's first accepted foreign tuple has the name of
  the place where `walk` of the plan's sendings stops (the full sending, ledger and pool are
  compared between game walks only); when there is none, the masks agree with the
  pool after `walk`. `prefix_agree` — the masks agree after every rejected prefix of the foreign
  tuples.
* `short_frame` — `walk` of the shorter list keeps the target's cell and the pool's length, and the
  attempt stays in flight.
* `short_delivered`, `short_node_delivered` — with the target decided after the windows `pre`: the
  wire name of the first accepted decision in `pre` agrees with the name obtained from `walk`; if
  there is none, the decision on the target
  is the answer of `land` with Alice's mask and the masks agree after `land`, from the pool after
  `walk`. The node selects the forgery-stop branch exactly when there is an accepted decision in
  the prefix `pre`. Otherwise its count is the count of the closed tail after `walk`. The two
  counts can coincide, for instance for a verdict that is always false.
* `short_missed`, `short_node_missed` — without delivery the prefix is the whole stream; when no
  decision is accepted, the masks agree with Bob's state after the stream (`stateAfter`), a final
  incomplete window included (`incomplete_state`, `end_windows`, `end_run`).

## Examples

`all_seven`: repeats, a name without a place and the target leave the seven other places once
each. `first_hit`: after two rejected sets of 9, a set of 10 passes. `order_matters`: the first
appearance, not the last, has to be kept. `tail_matters`: a tail that spends the budget left can
tell the shorter plan from the full one.

## What is not here

* The seven sendings bound the plan of the game in this model of the first root attempt; they do
  not bound the receiver's checks, its work or the inputs it reads. The receiver's counter of
  checks is a separate quantity.
* Windows after the decision on the attempt, several attempts, the check limit, confirmations,
  restarts, Alice's masks.
* The transfer of the game's bounds to the executions of the devices: the event of the receiver
  and the event of the game, and their distributions, are not related here.
-/

namespace Retry.FirstSeen

open WC (Tape)
open Multipath (combine)
open Retry.Veil (VPlan VFlights veilX veilSize)
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Stray Retry.Trace Retry.Foreign
open Confirm.Loss (getAt)

variable {d w m : Nat}
/-- An own sending of the plan: the place, the key and the tag. -/
abbrev Send (d w : Nat) := Nat × RawB d w × BitVec (8 * w)
/-- A pool of the game. -/
abbrev Pool (w : Nat) := List (MCell (8 * w))
/-- The result of `walk`: the first passing sending, if any, the ledger and the pool. -/
abbrev Walked (d w : Nat) := Option (Send d w) × Resume.Sys × Pool w

/-- Keep exactly the first sending at each initially available place. -/
def thin (av : List Nat) : List (Send d w) → List (Send d w)
  | [] => []
  | x :: xs => if x.1 ∈ av then x :: thin (av.erase x.1) xs else thin av xs

theorem thin_length (av : List Nat) (xs : List (Send d w)) : (thin av xs).length ≤ av.length := by
  induction xs generalizing av with
  | nil => simp [thin]
  | cons x xs ih =>
    rw [thin]
    split
    next hx =>
      have a := ih (av.erase x.1)
      rw [List.length_erase_of_mem hx] at a
      have b := List.length_pos_of_mem hx
      rw [List.length_cons]
      omega
    next => exact ih av

theorem prefix_test {X : Type} (f : X → Bool) (x : X) (xs : List X)
    (mem : x ∈ xs.takeWhile f) : f x = true := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    by_cases h : f a = true
    · simp [List.takeWhile, h] at mem
      rcases mem with rfl | m
      · exact h
      · exact ih m
    · simp [List.takeWhile, h] at mem

/-- The root places other than the target's place `j`. -/
def available (j : Nat) := (List.range 8).erase j

theorem eligible (label : Bytes) (wire j : Nat) (bind : Binds (Devices.winit 8).names j wire)
    (moves : List (Move d w)) (x : Send d w)
    (mem : x ∈ soloList m label (Devices.winit 8).names wire moves) : x.1 ∈ available j := by
  obtain ⟨p, hp, hs⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, q, pl, rfl⟩ := soloFor_some _ p x hs
  obtain ⟨y, hy, hr⟩ := placeOf_some _ _ _ pl
  obtain ⟨hq, rfl⟩ := getAt_roots 8 q y hy
  change 8 + q = p.1 at hr
  obtain ⟨z, hz, he⟩ := List.mem_filterMap.mp hp
  have no := prefix_test _ _ _ hz
  have eq : z.1 = p.1 := by
    cases e : z.2 <;> simp [e] at he
    cases he
    rfl
  have nw : z.1 ≠ wire := by simpa using no
  have bj := (binds_init j wire bind).2
  exact (List.mem_erase_of_ne (show q ≠ j by omega)).mpr (List.mem_range.mpr hq)

theorem seven (j : Nat) (hj : j < 8) (xs : List (Send d w)) :
    (thin (available j) xs).length ≤ 7 := by
  have h := thin_length (available j) xs
  rwa [available, List.length_erase_of_mem (List.mem_range.mpr hj), List.length_range] at h

/-- After a miss, both updates at that place are idempotent. -/
def Dead (p : Nat) (s : Resume.Sys) (P : Pool w) : Prop :=
  (Resume.look (none, none) p P).2 = none ∧
  Resume.burn (Resume.look .off p s.bob.masks) = Resume.look .off p s.bob.masks

/-- The pool after an own sending at `p` that does not pass: Bob's half is taken. -/
def cut (p : Nat) (P : Pool w) := Resume.upd (fun cl : MCell (8*w) => (takeSolo cl).2) p P

theorem unchanged {X : Type} (dflt : X) (f : X → X) :
    ∀ (xs : List X) (p : Nat), f (Resume.look dflt p xs) = Resume.look dflt p xs →
      Resume.upd f p xs = xs
  | [], _, _ => rfl
  | x :: xs, 0, h => congrArg (fun a => a :: xs) (show f x = x from h)
  | x :: xs, p+1, h => congrArg (x :: ·) (unchanged dflt f xs p h)

theorem dead_step (p : Nat) (s : Resume.Sys) (P : Pool w) (h : Dead p s P) :
    Resume.step s (.stray p) = s ∧ cut p P = P := by
  refine ⟨?_, upd_takeSolo_none p P h.1⟩
  simp only [Resume.step, unchanged .off Resume.burn s.bob.masks p h.2]

theorem dead_after (p q : Nat) (s : Resume.Sys) (P : Pool w) (h : p = q ∨ Dead p s P) :
    Dead p (Resume.step s (.stray q)) (cut q P) := by
  simp only [Dead, cut, Resume.step,
    Resume.look_upd (none, none) (fun cl : MCell (8*w) => (takeSolo cl).2) rfl,
    Resume.look_upd .off Resume.burn rfl]
  by_cases e : p = q
  · simp only [ite_eq_left e]
    exact ⟨rfl, by cases Resume.look .off p s.bob.masks <;> rfl⟩
  · simp only [ite_eq_right e]
    exact h.resolve_left e

/-- Return the first passing sending (including its key and tag), the ledger and the pool
at the stopping point. A hit stops before performing the miss updates. -/
def walk (H : RawB d w → BitVec (8*w)) (s : Resume.Sys) (P : Pool w) :
    List (Send d w) → Walked d w
  | [] => (none, s, P)
  | x :: xs =>
    if soloHits H x.2.1 x.2.2 (Resume.look (none, none) x.1 P).2 then (some x, s, P)
    else walk H (Resume.step s (.stray x.1)) (cut x.1 P) xs

theorem walk_thin (H : RawB d w → BitVec (8*w)) (xs : List (Send d w))
    (av : List Nat) (s : Resume.Sys) (P : Pool w)
    (inv : ∀ x ∈ xs, x.1 ∉ av → Dead x.1 s P) :
    walk H s P (thin av xs) = walk H s P xs := by
  induction xs generalizing av s P with
  | nil => rfl
  | cons x xs ih =>
    rw [thin]
    split
    next hx =>
      rw [walk, walk]
      split
      · rfl
      · apply ih
        intro y hy hn
        apply dead_after
        by_cases e : y.1 = x.1
        · exact .inl e
        · exact .inr (inv y (.tail _ hy) (fun h => hn ((List.mem_erase_of_ne e).mpr h)))
    next hx =>
      have D := inv x (.head _) hx
      obtain ⟨a,b⟩ := dead_step _ _ _ D
      conv => rhs; rw [walk, D.1, a, b]
      exact ih av s P (fun y hy => inv y (.tail _ hy))

variable {K : Type} (hash : K → RawB d w → BitVec (8*w)) (k : K)
  (h : BitVec (8*d) → BitVec (8*w)) (codes : List (BitVec (8*d)))
  (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch →
    Data.State (8*d) (8*w) (8*w) (8*w) m → List (BitVec (8*d)) → Bool)
  (mm : Resume.Memo) (air lost : List Nat) (g : Fidelity.Watch)
  (st : Data.State (8*d) (8*w) (8*w) (8*w) m) (hist : List (BitVec (8*d)))
  {e q : Nat} (fl : VFlights (Wd d w) (8*w) m)

/-- Plans at the widths of the device. -/
abbrev Plan (d w m e r q : Nat) := VPlan (8*d) (8*w) (8*w) (8*w) m e r q

/-- The count after `walk`: the value of a stop with the forgery flag set at the first passing
sending, or the count of the tail from the ledger and pool after all sendings. -/
def finish {r : Nat} (t : Plan d w m e r q) (res : Walked d w) : Nat :=
  if res.1.isSome then
    (if W res.2.1 air lost g ⟨st.cells, true, st.log⟩ hist then 1 else 0) *
      veilSize (Wd d w) (8*w) m ^ e
  else veilX hash h codes W k res.2.1 mm air lost g st hist t res.2.2 fl

theorem chain_eval (tail : (r : Nat) → Plan d w m e (r+1) q) (xs : List (Send d w))
    (s : Resume.Sys) (P : Pool w) (r : Nat) (len : xs.length ≤ r) :
    veilX hash h codes W k s mm air lost g st hist (chain tail r xs) P fl =
      finish hash k h codes W mm air lost g st hist fl (tail (r - xs.length))
        (walk (hash k) s P xs) := by
  induction xs generalizing s P r with
  | nil => simp [chain, walk, finish]
  | cons x xs ih =>
    cases r with
    | zero => simp at len
    | succ r =>
      rw [chain, List.length_cons, Nat.add_sub_add_right, walk]
      split
      next hit =>
        rw [veil_solo_hit hash h codes W k s mm air lost g st hist _ _ _ _ P fl hit]
        rfl
      next miss =>
        rw [veil_solo_miss hash h codes W k s mm air lost g st hist _ _ _ _ P fl
          (Bool.eq_false_iff.mpr miss)]
        exact ih _ _ _ (Nat.le_of_succ_le_succ len)

variable (label : Bytes) (wire j : Nat)
  (S : View d w m → List (Move d w))
  (echo : View d w m → Bool → Option (BitVec (8*w)) → Option (BitVec (8*w)))

/-- The own sendings of `Foreign.soloList` for the moves of the view. -/
def sends (v : View d w m) : List (Send d w) :=
  soloList m label (Devices.winit 8).names wire (S v)

/-- The first own sending at each other root place, in order. -/
def short (v : View d w m) : List (Send d w) :=
  thin (available j) (sends label wire S v)

theorem walk_short (v : View d w m) (bind : Binds (Devices.winit 8).names j wire)
    (s : Resume.Sys) (P : Pool w) :
    walk (hash k) s P (short label wire j S v) = walk (hash k) s P (sends label wire S v) := by
  apply walk_thin
  exact fun x hx hn => absurd (eligible (m := m) label wire j bind (S v) x hx) hn

/-- The exact residual budget is exposed for arbitrary continuations. -/
theorem short_eval (v : View d w m) (bind : Binds (Devices.winit 8).names j wire)
    (s : Resume.Sys) (P : Pool w) (tail : (r : Nat) → Plan d w m e (r+1) q) :
    veilX hash h codes W k s mm air lost g st hist (chain tail 7 (short label wire j S v)) P fl =
      finish hash k h codes W mm air lost g st hist fl
        (tail (7 - (short label wire j S v).length))
        (walk (hash k) s P (sends label wire S v)) := by
  rw [chain_eval hash k h codes W mm air lost g st hist fl tail (short label wire j S v) s P 7
    (seven j (binds_init j wire bind).1 (sends label wire S v)), walk_short _ _ _ _ _ _ _ bind]

/-- The tail of one attempt with every continuation and `quiet` fixed to `.done`. -/
def closed (v : View d w m) (r : Nat) : Plan d w m 0 (r+1) 0 :=
  afterStart label wire j S echo (fun _ _ _ => .done) (fun _ => .done) (fun _ => .done) v

/-- The plan with the shorter list: start at `j`, at most seven own sendings, then the closed
tail; budget eight. -/
def shortPlan (taps : Tape Bool (m+1)) : Plan d w m 1 8 0 :=
  .start j taps (fun po to => chain (closed label wire j S echo (po,to)) 7
    (short label wire j S (po,to))) .done

theorem short_incomplete (taps : Tape Bool (m+1)) (ht : Multipath.tapped taps ≤ m) :
    (shortPlan label wire j S echo taps).Incomplete :=
  ⟨ht, fun po to => chain_incomplete (closed label wire j S echo (po,to))
    (fun r => afterStart_incomplete (e := 0) (r := r) (q := 0) label wire j S echo
    (fun _ _ _ => .done) (fun _ => .done) (fun _ => .done) (po,to)
    (fun _ _ => trivial) trivial trivial) _ _, trivial⟩

theorem closed_eq (v : View d w m) (s : Resume.Sys) (P : Pool w) (r b : Nat) :
    veilX hash h codes W k s mm air lost g st hist (closed label wire j S echo v r) P fl =
    veilX hash h codes W k s mm air lost g st hist (closed label wire j S echo v b) P fl := by
  unfold closed afterStart
  split <;> rfl

theorem node_eq (v : View d w m) (bind : Binds (Devices.winit 8).names j wire)
    (s : Resume.Sys) (P : Pool w) (B : Nat) (len : (sends label wire S v).length ≤ B) :
    veilX hash h codes W k s mm air lost g st hist
        (chain (closed label wire j S echo v) 7 (short label wire j S v)) P fl =
      veilX hash h codes W k s mm air lost g st hist
        (chain (closed label wire j S echo v) B (sends label wire S v)) P fl := by
  rw [short_eval hash k h codes W mm air lost g st hist fl label wire j S v bind,
    chain_eval hash k h codes W mm air lost g st hist fl _ _ _ _ _ len]
  unfold finish
  split
  · rfl
  · exact closed_eq hash k h codes W mm air lost g st hist fl label wire j S echo v _ _ _ _

/-- `Foreign.foreignPlan` with closed continuations and budget `B`. -/
def fullPlan (taps : Tape Bool (m+1)) (B : Nat) : Plan d w m 1 (B+1) 0 :=
  foreignPlan label (Devices.winit 8).names wire j taps S echo
    (fun _ _ _ _ => .done) (fun _ _ => .done) (fun _ _ => .done) .done

/-- Comparison includes start and the sum over both packet and tag-share randomness.
The bound B for the old plan is chosen before any observation. -/
theorem plan_eq (taps : Tape Bool (m+1)) (bind : Binds (Devices.winit 8).names j wire)
    (s : Resume.Sys) (P : Pool w) (a : BitVec (8*w))
    (ok : Await.mayStart s air j = true) (ha : (Resume.look (none, none) j P).1 = some a)
    (B : Nat) (bound : ∀ v, (S v).length ≤ B) :
    veilX hash h codes W k s mm air lost g st hist (shortPlan label wire j S echo taps) P fl =
    veilX hash h codes W k s mm air lost g st hist (fullPlan label wire j S echo taps B) P fl := by
  unfold shortPlan fullPlan foreignPlan
  rw [veil_go hash h codes W k s mm air lost g st hist j taps _ _ P fl a ok ha,
      veil_go hash h codes W k s mm air lost g st hist j taps _ _ P fl a ok ha]
  apply congrArg
  funext packets
  apply congrArg
  funext sm
  have len : ∀ v, (sends label wire S v).length ≤ B := fun v =>
    Nat.le_trans (soloList_length (m := m) label _ wire (S v)) (bound v)
  exact node_eq hash k h codes W mm (j :: air) lost g st hist _ label wire j S echo _ bind s _ B
    (len _)

/-- Wire name of the first accepted decision, with none for an entirely rejected prefix. -/
def firstAccepted : List (Nat × Decision d w × State w) → Option Nat
  | [] => none
  | x :: xs => if accepts x.2.1 then some x.1 else firstAccepted xs

/-- The name of the place of the first passing sending of `walk`. -/
def named (res : Walked d w) := res.1.map (fun x => 8 + x.1)

theorem receiver_walk (H : RawB d w → BitVec (8*w)) (cfg : Config) (nolimit : cfg.limit = none)
    (L : List (Nat × Tape (Body d w) (m+1))) (bst : State w) (s : Resume.Sys) (P : Pool w)
    (A : Agree (Devices.winit 8).names P bst.masks) :
    let res := walk H s P (L.filterMap (soloFor (Devices.winit 8).names))
    firstAccepted (runDecide (m := m) H cfg bst L) = named res ∧
      (res.1 = none →
        Agree (Devices.winit 8).names res.2.2 (stateRun (m := m) H cfg bst L).masks) := by
  induction L generalizing bst s P with
  | nil => exact ⟨rfl, fun _ => A⟩
  | cons x xs ih =>
    have room : atLimit cfg bst.checks = false := by simp [atLimit, nolimit]
    cases hs : soloFor (Devices.winit 8).names x with
    | none =>
      have no : accepts (decideRound (m := m) H cfg bst x.1 x.2).1 ≠ true := by
        intro acc
        obtain ⟨hi, hm⟩ := accepts_decide H cfg bst x.1 x.2 acc
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hm
        obtain ⟨p, y, hy, hr⟩ := A.2 x.1 b hb
        rcases soloFor_none _ x hs with big | out
        · omega
        · exact placeOf_none _ _ out p y hy hr
      simp only [runDecide, firstAccepted, ite_eq_right no, List.filterMap_cons, hs, stateRun]
      exact ih _ s P (skip_agree H cfg _ P bst A x hs)
    | some z =>
      obtain ⟨hi, p, pl, rfl⟩ := soloFor_some _ x z hs
      obtain ⟨y, hy, hr⟩ := placeOf_some _ _ _ pl
      have uniq : ∀ q y', getAt q (Devices.winit 8).names = some y' →
          Pilot.rank y' = Pilot.rank y → q = p := fun q y' hq eq => distinct_init q p y' y hq hy eq
      have step := solo_step (m := m) H cfg _ P bst A p y hy uniq (by omega) room x.2
      rw [hr] at step
      obtain ⟨_, rfl⟩ := getAt_roots 8 p y hy
      change 8 + p = x.1 at hr
      simp only [runDecide, firstAccepted, List.filterMap_cons, hs, stateRun, step.1, walk]
      split
      next hit => exact ⟨congrArg some hr.symm, by intro impossible; cases impossible⟩
      next no => exact ih _ (Resume.step s (.stray p)) _ (step.2 (Bool.eq_false_iff.mpr no))

theorem receiver_short (v : View d w m) (bind : Binds (Devices.winit 8).names j wire)
    (cfg : Config) (nolimit : cfg.limit = none) (bst : State w) (s : Resume.Sys) (P : Pool w)
    (A : Agree (Devices.winit 8).names P bst.masks) :
    let res := walk (hash k) s P (short label wire j S v)
    let L := foreignOf m label wire (S v)
    firstAccepted (runDecide (m := m) (hash k) cfg bst L) = named res ∧
      (res.1 = none → Agree (Devices.winit 8).names res.2.2
        (stateRun (m := m) (hash k) cfg bst L).masks) := by
  rw [walk_short hash k label wire j S v bind]
  exact receiver_walk _ cfg nolimit _ bst s P A

theorem walk_frame (H : RawB d w → BitVec (8*w)) (s : Resume.Sys) (P : Pool w)
    (xs : List (Send d w)) (other : ∀ x ∈ xs, x.1 ≠ j) :
    let R := walk H s P xs
    Resume.look (none, none) j R.2.2 = Resume.look (none, none) j P ∧
    Await.inAir R.2.1 air j = Await.inAir s air j ∧ R.2.2.length = P.length := by
  induction xs generalizing s P with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    rw [walk]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨lk, ia, len⟩ := ih (Resume.step s (.stray x.1)) (cut x.1 P)
        (fun y hy => other y (.tail _ hy))
      refine ⟨lk.trans ?_, ia.trans (inAir_stray ..), len.trans (Resume.upd_length ..)⟩
      unfold cut
      rw [Resume.look_upd (none, none) _ rfl, ite_eq_right (Ne.symm (other x (.head _)))]

theorem short_frame (v : View d w m) (bind : Binds (Devices.winit 8).names j wire)
    (s : Resume.Sys) (P : Pool w) :
    let R := walk (hash k) s P (short label wire j S v)
    Resume.look (none, none) j R.2.2 = Resume.look (none, none) j P ∧
    Await.inAir R.2.1 air j = Await.inAir s air j ∧ R.2.2.length = P.length := by
  rw [walk_short hash k label wire j S v bind]
  apply walk_frame
  intro x hx eq
  have hmem := eligible (m := m) label wire j bind (S v) x hx
  rw [eq, available] at hmem
  have h : ∀ i : Fin 8, i.val ∉ (List.range 8).erase i.val := by decide
  exact h ⟨j, (binds_init j wire bind).1⟩ hmem

theorem named_none (R : Walked d w) (h : named R = none) : R.1 = none := by
  simpa [named] using h

section Examples

theorem all_seven : (short lab 8 0 (fun _ => mid 9 ++ mid 9 ++ mid 10 ++ mid 11 ++
    mid 32 ++ mid 12 ++ mid 13 ++ mid 14 ++ mid 15 ++ mid 8 ++ mid 9) (viewOf ff)).map
    (·.1) = [1,2,3,4,5,6,7] := by decide

theorem first_hit : named (walk zeroHash (Resume.init 8) (startPool 0 (commonPool pads8))
    (short lab 8 0 (fun _ => mid 9 ++ mid 9 ++ mid 10 ++ mid 11 ++ h0) (viewOf ff))) =
    some 10 := by decide

/-- Both chains start with budget 2. The tail spends one more step on a passing
sending at place 2 only when the residual budget is positive. -/
def dependentTail : (r : Nat) → Plan 1 1 1 0 (r+1) 0
  | 0 => .done
  | _ + 1 => .solo 2 0 0 .done

/-- The count of the game for own sendings with budget two and `dependentTail`. -/
def probe (xs : List (Send 1 1)) : Nat :=
  veilX (fun _ : Unit => zeroHash) (fun _ => 0) [] verdict () (Resume.init 8) [] [0] []
    Fidelity.Watch.start ⟨[], false, []⟩ [] (chain dependentTail 2 xs)
    (startPool 0 (commonPool pads8)) (Defer.upd (fun _ => none) 0 (some ff))

theorem tail_matters :
    probe [(1,0,0),(1,0,0)] = 0 ∧ probe (thin (available 0) [(1,0,0),(1,0,0)]) = 1 := by decide

end Examples

/-- Incomplete windows can be dropped when reading the final state from decisions. -/
theorem incomplete_state (H : RawB d w → BitVec (8*w)) (cfg : Config)
    (buf : Buffer (Body d w)) (bst : State w) (inputs : List (Nat × Bytes)) :
    (window m H cfg label buf bst inputs).outcome = .incomplete →
    (window m H cfg label buf bst inputs).state = bst := by
  induction inputs generalizing buf with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    rw [window]
    split
    · exact ih _
    · dsimp only
      split
      · intro h; cases h
      · exact ih _

/-- Bob's state after the last decision of a list, or `bst`. -/
def endState (bst : State w) : List (Nat × Decision d w × State w) → State w
  | [] => bst
  | x :: xs => endState x.2.2 xs

theorem end_windows (H : RawB d w → BitVec (8*w)) (cfg : Config) (fuel : Nat)
    (buf : Buffer (Body d w)) (bst : State w) (inputs : List (Nat × Bytes)) :
    stateAfter bst (windows m H cfg label fuel buf bst inputs) =
      endState bst (decisions (windows m H cfg label fuel buf bst inputs)) := by
  induction fuel generalizing buf bst inputs with
  | zero => rfl
  | succ fuel ih =>
    rw [windows]
    have step : ∀ rest : List (Receiver.Result d w),
        let r := window m H cfg label buf bst inputs
        endState bst (decisions (r :: rest)) = endState r.state (decisions rest) := by
      intro rest
      dsimp only
      cases ho : (window m H cfg label buf bst inputs).outcome with
      | complete n dec => rw [decisions_complete _ _ _ _ ho, endState]
      | incomplete =>
        simp [decisions, ho, incomplete_state label H cfg buf bst inputs ho]
    split
    · rw [stateAfter, step]
      exact ih _ _ _
    · rw [stateAfter, step]
      rfl

theorem end_run (H : RawB d w → BitVec (8*w)) (cfg : Config)
    (bst : State w) (L : List (Nat × Tape (Body d w) (m+1))) :
    endState bst (runDecide (m := m) H cfg bst L) = stateRun (m := m) H cfg bst L := by
  induction L generalizing bst with
  | nil => rfl
  | cons x xs ih => rw [runDecide, endState, stateRun]; exact ih _

/-- If the target never completes, compare to the receiver's actual final state,
including a possible trailing incomplete window. The flight can be arbitrary. -/
theorem short_missed (cfg : Config) (nolimit : cfg.limit = none) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (bind : Binds (Devices.winit 8).names j wire)
    (bst : State w) (s : Resume.Sys) (P : Pool w) (A : Agree (Devices.winit 8).names P bst.masks)
    (f : Flight d w m) (miss : ready m label wire (S (viewOf f)) (m+1) 0 = false) :
    let R := walk (hash k) s P (short label wire j S (viewOf f))
    let rs := stream m (hash k) cfg label bst (inputsOf label wire f (S (viewOf f)))
    firstAccepted (decisions rs) = named R ∧
      (firstAccepted (decisions rs) = none →
        Agree (Devices.winit 8).names R.2.2 (stateAfter bst rs).masks) := by
  have hj := binds_init j wire bind
  obtain ⟨eq, _⟩ := foreign_miss hash k cfg label hl routes bst wire (by omega) (by omega) S f miss
  obtain ⟨nm, agree⟩ := receiver_short hash k label wire j S (viewOf f) bind cfg nolimit bst s P A
  dsimp only
  refine ⟨(congrArg firstAccepted eq).trans nm, ?_⟩
  · intro no
    rw [eq, nm] at no
    unfold stream at eq ⊢
    rw [end_windows, eq, end_run]
    exact agree (named_none _ no)

/-- On delivery, the first acceptance is identified by its wire name.
If there was none, land uses the actual residual pool of the shortened walk. -/
theorem short_delivered {dB wB : Nat} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (nolimit : cfg.limit = none) (label : Bytes) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (pads : List (BitVec (8 * wB))) (count : pads.length = 8)
    (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB))
    (hp : pads[j]? = some a) (checks : Nat) (taps : Tape Bool (m + 1))
    (P : Tape (BitVec (Wd dB wB)) (m + 1)) (sm : Tape (BitVec (8 * wB)) m)
    (S : View dB wB m → List (Move dB wB))
    (pre post : List (Receiver.Result dB wB)) (r : Receiver.Result dB wB) (d : Decision dB wB)
    (hs : stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
      (inputsOf label wire (flightOf hash k a taps P sm)
        (S (viewOf (flightOf hash k a taps P sm)))) = pre ++ r :: post)
    (first : ∀ q ∈ pre, ∀ d', q.outcome ≠ .complete wire d')
    (ho : r.outcome = .complete wire d) :
    let f := flightOf hash k a taps P sm
    let R := walk (hash k) (Resume.init 8) (startPool j (commonPool pads))
      (short label wire j S (viewOf f))
    let E := chooseEdits m label wire (S (viewOf f))
    firstAccepted (decisions pre) = named R ∧
      (firstAccepted (decisions pre) = none →
        Await.inAir R.2.1 [j] j = true ∧
        ready m label wire (S (viewOf f)) (m+1) 0 = true ∧
        d = landAnswer hash k (some a) f E.1 E.2 wire ∧
        ∀ ack, Agree ((Devices.winit 8).names ++ [.kid (.root j) false, .kid (.root j) true])
          (landPool hash k R.2.2 j f E.1 E.2 ack) r.state.masks) := by
  obtain ⟨hj, rfl⟩ := binds_init j wire bind
  let v := viewOf (flightOf hash k a taps P sm)
  let P' := (walk (hash k) (Resume.init 8) (startPool j (commonPool pads))
    (short label (8+j) j S v)).2.2
  obtain ⟨dec, _⟩ := foreign_before hash k cfg label hl routes ⟨numbered 8 pads, checks⟩
    (8 + j) (by omega) (by omega) S _ pre post r d hs first ho
  obtain ⟨-, -, -, -, -, -, -, -, rdy, hd2⟩ := before_target hash k cfg label hl routes
    ⟨numbered 8 pads, checks⟩ (8 + j) (by omega) (by omega) S _ pre post r d hs first ho
  have A0 := agree_start _ _ _ (agree_init pads count) j
  obtain ⟨nm, agr⟩ := receiver_short hash k label (8+j) j S v bind cfg nolimit
    ⟨numbered 8 pads, checks⟩ (Resume.init 8) _ A0
  refine ⟨(congrArg firstAccepted dec).trans nm, fun no => ?_⟩
  have A' := agr (named_none _ (nm.symm.trans ((congrArg firstAccepted dec).symm.trans no)))
  obtain ⟨lk, air', pl'⟩ := short_frame hash k [j] label (8+j) j S v bind (Resume.init 8)
    (startPool j (commonPool pads))
  have all := windows_decide_before (hash k) cfg label _ [] _ _ pre post r hs
  have sa := stateAfter_run (hash k) cfg pre ⟨numbered 8 pads, checks⟩ _ all dec
  rw [sa] at hd2
  change Resume.look (none, none) j P' = _ at lk
  change P'.length = _ at pl'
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
  exact ⟨air'.trans (inAir_first j hj), rdy, dd, agr⟩

/-- A real start with the shared pad at j, then exactly the short walk and a closed tail.
No large strategy-dependent bound appears in the formula. -/
theorem session_eval (taps : Tape Bool (m+1)) (bind : Binds (Devices.winit 8).names j wire)
    (pads : List (BitVec (8*w))) (count : pads.length = 8)
    (a : BitVec (8*w)) (hp : pads[j]? = some a) :
    veilX hash h codes W k (Resume.init 8) mm [] lost g st hist
        (shortPlan label wire j S echo taps) (commonPool pads) fl =
      WC.mass (WC.tapes (WC.words (Wd d w)) (m+1)) fun packets =>
      WC.mass (WC.tapes (WC.words (8*w)) m) fun sm =>
        let f := flightOf hash k a taps packets sm
        let v := viewOf f
        let xs := short label wire j S v
        finish hash k h codes W mm [j] lost g st hist (Defer.upd fl j (some f))
          (closed label wire j S echo v (7 - xs.length))
          (walk (hash k) (Resume.init 8) (startPool j (commonPool pads)) xs) := by
  obtain ⟨hj, _⟩ := binds_init j wire bind
  have ok := (initial_root pads count j hj).2.2.1
  rw [commonPool_length, count] at ok
  unfold shortPlan
  rw [veil_go hash h codes W k (Resume.init 8) mm [] lost g st hist j taps _ _ (commonPool pads)
    fl a ok (by rw [look_commonPool pads j a hp])]
  apply congrArg
  funext packets
  apply congrArg
  funext sm
  let f := flightOf hash k a taps packets sm
  let v := viewOf f
  exact chain_eval hash k h codes W mm [j] lost g st hist (Defer.upd fl j (some f))
    (closed label wire j S echo v) (short label wire j S v) (Resume.init 8)
    (startPool j (commonPool pads)) 7 (seven j hj _)

/-- The second tag would pass on a fresh mask. Keeping the last occurrence is wrong. -/
theorem order_matters :
    let run := fun xs : List (Send 1 1) =>
      named (walk zeroHash (Resume.init 8) (startPool 0 (commonPool pads8)) (thin (available 0) xs))
    run [(1,0,0),(1,0,1)] = none ∧ run [(1,0,1),(1,0,0)] = some 9 := by decide

/-! ## Direct consequences -/

section Direct

/-- The first accepted decision is none exactly when every decision rejects. -/
theorem firstAccepted_none : ∀ xs : List (Nat × Decision d w × State w),
    firstAccepted xs = none ↔ ∀ x ∈ xs, accepts x.2.1 = false
  | [] => by simp [firstAccepted]
  | x :: xs => by
    rw [firstAccepted]
    cases hx : accepts x.2.1
    · simp only [Bool.false_eq_true, ite_false]
      rw [firstAccepted_none xs]
      constructor
      · intro h y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact h y hy
      · exact fun h y hy => h y (List.mem_cons_of_mem _ hy)
    · simp only [ite_true]
      constructor
      · intro h; cases h
      · intro h
        have := h x (List.mem_cons_self ..)
        rw [hx] at this
        cases this

/-- **Agreement after every rejected prefix.** For every `n`, if Bob rejects the first `n` foreign
tuples, the masks agree with the pool after `walk` of the plan's own sendings for those tuples. -/
theorem prefix_agree (H : RawB d w → BitVec (8 * w)) (cfg : Config) (nolimit : cfg.limit = none)
    (L : List (Nat × Tape (Body d w) (m + 1))) (bst : State w) (s : Resume.Sys) (P : Pool w)
    (A : Agree (Devices.winit 8).names P bst.masks) (n : Nat)
    (rej : ∀ x ∈ runDecide (m := m) H cfg bst (L.take n), accepts x.2.1 = false) :
    Agree (Devices.winit 8).names
      (walk H s P ((L.take n).filterMap (soloFor (Devices.winit 8).names))).2.2
      (stateRun (m := m) H cfg bst (L.take n)).masks := by
  obtain ⟨nm, ag⟩ := receiver_walk H cfg nolimit (L.take n) bst s P A
  exact ag (named_none _ (nm.symm.trans ((firstAccepted_none _).mpr rej)))

/-- **One budget for the comparison.** For every strategy there is one number `B`, fixed before
any view, such that the shorter plan and `Foreign.foreignPlan` with budget `B` have the same count,
with closed continuations, from every state where the start is allowed and Alice holds a mask at
the target's place. The shorter plan itself does not depend on `B`. -/
theorem plan_eq_exists (S : View d w m → List (Move d w)) :
    ∃ B : Nat, (∀ v, (S v).length ≤ B) ∧
      ∀ {K : Type} (hash : K → RawB d w → BitVec (8 * w)) (k : K)
        (h : BitVec (8 * d) → BitVec (8 * w)) (codes : List (BitVec (8 * d)))
        (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch →
          Data.State (8 * d) (8 * w) (8 * w) (8 * w) m → List (BitVec (8 * d)) → Bool)
        (mm : Resume.Memo) (air lost : List Nat) (g : Fidelity.Watch)
        (st : Data.State (8 * d) (8 * w) (8 * w) (8 * w) m) (hist : List (BitVec (8 * d)))
        (fl : VFlights (Wd d w) (8 * w) m) (label : Bytes) (wire j : Nat)
        (echo : View d w m → Bool → Option (BitVec (8 * w)) → Option (BitVec (8 * w)))
        (taps : Tape Bool (m + 1)) (_bind : Binds (Devices.winit 8).names j wire)
        (s : Resume.Sys) (P : Pool w) (a : BitVec (8 * w))
        (_ok : Await.mayStart s air j = true) (_ha : (Resume.look (none, none) j P).1 = some a),
        veilX hash h codes W k s mm air lost g st hist (shortPlan label wire j S echo taps) P fl =
          veilX hash h codes W k s mm air lost g st hist (fullPlan label wire j S echo taps B) P
            fl := by
  obtain ⟨B, hB⟩ := budget_exists S
  exact ⟨B, fun v => (hB v).1, fun hash k h codes W mm air lost g st hist fl label wire j echo taps
    bind s P a ok ha => plan_eq hash k h codes W mm air lost g st hist fl label wire j S echo taps
      bind s P a ok ha B (fun v => (hB v).1)⟩

/-- **The node, from the receiver's decisions, without delivery.** For any flight, with the masks in
agreement: the count of the game for the shorter list and the closed tail is the value of a stop
with the forgery flag set when the receiver's stream has an accepted decision, and otherwise the
count of the closed tail with the budget left, from the ledger and pool after `walk`. -/
theorem short_node_missed (cfg : Config) (nolimit : cfg.limit = none) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (bind : Binds (Devices.winit 8).names j wire)
    (bst : State w) (s : Resume.Sys) (P : Pool w) (A : Agree (Devices.winit 8).names P bst.masks)
    (f : Flight d w m) (miss : ready m label wire (S (viewOf f)) (m + 1) 0 = false) :
    veilX hash h codes W k s mm air lost g st hist
        (chain (closed label wire j S echo (viewOf f)) 7 (short label wire j S (viewOf f))) P fl =
      if (firstAccepted (decisions (stream m (hash k) cfg label bst
          (inputsOf label wire f (S (viewOf f)))))).isSome then
        (if W (walk (hash k) s P (short label wire j S (viewOf f))).2.1 air lost g
          ⟨st.cells, true, st.log⟩ hist then 1 else 0) * veilSize (Wd d w) (8 * w) m ^ 0
      else veilX hash h codes W k (walk (hash k) s P (short label wire j S (viewOf f))).2.1 mm air
        lost g st hist (closed label wire j S echo (viewOf f)
          (7 - (short label wire j S (viewOf f)).length))
        (walk (hash k) s P (short label wire j S (viewOf f))).2.2 fl := by
  rw [chain_eval hash k h codes W mm air lost g st hist fl (closed label wire j S echo (viewOf f))
    (short label wire j S (viewOf f)) s P 7 (seven j (binds_init j wire bind).1 _)]
  have nm := (short_missed hash k label wire j S cfg nolimit hl routes bind bst s P A f miss).1
  unfold finish
  rw [nm]
  simp only [named, Option.isSome_map]

end Direct

/-- **The node, from the receiver's decisions, with delivery.** From the start of a session, with
the target decided after the windows `pre`: the count of the game at the node after the start, for
the shorter list and the closed tail, is the value of a stop with the forgery flag set when `pre`
has an accepted decision, and otherwise the count of the closed tail with the budget left, from the
ledger and pool after `walk`, where the decision on the target agrees with `land`
(`short_delivered`). -/
theorem short_node_delivered {dB wB : Nat} {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB))
    (k : K) (cfg : Config) (nolimit : cfg.limit = none) (label : Bytes) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (pads : List (BitVec (8 * wB))) (count : pads.length = 8)
    (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB))
    (hp : pads[j]? = some a) (checks : Nat) (taps : Tape Bool (m + 1))
    (P : Tape (BitVec (Wd dB wB)) (m + 1)) (sm : Tape (BitVec (8 * wB)) m)
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (pre post : List (Receiver.Result dB wB)) (r : Receiver.Result dB wB) (d : Decision dB wB)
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
    (fl : VFlights (Wd dB wB) (8 * wB) m) :
    veilX hash h codes W k (Resume.init 8) mm [j] lost g st hist
        (chain (closed label wire j S echo (viewOf (flightOf hash k a taps P sm))) 7
          (short label wire j S (viewOf (flightOf hash k a taps P sm))))
        (startPool j (commonPool pads)) (Defer.upd fl j (some (flightOf hash k a taps P sm))) =
      if (firstAccepted (decisions pre)).isSome then
        (if W (walk (hash k) (Resume.init 8) (startPool j (commonPool pads))
            (short label wire j S (viewOf (flightOf hash k a taps P sm)))).2.1 [j] lost g
          ⟨st.cells, true, st.log⟩ hist then 1 else 0) * veilSize (Wd dB wB) (8 * wB) m ^ 0
      else veilX hash h codes W k (walk (hash k) (Resume.init 8) (startPool j (commonPool pads))
          (short label wire j S (viewOf (flightOf hash k a taps P sm)))).2.1 mm [j] lost g st hist
        (closed label wire j S echo (viewOf (flightOf hash k a taps P sm))
          (7 - (short label wire j S (viewOf (flightOf hash k a taps P sm))).length))
        (walk (hash k) (Resume.init 8) (startPool j (commonPool pads))
          (short label wire j S (viewOf (flightOf hash k a taps P sm)))).2.2
        (Defer.upd fl j (some (flightOf hash k a taps P sm))) := by
  rw [chain_eval hash k h codes W mm [j] lost g st hist
    (Defer.upd fl j (some (flightOf hash k a taps P sm)))
    (closed label wire j S echo (viewOf (flightOf hash k a taps P sm)))
    (short label wire j S (viewOf (flightOf hash k a taps P sm))) (Resume.init 8)
    (startPool j (commonPool pads)) 7 (seven j (binds_init j wire bind).1 _)]
  have nm := (short_delivered hash k cfg nolimit label hl routes pads count j wire bind a hp checks
    taps P sm S pre post r d hs first ho).1
  unfold finish
  rw [nm]
  simp only [named, Option.isSome_map]

end Retry.FirstSeen
