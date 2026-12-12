import Landing

set_option autoImplicit false

/-!
# One attempt of the devices against a plan of the game (stage A2, corrective round)

`Landing.lean` relates Bob's decision on a full tuple to the local computation of the step
`land`. Its template `Landing.planOf` uses one number for two things of different meaning: the
name of an attempt on the wire and the place of its mask in the pool of the game. At the start of
a session the eight shared masks have the places `0, …, 7` and the names `8, …, 15`; after the
first attempt the places `8, 9` hold the children of the attempt that landed first, and their
names depend on that attempt (`16, 17` after the place `0`, `18, 19` after the place `1`). Later
the two numbers of a mask can be equal (`coincident_numbers`), but one does not determine the
other. The dictionary of names of `Devices.lean` (`Devices.World.names`, `Devices.wstep`) is that
correspondence. Here the place and the name are separate, the plan branches on delivery by what
the adversary can compute, and the masks themselves are followed through the dictionary.

## Whether the device decides, from the view

`ready m label i moves (m + 1) 0`: on every route some move puts a frame of name `i`, honest or the
adversary's own. It reads the moves and the public parameters only; it does not say that the
honest frames arrived.

* `decision_from_view` — in the stream of windows the bench runs from an empty buffer (`stream`),
  some window decides on name `i` exactly when `ready` holds for the moves `S (viewOf f)`. Windows
  that decide on other names before it are included.
* `first_decision_from_view` — when `ready` holds, a first window deciding on `i` exists, and it
  decides, with Bob's state at that point, on the tuple of the attempt after the edits chosen from
  the moves. `ready` says that the device decides, not how.

## The start of a session

`commonPool pads` is the pool of the game from the shared masks `pads`, `numbered 8 pads` is the
list of Bob's masks on the device with the mask number `j` under the name `8 + j`.

* `initial_root` — for eight masks of one width and a place `j < 8`: the pool satisfies
  `Fidelity.Common`, the dictionary of `Devices` holds `root j` at the place `j`, the ledger allows
  the start at `j`, and the device's mask under `Pilot.rank (root j) = 8 + j` is Bob's mask at the
  place `j`.
* `Binds names place wire` — the dictionary holds at `place` a name with the wire number `wire`.
  At the start it holds exactly for a place below 8 and the number `8 + place` (`binds_root`,
  `binds_init`).

## The plan of one attempt

`attemptPlan label wire place taps S …` starts the attempt at the place `place` reading `taps`.
After the start, with the view `v`, it lands the attempt at the same place with the edits chosen
for the name `wire` when `ready` holds for `S v`, and otherwise goes on with `quiet v`, leaving the
attempt in flight (`afterStart`). The branch and the edits are computed from the view. The
continuation `quiet` is free: it may land the attempt itself, and `attemptPlan_incomplete` does
not prevent that (examples at the end).

* `first_attempt_game` — from the start of a session, the count of the game for this plan is the
  sum over the randomness of the attempt of the count for `afterStart` on the view of the flight
  the game creates (`flightOf`), with the attempt in flight at its place.
* `first_attempt_node` — there the attempt is in flight (`land` takes its live branch,
  `veil_live`), the game holds the flight under the place, and Bob's mask of the game at the place
  is the device's mask under the name.
* `first_attempt_device` — for every flight and every strategy: when `ready` holds, the first
  decision on the name in the device's stream is `limit` if the check budget at that point is
  spent, and otherwise `landAnswer` with that same mask and the chosen edits, the answer `land`
  computes (`Landing.landAnswer_accepts`). When `ready` fails, no window decides on the name and
  the device still holds the mask. Windows of other names before it keep the mask
  (`windows_keep_mask`).
* `first_attempt_honest` — without a limit, the honest delivery is accepted with the material of
  the attempt's own key.
* `first_attempt_closed` — with `quiet` ending the plan, the node after the start is `land` at the
  place exactly when some window of the device's stream decides on the name, whatever the
  decision (a refusal at the limit included); with the start allowed, the attempt in flight and
  the mask of the game equal to the device's. This is about the next node only.

## Bob's masks after `land`

`Agree names pool masks`: for every place with a name, the device holds under the name's number
exactly Bob's half of the cell at the place, and every mask the device holds is under the number
of a name of the dictionary. `startPool` and `landPool` are the pool after the steps `start` and
`land` of `Veil.veilX`.

* `agree_step` — the step `land` at the place of a name and the device's decision on that name,
  with the check reached, keep the masks in agreement for the dictionary with the two children
  appended, as `Devices.wstep` appends them (`names_after_root`). This covers acceptance, a wrong
  tag and an attempt in flight without Bob's mask.
* `first_children`, `second_children` — from the start of a session, after one pair of the game's
  `start` and `land` at a root matched with the device's decision on its name, and after two such
  pairs one after the other at two different roots, in either order; without a check limit for
  the second, and with no other window between them. Two attempts in flight at once and the link
  of the second pair to a node of a plan are not covered.
* `other_window_breaks_agree` — with a window of another name before the decision on the attempt
  (a wrong tag under the name 9), the device has spent a mask that a plan with only the steps of
  the attempt keeps: the agreement of all masks fails. With a strict limit of one check the same
  window turns the decision on the attempt into `limit`.

## What is not here

* A whole execution as one run of a plan. A window of another name before the first decision on
  the attempt decides on the adversary's own frames; the plan here does not put the game's `solo`
  for it, so the masks are followed only from the initial state into the first decisions, with no
  such window (`first_children`, `second_children`, `other_window_breaks_agree`). `Stray.lean`
  puts the game's `solo` for one such window before the first decision on the attempt.
  Confirmations, restarts and a second full tuple under a name are not related to the game here.
* The limit. The game has no budget of checks; when the device answers `limit`, the plan still
  lands the attempt, and the masks no longer agree. The correspondence holds while the budget
  lasts.
* Alice's masks: the receiver of this stage is Bob's.
* The transfer of the game's bounds to the executions of the devices: it needs that composition.
-/

namespace Retry
namespace Attempt

open WC (Tape tag tapes words mass)
open AuthRound (Edit)
open Multipath (combine observe split)
open Retry.Veil (VFlight VFlights VPlan vAcc vTheir vReply veilX)
open Retry.Receiver
open Retry.Landing
open Retry.Frames (Frame firstOn gather pairUp)
open Confirm.Loss (getAt)

/-! ## Whether the device decides, from the view -/

section Delivery

variable {dB wB m : Nat}

/-- Whether the moves put a frame of name `i` on each of the `n` routes from `j`: on each such
route `Landing.pick` finds a move. It reads the moves and the public parameters only, not the
shares of the attempt. -/
def ready (m : Nat) (label : Bytes) (i : Nat) (moves : List (Move dB wB)) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, j => (pick m label i j moves).isSome && ready m label i moves n (j + 1)

/-- A pair of an element and a tuple is present exactly when both are. -/
theorem pairUp_isSome {X : Type} {n : Nat} (x : Option X) (t : Option (Tape X n)) :
    (pairUp x t).isSome = (x.isSome && t.isSome) := by
  cases x <;> cases t <;> rfl

/-- The tuple of name `i` is full among the frames of the moves exactly when `ready` holds. -/
theorem gather_ready (label : Bytes) (i : Nat) (hl : label.length = 8)
    (lo : 8 ≤ i) (hi : i < 2 ^ 32) (routes : m + 1 ≤ 256)
    (f : Flight dB wB m) (moves : List (Move dB wB)) (n j : Nat) (bound : j + n ≤ m + 1) :
    (gather i n j (parsed dB wB m label (inputsOf label i f moves))).isSome =
      ready m label i moves n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have hj : j < m + 1 := by omega
    obtain ⟨x, hx⟩ := nthT_lt f.packets j hj
    obtain ⟨y, hy⟩ := nthT_lt f.tags j hj
    rw [gather, pairUp_isSome, firstOn_inputs label i hl lo hi routes f j hj x y hx hy,
        ih (j + 1) (by omega), ready]
    simp

/-- Whether some window of the list decides on name `i`. -/
def appears (i : Nat) : List (Result dB wB) → Bool
  | [] => false
  | r :: rs => match r.outcome with
    | .incomplete => appears i rs
    | .complete j _ => (i == j) || appears i rs

/-- Removing the frames of another name does not change the tuple of name `i`. -/
theorem gather_skip_other {X : Type} (i j n : Nat) (fs rest : List (Frame X)) (hne : i ≠ j) :
    gather i n 0 ((fs.filter (fun f => f.name != j)) ++ rest) = gather i n 0 (fs ++ rest) := by
  apply gather_congr_lt
  intro k _ _
  rw [firstOn_append, firstOn_append, firstOn_filter, ite_eq_right hne]

/-- In the stream of windows from a buffer of frames among which no tuple is full, with enough
fuel, some window decides on name `i` exactly when the tuple of `i` is full among those frames and
the frames of the inputs. Windows that decide on other names before it are included. -/
theorem stream_appears (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes)
    (i : Nat) (fuel : Nat) (buf : Buffer (Body dB wB)) (st : State wB)
    (fs : List (Frame (Body dB wB))) (xs : List (Nat × Bytes)) (rep : Represents (m + 1) buf fs)
    (nf : NoneFull (m + 1) fs) (enough : xs.length < fuel) :
    appears i (windows m hash cfg label fuel buf st xs) =
      (gather i (m + 1) 0 (fs ++ parsed dB wB m label xs)).isSome := by
  induction fuel generalizing buf st fs xs with
  | zero => omega
  | succ fuel ih =>
    rw [windows]
    generalize hr : window m hash cfg label buf st xs = r
    cases ho : r.outcome with
    | incomplete =>
      have miss := (window_incomplete xs buf st fs r rep nf hr ho).2.2.2 i
      simp [goesOn, ho, appears, miss]
    | complete j dec =>
      obtain ⟨pos, _, _, _, t, hg, _, rep', nf'⟩ :=
        window_complete xs buf st fs r j dec rep nf hr ho
      have split : fs ++ parsed dB wB m label xs =
          (fs ++ parsed dB wB m label (xs.take r.used)) ++
            parsed dB wB m label (xs.drop r.used) := by
        rw [List.append_assoc, ← parsed_append, List.take_append_drop]
      rw [split]
      by_cases eq : i = j
      · subst j
        have full := gather_append_some i _ (parsed dB wB m label (xs.drop r.used)) _ _ _ hg
        rw [full]
        split <;> simp [appears, ho]
      · rw [← gather_skip_other i j _ _ _ eq]
        by_cases empty : xs.drop r.used = []
        · have stop : goesOn r xs = false := by simp [goesOn, ho, empty]
          rw [ite_eq_right (by simp [stop]), empty]
          have pe : parsed dB wB m label [] = [] := rfl
          rw [pe, List.append_nil, nf' i]
          simp [appears, ho, eq]
        · have more : goesOn r xs = true := by simp [goesOn, ho, empty]
          have len : (xs.drop r.used).length < fuel := by rw [List.length_drop]; omega
          rw [ite_eq_left more, ← ih r.buffer r.state _ _ rep' nf' len]
          simp [appears, ho, eq]

/-- **Whether the device decides, from the view.** In the stream of windows the bench runs from
an empty buffer, some window decides on the name `i` of the attempt `f` exactly when `ready` holds
for the moves `S (viewOf f)`. The right side reads the view and the public parameters only. -/
theorem decision_from_view (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (label : Bytes) (st : State wB) (i : Nat) (hl : label.length = 8)
    (lo : 8 ≤ i) (hi : i < 2 ^ 32) (routes : m + 1 ≤ 256)
    (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m) :
    appears i (windows m hash cfg label ((inputsOf label i f (S (viewOf f))).length + 1) [] st
      (inputsOf label i f (S (viewOf f)))) = ready m label i (S (viewOf f)) (m + 1) 0 := by
  rw [stream_appears hash cfg label i _ _ _ [] _ (represents_nil _)
    (nonefull_nil _ (by omega)) (Nat.lt_succ_self _), List.nil_append]
  exact gather_ready label i hl lo hi routes f _ _ _ (by omega)

/-- A list in which some result decides on `i` splits at the first such result. -/
theorem first_hit (i : Nat) (xs : List (Result dB wB)) (hit : appears i xs = true) :
    ∃ pre r post dec, xs = pre ++ r :: post ∧
      (∀ q ∈ pre, ∀ a, q.outcome ≠ .complete i a) ∧ r.outcome = .complete i dec := by
  induction xs with
  | nil => simp [appears] at hit
  | cons r rs ih =>
    by_cases yes : ∃ a, r.outcome = .complete i a
    · obtain ⟨a, ha⟩ := yes
      exact ⟨[], r, rs, a, rfl, by simp, ha⟩
    · have tail : appears i rs = true := by
        cases hr : r.outcome with
        | incomplete => simpa [appears, hr] using hit
        | complete j a =>
          have ne : i ≠ j := by intro e; subst j; exact yes ⟨a, hr⟩
          simpa [appears, hr, ne] using hit
      obtain ⟨pre, q, post, dec, eq, first, ho⟩ := ih tail
      refine ⟨r :: pre, q, post, dec, by rw [eq]; rfl, ?_, ho⟩
      intro p mem a
      rcases List.mem_cons.mp mem with e | hmem
      · subst p; exact fun e => yes ⟨a, e⟩
      · exact first p hmem a

/-- When `ready` holds, a first window deciding on name `i` exists, and it decides, with Bob's
state after the windows before it, on the tuple of the attempt after the edits chosen from the
moves (`Landing.stream_lands`). The decision can still be `limit`, `noChildren`, `noMask` or
`badTag`: `ready` says that the device decides, not how. -/
theorem first_decision_from_view {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (label : Bytes) (st : State wB) (i : Nat) (hl : label.length = 8)
    (lo : 8 ≤ i) (hi : i < 2 ^ 32) (routes : m + 1 ≤ 256)
    (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m)
    (full : ready m label i (S (viewOf f)) (m + 1) 0 = true) :
    ∃ pre r post dec,
      windows m (hash k) cfg label ((inputsOf label i f (S (viewOf f))).length + 1) [] st
        (inputsOf label i f (S (viewOf f))) = pre ++ r :: post ∧
      (∀ q ∈ pre, ∀ a, q.outcome ≠ .complete i a) ∧ r.outcome = .complete i dec ∧
      decideRound (m := m) (hash k) cfg (stateAfter st pre) i
        (landed f (chooseEdits m label i (S (viewOf f))).1
          (chooseEdits m label i (S (viewOf f))).2) = (dec, r.state) := by
  have eq := decision_from_view (hash k) cfg label st i hl lo hi routes S f
  obtain ⟨pre, r, post, dec, hw, first, ho⟩ := first_hit i _ (eq.trans full)
  exact ⟨pre, r, post, dec, hw, first, ho,
    stream_lands label i hl lo hi routes hash k cfg st S f _ pre post r dec hw first ho⟩

end Delivery

/-! ## Other windows keep the mask of a root name -/

section Keep

variable {dB wB m : Nat}

/-- Spending the mask under another name does not change the mask under `i`. -/
theorem maskOf_spend_ne {w : Nat} (l : List (Nat × BitVec w)) (i i' : Nat) (h : i ≠ i') :
    maskOf (spend l i') i = maskOf l i := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, b⟩ := p
    by_cases e : k = i'
    · have ne : ¬ k = i := fun h' => h (h'.symm.trans e)
      simp only [spend, maskOf, e, ite_true, ih]
      rw [← e, ite_eq_right ne]
    · simp only [spend, maskOf, e, ite_false, ih]

/-- A decision on the name `i'` does not change Bob's mask under a name `i` other than `i'` and
below `2 * i'`: it spends only `i'` and adds only `2 * i'` and `2 * i' + 1`. -/
theorem decide_keeps_mask (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (st : State wB)
    (i i' : Nat) (t : Tape (Body dB wB) (m + 1)) (hne : i ≠ i') (low : i < 2 * i') :
    maskOf (decideRound (m := m) hash cfg st i' t).2.masks i = maskOf st.masks i := by
  unfold decideRound
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · rfl
      · split
        · rfl
        · split
          · exact maskOf_spend_ne _ _ _ hne
          · simp only [maskOf]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            exact maskOf_spend_ne _ _ _ hne

/-- A frame that parses has a name from `8`. -/
theorem frame_name_ge (label : Bytes) (x : Nat × Bytes) (fr : Frame (Body dB wB))
    (h : (parseEnvelope dB wB m label x).frame? = some fr) : 8 ≤ fr.name := by
  obtain ⟨r, bs⟩ := x
  cases hp : parseEnvelope dB wB m label (r, bs) <;> rw [hp] at h <;> simp [Arrival.frame?] at h
  subst h
  exact (parse_sound label r bs _ hp).2.2.2.1

/-- Windows that decide on names other than `i` keep Bob's mask under a root name `i < 16`: the
names of their frames are from `8`, so the masks they add have numbers from `16`. -/
theorem windows_keep_mask (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes)
    (i : Nat) (small : i < 16) :
    ∀ (fuel : Nat) (buf : Buffer (Body dB wB)) (st : State wB) (fs : List (Frame (Body dB wB)))
      (xs : List (Nat × Bytes)) (pre post : List (Result dB wB)),
      Represents (m + 1) buf fs → NoneFull (m + 1) fs →
      windows m hash cfg label fuel buf st xs = pre ++ post →
      (∀ q ∈ pre, ∀ d, q.outcome ≠ .complete i d) →
      maskOf (stateAfter st pre).masks i = maskOf st.masks i := by
  intro fuel
  induction fuel with
  | zero =>
    intro buf st fs xs pre post _ _ hw _
    cases pre with
    | nil => rfl
    | cons _ _ => simp [windows] at hw
  | succ fuel ih =>
    intro buf st fs xs pre post rep nf hw none_i
    cases pre with
    | nil => rfl
    | cons q pre' =>
      rw [windows] at hw
      generalize hr : window m hash cfg label buf st xs = r at hw
      have hq : r = q := by
        split at hw
        · exact (List.cons.inj hw).1
        · exact (List.cons.inj hw).1
      subst hq
      cases ho : r.outcome with
      | incomplete =>
        have same := (window_incomplete xs buf st fs r rep nf hr ho).2.1
        have stop : goesOn r xs = false := by simp [goesOn, ho]
        rw [ite_eq_right (by simp [stop])] at hw
        have hpre : pre' = [] := by
          cases pre' with
          | nil => rfl
          | cons _ _ => simp at hw
        subst hpre
        show maskOf r.state.masks i = _
        rw [same]
      | complete j d =>
        obtain ⟨_, _, _, ⟨x, fr, _, hfr, hname⟩, t, _, hdec, rep', nf'⟩ :=
          window_complete xs buf st fs r j d rep nf hr ho
        have hj : 8 ≤ j := hname ▸ frame_name_ge label x fr hfr
        have hne : i ≠ j := by
          intro e; subst e; exact none_i r (by simp) d ho
        have step : maskOf r.state.masks i = maskOf st.masks i := by
          have e := decide_keeps_mask hash cfg st i j t hne (by omega)
          rw [hdec] at e
          exact e
        show maskOf (stateAfter r.state pre').masks i = _
        rw [← step]
        by_cases g : goesOn r xs = true
        · rw [ite_eq_left g] at hw
          exact ih r.buffer r.state _ _ pre' post rep' nf' (List.cons.inj hw).2
            (fun q hq => none_i q (by simp [hq]))
        · rw [ite_eq_right g] at hw
          have hpre : pre' = [] := by
            cases pre' with
            | nil => rfl
            | cons _ _ => simp at hw
          subst hpre
          rfl

end Keep


/-! ## The start of a session -/

section Initial

variable {w : Nat}

/-- The pool of the game at the start of a session from the shared masks `pads`: in each cell
the same mask for Alice and for Bob. -/
def commonPool (pads : List (BitVec w)) : List (MCell w) :=
  pads.map (fun p => (some p, some p))

/-- Bob's masks on the device from the same masks: the mask with number `j` under the name
`base + j`. -/
def numbered : Nat → List (BitVec w) → List (Nat × BitVec w)
  | _, [] => []
  | base, p :: rest => (base, p) :: numbered (base + 1) rest

/-- The pool from shared masks satisfies `Fidelity.Common`. -/
theorem commonPool_common (pads : List (BitVec w)) : Fidelity.Common (commonPool pads) := by
  induction pads with
  | nil => trivial
  | cons p rest ih => exact ⟨⟨p, rfl⟩, ih⟩

/-- The pool has one cell per mask. -/
theorem commonPool_length (pads : List (BitVec w)) : (commonPool pads).length = pads.length := by
  simp [commonPool]

/-- The cell at the place `j` holds the mask number `j` for both parties. -/
theorem look_commonPool (pads : List (BitVec w)) (j : Nat) (a : BitVec w)
    (hp : pads[j]? = some a) :
    Resume.look (none, none) j (commonPool pads) = (some a, some a) := by
  induction pads generalizing j with
  | nil => simp at hp
  | cons p rest ih =>
    cases j with
    | zero =>
      simp at hp
      subst hp
      rfl
    | succ j => exact ih j (by simpa using hp)

/-- The device's mask under the name `base + j` is Bob's half of the cell at the place `j`. -/
theorem numbered_lookup (pads : List (BitVec w)) (base j : Nat) :
    maskOf (numbered base pads) (base + j) =
      (Resume.look (none, none) j (commonPool pads)).2 := by
  induction pads generalizing base j with
  | nil => rfl
  | cons p rest ih =>
    cases j with
    | zero => simp [numbered, maskOf, commonPool, Resume.look]
    | succ j =>
      rw [numbered, maskOf, ite_eq_right (by omega), show base + (j + 1) = base + 1 + j by omega,
          ih (base + 1) j]
      rfl

/-- The device holds masks only under the names `base, …, base + pads.length - 1`. -/
theorem maskOf_numbered (pads : List (BitVec w)) : ∀ (base n : Nat) (b : BitVec w),
    maskOf (numbered base pads) n = some b → base ≤ n ∧ n < base + pads.length := by
  induction pads with
  | nil => intro base n b h; cases h
  | cons p rest ih =>
    intro base n b h
    simp only [numbered, maskOf] at h
    by_cases e : base = n
    · subst e; simp
    · rw [ite_eq_right e] at h
      have := ih (base + 1) n b h
      simp only [List.length_cons]
      omega

/-- **The start of a session.** For eight masks of one width and a place `j < 8`: the pool
satisfies `Fidelity.Common`, the dictionary of `Devices` holds `root j` at the place `j`, the
ledger allows the start at the place `j`, and the device's mask under the name
`Pilot.rank (root j)` equals Bob's half of the cell at the place `j`. -/
theorem initial_root (pads : List (BitVec w)) (count : pads.length = 8) (j : Nat) (hj : j < 8) :
    Fidelity.Common (commonPool pads) ∧
    getAt j (Devices.winit 8).names = some (.root j) ∧
    Await.mayStart (Resume.init (commonPool pads).length) [] j = true ∧
    maskOf (numbered 8 pads) (Pilot.rank (.root j)) =
      (Resume.look (none, none) j (commonPool pads)).2 := by
  refine ⟨commonPool_common pads, Devices.roots_at 8 j hj, ?_, numbered_lookup pads 8 j⟩
  rw [commonPool_length, count]
  unfold Await.mayStart
  change (decide (Resume.look Resume.Slot.off j (List.replicate 8 Resume.Slot.spare) =
    .spare) && !([] : List Nat).contains j) = true
  rw [Fidelity.look_replicate, ite_eq_left hj]
  rfl

/-- After the start at a root place the attempt is in flight in the ledger of the start. -/
theorem inAir_first (j : Nat) (hj : j < 8) : Await.inAir (Resume.init 8) [j] j = true := by
  unfold Await.inAir
  change ([j].contains j && decide (Resume.look Resume.Slot.off j
    (List.replicate 8 Resume.Slot.spare) = .spare)) = true
  rw [Fidelity.look_replicate, ite_eq_left hj]
  simp

/-- The initial dictionary has one name per mask. -/
theorem roots_length : ∀ n, (Devices.roots n).length = n
  | 0 => rfl
  | n + 1 => by simp [Devices.roots, roots_length n]

/-- The initial dictionary holds `root p` at the place `p` and nothing beyond. -/
theorem getAt_roots (n p : Nat) (y : Devices.Name) (h : getAt p (Devices.roots n) = some y) :
    p < n ∧ y = .root p := by
  have hl := Devices.getAt_lt p _ y h
  rw [roots_length] at hl
  rw [Devices.roots_at n p hl] at h
  exact ⟨hl, (Option.some.inj h).symm⟩

/-- The dictionary `names` holds at the place `place` a name whose number on the wire is
`wire`. -/
def Binds (names : List Devices.Name) (place wire : Nat) : Prop :=
  ∃ x, getAt place names = some x ∧ Pilot.rank x = wire

/-- At the start the place `j < 8` holds the name with the number `8 + j`. -/
theorem binds_root (j : Nat) (hj : j < 8) : Binds (Devices.winit 8).names j (8 + j) :=
  ⟨.root j, Devices.roots_at 8 j hj, rfl⟩

end Initial

/-! ## The plan of one attempt -/

section Plan

variable {dB wB m : Nat}

/-- What the plan of one attempt does after the start, given the view `v`: when the moves
`S v` put a frame of the name `wire` on every route, it lands the attempt at the place `place`
with the edits chosen for the name `wire`; otherwise it goes on with `quiet v` and leaves the
attempt in flight. The branch and the edits are computed from the view. -/
def afterStart {e r q : Nat} (label : Bytes) (wire place : Nat)
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent quiet : View dB wB m → VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (v : View dB wB m) : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q :=
  if ready m label wire (S v) (m + 1) 0 then
    .land place (chooseEdits m label wire (S v)).1 (chooseEdits m label wire (S v)).2 (echo v)
      (next v) (absent v)
  else quiet v

/-- The plan of the game for one attempt that the device's adversary makes with the strategy
`S`: start at the place `place` reading `taps`, then `afterStart`. The name on the wire `wire` and
the place are separate; `Binds` relates them. The answer to Alice (`echo`), the continuations and
the other branches are free. -/
def attemptPlan {e r q : Nat} (label : Bytes) (wire place : Nat) (taps : Tape Bool (m + 1))
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent quiet : View dB wB m → VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (refused : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q) :
    VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q :=
  .start place taps (fun po to => afterStart label wire place S echo next absent quiet (po, to))
    refused

/-- The plan reads at most `m` routes when the taps do and the other branches do. This puts no
restriction on what the continuations do; `quiet` may land the attempt. -/
theorem attemptPlan_incomplete {e r q : Nat} (label : Bytes) (wire place : Nat)
    (taps : Tape Bool (m + 1)) (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent quiet : View dB wB m → VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (refused : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q)
    (ht : Multipath.tapped taps ≤ m) (hn : ∀ v acc rp, (next v acc rp).Incomplete)
    (ha : ∀ v, (absent v).Incomplete) (hq : ∀ v, (quiet v).Incomplete)
    (hr : refused.Incomplete) :
    (attemptPlan label wire place taps S echo next absent quiet refused).Incomplete := by
  refine ⟨ht, fun po to => ?_, hr⟩
  show (afterStart label wire place S echo next absent quiet (po, to)).Incomplete
  unfold afterStart
  split
  · exact ⟨fun acc rp => hn (po, to) acc rp, ha (po, to)⟩
  · exact hq (po, to)

end Plan

/-! ## The steps of the game -/

section Steps

variable {K : Type} {d v w c m : Nat}

/-- The step `start` when the ledger allows it and Alice holds the mask `a` at the place: the
count is the sum over the key packets and the tag-splitting masks of the count of the
continuation on what is read, with the attempt in flight at the place, Alice's half of the cell
taken, and the flight remembered. -/
theorem veil_go (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch → Data.State d v w c m →
      List (BitVec d) → Bool)
    (k : K) (s : Resume.Sys) (mm : Resume.Memo) (air lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State d v w c m) (hist : List (BitVec d)) {e r q : Nat} (i : Nat)
    (taps : Tape Bool (m+1))
    (next : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1) →
      Tape (Option (BitVec w)) (m+1) → VPlan d v w c m e r q)
    (refused : VPlan d v w c m (e+1) r q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (a : BitVec w)
    (ok : Await.mayStart s air i = true) (ha : (Resume.look (none, none) i pool).1 = some a) :
    veilX hash h codes W k s mm air lost g st hist (.start i taps next refused) pool fl =
      mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
        mass (tapes (words w) m) fun sm =>
          veilX hash h codes W k s mm (i :: air) lost g st hist
            (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
            (Resume.upd (fun cl : MCell w => (Defer.takeA cl).2) i pool)
            (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) := by
  show (if Await.mayStart s air i = true then _ else _) = _
  rw [ok, ha]
  rfl

/-- The step `land` of an attempt in flight does not take the branch `absent`. -/
theorem veil_live (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch → Data.State d v w c m →
      List (BitVec d) → Bool)
    (k : K) (s : Resume.Sys) (mm : Resume.Memo) (air lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State d v w c m) (hist : List (BitVec d)) {e r q : Nat} (i : Nat)
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1)) (tagEdits : Tape (Edit w) (m+1))
    (echo : Bool → Option (BitVec c) → Option (BitVec c))
    (next : Bool → Option (BitVec c) → VPlan d v w c m e r q)
    (absent absent' : VPlan d v w c m e (r+1) q) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (hin : Await.inAir s air i = true) :
    veilX hash h codes W k s mm air lost g st hist (.land i edits tagEdits echo next absent)
        pool fl =
      veilX hash h codes W k s mm air lost g st hist (.land i edits tagEdits echo next absent')
        pool fl := by
  show (if Await.inAir s air i = true then _ else _) =
    (if Await.inAir s air i = true then _ else _)
  rw [hin]
  rfl

end Steps

/-! ## The first attempt of a session -/

section First

variable {dB wB m : Nat}

/-- The stream of windows the bench runs on the inputs `xs` from an empty buffer. -/
def stream (m : Nat) (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes)
    (st : State wB) (xs : List (Nat × Bytes)) : List (Result dB wB) :=
  windows m hash cfg label (xs.length + 1) [] st xs

/-- The flight the step `start` creates with Alice's mask `a`, the taps, the key packets `P`
and the tag-splitting masks `sm`. -/
def flightOf {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K) (a : BitVec (8 * wB))
    (taps : Tape Bool (m + 1)) (P : Tape (BitVec (Wd dB wB)) (m + 1))
    (sm : Tape (BitVec (8 * wB)) m) : Flight dB wB m :=
  ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩

/-- If no result decides on `i`, no result of the list does. -/
theorem appears_false (i : Nat) : ∀ (xs : List (Result dB wB)), appears i xs = false →
    ∀ q ∈ xs, ∀ d, q.outcome ≠ .complete i d
  | [], _ => by simp
  | r :: rs, h => by
    intro q hq d hd
    rcases List.mem_cons.mp hq with e | mem
    · subst e
      simp [appears, hd] at h
    · cases ho : r.outcome with
      | incomplete =>
        simp only [appears, ho] at h
        exact appears_false i rs h q mem d hd
      | complete j a =>
        simp only [appears, ho, Bool.or_eq_false_iff] at h
        exact appears_false i rs h.2 q mem d hd

/-- A binding in the initial dictionary is a root place with the number `8 + place`. -/
theorem binds_init (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire) :
    j < 8 ∧ wire = 8 + j := by
  obtain ⟨x, hx, hr⟩ := bind
  obtain ⟨hj, rfl⟩ := getAt_roots 8 j x hx
  exact ⟨hj, hr.symm⟩

/-- **The first attempt, the device.** At the start of a session, for a place `j` bound to the
name `wire`, the mask `a` at the place, any check counter, any strategy and any flight `f`: the
device holds `a` under `wire`. When `ready` holds, the first decision on `wire` in the stream is
`limit` if the check budget at that point is spent, and otherwise `landAnswer` with the mask `a`
and the chosen edits. When `ready` fails, no window decides on `wire` and the device still holds
`a` under it. -/
theorem first_attempt_device {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (label : Bytes) (hl : label.length = 8) (routes : m + 1 ≤ 256)
    (pads : List (BitVec (8 * wB))) (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire)
    (a : BitVec (8 * wB)) (hp : pads[j]? = some a) (checks : Nat)
    (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m) :
    maskOf (numbered 8 pads) wire = some a ∧
    (ready m label wire (S (viewOf f)) (m + 1) 0 = true →
      ∃ pre r post dec,
        stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
          (inputsOf label wire f (S (viewOf f))) = pre ++ r :: post ∧
        (∀ q ∈ pre, ∀ d, q.outcome ≠ .complete wire d) ∧ r.outcome = .complete wire dec ∧
        dec = if atLimit cfg (stateAfter ⟨numbered 8 pads, checks⟩ pre).checks then .limit
          else landAnswer hash k (some a) f (chooseEdits m label wire (S (viewOf f))).1
            (chooseEdits m label wire (S (viewOf f))).2 wire) ∧
    (ready m label wire (S (viewOf f)) (m + 1) 0 = false →
      appears wire (stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
        (inputsOf label wire f (S (viewOf f)))) = false ∧
      maskOf (stateAfter ⟨numbered 8 pads, checks⟩ (stream m (hash k) cfg label
        ⟨numbered 8 pads, checks⟩ (inputsOf label wire f (S (viewOf f))))).masks wire =
        some a) := by
  obtain ⟨hj, rfl⟩ := binds_init j wire bind
  have lo : 8 ≤ 8 + j := by omega
  have small : 8 + j < 16 := by omega
  have hi : 8 + j < 2 ^ 32 := by omega
  have mask : maskOf (numbered 8 pads) (8 + j) = some a := by
    rw [numbered_lookup, look_commonPool pads j a hp]
  refine ⟨mask, fun full => ?_, fun empty => ?_⟩
  · obtain ⟨pre, r, post, dec, hw, first, ho, hdec⟩ :=
      first_decision_from_view hash k cfg label ⟨numbered 8 pads, checks⟩ _ hl lo hi routes S f full
    refine ⟨pre, r, post, dec, hw, first, ho, ?_⟩
    have keep : maskOf (stateAfter ⟨numbered 8 pads, checks⟩ pre).masks (8 + j) = some a :=
      (windows_keep_mask (hash k) cfg label _ small _ [] ⟨numbered 8 pads, checks⟩ [] _
        pre (r :: post) (represents_nil _) (nonefull_nil _ (by omega)) hw first).trans mask
    have e := congrArg Prod.fst hdec
    simp only at e
    rw [decide_land_cases hash k cfg _ _ f _ _] at e
    rw [← e, keep, ite_eq_right (by omega)]
    simp only [Option.isSome_some, or_true, and_true]
  · have hres := decision_from_view (hash k) cfg label ⟨numbered 8 pads, checks⟩ _ hl lo hi
      routes S f
    rw [empty] at hres
    refine ⟨hres, ?_⟩
    unfold stream
    rw [windows_keep_mask (hash k) cfg label _ small _ [] ⟨numbered 8 pads, checks⟩ [] _ _ []
      (represents_nil _) (nonefull_nil _ (by omega)) (List.append_nil _).symm
      (appears_false _ _ hres), mask]

/-- **The first attempt, the game.** At the start of a session, for a place `j` bound to the
name `wire`, the count of the game for `attemptPlan` is the sum over the randomness of the
attempt of the count for `afterStart` on the view of `flightOf`, with the attempt in flight at
the place `j`, Alice's half of the cell taken and the flight remembered. -/
theorem first_attempt_game {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB))
    (h : BitVec (8 * dB) → BitVec (8 * wB)) (codes : List (BitVec (8 * dB)))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch →
      Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m → List (BitVec (8 * dB)) → Bool)
    (k : K) (mm : Resume.Memo) (lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m) (hist : List (BitVec (8 * dB)))
    {e r q : Nat} (label : Bytes) (taps : Tape Bool (m + 1)) (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent quiet : View dB wB m → VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (refused : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q)
    (pads : List (BitVec (8 * wB))) (count : pads.length = 8) (j wire : Nat)
    (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB)) (hp : pads[j]? = some a)
    (fl : VFlights (Wd dB wB) (8 * wB) m) :
    veilX hash h codes W k (Resume.init 8) mm [] lost g st hist
        (attemptPlan label wire j taps S echo next absent quiet refused) (commonPool pads) fl =
      mass (tapes (words (Wd dB wB)) (m + 1)) fun P => mass (tapes (words (8 * wB)) m) fun sm =>
        veilX hash h codes W k (Resume.init 8) mm [j] lost g st hist
          (afterStart label wire j S echo next absent quiet (viewOf (flightOf hash k a taps P sm)))
          (Resume.upd (fun cl : MCell (8 * wB) => (Defer.takeA cl).2) j (commonPool pads))
          (Defer.upd fl j (some (flightOf hash k a taps P sm))) := by
  obtain ⟨hj, _⟩ := binds_init j wire bind
  have ok := (initial_root pads count j hj).2.2.1
  rw [commonPool_length, count] at ok
  exact veil_go hash h codes W k (Resume.init 8) mm [] lost g st hist j taps _ refused
    (commonPool pads) fl a ok (by rw [look_commonPool pads j a hp])

/-- **The first attempt, the node.** After the start at the place `j`, the attempt is in flight
(the step `land` takes its live branch, `veil_live`), the game holds the flight under the place,
and Bob's half of the cell at the place is the mask `a` the device holds under `wire`. Together
with `first_attempt_device` and `Landing.landAnswer_accepts`: the answer `land` computes there,
`vAcc` with that mask and the edits chosen for `wire`, is the device's acceptance, unless the
device answers `limit`. -/
theorem first_attempt_node (pads : List (BitVec (8 * wB))) (j wire : Nat)
    (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB)) (hp : pads[j]? = some a)
    (fl : VFlights (Wd dB wB) (8 * wB) m) (f : Flight dB wB m) :
    Await.inAir (Resume.init 8) [j] j = true ∧ Defer.upd fl j (some f) j = some f ∧
    (Resume.look (none, none) j
      (Resume.upd (fun cl : MCell (8 * wB) => (Defer.takeA cl).2) j (commonPool pads))).2 =
      some a ∧
    maskOf (numbered 8 pads) wire = some a := by
  obtain ⟨hj, rfl⟩ := binds_init j wire bind
  refine ⟨inAir_first j hj, Defer.upd_same _ _ _, ?_, ?_⟩
  · rw [Resume.look_upd (none, none) _ rfl, ite_eq_left rfl, look_commonPool pads j a hp]
    rfl
  · rw [numbered_lookup, look_commonPool pads j a hp]

/-- The honest delivery puts a frame on every route. -/
theorem ready_honest (label : Bytes) (i : Nat) : ∀ (n j : Nat), j + n ≤ m + 1 →
    ready m label i (honestMoves (dB := dB) (wB := wB) (m + 1) 0) n j = true
  | 0, _, _ => rfl
  | n + 1, j, h => by
    rw [ready, pick_honest label i (m + 1) 0 j (by omega) (by omega),
      ready_honest label i n (j + 1) (by omega)]
    rfl

/-- On the honest delivery the answer of `land` is the acceptance with the material of the
attempt's own key. -/
theorem landAnswer_honest {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (a : BitVec (8 * wB)) (taps : Tape Bool (m + 1)) (P : Tape (BitVec (Wd dB wB)) (m + 1))
    (sm : Tape (BitVec (8 * wB)) m) (i : Nat) :
    landAnswer hash k (some a) (flightOf hash k a taps P sm)
        (AuthRound.untouched (Wd dB wB) (m + 1)) (AuthRound.untouched (8 * wB) (m + 1)) i =
      .accepted (Pilot.derive (combine P))
        (bigBytes 4 i ++ toBytes wB (Data.confOf (KeyGrowth.outOf (combine P)))) := by
  have acc : vAcc hash k (some a) (flightOf hash k a taps P sm)
      (AuthRound.untouched (Wd dB wB) (m + 1)) (AuthRound.untouched (8 * wB) (m + 1)) = true := by
    simp [vAcc, flightOf, Veil.deliver_same, Multipath.combine_split]
  have their : vTheir hash k (some a) (flightOf hash k a taps P sm)
      (AuthRound.untouched (Wd dB wB) (m + 1)) (AuthRound.untouched (8 * wB) (m + 1)) =
      combine P := by
    simp [vTheir, flightOf, Veil.deliver_same]
  simp [landAnswer, acc, their, vReply]

/-- Without a limit, at the start of a session, the honest delivery of the first attempt is
accepted in the device's stream with the material and the confirmation of the attempt's own
key. -/
theorem first_attempt_honest {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (nolimit : cfg.limit = none) (label : Bytes) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (pads : List (BitVec (8 * wB))) (j wire : Nat)
    (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB)) (hp : pads[j]? = some a)
    (checks : Nat) (taps : Tape Bool (m + 1)) (P : Tape (BitVec (Wd dB wB)) (m + 1))
    (sm : Tape (BitVec (8 * wB)) m) :
    ∃ pre r post,
      stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
        (inputsOf label wire (flightOf hash k a taps P sm)
          (honestMoves (dB := dB) (wB := wB) (m + 1) 0)) = pre ++ r :: post ∧
      (∀ q ∈ pre, ∀ d, q.outcome ≠ .complete wire d) ∧
      r.outcome = .complete wire (.accepted (Pilot.derive (combine P))
        (bigBytes 4 wire ++ toBytes wB (Data.confOf (KeyGrowth.outOf (combine P))))) := by
  have dev := (first_attempt_device hash k cfg label hl routes pads j wire bind a hp checks
    (fun _ => honestMoves (m + 1) 0) (flightOf hash k a taps P sm)).2.1
    (ready_honest label wire (m + 1) 0 (by omega))
  obtain ⟨pre, r, post, dec, hw, first, ho, hdec⟩ := dev
  refine ⟨pre, r, post, hw, first, ?_⟩
  have room : ∀ n, atLimit cfg n = false := by intro n; simp [atLimit, nolimit]
  rw [ho, hdec, room, ite_eq_right (by simp)]
  simp only [honest_choose, landAnswer_honest]

end First

/-! ## Bob's masks on the device and Bob's halves of the pool -/

section Agree

variable {w : Nat}

/-- Bob's masks on the device agree with Bob's halves of the pool through the dictionary: for every
place with a name, the device holds under the name's number exactly Bob's half of the cell at the
place, and every mask the device holds is under the number of some name of the dictionary. -/
def Agree (names : List Devices.Name) (pool : List (MCell w)) (masks : List (Nat × BitVec w)) :
    Prop :=
  (∀ p x, getAt p names = some x →
    maskOf masks (Pilot.rank x) = (Resume.look (none, none) p pool).2) ∧
  (∀ n b, maskOf masks n = some b → ∃ p x, getAt p names = some x ∧ Pilot.rank x = n)

/-- Bob's masks on the device after a check under the name `wire` with the answer `acc` and
Bob's key `z`: without a mask nothing changes; with one, the mask is spent, and on acceptance the
masks of `z` are added under `2 * wire` and `2 * wire + 1`. -/
def bobAfter {g : Nat} (masks : List (Nat × BitVec w)) (wire : Nat) (acc : Bool)
    (z : BitVec (g + (w + w))) : List (Nat × BitVec w) :=
  match maskOf masks wire with
  | none => masks
  | some _ =>
    if acc then (2 * wire, maskOne z) :: (2 * wire + 1, maskTwo z) :: spend masks wire
    else spend masks wire

/-- The pool after the step `start` at the place `i`: Alice's half of the cell is taken. -/
def startPool (i : Nat) (pool : List (MCell w)) : List (MCell w) :=
  Resume.upd (fun cl : MCell w => (Defer.takeA cl).2) i pool

/-- The pool after the step `land` at the place `i` of `Veil.veilX`: the cell is emptied and two
cells are appended with the masks of Alice's key and of Bob's key `vTheir`, Bob's halves present
exactly when `vAcc` accepts. `ack` is whether Alice got the confirmation. -/
def landPool {K : Type} {g m : Nat} (hash : K → BitVec (g + (w + w)) → BitVec w) (k : K)
    (pool : List (MCell w)) (i : Nat) (f : VFlight (g + (w + w)) w m)
    (edits : Tape (Edit (g + (w + w))) (m + 1)) (tagEdits : Tape (Edit w) (m + 1)) (ack : Bool) :
    List (MCell w) :=
  grown (Resume.upd (fun cl : MCell w => (Defer.takeFly cl).2) i pool) ack
    (vAcc hash k (Resume.look (none, none) i pool).2 f edits tagEdits) (combine f.packets)
    (vTheir hash k (Resume.look (none, none) i pool).2 f edits tagEdits)

/-- The step `land` adds two cells. -/
theorem landPool_length {K : Type} {g m : Nat} (hash : K → BitVec (g + (w + w)) → BitVec w)
    (k : K) (pool : List (MCell w)) (i : Nat) (f : VFlight (g + (w + w)) w m)
    (edits : Tape (Edit (g + (w + w))) (m + 1)) (tagEdits : Tape (Edit w) (m + 1)) (ack : Bool) :
    (landPool hash k pool i f edits tagEdits ack).length = pool.length + 2 := by
  simp [landPool, grown, Resume.upd_length]

/-- A spent name has no mask. -/
theorem maskOf_spend_self (l : List (Nat × BitVec w)) (i : Nat) :
    maskOf (spend l i) i = none := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, b⟩ := p
    by_cases e : k = i
    · subst e; simp [spend, ih]
    · simp [spend, maskOf, e, ih]

/-- A mask present after spending `i` is under another name and was present before. -/
theorem maskOf_spend_some (l : List (Nat × BitVec w)) (i n : Nat) (b : BitVec w)
    (h : maskOf (spend l i) n = some b) : n ≠ i ∧ maskOf l n = some b := by
  have ne : n ≠ i := by
    intro e; subst e; rw [maskOf_spend_self] at h; cases h
  exact ⟨ne, by rw [← maskOf_spend_ne l n i ne]; exact h⟩

/-- At the start of a session from eight shared masks the masks agree. -/
theorem agree_init (pads : List (BitVec w)) (count : pads.length = 8) :
    Agree (Devices.winit 8).names (commonPool pads) (numbered 8 pads) := by
  constructor
  · intro p x hx
    obtain ⟨_, rfl⟩ := getAt_roots 8 p x hx
    exact numbered_lookup pads 8 p
  · intro n b h
    have hb := maskOf_numbered pads 8 n b h
    rw [count] at hb
    exact ⟨n - 8, .root (n - 8), Devices.roots_at 8 (n - 8) (by omega),
      show 8 + (n - 8) = n by omega⟩

/-- The step `start` changes only Alice's half of a cell: the masks still agree. -/
theorem agree_start (names : List Devices.Name) (pool : List (MCell w))
    (masks : List (Nat × BitVec w)) (A : Agree names pool masks) (i : Nat) :
    Agree names (startPool i pool) masks := by
  refine ⟨fun p x hx => ?_, A.2⟩
  rw [A.1 p x hx, startPool, Resume.look_upd (none, none) _ rfl]
  split <;> rfl

/-- The masks still agree after a check at the place `i` of the name `x` on both sides, when the
numbers of the names are distinct, the numbers of the children of `x` are not yet in the
dictionary, and the answer is a refusal whenever the device has no mask under `x`. -/
theorem agree_land {g : Nat} (names : List Devices.Name) (pool : List (MCell w))
    (masks : List (Nat × BitVec w)) (A : Agree names pool masks)
    (len : pool.length = names.length) (i : Nat) (x : Devices.Name)
    (hx : getAt i names = some x)
    (uniq : ∀ p y, getAt p names = some y → Pilot.rank y = Pilot.rank x → p = i)
    (fresh : ∀ p y, getAt p names = some y →
      Pilot.rank y ≠ 2 * Pilot.rank x ∧ Pilot.rank y ≠ 2 * Pilot.rank x + 1)
    (ack acc : Bool) (y z : BitVec (g + (w + w)))
    (hacc : maskOf masks (Pilot.rank x) = none → acc = false) :
    Agree (names ++ [.kid x false, .kid x true])
      (grown (Resume.upd (fun cl : MCell w => (Defer.takeFly cl).2) i pool) ack acc y z)
      (bobAfter masks (Pilot.rank x) acc z) := by
  have nz : Pilot.rank x ≠ 0 := by
    have := (fresh i x hx).1
    omega
  have hk0 : Pilot.rank (.kid x false) = 2 * Pilot.rank x := by simp [Pilot.rank]
  have hk1 : Pilot.rank (.kid x true) = 2 * Pilot.rank x + 1 := by simp [Pilot.rank]
  have ulen : names.length =
      (Resume.upd (fun cl : MCell w => (Defer.takeFly cl).2) i pool).length := by
    rw [Resume.upd_length, len]
  have clean : ∀ n, (n = 2 * Pilot.rank x ∨ n = 2 * Pilot.rank x + 1) →
      maskOf masks n = none := by
    intro n hn
    cases h : maskOf masks n with
    | none => rfl
    | some b =>
      obtain ⟨p, y', hy, hr⟩ := A.2 n b h
      have := fresh p y' hy
      omega
  have c0 := clean _ (Or.inl rfl)
  have c1 := clean _ (Or.inr rfl)
  have d0 : 2 * Pilot.rank x ≠ Pilot.rank x := by omega
  have d1 : 2 * Pilot.rank x + 1 ≠ Pilot.rank x := by omega
  have d2 : 2 * Pilot.rank x + 1 ≠ 2 * Pilot.rank x := by omega
  constructor
  · intro p y' hy
    rcases Devices.getAt_two _ _ p names y' hy with old | ⟨hp, hy'⟩ | ⟨hp, hy'⟩
    · have hpl := Devices.getAt_lt p names y' old
      rw [grown, Resume.look_append _ _ _ _ (by rw [← ulen]; exact hpl),
        Resume.look_upd (none, none) _ rfl]
      by_cases e : p = i
      · subst e
        obtain rfl : x = y' := Option.some.inj (hx.symm.trans old)
        rw [ite_eq_left rfl]
        show maskOf (bobAfter masks (Pilot.rank x) acc z) (Pilot.rank x) = none
        cases hm : maskOf masks (Pilot.rank x) with
        | none => simp [bobAfter, hm]
        | some b =>
          cases acc
          · simp [bobAfter, hm, maskOf_spend_self]
          · simp [bobAfter, hm, maskOf, d0, d1, maskOf_spend_self]
      · rw [ite_eq_right e, ← A.1 p y' old]
        have r0 : Pilot.rank y' ≠ Pilot.rank x := fun h' => e (uniq p y' old h')
        obtain ⟨r1, r2⟩ := fresh p y' old
        cases hm : maskOf masks (Pilot.rank x) with
        | none => simp [bobAfter, hm]
        | some b =>
          cases acc
          · simp [bobAfter, hm, maskOf_spend_ne _ _ _ r0]
          · simp [bobAfter, hm, maskOf, Ne.symm r1, Ne.symm r2, maskOf_spend_ne _ _ _ r0]
    · subst hy'
      rw [hk0, grown, Fidelity.look_len0 _ _ _ _ _ (hp.trans ulen)]
      cases hm : maskOf masks (Pilot.rank x) with
      | none =>
        rw [hacc hm]
        simp [bobAfter, hm, c0, newCell]
      | some b =>
        cases acc
        · simp [bobAfter, hm, newCell, maskOf_spend_ne _ _ _ d0, c0]
        · simp [bobAfter, hm, newCell, maskOf]
    · subst hy'
      rw [hk1, grown, Fidelity.look_len1 _ _ _ _ _ (by rw [hp, ulen])]
      cases hm : maskOf masks (Pilot.rank x) with
      | none =>
        rw [hacc hm]
        simp [bobAfter, hm, c1, newCell]
      | some b =>
        cases acc
        · simp [bobAfter, hm, newCell, maskOf_spend_ne _ _ _ d1, c1]
        · simp [bobAfter, hm, newCell, maskOf]
  · intro n b h
    have back : maskOf masks n = some b →
        ∃ p y', getAt p (names ++ [.kid x false, .kid x true]) = some y' ∧
          Pilot.rank y' = n := by
      intro h'
      obtain ⟨p, y', hy, hr⟩ := A.2 n b h'
      exact ⟨p, y', Resume.getAt_left p names _ y' hy, hr⟩
    cases hm : maskOf masks (Pilot.rank x) with
    | none =>
      simp only [bobAfter, hm] at h
      exact back h
    | some b' =>
      cases acc
      · simp only [bobAfter, hm] at h
        exact back (maskOf_spend_some _ _ _ _ h).2
      · simp only [bobAfter, hm, ite_true] at h
        by_cases e0 : n = 2 * Pilot.rank x
        · exact ⟨names.length, .kid x false, Devices.getAt_two0 _ _ names, hk0.trans e0.symm⟩
        · by_cases e1 : n = 2 * Pilot.rank x + 1
          · exact ⟨names.length + 1, .kid x true, Devices.getAt_two1 _ _ names,
              hk1.trans e1.symm⟩
          · simp only [maskOf, Ne.symm e0, Ne.symm e1, ite_false] at h
            exact back (maskOf_spend_some _ _ _ _ h).2

/-- When the check is reached, Bob's masks after the decision on the tuple of the attempt `f`
after the edits are `bobAfter` with the answer `vAcc` and the key `vTheir` of the game. -/
theorem decide_bobAfter {K : Type} {dB wB m : Nat} (hash : K → RawB dB wB → BitVec (8 * wB))
    (k : K) (cfg : Config) (st : State wB) (i : Nat) (f : Flight dB wB m)
    (edits : Tape (Edit (Wd dB wB)) (m + 1)) (tagEdits : Tape (Edit (8 * wB)) (m + 1))
    (hi : i < 2 ^ 31) (room : atLimit cfg st.checks = false) :
    (decideRound (m := m) (hash k) cfg st i (landed f edits tagEdits)).2.masks =
      bobAfter st.masks i (vAcc hash k (maskOf st.masks i) f edits tagEdits)
        (vTheir hash k (maskOf st.masks i) f edits tagEdits) := by
  cases hp : maskOf st.masks i with
  | none =>
    rw [decide_noMask (hash k) cfg st i (landed f edits tagEdits) hi (by simp [room]) hp]
    simp [bobAfter, hp]
  | some b =>
    rw [decide_check (hash k) cfg st i (landed f edits tagEdits) hi room b hp]
    simp only [landed, firsts_zipT, seconds_zipT]
    by_cases acc : vAcc hash k (some b) f edits tagEdits = true
    · rw [Frames.receive_material hash k b f edits tagEdits acc]
      simp [bobAfter, hp, acc, Pilot.derive]
    · have hn : Pilot.receiveVeiled (hash k) b (AuthRound.deliver edits f.packets)
          (AuthRound.deliver tagEdits f.tags) = none := by
        have e := Frames.receive_accepts hash k b f edits tagEdits
        cases h : Pilot.receiveVeiled (hash k) b (AuthRound.deliver edits f.packets)
            (AuthRound.deliver tagEdits f.tags) with
        | none => rfl
        | some _ => rw [h] at e; exact absurd e.symm (by simpa using acc)
      rw [hn]
      simp [bobAfter, hp, acc]

/-- **The step `land` keeps the masks in agreement.** If the masks agree, the numbers of the names
are distinct and the numbers of the children of the name `x` at the place `i` are fresh, then
after the game's `land` at the place `i` and the device's decision on `Pilot.rank x`, with the
check reached and the same flight and edits, the masks agree for the dictionary with the two
children appended. It covers acceptance (two new masks on both sides), a wrong tag (the mask is
spent on both sides) and an attempt in flight without Bob's mask (no new mask on either side). -/
theorem agree_step {K : Type} {dB wB m : Nat} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (names : List Devices.Name) (pool : List (MCell (8 * wB))) (st : State wB)
    (A : Agree names pool st.masks) (len : pool.length = names.length) (i : Nat)
    (x : Devices.Name) (hx : getAt i names = some x)
    (uniq : ∀ p y, getAt p names = some y → Pilot.rank y = Pilot.rank x → p = i)
    (fresh : ∀ p y, getAt p names = some y →
      Pilot.rank y ≠ 2 * Pilot.rank x ∧ Pilot.rank y ≠ 2 * Pilot.rank x + 1)
    (hi : Pilot.rank x < 2 ^ 31) (room : atLimit cfg st.checks = false)
    (f : Flight dB wB m) (edits : Tape (Edit (Wd dB wB)) (m + 1))
    (tagEdits : Tape (Edit (8 * wB)) (m + 1)) (ack : Bool) :
    Agree (names ++ [.kid x false, .kid x true]) (landPool hash k pool i f edits tagEdits ack)
      (decideRound (m := m) (hash k) cfg st (Pilot.rank x) (landed f edits tagEdits)).2.masks := by
  rw [decide_bobAfter hash k cfg st _ f edits tagEdits hi room, landPool, ← A.1 i x hx]
  exact agree_land names pool st.masks A len i x hx uniq fresh ack _ _ _
    (fun h => by rw [h]; rfl)

/-- After the first attempt of a session at a root, the masks of the children agree. -/
theorem first_children {K : Type} {dB wB m : Nat} (hash : K → RawB dB wB → BitVec (8 * wB))
    (k : K) (cfg : Config) (pads : List (BitVec (8 * wB))) (count : pads.length = 8)
    (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire) (checks : Nat)
    (room : atLimit cfg checks = false) (f : Flight dB wB m)
    (edits : Tape (Edit (Wd dB wB)) (m + 1)) (tagEdits : Tape (Edit (8 * wB)) (m + 1))
    (ack : Bool) :
    Agree ((Devices.winit 8).names ++ [.kid (.root j) false, .kid (.root j) true])
      (landPool hash k (startPool j (commonPool pads)) j f edits tagEdits ack)
      (decideRound (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩ wire
        (landed f edits tagEdits)).2.masks := by
  obtain ⟨hj, rfl⟩ := binds_init j wire bind
  have A := agree_start _ _ _ (agree_init pads count) j
  refine agree_step hash k cfg (Devices.winit 8).names _ ⟨numbered 8 pads, checks⟩ A ?_ j (.root j)
    (Devices.roots_at 8 j hj) ?_ ?_ (show 8 + j < 2 ^ 31 by omega) room f edits tagEdits ack
  · rw [startPool, Resume.upd_length, commonPool_length, count]
    exact (roots_length 8).symm
  · intro p y hy hr
    obtain ⟨_, rfl⟩ := getAt_roots 8 p y hy
    change 8 + p = 8 + j at hr
    omega
  · intro p y hy
    obtain ⟨hp, rfl⟩ := getAt_roots 8 p y hy
    change 8 + p ≠ 2 * (8 + j) ∧ 8 + p ≠ 2 * (8 + j) + 1
    omega

/-- The dictionary after one attempt at the root `j`. -/
theorem getAt_after_root (j p : Nat) (y : Devices.Name)
    (h : getAt p (Devices.roots 8 ++ [.kid (.root j) false, .kid (.root j) true]) = some y) :
    (p < 8 ∧ y = .root p) ∨ (p = 8 ∧ y = .kid (.root j) false) ∨
      (p = 9 ∧ y = .kid (.root j) true) := by
  rcases Devices.getAt_two _ _ p _ y h with old | ⟨hp, hy⟩ | ⟨hp, hy⟩
  · exact Or.inl (getAt_roots 8 p y old)
  · rw [roots_length] at hp; exact Or.inr (Or.inl ⟨hp, hy⟩)
  · rw [roots_length] at hp; exact Or.inr (Or.inr ⟨hp, hy⟩)

/-- Without a limit, from the start of a session: after the game's `start` and `land` at the root
`j1`, then at the root `j2 ≠ j1`, and the device's decisions on the two names in the same order,
with no other decision between them, the masks agree. With `j1` and `j2` exchanged this is the
other order of landing. The second start comes after the first `land`: the two attempts are not in
flight at once. -/
theorem second_children {K : Type} {dB wB m : Nat} (hash : K → RawB dB wB → BitVec (8 * wB))
    (k : K) (cfg : Config) (nolimit : cfg.limit = none) (pads : List (BitVec (8 * wB)))
    (count : pads.length = 8) (j1 j2 : Nat) (h1 : j1 < 8) (h2 : j2 < 8) (ne : j1 ≠ j2)
    (checks : Nat) (f1 f2 : Flight dB wB m) (edits1 edits2 : Tape (Edit (Wd dB wB)) (m + 1))
    (tagEdits1 tagEdits2 : Tape (Edit (8 * wB)) (m + 1)) (ack1 ack2 : Bool) :
    Agree ((Devices.winit 8).names ++ [.kid (.root j1) false, .kid (.root j1) true] ++
        [.kid (.root j2) false, .kid (.root j2) true])
      (landPool hash k (startPool j2
          (landPool hash k (startPool j1 (commonPool pads)) j1 f1 edits1 tagEdits1 ack1))
        j2 f2 edits2 tagEdits2 ack2)
      (decideRound (m := m) (hash k) cfg
        (decideRound (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩ (8 + j1)
          (landed f1 edits1 tagEdits1)).2 (8 + j2) (landed f2 edits2 tagEdits2)).2.masks := by
  have room : ∀ n, atLimit cfg n = false := by intro n; simp [atLimit, nolimit]
  have A1 := first_children hash k cfg pads count j1 (8 + j1) (binds_root j1 h1) checks (room _)
    f1 edits1 tagEdits1 ack1
  have A2 := agree_start _ _ _ A1 j2
  refine agree_step hash k cfg _ _ _ A2 ?_ j2 (.root j2)
    (Resume.getAt_left j2 _ _ _ (Devices.roots_at 8 j2 h2)) ?_ ?_ (show 8 + j2 < 2 ^ 31 by omega)
    (room _) f2 edits2 tagEdits2 ack2
  · rw [startPool, Resume.upd_length, landPool_length, startPool, Resume.upd_length,
      commonPool_length, count, List.length_append]
    show 8 + 2 = (Devices.roots 8).length + 2
    rw [roots_length]
  · intro p y hy hr
    rcases getAt_after_root j1 p y hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · change 8 + p = 8 + j2 at hr; omega
    · change 2 * (8 + j1) + 0 = 8 + j2 at hr; omega
    · change 2 * (8 + j1) + 1 = 8 + j2 at hr; omega
  · intro p y hy
    rcases getAt_after_root j1 p y hy with ⟨hp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · change 8 + p ≠ 2 * (8 + j2) ∧ 8 + p ≠ 2 * (8 + j2) + 1; omega
    · change 2 * (8 + j1) + 0 ≠ 2 * (8 + j2) ∧ 2 * (8 + j1) + 0 ≠ 2 * (8 + j2) + 1; omega
    · change 2 * (8 + j1) + 1 ≠ 2 * (8 + j2) ∧ 2 * (8 + j1) + 1 ≠ 2 * (8 + j2) + 1; omega

end Agree

/-! ## The first attempt with the branch without delivery closed -/

section Closed

variable {dB wB m : Nat}

/-- Whether a node of a plan is the step `land` at the place `place`. -/
def landsAt {d v w c m e r q : Nat} (place : Nat) : VPlan d v w c m e r q → Bool
  | .land j _ _ _ _ _ => place == j
  | _ => false

/-- **The first attempt, closed.** At the start of a session, for a place `j` bound to the name
`wire`, the mask `a` at the place, any check counter, any strategy and the flight the game creates
from any randomness: the ledger allows the start at `j`, after it the attempt is in flight, Bob's
half of the cell at `j` is the device's mask under `wire`, and, when the branch without delivery
ends the plan (`quiet` is `.done`), the node after the start is the step `land` at `j` exactly
when some window of the device's stream decides on `wire`. That decision may be any, a refusal at
the limit included. The statement is about the node after the start, not the steps after it;
with another `quiet` the node may be a `land` without a decision (example below). -/
theorem first_attempt_closed {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (label : Bytes) (hl : label.length = 8) (routes : m + 1 ≤ 256)
    (pads : List (BitVec (8 * wB))) (count : pads.length = 8) (j wire : Nat)
    (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB)) (hp : pads[j]? = some a)
    (checks : Nat) {e r q : Nat}
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent : View dB wB m → VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (taps : Tape Bool (m + 1)) (P : Tape (BitVec (Wd dB wB)) (m + 1))
    (sm : Tape (BitVec (8 * wB)) m) (S : View dB wB m → List (Move dB wB)) :
    Await.mayStart (Resume.init 8) [] j = true ∧
    Await.inAir (Resume.init 8) [j] j = true ∧
    (Resume.look (none, none) j (startPool j (commonPool pads))).2 =
      maskOf (numbered 8 pads) wire ∧
    landsAt j (afterStart label wire j S echo next absent (fun _ => .done)
        (viewOf (flightOf hash k a taps P sm))) =
      appears wire (stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
        (inputsOf label wire (flightOf hash k a taps P sm)
          (S (viewOf (flightOf hash k a taps P sm))))) := by
  have bj := binds_init j wire bind
  have ok := (initial_root pads count j bj.1).2.2.1
  rw [commonPool_length, count] at ok
  have node := first_attempt_node pads j wire bind a hp (fun _ => none)
    (flightOf hash k a taps P sm)
  refine ⟨ok, node.1, node.2.2.1.trans node.2.2.2.symm, ?_⟩
  have dec := decision_from_view (hash k) cfg label ⟨numbered 8 pads, checks⟩ wire hl
    (by omega) (by omega) routes S (flightOf hash k a taps P sm)
  unfold stream
  rw [dec]
  unfold afterStart
  split <;> simp_all only [landsAt, beq_self_eq_true, Bool.not_eq_true]

end Closed

/-! ## Examples -/

section Examples

-- The first name of a session is 8 and its place is 0. The ledger of the start allows the place
-- 0 and refuses the place 8: a single number for both is refused at the start.
example : Pilot.rank (.root 0) = 8 := rfl
example : Await.mayStart (Resume.init 8) [] 0 = true := by decide
example : Await.mayStart (Resume.init 8) [] 8 = false := by decide

-- The place 8 after the first attempt holds the name 16 or 18, depending on that attempt.
example : ((Devices.wstep (Devices.winit 8) (.attempt 0 true)).names[8]?).map Pilot.rank =
    some 16 := by decide
example : ((Devices.wstep (Devices.winit 8) (.attempt 1 true)).names[8]?).map Pilot.rank =
    some 18 := by decide

/-- The dictionary of `Devices` after an attempt at a root place appends the two children. -/
theorem names_after_root (j : Nat) (hj : j < 8) (acc : Bool) :
    (Devices.wstep (Devices.winit 8) (.attempt j acc)).names =
      (Devices.winit 8).names ++ [.kid (.root j) false, .kid (.root j) true] := by
  revert acc
  revert j
  decide

-- The place 8 has no name at the start.
example (wire : Nat) : ¬ Binds (Devices.winit 8).names 8 wire := by
  intro ⟨x, hx, _⟩
  have none8 : getAt 8 (Devices.winit 8).names = none := by decide
  rw [none8] at hx
  cases hx

-- An attempt in flight whose mask Bob no longer holds (spent by an own sending): `land` still
-- changes the ledger, two places are added.
example : Resume.bobHas (Resume.step (Resume.init 8) (.stray 0)) 0 = false := by decide
example : Await.inAir (Resume.step (Resume.init 8) (.stray 0)) [0] 0 = true := by decide
example :
    (Resume.step (Resume.step (Resume.init 8) (.stray 0)) (.attempt 0 false)).bob.masks.length =
      10 := by decide

/-- An eight-byte session label for the small examples. -/
def lab : Bytes := List.replicate 8 0

/-- A flight with two routes, one-byte blocks and tags, nothing read. -/
def toy : Flight 1 1 1 :=
  ⟨0, .cons false (.cons false .nil), .cons 0 (.cons 0 .nil), .cons 0 (.cons 0 .nil)⟩

-- No delivery, one route missing, full delivery.
example : ready 1 lab 8 ([] : List (Move 1 1)) 2 0 = false := rfl
example : ready 1 lab 8 (honestMoves (dB := 1) (wB := 1) 1 0) 2 0 = false := rfl
example : ready 1 lab 8 (honestMoves (dB := 1) (wB := 1) 2 0) 2 0 = true := rfl

-- Without delivery the node after the start is `quiet`.
example {e r q : Nat} (echo : View 1 1 1 → Bool → Option (BitVec 8) → Option (BitVec 8))
    (next : View 1 1 1 → Bool → Option (BitVec 8) → VPlan 8 8 8 8 1 e r q)
    (absent quiet : View 1 1 1 → VPlan 8 8 8 8 1 e (r + 1) q) :
    afterStart lab 8 0 (fun _ => []) echo next absent quiet (viewOf toy) = quiet (viewOf toy) :=
  rfl

/-- A hash that is constant zero, for the small examples. -/
def zeroHash : RawB 1 1 → BitVec 8 := fun _ => 0

/-- The name and the kind of a decision: limit 1, no mask 2, wrong tag 3, acceptance 4. -/
def code : Result 1 1 → Nat × Nat
  | ⟨.complete i .limit, _, _, _⟩ => (i, 1)
  | ⟨.complete i .noMask, _, _, _⟩ => (i, 2)
  | ⟨.complete i .badTag, _, _, _⟩ => (i, 3)
  | ⟨.complete i (.accepted _ _), _, _, _⟩ => (i, 4)
  | _ => (0, 0)

/-- Own frames of the name 9 on both routes, then the honest frames of the attempt. -/
def otherFirst : List (Move 1 1) :=
  [.own (0, encodeEnvelope 1 1 lab ⟨9, 0, (0, 0)⟩),
    .own (1, encodeEnvelope 1 1 lab ⟨9, 1, (0, 0)⟩)] ++ honestMoves 2 0

-- With a strict limit of one check, a window of another name spends the budget, and the full
-- tuple of the attempt is refused with `limit`. Without the limit it is accepted.
example : (stream 1 zeroHash ⟨some 1, true⟩ lab ⟨[(8, 0)], 0⟩
    (inputsOf lab 8 toy otherFirst)).map code = [(9, 2), (8, 1)] := by decide
example : (stream 1 zeroHash ⟨none, true⟩ lab ⟨[(8, 0)], 0⟩
    (inputsOf lab 8 toy otherFirst)).map code = [(9, 2), (8, 4)] := by decide
-- Another mask: a wrong tag. One route missing: no decision.
example : (stream 1 zeroHash ⟨none, true⟩ lab ⟨[(8, 1)], 0⟩
    (inputsOf lab 8 toy (honestMoves 2 0))).map code = [(8, 3)] := by decide
example : (stream 1 zeroHash ⟨none, true⟩ lab ⟨[(8, 0)], 0⟩
    (inputsOf lab 8 toy (honestMoves 1 0))).map code = [(0, 0)] := by decide

-- Without delivery, `quiet` ending the plan gives no `land`; a free `quiet` may itself be a
-- `land` at the same place, and the plan still reads at most one route of two.
example (v : View 1 1 1) :
    landsAt 0 (afterStart (dB := 1) (wB := 1) (m := 1) (e := 0) (r := 0) (q := 0) lab 8 0
      (fun _ => []) (fun _ _ z => z) (fun _ _ _ => .done) (fun _ => .done) (fun _ => .done) v) =
      false ∧
    landsAt 0 (afterStart (dB := 1) (wB := 1) (m := 1) (e := 0) (r := 0) (q := 0) lab 8 0
      (fun _ => []) (fun _ _ z => z) (fun _ _ _ => .done) (fun _ => .done)
      (fun _ => .land 0 (AuthRound.untouched 40 2) (AuthRound.untouched 8 2) (fun _ z => z)
        (fun _ _ => .done) .done) v) = true :=
  ⟨rfl, rfl⟩
example : (attemptPlan (dB := 1) (wB := 1) (m := 1) (e := 0) (r := 0) (q := 0) lab 8 0 toy.taps
    (fun _ => []) (fun _ _ z => z) (fun _ _ _ => .done) (fun _ => .done)
    (fun _ => .land 0 (AuthRound.untouched 40 2) (AuthRound.untouched 8 2) (fun _ z => z)
      (fun _ _ => .done) .done) .done).Incomplete := by
  apply attemptPlan_incomplete
  · decide
  · intro _ _ _; trivial
  · intro _; trivial
  · intro _; exact ⟨fun _ _ => trivial, trivial⟩
  · trivial

/-- The place and the name of a mask can coincide in value later in a session: when the root
places `1, 2, 3, 4, 0` land in that order, the place 16 holds the first child of the root 0,
whose name is 16. The two numbers still have different meanings. -/
theorem coincident_numbers :
    Binds (Devices.wrun (Devices.winit 8) [.attempt 1 true, .attempt 2 true, .attempt 3 true,
      .attempt 4 true, .attempt 0 true]).names 16 16 :=
  ⟨.kid (.root 0) false, by decide, rfl⟩

/-- Eight shared one-byte masks for the small examples; the mask of the name 9 differs from the
others. -/
def pads8 : List (BitVec 8) := [0, 1, 0, 0, 0, 0, 0, 0]

/-- The device's stream from the eight masks `pads8`: own frames of the name 9 on both routes,
then the honest frames of the attempt under the name 8. -/
def otherRun (cfg : Config) : List (Result 1 1) :=
  stream 1 zeroHash cfg lab ⟨numbered 8 pads8, 0⟩ (inputsOf lab 8 toy otherFirst)

/-- The game's pool after the steps `start` and `land` at the place 0 alone, with the edits
chosen for the name 8. -/
def targetPool : List (MCell 8) :=
  landPool (g := 24) (fun _ : Unit => zeroHash) () (startPool 0 (commonPool pads8)) 0 toy
    (chooseEdits 1 lab 8 otherFirst).1 (chooseEdits 1 lab 8 otherFirst).2 true

-- A window of the name 9 with a wrong tag before the attempt 8: without a limit the device
-- spends the mask 9 and accepts 8; with a strict limit of one check it refuses 8 with `limit`.
example : (otherRun ⟨none, true⟩).map code = [(9, 3), (8, 4)] := by decide
example : (otherRun ⟨some 1, true⟩).map code = [(9, 3), (8, 1)] := by decide
example : maskOf (stateAfter ⟨numbered 8 pads8, 0⟩ (otherRun ⟨none, true⟩)).masks 9 = none := by
  decide
example : (Resume.look (none, none) 1 targetPool).2 = some 1 := by decide

/-- A window of another name between the start of a session and the attempt breaks the agreement
of all masks with a plan that has only the steps of the attempt: the device has spent the mask 9,
the pool of the game still holds it at the place 1. `first_children` and `second_children` have
no such window. -/
theorem other_window_breaks_agree :
    ¬ Agree ((Devices.winit 8).names ++ [.kid (.root 0) false, .kid (.root 0) true]) targetPool
      (stateAfter ⟨numbered 8 pads8, 0⟩ (otherRun ⟨none, true⟩)).masks := by
  intro A
  have e := A.1 1 (.root 1) (by decide)
  change maskOf (stateAfter ⟨numbered 8 pads8, 0⟩ (otherRun ⟨none, true⟩)).masks 9 =
    (Resume.look (none, none) 1 targetPool).2 at e
  have h9 : maskOf (stateAfter ⟨numbered 8 pads8, 0⟩ (otherRun ⟨none, true⟩)).masks 9 = none := by
    decide
  have h1 : (Resume.look (none, none) 1 targetPool).2 = some 1 := by decide
  rw [h9, h1] at e
  cases e

end Examples

end Attempt
end Retry
