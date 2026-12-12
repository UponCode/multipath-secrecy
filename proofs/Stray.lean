import Attempt

set_option autoImplicit false

/-!
# One own window of the adversary before the decision on the attempt (stage A3.1)

`Attempt.lean` relates the first attempt of a session to a plan of the game when no other window
comes before the decision on it. A window of another name decides on the adversary's own frames
(`Landing.window_solo`); with a wrong tag it spends a mask of Bob that a plan with only the steps
of the attempt keeps (`Attempt.other_window_breaks_agree`). Here one such window is related to the
game's own sending `solo` of `Veil.veilX`. The window comes after the start of the attempt and
before the first decision on it; frames of the attempt may already be in the buffer. The main
correspondence results `one_window_root`, `one_window_root_game` and `one_window_unnamed` assume
no check limit; `first_window_name` and `one_window_view` hold for any configuration, and
`solo_step` needs the check budget not reached.

## The first window, from the view

`skeleton m label i moves` lists the name and the route of each frame the moves put at Bob while
the attempt under the name `i` is in flight. It reads the moves and the public parameters only,
not the shares of the attempt. `firstName n sk` is the name whose tuple of `n` routes is full
first when the entries arrive in order.

* `first_window_name` — the first window from an empty buffer decides on `firstName` of the
  skeleton; when it ends without a full tuple, `firstName` is `none`.

## The game's own sending

`soloHits h key tg ob`: Bob holds a mask in his half `ob` of the cell, and the tag matches.

* `veil_solo_hit` — the game stops at an own sending that passes: its count is the verdict on the
  state marked forged times the variants of the remaining sendings.
* `veil_solo_miss` — otherwise the game takes Bob's half of the cell, keeps Alice's
  (`solo_keeps_alice`), marks the place in the ledger and goes on; an attempt in flight stays in
  flight (`inAir_stray`).

## One window, case by case, with the masks in agreement

* `solo_step` — a name at exactly one place `p`, its number below `2^31`, the check budget not
  reached: Bob accepts the adversary's tuple of the name exactly when the game's own sending at `p`
  with the sum of the value shares and the sum of the tag shares passes the check with Bob's half
  of the cell at `p`. When it does not (a wrong tag, or no mask), the masks agree with the pool
  after the own sending.
* `window_no_bob_mask` — a known place without Bob's mask: the receiver keeps its masks, and a
  solo check cannot pass or change the pool. For an eligible other name at that place,
  `soloStep` still schedules `solo`. A strict `noMask` decision increments the counter.
* `window_unnamed` — a number that no place has: Bob holds no mask under it, his masks stay and
  agree with the same pool. The plan puts no step; the number is not used as a place.
* `window_noChildren` — a number from `2^31`: Bob's whole state stays. The plan puts no step, even
  when a place has the name and Bob's half there is a mask.

With strict counting and no check limit, a missing mask costs one check for an eligible name; a
name of `2^31` or greater is refused before counting. Neither refusal changes Bob's masks, so the
agreement of masks says nothing about the check budget.

## The plan

`soloStep` reads the moves: when the first window decides on another name below `2^31` that a place
of the dictionary has (`placeOf`), it gives the own sending at that place with the key and the tag
of the adversary's first full tuple of the name (`soloOf`); otherwise nothing. `windowNode` puts
it before `Attempt.afterStart`; `windowPlan` starts the attempt first.

* `windowNode_some`, `windowNode_none` — the node is `solo` before `afterStart`, or `afterStart`.
* `windowPlan_incomplete`, `window_plan_game` — as `Attempt.attemptPlan_incomplete` and
  `Attempt.first_attempt_game` for this plan.

## One own window before the decision on the attempt in the device's stream

The stream is the one the bench runs from an empty buffer (`Attempt.stream`). The first window
decides on another name, the second on the attempt.

* `one_window_view` — the first name is `firstName` of the skeleton; the first decision is on the
  adversary's first full tuple of that name, with Bob's state at the start; `ready` holds for the
  attempt; the second decision is on the attempt's tuple after the edits chosen from the moves,
  with Bob's state after the first. Frames of the attempt that arrived before stay in the buffer.
* `one_window_root` — from the start of a session, a window of another root `p`: the plan's node
  is the own sending at `p`; the device accepts exactly when that sending passes; otherwise the
  masks agree after it, the decision on the attempt is the answer of `land` with Alice's mask, and
  the masks agree after the game's `land`.
* `one_window_root_game` — there, on acceptance the game's count at the node is the value at which
  it stops, with the forgery flag set and before `land`, whatever the device decides later;
  otherwise it is the count of `afterStart` after the own sending, the attempt is still in
  flight, and `afterStart` is `land` at the place.
* `one_window_unnamed` — from the start of a session, a window of a number no root has: no step;
  the first decision is `noChildren` or `noMask` and the masks stay; the decision on the attempt
  and the masks after `land` as above.

## Examples

The first name and the own sending for 9 → 8, 32 → 8, a name from `2^31` and an honest frame that
arrives before the other window. `other_window_solo_agrees` is the run of
`Attempt.other_window_breaks_agree` with the own sending in the plan: the masks agree.
`unnamed_window_agrees` is 32 → 8. For two attempts with a window between them: 8 → 32 → 10 keeps
the masks of 8 → 10 and counts one check more; `between_solo_agrees` shows that with the own
sending between the attempts the masks agree on the run 8 → 9 → 10.

## What is not here

* More than one window before the decision on the attempt, windows after the decision on it,
  and windows between two attempts as a theorem. `between_solo_agrees` is one run.
* The check limit. The main correspondence results assume `cfg.limit = none`. With a limit, the
  window spends budget and the decision on the attempt can become `limit`, which the game does
  not have.
* A second full tuple under the attempt's name, confirmations, restarts, Alice's masks.
* The transfer of the game's bounds to the executions of the devices.
-/

namespace Retry
namespace Stray

open WC (Tape tag tapes words mass)
open AuthRound (Edit)
open Multipath (combine observe split)
open Retry.Veil (VFlight VFlights VPlan vAcc vTheir vReply veilX veilSize)
open Retry.Receiver
open Retry.Landing
open Retry.Attempt
open Retry.Frames (Frame firstOn gather pairUp)
open Confirm.Loss (getAt)

/-! ## The first window, from the view -/

section Skeleton

variable {dB wB m : Nat}

/-- The name and the route of a frame. -/
def spot {X : Type} (g : Frame X) : Nat × Nat := (g.name, g.route)

/-- The name and route of each frame the moves put at Bob, in order, when the attempt under the
name `i` is in flight: a `pass` of a route of the session gives `(i, j)`, an own input gives the
name and route it parses to, an input that does not parse gives nothing. It reads the moves and
the public parameters only. -/
def skeleton (m : Nat) (label : Bytes) (i : Nat) : List (Move dB wB) → List (Nat × Nat)
  | [] => []
  | .pass j _ _ :: rest =>
    if j < m + 1 then (i, j) :: skeleton m label i rest else skeleton m label i rest
  | .own x :: rest =>
    ((parseEnvelope dB wB m label x).frame?.map spot).toList ++ skeleton m label i rest

/-- The frames of the inputs of the moves have the names and routes of `skeleton`. -/
theorem skeleton_parsed (label : Bytes) (i : Nat) (hl : label.length = 8) (lo : 8 ≤ i)
    (hi : i < 2 ^ 32) (routes : m + 1 ≤ 256) (f : Flight dB wB m) :
    ∀ moves : List (Move dB wB),
      (parsed dB wB m label (inputsOf label i f moves)).map spot = skeleton m label i moves
  | [] => rfl
  | .pass j ev et :: rest => by
    have ih := skeleton_parsed label i hl lo hi routes f rest
    by_cases hj : j < m + 1
    · obtain ⟨p, hp⟩ := nthT_lt f.packets j hj
      obtain ⟨t, ht⟩ := nthT_lt f.tags j hj
      obtain ⟨e1, e2⟩ := realize_pass label i hl lo hi routes f j hj ev et p t hp ht
      have cons : inputsOf label i f (.pass j ev et :: rest) =
          (j, encodeEnvelope dB wB label ⟨i, j, (ev.apply p, et.apply t)⟩) ::
            inputsOf label i f rest := by
        simp only [inputsOf, List.filterMap_cons, e1]
      rw [cons, parsed_cons_some m label _ e2, List.map_cons, ih]
      simp [skeleton, hj, spot]
    · have none : realize label i f (.pass j ev et) = none := by
        simp [realize, nthT_ge f.packets j (by omega)]
      have cons : inputsOf label i f (.pass j ev et :: rest) = inputsOf label i f rest := by
        simp only [inputsOf, List.filterMap_cons, none]
      rw [cons, ih]
      simp [skeleton, hj]
  | .own x :: rest => by
    have ih := skeleton_parsed label i hl lo hi routes f rest
    have cons : inputsOf label i f (.own x :: rest) = x :: inputsOf label i f rest := by
      simp [inputsOf, realize]
    rw [cons]
    cases hp : (parseEnvelope dB wB m label x).frame? with
    | none => rw [parsed_cons_none m label _ hp, ih]; simp [skeleton, hp]
    | some g => rw [parsed_cons_some m label _ hp, List.map_cons, ih]; simp [skeleton, hp]

/-- Whether the entries have the name `i` on each of the `n` routes from `j`. -/
def fullIn (i : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _ => true
  | n + 1, j, sk => sk.contains (i, j) && fullIn i n (j + 1) sk

theorem firstOn_isSome {X : Type} (i j : Nat) : ∀ fs : List (Frame X),
    (firstOn i j fs).isSome = (fs.map spot).contains (i, j)
  | [] => rfl
  | g :: gs => by
    by_cases e : g.name = i ∧ g.route = j
    · have h : firstOn i j (g :: gs) = some g.body := by simp [firstOn, e]
      rw [h]
      simp [spot, e.1, e.2]
    · rw [Frames.firstOn_skip i j g gs e, firstOn_isSome i j gs]
      have ne : ¬ ((i, j) = (g.name, g.route)) := by
        intro h; simp only [Prod.mk.injEq] at h; exact e ⟨h.1.symm, h.2.symm⟩
      simp [spot, ne]

/-- Whether a tuple is full depends on the names and routes of the frames only. -/
theorem gather_isSome {X : Type} (i : Nat) (fs : List (Frame X)) : ∀ (n j : Nat),
    (gather i n j fs).isSome = fullIn i n j (fs.map spot)
  | 0, _ => rfl
  | n + 1, j => by
    rw [gather, pairUp_isSome, firstOn_isSome, gather_isSome i fs n (j + 1)]
    rfl

/-- More entries keep a full tuple full. -/
theorem fullIn_append (i : Nat) (more : List (Nat × Nat)) : ∀ (n j : Nat) (sk : List (Nat × Nat)),
    fullIn i n j sk = true → fullIn i n j (sk ++ more) = true
  | 0, _, _, _ => rfl
  | n + 1, j, sk, h => by
    simp only [fullIn, Bool.and_eq_true] at h ⊢
    have h1 := h.1
    exact ⟨by simp only [List.contains_append, h1, Bool.true_or],
      fullIn_append i more n (j + 1) sk h.2⟩

/-- After the entries `seen`, the name of the first entry with which the tuple of `n` routes of
its own name is full. -/
def firstFull (n : Nat) : List (Nat × Nat) → List (Nat × Nat) → Option Nat
  | _, [] => none
  | seen, x :: rest =>
    if fullIn x.1 n 0 (seen ++ [x]) then some x.1 else firstFull n (seen ++ [x]) rest

/-- The name whose tuple of `n` routes is full first when the entries arrive in order. -/
def firstName (n : Nat) (sk : List (Nat × Nat)) : Option Nat := firstFull n [] sk

theorem firstFull_skip (n : Nat) (rest : List (Nat × Nat)) : ∀ (A seen : List (Nat × Nat)),
    (∀ y, fullIn y n 0 (seen ++ A) = false) →
      firstFull n seen (A ++ rest) = firstFull n (seen ++ A) rest
  | [], seen, _ => by simp
  | a :: A, seen, h => by
    have ha : fullIn a.1 n 0 (seen ++ [a]) = false := by
      cases e : fullIn a.1 n 0 (seen ++ [a]) with
      | false => rfl
      | true =>
        have := fullIn_append a.1 A n 0 _ e
        rw [List.append_assoc, List.singleton_append, h a.1] at this
        exact absurd this (by simp)
    have h' : ∀ y, fullIn y n 0 ((seen ++ [a]) ++ A) = false := by
      intro y; rw [List.append_assoc, List.singleton_append]; exact h y
    show (if fullIn a.1 n 0 (seen ++ [a]) = true then some a.1
      else firstFull n (seen ++ [a]) (A ++ rest)) = _
    rw [ha, firstFull_skip n rest A (seen ++ [a]) h', List.append_assoc, List.singleton_append]
    rfl

theorem firstFull_none (n : Nat) (A seen : List (Nat × Nat))
    (h : ∀ y, fullIn y n 0 (seen ++ A) = false) : firstFull n seen A = none := by
  have e := firstFull_skip n [] A seen h
  rw [List.append_nil] at e
  rw [e]
  rfl

/-- **The first window, from the view.** The first window from an empty buffer on the inputs of
the moves decides on the name `firstName` of the skeleton; when it ends without a full tuple,
`firstName` is `none`. The skeleton reads the moves and the public parameters only. -/
theorem first_window_name (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes)
    (i : Nat) (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2 ^ 32) (routes : m + 1 ≤ 256)
    (st : State wB) (f : Flight dB wB m) (moves : List (Move dB wB)) (r : Result dB wB)
    (hr : window m hash cfg label [] st (inputsOf label i f moves) = r) :
    (∀ n d, r.outcome = .complete n d → firstName (m + 1) (skeleton m label i moves) = some n) ∧
    (r.outcome = .incomplete → firstName (m + 1) (skeleton m label i moves) = none) := by
  have sk := skeleton_parsed label i hl lo hi routes f moves
  refine ⟨fun n d ho => ?_, fun ho => ?_⟩
  · obtain ⟨pos, le, nf, ⟨x, g, hx, hg, gn⟩, t, ht, -, -, -⟩ :=
      window_complete _ [] st [] r n d (represents_nil _) (nonefull_nil _ (by omega)) hr ho
    generalize hxs : inputsOf label i f moves = xs at *
    obtain ⟨u, hu⟩ : ∃ u, r.used = u + 1 := ⟨r.used - 1, by omega⟩
    rw [hu, Nat.add_sub_cancel] at nf hx
    rw [hu] at ht
    have take1 : xs.take (u + 1) = xs.take u ++ [x] := by
      rw [List.take_add_one, hx]; rfl
    have whole : xs = xs.take u ++ x :: xs.drop (u + 1) := by
      conv => lhs; rw [← List.take_append_drop (u + 1) xs]
      rw [take1, List.append_assoc]; rfl
    have pxs : parsed dB wB m label xs = parsed dB wB m label (xs.take u) ++
        g :: parsed dB wB m label (xs.drop (u + 1)) := by
      conv => lhs; rw [whole]
      rw [parsed_append, parsed_cons_some m label _ hg]
    have keys : skeleton m label i moves =
        (parsed dB wB m label (xs.take u)).map spot ++
          spot g :: (parsed dB wB m label (xs.drop (u + 1))).map spot := by
      rw [← sk, pxs, List.map_append, List.map_cons]
    have none : ∀ y, fullIn y (m + 1) 0 ([] ++ (parsed dB wB m label (xs.take u)).map spot)
        = false := by
      intro y
      have e := nf y
      rw [List.nil_append] at e
      rw [List.nil_append, ← gather_isSome, e]
      rfl
    have full : fullIn n (m + 1) 0 ((parsed dB wB m label (xs.take u)).map spot ++ [spot g])
        = true := by
      have pn : parsed dB wB m label [] = [] := rfl
      rw [List.nil_append, take1, parsed_append, parsed_cons_some m label _ hg, pn] at ht
      have e := gather_isSome n (parsed dB wB m label (xs.take u) ++ [g]) (m + 1) 0
      rw [ht, List.map_append] at e
      exact e.symm
    rw [keys, firstName, firstFull_skip _ _ _ [] none, List.nil_append]
    show (if fullIn (spot g).1 (m + 1) 0 (_ ++ [spot g]) = true then some (spot g).1
      else _) = _
    have gn' : (spot g).1 = n := gn
    rw [gn', full]
    rfl
  · have nf := (window_incomplete _ [] st [] r (represents_nil _) (nonefull_nil _ (by omega))
      hr ho).2.2.2
    apply firstFull_none
    intro y
    have e := nf y
    rw [List.nil_append] at e ⊢
    rw [← sk, ← gather_isSome, e]
    rfl

end Skeleton
/-! ## The game's own sending and Bob's check -/

section Solo

/-- Whether the game's own sending with the key `key` and the tag `tg` passes Bob's check with his
half `ob` of the cell: Bob holds a mask and the tag matches. -/
def soloHits {g w : Nat} (h : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w)))
    (tg : BitVec w) : Option (BitVec w) → Bool
  | some b => decide (tag h b key = tg)
  | none => false

variable {K : Type} {d v w c m : Nat}

/-- **The game stops at an own sending that passes.** When the game's own sending at the place
`i` passes Bob's check with his half of the cell, the count of the game is the verdict on the
state marked forged, times the variants of the remaining sendings: the game ends there. -/
theorem veil_solo_hit (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch → Data.State d v w c m →
      List (BitVec d) → Bool)
    (k : K) (s : Resume.Sys) (mm : Resume.Memo) (air lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State d v w c m) (hist : List (BitVec d)) {e r q : Nat} (i : Nat)
    (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w) (next : VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m)
    (hit : soloHits (hash k) key tg (Resume.look (none, none) i pool).2 = true) :
    veilX hash h codes W k s mm air lost g st hist (.solo i key tg next) pool fl =
      (if W s air lost g ⟨st.cells, true, st.log⟩ hist then 1 else 0) *
        (veilSize (((d + v) + c) + (w + w)) w m) ^ e := by
  show trySolo _ _ (hash k) key tg (Resume.look (none, none) i pool).2 _ = _
  cases hb : (Resume.look (none, none) i pool).2 with
  | none => rw [hb] at hit; cases hit
  | some b =>
    rw [hb] at hit
    have ht : tag (hash k) b key = tg := of_decide_eq_true hit
    simp [trySolo, ht]

/-- **The game goes on after an own sending that fails.** Otherwise the game takes Bob's half of
the cell at the place `i`, keeps Alice's half, marks the place in the ledger and goes on. -/
theorem veil_solo_miss (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch → Data.State d v w c m →
      List (BitVec d) → Bool)
    (k : K) (s : Resume.Sys) (mm : Resume.Memo) (air lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State d v w c m) (hist : List (BitVec d)) {e r q : Nat} (i : Nat)
    (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w) (next : VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m)
    (miss : soloHits (hash k) key tg (Resume.look (none, none) i pool).2 = false) :
    veilX hash h codes W k s mm air lost g st hist (.solo i key tg next) pool fl =
      veilX hash h codes W k (Resume.step s (.stray i)) mm air lost g st hist next
        (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool) fl := by
  show trySolo _ _ (hash k) key tg (Resume.look (none, none) i pool).2 _ = _
  cases hb : (Resume.look (none, none) i pool).2 with
  | none => rfl
  | some b =>
    rw [hb] at miss
    have ht : ¬ tag (hash k) b key = tg := of_decide_eq_false miss
    simp [trySolo, ht]

/-- The own sending changes only Bob's side of the ledger: an attempt in flight stays in flight. -/
theorem inAir_stray (s : Resume.Sys) (air : List Nat) (i p : Nat) :
    Await.inAir (Resume.step s (.stray p)) air i = Await.inAir s air i := rfl

/-- The own sending keeps Alice's half of every cell. -/
theorem solo_keeps_alice (pool : List (MCell w)) (p q : Nat) :
    (Resume.look (none, none) q (Resume.upd (fun cl : MCell w => (takeSolo cl).2) p pool)).1 =
      (Resume.look (none, none) q pool).1 := by
  rw [Resume.look_upd (none, none) _ rfl]
  split <;> rfl

/-- At a cell without Bob's half the own sending changes nothing in the pool. -/
theorem upd_takeSolo_none : ∀ (p : Nat) (pool : List (MCell w)),
    (Resume.look (none, none) p pool).2 = none →
      Resume.upd (fun cl : MCell w => (takeSolo cl).2) p pool = pool
  | _, [], _ => rfl
  | 0, cl :: rest, h => by
    obtain ⟨a, b⟩ := cl
    change b = none at h
    subst h
    rfl
  | p + 1, cl :: rest, h => by
    show cl :: Resume.upd _ p rest = cl :: rest
    rw [upd_takeSolo_none p rest h]

end Solo

/-! ## One own window and the masks -/

section Masks

variable {w : Nat}

/-- Two lists of masks with the same mask under every number agree with the same pool. -/
theorem agree_congr (names : List Devices.Name) (pool : List (MCell w))
    (masks masks' : List (Nat × BitVec w)) (same : ∀ n, maskOf masks' n = maskOf masks n)
    (A : Agree names pool masks) : Agree names pool masks' :=
  ⟨fun p x hx => (same _).trans (A.1 p x hx), fun n b h => A.2 n b ((same n).symm.trans h)⟩

/-- The game's own sending at the place `p` of the name `x` and spending the mask under the
number of `x` keep the masks in agreement, when no other place has a name of that number. -/
theorem agree_solo (names : List Devices.Name) (pool : List (MCell w))
    (masks : List (Nat × BitVec w)) (A : Agree names pool masks) (p : Nat) (x : Devices.Name)
    (hx : getAt p names = some x)
    (uniq : ∀ q y, getAt q names = some y → Pilot.rank y = Pilot.rank x → q = p) :
    Agree names (Resume.upd (fun cl : MCell w => (takeSolo cl).2) p pool)
      (spend masks (Pilot.rank x)) := by
  constructor
  · intro q y hy
    rw [Resume.look_upd (none, none) _ rfl]
    by_cases e : q = p
    · subst e
      obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
      rw [ite_eq_left rfl, maskOf_spend_self]
      rfl
    · rw [ite_eq_right e, ← A.1 q y hy]
      exact maskOf_spend_ne masks _ _ (fun h => e (uniq q y hy h))
  · intro n b h
    exact A.2 n b (maskOf_spend_some masks _ n b h).2

variable {dB wB m : Nat}

/-- Without a mask under `n`, Bob's decision is a refusal for the name, a refusal at the limit
with strict counting, or `noMask`, and his masks stay. -/
theorem decide_without_mask (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (st : State wB)
    (n : Nat) (t : Tape (Body dB wB) (m + 1)) (hm : maskOf st.masks n = none) :
    ((decideRound (m := m) hash cfg st n t).1 = .noChildren ∨
      (decideRound (m := m) hash cfg st n t).1 = .limit ∨
      (decideRound (m := m) hash cfg st n t).1 = .noMask) ∧
    (decideRound (m := m) hash cfg st n t).2.masks = st.masks := by
  by_cases h31 : 2 ^ 31 ≤ n
  · rw [decide_noChildren hash cfg st n t h31]; exact ⟨Or.inl rfl, rfl⟩
  · by_cases hs : cfg.strict = true ∧ atLimit cfg st.checks = true
    · rw [decide_limit_strict hash cfg st n t (by omega) hs.1 hs.2]
      exact ⟨Or.inr (Or.inl rfl), rfl⟩
    · rw [decide_noMask hash cfg st n t (by omega) hs hm]
      exact ⟨Or.inr (Or.inr rfl), rfl⟩

/-- **An own tuple at a place with Bob's mask.** With the masks in agreement, the name `x` at the
place `p` and at no other place, its number below `2^31` and the check budget not reached, Bob
accepts the adversary's tuple `t` of the name exactly when the game's own sending with the sum of
the value shares and the sum of the tag shares of `t` passes the check with Bob's half of the cell
at `p`. When it does not (a wrong tag, or no mask: `noMask`), the masks still agree with the pool
after the game's own sending at `p`: Bob's half is taken (`solo_keeps_alice`: Alice's half
stays). -/
theorem solo_step (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (names : List Devices.Name) (pool : List (MCell (8 * wB))) (st : State wB)
    (A : Agree names pool st.masks) (p : Nat) (x : Devices.Name) (hx : getAt p names = some x)
    (uniq : ∀ q y, getAt q names = some y → Pilot.rank y = Pilot.rank x → q = p)
    (hi : Pilot.rank x < 2 ^ 31) (room : atLimit cfg st.checks = false)
    (t : Tape (Body dB wB) (m + 1)) :
    accepts (decideRound (m := m) hash cfg st (Pilot.rank x) t).1 =
        soloHits hash (combine (firsts t)) (combine (seconds t))
          (Resume.look (none, none) p pool).2 ∧
      (soloHits hash (combine (firsts t)) (combine (seconds t))
          (Resume.look (none, none) p pool).2 = false →
        Agree names (Resume.upd (fun cl : MCell (8 * wB) => (takeSolo cl).2) p pool)
          (decideRound (m := m) hash cfg st (Pilot.rank x) t).2.masks) := by
  have hm := A.1 p x hx
  have S := agree_solo names pool st.masks A p x hx uniq
  cases hb : (Resume.look (none, none) p pool).2 with
  | none =>
    rw [hb] at hm
    have hs : ¬ (cfg.strict = true ∧ atLimit cfg st.checks = true) := by simp [room]
    rw [decide_noMask hash cfg st _ t hi hs hm]
    refine ⟨rfl, fun _ => agree_congr _ _ _ _ ?_ S⟩
    intro n
    by_cases e : n = Pilot.rank x
    · subst e; rw [maskOf_spend_self, hm]
    · exact (maskOf_spend_ne _ _ _ e).symm
  | some b =>
    rw [hb] at hm
    rw [decide_check hash cfg st _ t hi room b hm]
    have sc := solo_check (m := m) hash b t
    cases hr : Pilot.receiveVeiled hash b (firsts t) (seconds t) with
    | none =>
      rw [hr] at sc
      refine ⟨?_, fun _ => S⟩
      show false = decide (tag hash b (combine (firsts t)) = combine (seconds t))
      exact sc
    | some mat =>
      rw [hr] at sc
      refine ⟨?_, fun miss => ?_⟩
      · show true = decide (tag hash b (combine (firsts t)) = combine (seconds t))
        exact sc
      · exact absurd (sc.trans miss) (by simp)

/-- **A name outside the dictionary.** When no place of the dictionary has a name with the number
`n`, the masks agreeing, Bob holds no mask under `n`; his decision on any tuple of `n` is
`noChildren`, `limit` or `noMask`, his masks stay, and they agree with the same pool: the plan
accounts for the window by no step. The number `n` is not used as a place. With strict counting
`noMask` counts a check and `noChildren` does not. -/
theorem window_unnamed (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (names : List Devices.Name) (pool : List (MCell (8 * wB))) (st : State wB)
    (A : Agree names pool st.masks) (n : Nat)
    (out : ∀ p y, getAt p names = some y → Pilot.rank y ≠ n) (t : Tape (Body dB wB) (m + 1)) :
    ((decideRound (m := m) hash cfg st n t).1 = .noChildren ∨
      (decideRound (m := m) hash cfg st n t).1 = .limit ∨
      (decideRound (m := m) hash cfg st n t).1 = .noMask) ∧
    (decideRound (m := m) hash cfg st n t).2.masks = st.masks ∧
    Agree names pool (decideRound (m := m) hash cfg st n t).2.masks := by
  have hm : maskOf st.masks n = none := by
    cases h : maskOf st.masks n with
    | none => rfl
    | some b =>
      obtain ⟨p, y, hy, hr⟩ := A.2 n b h
      exact absurd hr (out p y hy)
  have key := decide_without_mask (m := m) hash cfg st n t hm
  exact ⟨key.1, key.2, by rw [key.2]; exact A⟩

/-- **A place without Bob's mask.** At a place of the dictionary whose cell holds no half of Bob,
the masks agreeing, Bob's decision on any tuple of the name is `noChildren`, `limit` or `noMask`
and his masks stay; the game's own sending at the place passes no check and leaves the pool as it
is. For an eligible other name at that place, `soloStep` still schedules `solo`. A strict `noMask`
decision increments the receiver's counter. -/
theorem window_no_bob_mask (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (names : List Devices.Name) (pool : List (MCell (8 * wB))) (st : State wB)
    (A : Agree names pool st.masks) (p : Nat) (x : Devices.Name) (hx : getAt p names = some x)
    (hnone : (Resume.look (none, none) p pool).2 = none) (t : Tape (Body dB wB) (m + 1)) :
    ((decideRound (m := m) hash cfg st (Pilot.rank x) t).1 = .noChildren ∨
      (decideRound (m := m) hash cfg st (Pilot.rank x) t).1 = .limit ∨
      (decideRound (m := m) hash cfg st (Pilot.rank x) t).1 = .noMask) ∧
    (decideRound (m := m) hash cfg st (Pilot.rank x) t).2.masks = st.masks ∧
    (∀ key tg, soloHits hash key tg (Resume.look (none, none) p pool).2 = false) ∧
    Resume.upd (fun cl : MCell (8 * wB) => (takeSolo cl).2) p pool = pool := by
  have hm : maskOf st.masks (Pilot.rank x) = none := (A.1 p x hx).trans hnone
  have key := decide_without_mask (m := m) hash cfg st _ t hm
  refine ⟨key.1, key.2, fun key tg => by rw [hnone]; rfl, upd_takeSolo_none p pool hnone⟩

/-- **A name that cannot start a round.** For a number from `2^31` Bob refuses before anything
changes: his whole state stays and the masks agree with the same pool. The plan accounts for the
window by no step, even when a place of the dictionary has the name and Bob's half there is a
mask, which the game's own sending would take. -/
theorem window_noChildren (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (names : List Devices.Name) (pool : List (MCell (8 * wB))) (st : State wB)
    (A : Agree names pool st.masks) (n : Nat) (h : 2 ^ 31 ≤ n) (t : Tape (Body dB wB) (m + 1)) :
    decideRound (m := m) hash cfg st n t = (.noChildren, st) ∧
      Agree names pool (decideRound (m := m) hash cfg st n t).2.masks := by
  rw [decide_noChildren hash cfg st n t h]
  exact ⟨rfl, A⟩

end Masks

/-! ## The plan: one own window, then the attempt -/

section Plan

variable {dB wB m : Nat}

/-- The first place of the dictionary with a name of the number `n`. -/
def placeOf : List Devices.Name → Nat → Option Nat
  | [], _ => none
  | x :: rest, n => if Pilot.rank x = n then some 0 else (placeOf rest n).map (· + 1)

theorem placeOf_some : ∀ (names : List Devices.Name) (n p : Nat), placeOf names n = some p →
    ∃ x, getAt p names = some x ∧ Pilot.rank x = n
  | [], _, _, h => by cases h
  | x :: rest, n, p, h => by
    by_cases e : Pilot.rank x = n
    · simp only [placeOf, e, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨x, rfl, e⟩
    · simp only [placeOf, e, ite_false] at h
      cases hq : placeOf rest n with
      | none => rw [hq] at h; cases h
      | some q =>
        rw [hq] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact placeOf_some rest n q hq

theorem placeOf_none : ∀ (names : List Devices.Name) (n : Nat), placeOf names n = none →
    ∀ p y, getAt p names = some y → Pilot.rank y ≠ n
  | [], _, _, p, y, hy => by cases p <;> cases hy
  | x :: rest, n, h, p, y, hy => by
    by_cases e : Pilot.rank x = n
    · simp [placeOf, e] at h
    · simp only [placeOf, e, ite_false] at h
      have hr : placeOf rest n = none := by
        cases hq : placeOf rest n with
        | none => rfl
        | some q => rw [hq] at h; cases h
      cases p with
      | zero =>
        have : x = y := Option.some.inj hy
        subst this
        exact e
      | succ p => exact placeOf_none rest n hr p y hy

/-- The game's own sending for the tuple of the name `n` among the adversary's own inputs of the
moves, the first full one: the key is the sum of the value shares and the tag the sum of the tag
shares. -/
def soloOf (m : Nat) (label : Bytes) (n : Nat) (moves : List (Move dB wB)) :
    Option (RawB dB wB × BitVec (8 * wB)) :=
  (gather n (m + 1) 0 (parsed dB wB m label (ownInputs moves))).map
    fun t => (combine (firsts t), combine (seconds t))

/-- What the plan puts for the first window of the moves while the attempt under the name `wire`
is in flight, with the dictionary `names`: when that window decides on another name `n` below
`2^31` that a place `p` of the dictionary has, the game's own sending at `p` with the key and the
tag of the adversary's tuple of `n`; otherwise nothing. It reads the moves, the dictionary and the
public parameters only. -/
def soloStep (m : Nat) (label : Bytes) (names : List Devices.Name) (wire : Nat)
    (moves : List (Move dB wB)) : Option (Nat × RawB dB wB × BitVec (8 * wB)) :=
  (firstName (m + 1) (skeleton m label wire moves)).bind fun n =>
    if n ≠ wire ∧ n < 2 ^ 31 then
      (placeOf names n).bind fun p => (soloOf m label n moves).map fun kt => (p, kt.1, kt.2)
    else none

/-- What the plan does after the start, given the view `v`: the own sending `soloStep` if there is
one, then `afterStart`. The continuations after the step `land` are given for every number of
remaining deliveries, since the own sending uses one. -/
def windowNode {e r q : Nat} (label : Bytes) (names : List Devices.Name) (wire place : Nat)
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (v : View dB wB m) : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1 + 1) q :=
  match soloStep m label names wire (S v) with
  | some (p, key, tg) =>
    .solo p key tg (afterStart label wire place S echo (next r) (absent r) (quiet r) v)
  | none => afterStart label wire place S echo (next (r + 1)) (absent (r + 1)) (quiet (r + 1)) v

/-- The plan of one attempt with one own window of the adversary before its delivery: start at
the place `place` reading `taps`, then `windowNode`. -/
def windowPlan {e r q : Nat} (label : Bytes) (names : List Devices.Name) (wire place : Nat)
    (taps : Tape Bool (m + 1)) (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (refused : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1 + 1) q) :
    VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1 + 1) q :=
  .start place taps
    (fun po to => windowNode (r := r) label names wire place S echo next absent quiet (po, to))
    refused

theorem afterStart_incomplete {e r q : Nat} (label : Bytes) (wire place : Nat)
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent quiet : View dB wB m → VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (v : View dB wB m) (hn : ∀ acc rp, (next v acc rp).Incomplete) (ha : (absent v).Incomplete)
    (hq : (quiet v).Incomplete) :
    (afterStart label wire place S echo next absent quiet v).Incomplete := by
  unfold afterStart
  split
  · exact ⟨hn, ha⟩
  · exact hq

/-- The plan reads at most `m` routes when the taps do and the continuations do. -/
theorem windowPlan_incomplete {e r q : Nat} (label : Bytes) (names : List Devices.Name)
    (wire place : Nat) (taps : Tape Bool (m + 1)) (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (refused : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1 + 1) q)
    (ht : Multipath.tapped taps ≤ m) (hn : ∀ r' v acc rp, (next r' v acc rp).Incomplete)
    (ha : ∀ r' v, (absent r' v).Incomplete) (hq : ∀ r' v, (quiet r' v).Incomplete)
    (hr : refused.Incomplete) :
    (windowPlan label names wire place taps S echo next absent quiet refused).Incomplete := by
  refine ⟨ht, fun po to => ?_, hr⟩
  show (windowNode (r := r) label names wire place S echo next absent quiet (po, to)).Incomplete
  unfold windowNode
  split
  · exact afterStart_incomplete label wire place S echo _ _ _ _ (hn r _) (ha r _) (hq r _)
  · exact afterStart_incomplete label wire place S echo _ _ _ _ (hn (r + 1) _) (ha (r + 1) _)
      (hq (r + 1) _)

end Plan

/-! ## The game at the node -/

section Game

variable {dB wB m : Nat}

/-- With no own sending, the node is `afterStart`. -/
theorem windowNode_none {e r q : Nat} (label : Bytes) (names : List Devices.Name)
    (wire place : Nat) (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (v : View dB wB m) (step : soloStep m label names wire (S v) = none) :
    windowNode (r := r) label names wire place S echo next absent quiet v =
      afterStart label wire place S echo (next (r + 1)) (absent (r + 1)) (quiet (r + 1)) v := by
  unfold windowNode
  rw [step]

/-- With an own sending, the node is the game's `solo` before `afterStart`. -/
theorem windowNode_some {e r q : Nat} (label : Bytes) (names : List Devices.Name)
    (wire place : Nat) (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (v : View dB wB m) (p : Nat) (key : RawB dB wB) (tg : BitVec (8 * wB))
    (step : soloStep m label names wire (S v) = some (p, key, tg)) :
    windowNode (r := r) label names wire place S echo next absent quiet v =
      .solo p key tg (afterStart label wire place S echo (next r) (absent r) (quiet r) v) := by
  unfold windowNode
  rw [step]

/-- From the start of a session, the count of the game for `windowPlan` is the sum over the
randomness of the attempt of the count for `windowNode` on the view of the flight, with the
attempt in flight at the place `j`, Alice's half of the cell taken and the flight remembered. -/
theorem window_plan_game {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB))
    (h : BitVec (8 * dB) → BitVec (8 * wB)) (codes : List (BitVec (8 * dB)))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch →
      Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m → List (BitVec (8 * dB)) → Bool)
    (k : K) (mm : Resume.Memo) (lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m) (hist : List (BitVec (8 * dB)))
    {e r q : Nat} (label : Bytes) (names : List Devices.Name) (taps : Tape Bool (m + 1))
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (refused : VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1 + 1) q)
    (pads : List (BitVec (8 * wB))) (count : pads.length = 8) (j wire : Nat)
    (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB)) (hp : pads[j]? = some a)
    (fl : VFlights (Wd dB wB) (8 * wB) m) :
    veilX hash h codes W k (Resume.init 8) mm [] lost g st hist
        (windowPlan label names wire j taps S echo next absent quiet refused) (commonPool pads) fl =
      mass (tapes (words (Wd dB wB)) (m + 1)) fun P => mass (tapes (words (8 * wB)) m) fun sm =>
        veilX hash h codes W k (Resume.init 8) mm [j] lost g st hist
          (windowNode (r := r) label names wire j S echo next absent quiet
            (viewOf (flightOf hash k a taps P sm)))
          (startPool j (commonPool pads))
          (Defer.upd fl j (some (flightOf hash k a taps P sm))) := by
  obtain ⟨hj, _⟩ := binds_init j wire bind
  have ok := (initial_root pads count j hj).2.2.1
  rw [commonPool_length, count] at ok
  exact veil_go hash h codes W k (Resume.init 8) mm [] lost g st hist j taps _ refused
    (commonPool pads) fl a ok (by rw [look_commonPool pads j a hp])

end Game

/-! ## One own window before the decision on the attempt in the device's stream -/

section OneWindow

variable {dB wB m : Nat}

/-- The bench's stream begins with the first window from the empty buffer. -/
theorem stream_head (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes)
    (st : State wB) (xs : List (Nat × Bytes)) (r : Result dB wB) (rest : List (Result dB wB))
    (h : stream m hash cfg label st xs = r :: rest) : window m hash cfg label [] st xs = r := by
  unfold stream at h
  rw [windows] at h
  split at h
  · exact (List.cons.inj h).1
  · exact (List.cons.inj h).1

/-- **One window before the decision on the attempt, from the view.** In the stream from an
empty buffer, let the first window decide on another name `n` and the second on the attempt's name `wire`. Then
`firstName` of the skeleton of the moves is `n`; the adversary's own inputs hold a full tuple of
`n`, and the first window decides on the first such tuple with Bob's state at the start; `ready`
holds for `wire`; and the second window decides, with Bob's state after the first, on the tuple of
the attempt after the edits chosen from the moves. Frames of `wire` that arrived before or during
the first window stay in the buffer and count for the second (`Landing.stream_lands`). -/
theorem one_window_view {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (label : Bytes) (hl : label.length = 8) (routes : m + 1 ≤ 256)
    (st : State wB) (wire : Nat) (lo : 8 ≤ wire) (hi : wire < 2 ^ 32)
    (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m) (n : Nat) (hn : n ≠ wire)
    (r1 r2 : Result dB wB) (post : List (Result dB wB)) (d1 d2 : Decision dB wB)
    (hs : stream m (hash k) cfg label st (inputsOf label wire f (S (viewOf f))) =
      r1 :: r2 :: post)
    (h1 : r1.outcome = .complete n d1) (h2 : r2.outcome = .complete wire d2) :
    firstName (m + 1) (skeleton m label wire (S (viewOf f))) = some n ∧
    ready m label wire (S (viewOf f)) (m + 1) 0 = true ∧
    (∃ t, gather n (m + 1) 0 (parsed dB wB m label (ownInputs (S (viewOf f)))) = some t ∧
      decideRound (m := m) (hash k) cfg st n t = (d1, r1.state)) ∧
    decideRound (m := m) (hash k) cfg r1.state wire
      (landed f (chooseEdits m label wire (S (viewOf f))).1
        (chooseEdits m label wire (S (viewOf f))).2) = (d2, r2.state) := by
  have hr := stream_head (hash k) cfg label st _ r1 _ hs
  refine ⟨(first_window_name (hash k) cfg label wire hl lo hi routes st f _ r1 hr).1 n d1 h1, ?_,
    window_solo label wire hl lo hi routes hash k cfg st S f r1 n d1 hn hr h1, ?_⟩
  · rw [← decision_from_view (hash k) cfg label st wire hl lo hi routes S f]
    have hs' := hs
    unfold stream at hs'
    rw [hs']
    simp [appears, h1, h2]
  · refine stream_lands label wire hl lo hi routes hash k cfg st S f _ [r1] post r2 d2 hs ?_ h2
    intro q hq d' hd
    rw [List.mem_singleton] at hq
    subst hq
    rw [h1] at hd
    cases hd
    exact hn rfl

/-- In the initial dictionary the place of the name `8 + p` is `p`. -/
theorem placeOf_root (p : Nat) (hp : p < 8) : placeOf (Devices.winit 8).names (8 + p) = some p := by
  cases e : placeOf (Devices.winit 8).names (8 + p) with
  | none => exact absurd rfl (placeOf_none _ _ e p (.root p) (Devices.roots_at 8 p hp))
  | some q =>
    obtain ⟨y, hy, hr⟩ := placeOf_some _ _ _ e
    obtain ⟨_, rfl⟩ := getAt_roots 8 q y hy
    change 8 + q = 8 + p at hr
    rw [show q = p by omega]

/-- In the initial dictionary a number that is not `8 + p` for a root `p` has no place. -/
theorem placeOf_out (n : Nat) (out : ∀ p, p < 8 → n ≠ 8 + p) :
    placeOf (Devices.winit 8).names n = none := by
  cases e : placeOf (Devices.winit 8).names n with
  | none => rfl
  | some q =>
    obtain ⟨y, hy, hr⟩ := placeOf_some _ _ _ e
    obtain ⟨hq, rfl⟩ := getAt_roots 8 q y hy
    exact absurd hr.symm (out q hq)

/-- Numbers of the initial dictionary are distinct. -/
theorem uniq_init (p : Nat) : ∀ q y, getAt q (Devices.winit 8).names = some y →
    Pilot.rank y = Pilot.rank (.root p) → q = p := by
  intro q y hy hr
  obtain ⟨_, rfl⟩ := getAt_roots 8 q y hy
  change 8 + q = 8 + p at hr
  omega

/-- The children of a root are fresh in the initial dictionary. -/
theorem fresh_init (j : Nat) : ∀ q y, getAt q (Devices.winit 8).names = some y →
    Pilot.rank y ≠ 2 * Pilot.rank (.root j) ∧ Pilot.rank y ≠ 2 * Pilot.rank (.root j) + 1 := by
  intro q y hy
  obtain ⟨_, rfl⟩ := getAt_roots 8 q y hy
  change 8 + q ≠ 2 * (8 + j) ∧ 8 + q ≠ 2 * (8 + j) + 1
  omega

/-- Without a limit, the decision on the attempt after a window of another name is the answer of
`land` with Alice's mask, and the masks agree after the game's `land` at `j`, from any pool that
agrees before it. -/
theorem land_after {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (nolimit : cfg.limit = none) (pads : List (BitVec (8 * wB)))
    (j : Nat) (hj : j < 8) (a : BitVec (8 * wB)) (hp : pads[j]? = some a)
    (pool : List (MCell (8 * wB))) (len : pool.length = 8) (st1 : State wB)
    (A : Agree (Devices.winit 8).names pool st1.masks)
    (keep : maskOf st1.masks (8 + j) = maskOf (numbered 8 pads) (8 + j))
    (f : Flight dB wB m) (edits : Tape (Edit (Wd dB wB)) (m + 1))
    (tagEdits : Tape (Edit (8 * wB)) (m + 1)) (d2 : Decision dB wB) (st2 : State wB)
    (hd2 : decideRound (m := m) (hash k) cfg st1 (8 + j) (landed f edits tagEdits) = (d2, st2)) :
    d2 = landAnswer hash k (some a) f edits tagEdits (8 + j) ∧
    ∀ ack, Agree ((Devices.winit 8).names ++ [.kid (.root j) false, .kid (.root j) true])
      (landPool hash k pool j f edits tagEdits ack) st2.masks := by
  have room : ∀ c, atLimit cfg c = false := by intro c; simp [atLimit, nolimit]
  have mask : maskOf st1.masks (8 + j) = some a := by
    rw [keep, numbered_lookup, look_commonPool pads j a hp]
  refine ⟨?_, fun ack => ?_⟩
  · have e := decide_land hash k cfg st1 (8 + j) f edits tagEdits (by omega) (room _)
    rw [hd2, mask] at e
    exact e
  · have e := agree_step hash k cfg (Devices.winit 8).names pool st1 A
      (by rw [len]; exact (roots_length 8).symm) j (.root j) (Devices.roots_at 8 j hj)
      (uniq_init j) (fresh_init j) (show 8 + j < 2 ^ 31 by omega) (room _) f edits tagEdits ack
    have e2 : (decideRound (m := m) (hash k) cfg st1 (Pilot.rank (.root j))
        (landed f edits tagEdits)).2 = st2 := by
      show (decideRound (m := m) (hash k) cfg st1 (8 + j) (landed f edits tagEdits)).2 = st2
      rw [hd2]
    rw [e2] at e
    exact e

/-- **One own window at a root, then the attempt.** From the start of a session without a check
limit, the attempt is started at the root place `j` of its name `wire`. In the device's stream from
an empty buffer, the first window decides on the name `8 + p` of another root `p`, the second on
`wire`. Then, for some tuple `t` of the adversary's own frames, computed from the moves:

* the plan's own sending is at the place `p` with the key and the tag of `t`, so the node after the
  start is the game's `solo` there (`windowNode_some`);
* the first window decides on `t` with Bob's state at the start;
* Bob's half of the cell at `p` after the start is the device's mask under `8 + p`;
* the device accepts `t` exactly when the game's own sending passes the check there
  (`one_window_root_game`: the game then stops);
* when it does not, the masks agree after the game's own sending (Bob's half taken), the decision
  on `wire` is the answer of `land` with Alice's mask `a` and the edits chosen from the moves, and
  after the game's `land` at `j` the masks agree for the dictionary with the children of `root j`,
  for either answer to Alice.

The flight `f` and the strategy `S` are arbitrary. A check limit, a second own window and windows
after the decision on `wire` are not covered. -/
theorem one_window_root {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (nolimit : cfg.limit = none) (label : Bytes) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (pads : List (BitVec (8 * wB))) (count : pads.length = 8)
    (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB))
    (hp : pads[j]? = some a) (checks : Nat) (S : View dB wB m → List (Move dB wB))
    (f : Flight dB wB m) (p : Nat) (hp8 : p < 8) (hpj : p ≠ j)
    (r1 r2 : Result dB wB) (post : List (Result dB wB)) (d1 d2 : Decision dB wB)
    (hs : stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
      (inputsOf label wire f (S (viewOf f))) = r1 :: r2 :: post)
    (h1 : r1.outcome = .complete (8 + p) d1) (h2 : r2.outcome = .complete wire d2) :
    ∃ t : Tape (Body dB wB) (m + 1),
      soloStep m label (Devices.winit 8).names wire (S (viewOf f)) =
        some (p, combine (firsts t), combine (seconds t)) ∧
      decideRound (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩ (8 + p) t = (d1, r1.state) ∧
      (Resume.look (none, none) p (startPool j (commonPool pads))).2 =
        maskOf (numbered 8 pads) (8 + p) ∧
      accepts d1 = soloHits (hash k) (combine (firsts t)) (combine (seconds t))
        (Resume.look (none, none) p (startPool j (commonPool pads))).2 ∧
      (accepts d1 = false →
        Agree (Devices.winit 8).names
          (Resume.upd (fun cl : MCell (8 * wB) => (takeSolo cl).2) p
            (startPool j (commonPool pads))) r1.state.masks ∧
        d2 = landAnswer hash k (some a) f (chooseEdits m label wire (S (viewOf f))).1
          (chooseEdits m label wire (S (viewOf f))).2 wire ∧
        ∀ ack, Agree ((Devices.winit 8).names ++ [.kid (.root j) false, .kid (.root j) true])
          (landPool hash k (Resume.upd (fun cl : MCell (8 * wB) => (takeSolo cl).2) p
              (startPool j (commonPool pads))) j f (chooseEdits m label wire (S (viewOf f))).1
            (chooseEdits m label wire (S (viewOf f))).2 ack) r2.state.masks) := by
  obtain ⟨hj, rfl⟩ := binds_init j wire bind
  have hn : 8 + p ≠ 8 + j := by omega
  obtain ⟨fn, -, ⟨t, ht, hd1⟩, hd2⟩ := one_window_view hash k cfg label hl routes
    ⟨numbered 8 pads, checks⟩ (8 + j) (by omega) (by omega) S f (8 + p) hn r1 r2 post d1 d2 hs h1 h2
  have A0 := agree_start _ _ _ (agree_init pads count) j
  have hx := Devices.roots_at 8 p hp8
  have room : ∀ c, atLimit cfg c = false := by intro c; simp [atLimit, nolimit]
  have step := solo_step (m := m) (hash k) cfg (Devices.winit 8).names _ ⟨numbered 8 pads, checks⟩
    A0 p (.root p) hx (uniq_init p) (show 8 + p < 2 ^ 31 by omega) (room _) t
  change accepts (decideRound (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩ (8 + p) t).1 = _ ∧
    (_ → Agree _ _ (decideRound (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩ (8 + p) t).2.masks)
    at step
  rw [hd1] at step
  have so : soloOf m label (8 + p) (S (viewOf f)) =
      some (combine (firsts t), combine (seconds t)) := by
    unfold soloOf; rw [ht]; rfl
  have ss : soloStep m label (Devices.winit 8).names (8 + j) (S (viewOf f)) =
      some (p, combine (firsts t), combine (seconds t)) := by
    unfold soloStep
    rw [fn, Option.bind_some, ite_eq_left ⟨hn, by omega⟩, placeOf_root p hp8, Option.bind_some, so]
    rfl
  refine ⟨t, ss, hd1, (A0.1 p (.root p) hx).symm, step.1, fun rej => ?_⟩
  have A1 := step.2 (step.1.symm.trans rej)
  have keep : maskOf r1.state.masks (8 + j) = maskOf (numbered 8 pads) (8 + j) := by
    have e := decide_keeps_mask (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩ (8 + j) (8 + p) t
      (Ne.symm hn) (by omega)
    rw [hd1] at e
    exact e
  have len : (Resume.upd (fun cl : MCell (8 * wB) => (takeSolo cl).2) p
      (startPool j (commonPool pads))).length = 8 := by
    rw [Resume.upd_length, startPool, Resume.upd_length, commonPool_length, count]
  obtain ⟨d, agr⟩ := land_after hash k cfg nolimit pads j hj a hp _ len r1.state A1 keep f
    _ _ d2 r2.state hd2
  exact ⟨A1, d, agr⟩

/-- **One own window of a name outside the dictionary, then the attempt.** From the start of a
session without a check limit, the attempt is started at the root place `j` of its name `wire`; in
the device's stream the first window decides on a name `n` that is no root's, the second on
`wire`. Then the plan puts no own sending (`windowNode_none`: the node after the start is
`afterStart`, the plan of one attempt); the first decision is `noChildren` or `noMask` and leaves
Bob's masks as they were; the decision on `wire` is the answer of `land` with Alice's mask `a` and
the edits chosen from the moves; and after the game's `land` at `j` the masks agree for the
dictionary with the children of `root j`, for either answer to Alice. With strict counting the
counter of checks still grows at `noMask`. -/
theorem one_window_unnamed {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (nolimit : cfg.limit = none) (label : Bytes) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (pads : List (BitVec (8 * wB))) (count : pads.length = 8)
    (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB))
    (hp : pads[j]? = some a) (checks : Nat) (S : View dB wB m → List (Move dB wB))
    (f : Flight dB wB m) (n : Nat) (out : ∀ p, p < 8 → n ≠ 8 + p)
    (r1 r2 : Result dB wB) (post : List (Result dB wB)) (d1 d2 : Decision dB wB)
    (hs : stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
      (inputsOf label wire f (S (viewOf f))) = r1 :: r2 :: post)
    (h1 : r1.outcome = .complete n d1) (h2 : r2.outcome = .complete wire d2) :
    soloStep m label (Devices.winit 8).names wire (S (viewOf f)) = none ∧
    (d1 = .noChildren ∨ d1 = .noMask) ∧ r1.state.masks = numbered 8 pads ∧
    d2 = landAnswer hash k (some a) f (chooseEdits m label wire (S (viewOf f))).1
      (chooseEdits m label wire (S (viewOf f))).2 wire ∧
    ∀ ack, Agree ((Devices.winit 8).names ++ [.kid (.root j) false, .kid (.root j) true])
      (landPool hash k (startPool j (commonPool pads)) j f
        (chooseEdits m label wire (S (viewOf f))).1 (chooseEdits m label wire (S (viewOf f))).2 ack)
      r2.state.masks := by
  obtain ⟨hj, rfl⟩ := binds_init j wire bind
  have hn : n ≠ 8 + j := out j hj
  obtain ⟨fn, -, ⟨t, -, hd1⟩, hd2⟩ := one_window_view hash k cfg label hl routes
    ⟨numbered 8 pads, checks⟩ (8 + j) (by omega) (by omega) S f n hn r1 r2 post d1 d2 hs h1 h2
  have A0 := agree_start _ _ _ (agree_init pads count) j
  have pl := placeOf_out n out
  have ss : soloStep m label (Devices.winit 8).names (8 + j) (S (viewOf f)) = none := by
    unfold soloStep
    rw [fn, Option.bind_some]
    split
    · rw [pl]; rfl
    · rfl
  have un := window_unnamed (m := m) (hash k) cfg (Devices.winit 8).names _
    ⟨numbered 8 pads, checks⟩ A0 n (placeOf_none _ _ pl) t
  rw [hd1] at un
  obtain ⟨cases, same, A1⟩ := un
  have room : ∀ c, atLimit cfg c = false := by intro c; simp [atLimit, nolimit]
  have dec : d1 = .noChildren ∨ d1 = .noMask := by
    rcases cases with e | e | e
    · exact Or.inl e
    · exfalso
      by_cases h31 : 2 ^ 31 ≤ n
      · rw [decide_noChildren (m := m) (hash k) cfg _ n t h31] at hd1
        cases (Prod.mk.inj hd1).1 ▸ e
      · have hm : maskOf (numbered 8 pads) n = none := by
          cases h : maskOf (numbered 8 pads) n with
          | none => rfl
          | some b =>
            obtain ⟨q, y, hy, hr⟩ := A0.2 n b h
            exact absurd hr (placeOf_none _ _ pl q y hy)
        rw [decide_noMask (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩ n t (by omega)
          (by simp [room]) hm] at hd1
        cases (Prod.mk.inj hd1).1 ▸ e
    · exact Or.inr e
  have keep : maskOf r1.state.masks (8 + j) = maskOf (numbered 8 pads) (8 + j) := by rw [same]
  have len : (startPool j (commonPool pads)).length = 8 := by
    rw [startPool, Resume.upd_length, commonPool_length, count]
  obtain ⟨d, agr⟩ := land_after hash k cfg nolimit pads j hj a hp _ len r1.state A1 keep f
    _ _ d2 r2.state hd2
  exact ⟨ss, dec, same, d, agr⟩

end OneWindow

/-! ## One own window at a root, the game -/

section RootGame

variable {dB wB m : Nat}

/-- **One own window at a root, the game.** In the situation of `one_window_root`, with the
flight of the attempt the one the game's `start` creates (`flightOf`) and the plan `windowNode`
after the start, as `window_plan_game` gives it: when the device accepts the adversary's tuple,
the count of the game at the node is the verdict on the state marked forged, times the variants of
the remaining sendings: the game stops at its own sending that passes (`Veil.veilX`, `trySolo`).
When the device does not accept it, the count at the node is the count of `afterStart` after the
game's own sending at `p` (Bob's half taken, the ledger marked), the attempt is still in flight,
and `afterStart` is the step `land` at `j`. No invariant is claimed after the stop. -/
theorem one_window_root_game {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (nolimit : cfg.limit = none) (label : Bytes) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (pads : List (BitVec (8 * wB))) (count : pads.length = 8)
    (j wire : Nat) (bind : Binds (Devices.winit 8).names j wire) (a : BitVec (8 * wB))
    (hp : pads[j]? = some a) (checks : Nat) (taps : Tape Bool (m + 1))
    (P : Tape (BitVec (Wd dB wB)) (m + 1)) (sm : Tape (BitVec (8 * wB)) m)
    (S : View dB wB m → List (Move dB wB)) (p : Nat) (hp8 : p < 8) (hpj : p ≠ j)
    (r1 r2 : Result dB wB) (post : List (Result dB wB)) (d1 d2 : Decision dB wB)
    (hs : stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
      (inputsOf label wire (flightOf hash k a taps P sm)
        (S (viewOf (flightOf hash k a taps P sm)))) = r1 :: r2 :: post)
    (h1 : r1.outcome = .complete (8 + p) d1) (h2 : r2.outcome = .complete wire d2)
    (h : BitVec (8 * dB) → BitVec (8 * wB)) (codes : List (BitVec (8 * dB)))
    (W : Resume.Sys → List Nat → List Nat → Fidelity.Watch →
      Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m → List (BitVec (8 * dB)) → Bool)
    (mm : Resume.Memo) (lost : List Nat) (g : Fidelity.Watch)
    (st : Data.State (8 * dB) (8 * wB) (8 * wB) (8 * wB) m) (hist : List (BitVec (8 * dB)))
    {e r q : Nat}
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : (r' : Nat) → View dB wB m → Bool → Option (BitVec (8 * wB)) →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r' q)
    (absent quiet : (r' : Nat) → View dB wB m →
      VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r' + 1) q)
    (fl : VFlights (Wd dB wB) (8 * wB) m) :
    (accepts d1 = true →
      veilX hash h codes W k (Resume.init 8) mm [j] lost g st hist
          (windowNode (r := r) label (Devices.winit 8).names wire j S echo next absent quiet
            (viewOf (flightOf hash k a taps P sm)))
          (startPool j (commonPool pads)) (Defer.upd fl j (some (flightOf hash k a taps P sm))) =
        (if W (Resume.init 8) [j] lost g ⟨st.cells, true, st.log⟩ hist then 1 else 0) *
          veilSize (Wd dB wB) (8 * wB) m ^ e) ∧
    (accepts d1 = false →
      veilX hash h codes W k (Resume.init 8) mm [j] lost g st hist
          (windowNode (r := r) label (Devices.winit 8).names wire j S echo next absent quiet
            (viewOf (flightOf hash k a taps P sm)))
          (startPool j (commonPool pads)) (Defer.upd fl j (some (flightOf hash k a taps P sm))) =
        veilX hash h codes W k (Resume.step (Resume.init 8) (.stray p)) mm [j] lost g st hist
          (afterStart label wire j S echo (next r) (absent r) (quiet r)
            (viewOf (flightOf hash k a taps P sm)))
          (Resume.upd (fun cl : MCell (8 * wB) => (takeSolo cl).2) p
            (startPool j (commonPool pads)))
          (Defer.upd fl j (some (flightOf hash k a taps P sm))) ∧
      Await.inAir (Resume.step (Resume.init 8) (.stray p)) [j] j = true ∧
      landsAt j (afterStart label wire j S echo (next r) (absent r) (quiet r)
        (viewOf (flightOf hash k a taps P sm))) = true) := by
  obtain ⟨t, ss, -, -, acc, -⟩ := one_window_root hash k cfg nolimit label hl routes pads count j
    wire bind a hp checks S (flightOf hash k a taps P sm) p hp8 hpj r1 r2 post d1 d2 hs h1 h2
  obtain ⟨hj, rfl⟩ := binds_init j wire bind
  have rdy := (one_window_view hash k cfg label hl routes ⟨numbered 8 pads, checks⟩ (8 + j)
    (by omega) (by omega) S (flightOf hash k a taps P sm) (8 + p) (by omega) r1 r2 post d1 d2 hs
    h1 h2).2.1
  rw [windowNode_some label _ _ j S echo next absent quiet _ p _ _ ss]
  refine ⟨fun yes => ?_, fun no => ⟨?_, ?_, ?_⟩⟩
  · exact veil_solo_hit hash h codes W k _ mm [j] lost g st hist p _ _ _ _ _ (acc.symm.trans yes)
  · exact veil_solo_miss hash h codes W k _ mm [j] lost g st hist p _ _ _ _ _ (acc.symm.trans no)
  · rw [inAir_stray]; exact inAir_first j hj
  · unfold afterStart
    rw [rdy]
    simp [landsAt]

end RootGame

/-! ## Examples -/

section Examples

/-- Own frames of the name 32 on both routes, then the honest frames of the attempt. No place of
the initial dictionary has the name 32. -/
def unnamedFirst : List (Move 1 1) :=
  [.own (0, encodeEnvelope 1 1 lab ⟨32, 0, (0, 0)⟩),
    .own (1, encodeEnvelope 1 1 lab ⟨32, 1, (0, 0)⟩)] ++ honestMoves 2 0

-- The first window, from the view: 9 for `otherFirst`, 32 for `unnamedFirst`, the attempt 8 for
-- the honest delivery alone, nothing with one route missing.
example : firstName 2 (skeleton 1 lab 8 otherFirst) = some 9 := by decide
example : firstName 2 (skeleton 1 lab 8 unnamedFirst) = some 32 := by decide
example : firstName 2 (skeleton 1 lab 8 (honestMoves (dB := 1) (wB := 1) 2 0)) = some 8 := by
  decide
example : firstName 2 (skeleton 1 lab 8 (honestMoves (dB := 1) (wB := 1) 1 0)) = none := by decide

-- The plan's own sending: at the place 1 for the name 9, none for the name 32 and none when the
-- first window is the attempt's own.
example : (soloStep 1 lab (Devices.winit 8).names 8 otherFirst).map (·.1) = some 1 := by decide
example : soloStep 1 lab (Devices.winit 8).names 8 unnamedFirst = none := by decide
example : soloStep 1 lab (Devices.winit 8).names 8 (honestMoves (dB := 1) (wB := 1) 2 0) = none :=
  by decide

/-- The device's stream from `pads8`: own frames of the name 32, then the attempt 8. -/
def unnamedRun (cfg : Config) : List (Result 1 1) :=
  stream 1 zeroHash cfg lab ⟨numbered 8 pads8, 0⟩ (inputsOf lab 8 toy unnamedFirst)

/-- The device's stream from `pads8` with the honest delivery of the attempt 8 alone. -/
def aloneRun (cfg : Config) : List (Result 1 1) :=
  stream 1 zeroHash cfg lab ⟨numbered 8 pads8, 0⟩ (inputsOf lab 8 toy (honestMoves 2 0))

-- 32 → 8 without a limit: no mask, then the attempt is accepted. The masks are those of the
-- attempt alone; with strict counting the counter is not.
example : (unnamedRun ⟨none, true⟩).map code = [(32, 2), (8, 4)] := by decide
example : (stateAfter ⟨numbered 8 pads8, 0⟩ (unnamedRun ⟨none, true⟩)).masks =
    (stateAfter ⟨numbered 8 pads8, 0⟩ (aloneRun ⟨none, true⟩)).masks := by decide
example : (stateAfter ⟨numbered 8 pads8, 0⟩ (unnamedRun ⟨none, true⟩)).checks = 2 ∧
    (stateAfter ⟨numbered 8 pads8, 0⟩ (aloneRun ⟨none, true⟩)).checks = 1 := by decide

/-- The name of a decision and its kind read back as the outcome. -/
theorem code_outcome : ∀ (r : Result 1 1) (i : Nat),
    (code r = (i, 2) → r.outcome = .complete i .noMask) ∧
    (code r = (i, 3) → r.outcome = .complete i .badTag) ∧
    (code r = (i, 4) → ∃ d, r.outcome = .complete i d)
  | ⟨.incomplete, _, _, _⟩, _ => by simp [code]
  | ⟨.complete i' d, _, _, _⟩, i => by
    cases d <;> simp [code]

end Examples

section Instances

/-- The stream of two windows split by the codes of their decisions. -/
theorem two_results (xs : List (Result 1 1)) (i1 k1 i2 k2 : Nat)
    (hc : xs.map code = [(i1, k1), (i2, k2)]) :
    ∃ r1 r2, xs = [r1, r2] ∧ code r1 = (i1, k1) ∧ code r2 = (i2, k2) := by
  rcases xs with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, rest⟩⟩⟩ <;> simp at hc
  exact ⟨r1, r2, rfl, hc.1, hc.2⟩

/-- **9 → 8 with the own sending in the plan.** The same device run as in
`Attempt.other_window_breaks_agree` (own frames of the name 9 with a wrong tag, then the attempt 8,
no limit): with the game's own sending at the place 1 in the plan, as `soloStep` puts it, the
masks agree after the game's `land` at the place 0. -/
theorem other_window_solo_agrees :
    Agree ((Devices.winit 8).names ++ [.kid (.root 0) false, .kid (.root 0) true])
      (landPool (g := 24) (fun _ : Unit => zeroHash) ()
        (Resume.upd (fun cl : MCell 8 => (takeSolo cl).2) 1 (startPool 0 (commonPool pads8))) 0
        toy (chooseEdits 1 lab 8 otherFirst).1 (chooseEdits 1 lab 8 otherFirst).2 true)
      (stateAfter ⟨numbered 8 pads8, 0⟩ (otherRun ⟨none, true⟩)).masks := by
  obtain ⟨r1, r2, hs, c1, c2⟩ :=
    two_results _ 9 3 8 4 (by decide : (otherRun ⟨none, true⟩).map code = _)
  obtain ⟨d2, h2⟩ := (code_outcome r2 8).2.2 c2
  obtain ⟨_, -, -, -, -, rest⟩ := one_window_root (fun _ : Unit => zeroHash) () ⟨none, true⟩ rfl
    lab rfl (by decide) pads8 rfl 0 8 (binds_root 0 (by decide)) 0 rfl 0 (fun _ => otherFirst) toy
    1 (by decide) (by decide) r1 r2 [] .badTag d2 hs ((code_outcome r1 9).2.1 c1) h2
  rw [hs]
  exact (rest rfl).2.2 true

/-- **32 → 8 with no step in the plan.** Own frames of the name 32, which no place has, then the
attempt 8, no limit: with the plan of the attempt alone the masks agree after the game's `land` at
the place 0. -/
theorem unnamed_window_agrees :
    Agree ((Devices.winit 8).names ++ [.kid (.root 0) false, .kid (.root 0) true])
      (landPool (g := 24) (fun _ : Unit => zeroHash) () (startPool 0 (commonPool pads8)) 0
        toy (chooseEdits 1 lab 8 unnamedFirst).1 (chooseEdits 1 lab 8 unnamedFirst).2 true)
      (stateAfter ⟨numbered 8 pads8, 0⟩ (unnamedRun ⟨none, true⟩)).masks := by
  obtain ⟨r1, r2, hs, c1, c2⟩ :=
    two_results _ 32 2 8 4 (by decide : (unnamedRun ⟨none, true⟩).map code = _)
  obtain ⟨d2, h2⟩ := (code_outcome r2 8).2.2 c2
  obtain ⟨-, -, -, -, agr⟩ := one_window_unnamed (fun _ : Unit => zeroHash) () ⟨none, true⟩ rfl
    lab rfl (by decide) pads8 rfl 0 8 (binds_root 0 (by decide)) 0 rfl 0 (fun _ => unnamedFirst)
    toy 32 (by omega) r1 r2 [] .noMask d2 hs ((code_outcome r1 32).1 c1) h2
  rw [hs]
  exact agr true

/-! ### Two attempts with a window between them -/

/-- Own frames of the name `i` on both routes. -/
def mid (i : Nat) : List (Move 1 1) :=
  [.own (0, encodeEnvelope 1 1 lab ⟨i, 0, (0, 0)⟩), .own (1, encodeEnvelope 1 1 lab ⟨i, 1, (0, 0)⟩)]

/-- The honest attempt 8, then own frames of the name `i`, then the honest attempt 10, from
`pads8` without a limit and with strict counting. -/
def twoRun (i : Nat) : List (Result 1 1) :=
  stream 1 zeroHash ⟨none, true⟩ lab ⟨numbered 8 pads8, 0⟩
    (inputsOf lab 8 toy (honestMoves 2 0) ++ inputsOf lab 10 toy (mid i ++ honestMoves 2 0))

/-- The honest attempts 8 and 10 with nothing between them. -/
def pairRun : List (Result 1 1) :=
  stream 1 zeroHash ⟨none, true⟩ lab ⟨numbered 8 pads8, 0⟩
    (inputsOf lab 8 toy (honestMoves 2 0) ++ inputsOf lab 10 toy (honestMoves 2 0))

-- 8 → 32 → 10 keeps the masks of 8 → 10 and counts one check more; 8 → 9 → 10 spends the mask 9.
example : (twoRun 32).map code = [(8, 4), (32, 2), (10, 4)] := by decide
example : (twoRun 9).map code = [(8, 4), (9, 3), (10, 4)] := by decide
example : (stateAfter ⟨numbered 8 pads8, 0⟩ (twoRun 32)).masks =
    (stateAfter ⟨numbered 8 pads8, 0⟩ pairRun).masks := by decide
example : (stateAfter ⟨numbered 8 pads8, 0⟩ (twoRun 32)).checks = 3 ∧
    (stateAfter ⟨numbered 8 pads8, 0⟩ pairRun).checks = 2 := by decide
example : maskOf (stateAfter ⟨numbered 8 pads8, 0⟩ (twoRun 9)).masks 9 = none ∧
    maskOf (stateAfter ⟨numbered 8 pads8, 0⟩ (twoRun 32)).masks 9 = some 1 := by decide

end Instances

section Between

/-- The edits chosen for an honest delivery on both routes. -/
def edHonest := chooseEdits 1 lab 8 (honestMoves (dB := 1) (wB := 1) 2 0)

/-- The pool after the attempt 8 landed at the place 0. -/
def afterEight : List (MCell 8) :=
  landPool (g := 24) (fun _ : Unit => zeroHash) () (startPool 0 (commonPool pads8)) 0 toy
    edHonest.1 edHonest.2 true

/-- The adversary's tuple of the name 9: zero shares on both routes. -/
def tupleNine : Tape (Body 1 1) 2 := .cons (0, 0) (.cons (0, 0) .nil)

/-- **8 → 9 → 10 with the own sending in the plan.** The game lands 8 at the place 0, starts 10 at
the place 2, puts its own sending at the place 1 for the window of the name 9 between them, and
lands 10 at the place 2. The masks agree with the device's after its three decisions in `twoRun 9`.
A plan without the own sending loses this agreement (the comparison in the review of A2). This is
one run, not a theorem about windows between attempts. -/
theorem between_solo_agrees :
    Agree ((Devices.winit 8).names ++ [.kid (.root 0) false, .kid (.root 0) true] ++
        [.kid (.root 2) false, .kid (.root 2) true])
      (landPool (g := 24) (fun _ : Unit => zeroHash) ()
        (Resume.upd (fun cl : MCell 8 => (takeSolo cl).2) 1 (startPool 2 afterEight)) 2 toy
        edHonest.1 edHonest.2 true)
      (stateAfter ⟨numbered 8 pads8, 0⟩ (twoRun 9)).masks := by
  have A1 := first_children (fun _ : Unit => zeroHash) () ⟨none, true⟩ pads8 rfl 0 8
    (binds_root 0 (by decide)) 0 rfl toy edHonest.1 edHonest.2 true
  have A2 := agree_start _ _ _ A1 2
  have hx1 : getAt 1 ((Devices.winit 8).names ++ [.kid (.root 0) false, .kid (.root 0) true]) =
      some (.root 1) := Resume.getAt_left 1 _ _ _ (Devices.roots_at 8 1 (by decide))
  have uniq1 : ∀ q y, getAt q ((Devices.winit 8).names ++
      [.kid (.root 0) false, .kid (.root 0) true]) = some y →
      Pilot.rank y = Pilot.rank (.root 1) → q = 1 := by
    intro q y hy hr
    rcases getAt_after_root 0 q y hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · change 8 + q = 8 + 1 at hr; omega
    · change 2 * (8 + 0) + 0 = 8 + 1 at hr; omega
    · change 2 * (8 + 0) + 1 = 8 + 1 at hr; omega
  have step := solo_step (m := 1) zeroHash ⟨none, true⟩ _ _ _ A2 1 (.root 1) hx1 uniq1
    (by decide) rfl tupleNine
  have miss : soloHits zeroHash (combine (firsts tupleNine)) (combine (seconds tupleNine))
      (Resume.look (none, none) 1 (startPool 2 afterEight)).2 = false := by decide
  have A3 := step.2 miss
  have hx2 : getAt 2 ((Devices.winit 8).names ++ [.kid (.root 0) false, .kid (.root 0) true]) =
      some (.root 2) := Resume.getAt_left 2 _ _ _ (Devices.roots_at 8 2 (by decide))
  have A4 := agree_step (fun _ : Unit => zeroHash) () ⟨none, true⟩ _ _ _ A3
    (by
      rw [Resume.upd_length, startPool, Resume.upd_length]
      show (landPool (g := 24) (fun _ : Unit => zeroHash) () (startPool 0 (commonPool pads8)) 0
        toy edHonest.1 edHonest.2 true).length = _
      rw [landPool_length, startPool, Resume.upd_length, commonPool_length]
      rfl)
    2 (.root 2) hx2
    (by
      intro q y hy hr
      rcases getAt_after_root 0 q y hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · change 8 + q = 8 + 2 at hr; omega
      · change 2 * (8 + 0) + 0 = 8 + 2 at hr; omega
      · change 2 * (8 + 0) + 1 = 8 + 2 at hr; omega)
    (by
      intro q y hy
      rcases getAt_after_root 0 q y hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · change 8 + q ≠ 2 * (8 + 2) ∧ 8 + q ≠ 2 * (8 + 2) + 1; omega
      · change 2 * (8 + 0) + 0 ≠ 2 * (8 + 2) ∧ 2 * (8 + 0) + 0 ≠ 2 * (8 + 2) + 1; omega
      · change 2 * (8 + 0) + 1 ≠ 2 * (8 + 2) ∧ 2 * (8 + 0) + 1 ≠ 2 * (8 + 2) + 1; omega)
    (by decide) rfl toy edHonest.1 edHonest.2 true
  have final : (decideRound (m := 1) zeroHash ⟨none, true⟩
      (decideRound (m := 1) zeroHash ⟨none, true⟩
        (decideRound (m := 1) zeroHash ⟨none, true⟩ ⟨numbered 8 pads8, 0⟩ 8
          (landed toy edHonest.1 edHonest.2)).2 9 tupleNine).2 10
      (landed toy edHonest.1 edHonest.2)).2.masks =
      (stateAfter ⟨numbered 8 pads8, 0⟩ (twoRun 9)).masks := by decide
  rw [← final]
  exact A4

end Between

section Boundary

-- A name from `2^31`: the window decides `noChildren` (code `(0, 0)`), and the plan puts no own
-- sending, although the name is first.
example : firstName 2 (skeleton 1 lab 8 (mid (2 ^ 31) ++ honestMoves 2 0)) = some (2 ^ 31) := by
  decide
example : soloStep 1 lab (Devices.winit 8).names 8 (mid (2 ^ 31) ++ honestMoves 2 0) = none := by
  decide
example : (stream 1 zeroHash ⟨none, true⟩ lab ⟨numbered 8 pads8, 0⟩
    (inputsOf lab 8 toy (mid (2 ^ 31) ++ honestMoves 2 0))).map code = [(0, 0), (8, 4)] := by
  decide

/-- The honest frame of route 0 arrives before the own window of the name 9 and stays in the
buffer for the decision on 8. -/
def interleaved : List (Move 1 1) := (honestMoves 2 0).take 1 ++ mid 9 ++ (honestMoves 2 0).drop 1

example : firstName 2 (skeleton 1 lab 8 interleaved) = some 9 := by decide
example : (soloStep 1 lab (Devices.winit 8).names 8 interleaved).map (·.1) = some 1 := by decide
example : (stream 1 zeroHash ⟨none, true⟩ lab ⟨numbered 8 pads8, 0⟩
    (inputsOf lab 8 toy interleaved)).map code = [(9, 3), (8, 4)] := by decide

end Boundary

end Stray
end Retry
