import Receiver

set_option autoImplicit false

/-!
# Bob's receiver and the local computation of the step `land` (stage A2)

`Receiver.lean` proves what Bob's executable receiver computes from envelope bytes. Here that
computation is related to the answer that the step `land` of the game `Veil.veilX`, for which
the bounds of authenticity and secrecy are proved, computes for a given flight, mask and edits.
Whether a run of the game reaches that step for the attempt is the subject of `Attempt.lean`.

## The decision on a tuple of the game

`landed f edits tagEdits` is the tuple Bob assembles when the route frames of the attempt `f`
arrive after the edits of the game: on each route the value share and the tag share, each after
its edit. `landAnswer` writes the answer of the step `land` as a decision of the device: without
a mask, `noMask`; with mask `b`, `accepted` exactly when `Veil.vAcc` accepts, with the material
`derive (Veil.vTheir …)` and the confirmation frame made of the name and the string of
`Veil.vReply`; otherwise `badTag`.

* `decide_land` — when the check is reached (the name is below `2^31`, the limit is not reached),
  Bob's decision on `landed f edits tagEdits` is `landAnswer` with the mask Bob holds under the
  name. A name from `2^31` and the limit are refusals without a check
  (`Receiver.decide_noChildren`, `decide_limit_strict`, `decide_limit_loose`); they change no
  mask, and no step of the game corresponds to them.

## The adversary at the level of envelopes

One attempt `f` of the game is in flight under the name `i`. What the adversary sees of it is
`viewOf f`: the value shares and the tag shares of the routes it reads (`f.taps`), exactly what
the step `start` of the game gives to a plan. A strategy `S` maps the view to a list of moves;
Bob gets the moves in that order (`inputsOf`):

* `pass j value tag` — the honest frame of route `j` on its own input `j`, its value share after
  the edit `value` and its tag share after the edit `tag` (`AuthRound.Edit`: a shift by a chosen
  difference or a replacement as a whole). With the position of the move, leaving a move out and
  repeating it, this is what the adversary can do with a frame it does not read: delay, drop,
  repeat, shift, replace.
* `own x` — bytes of its own, on any input.

What the type of moves rules out, and why:

1. The header of an honest frame (kind, label, route, name) is not changed without reading the
   frame. A changed kind, label or route makes the envelope fail to parse, which is the same as
   leaving the move out. A changed name carries an unread share to another attempt; the game
   does not express this (`Frames.lean`, section 10 of `pilot/SPEC.md`).
2. A share is edited as a whole. A partial overwrite of an unread share is outside the game;
   section 10 of the specification counts a route on which it is possible as a route that is
   read.
3. The strategy gets the whole view before any move. A real adversary sees a frame only when it
   is sent, so this gives the model's adversary more, not less.
4. Frames of other attempts are among the adversary's own bytes in this model. Frames of other
   names never enter the tuple of `i` (`others_own`). A strategy that also depends on something
   independent of the attempt (other attempts, the adversary's coins) is a family of strategies:
   fix that argument and apply the theorems.

## The edits are a choice made from the view

`chooseEdits m label i moves` computes the edits from the moves alone: on each route the first
move that puts a frame of name `i` on it decides; a `pass` gives its two edits, an own frame
gives the replacement by its content. Applied to `S (viewOf f)`, the edits depend on the view
and the public parameters, not on the packets of the attempt, so a plan of the game can make the
same choice in `land` after `start` (`Attempt.attemptPlan`). `Frames.deliver_setAll` is
different: it gives, for each assembled tuple, some edits after the fact.

* `firstOn_inputs`, `gather_inputs` — under name `i` and route `j` Bob takes the share of route
  `j` after the chosen edit; a full tuple of `i` is `landed f` with the chosen edits.
* `window_lands`, `window_land_answer` — from an empty buffer: if the window decides on name
  `i`, the decision and Bob's new state are those of `decideRound` on that tuple; when the check
  is reached, the decision is `landAnswer` with the mask Bob's device holds: acceptance by
  `vAcc`, material from `vTheir`, confirmation from `vReply`, all with the chosen edits.
* `strategy_edits_from_view` — the same with the order of quantifiers spelled out: for every
  strategy there is one function from views to edits that serves every attempt. Its earlier name
  `device_strategy_is_land` is kept with the same statement.
* `others_own`, `window_solo` — frames of other names are the adversary's own frames; a window
  that stops at another name decides on a tuple of own frames. Bob accepts it exactly when the
  tag check of the game's own sending `solo` passes for the sum of the values and the sum of
  the tags (`solo_check`).
* `planOf`, `planOf_incomplete` — a template of the nodes `start` and `land` that uses one
  number `i` both as the place of the mask in the pool and as the name on the wire, and lands
  after every start. The two numbers have different meanings: at the start the places are
  `0, …, 7` and the names `8, …, 15`, and later they can be equal for one mask
  (`Attempt.coincident_numbers`) without one determining the other. An attempt whose name gets no
  full tuple is not decided by the device. The plan for the devices is `Attempt.attemptPlan`.

## Frames kept between windows

`KeptFrom m label i buf before`: the buffer represents frames among which no tuple is full, and
under name `i` they hold on each route the first frame among the earlier inputs `before` of the
same execution. The empty buffer satisfies it (`kept_nil`), and a window that decides on another
name leaves a buffer that satisfies it again (`kept_step`).

* `window_kept_lands` — from such a buffer, a window that decides on `i` decides on `landed f`
  with the edits chosen from all inputs since the empty buffer. A kept frame is one of the
  earlier moves; if it is the first at its place, its edit is the one chosen for that route.
* `stream_lands` (`pilot3_stream`) — the bench runs windows one after another (`windows`): the
  first window of that stream that decides on name `i` decides on the tuple after the chosen
  edits, with Bob's state after the windows before it; that state can refuse with `limit`.

## What is not here

* A whole execution of the devices (many attempts, confirmations, restarts) as one run of a plan
  of the game. The theorems cover the first decision under the name of one attempt, and the
  other windows only through `window_solo`; that the game's bounds, proved for every incomplete
  plan, bound the probabilities of the device's executions needs that composition.
* A later full tuple under the same name: the game lands an attempt once; what the device decides
  on a second tuple of the name is `Receiver.decideRound` and is not related to the game here.
* The mask: the theorems give `vAcc` the mask Bob's device holds under the name. `Devices.lean`
  relates whether masks are present, not their values. The values are followed in
  `Attempt.lean`, from the start of a session into the first decisions.
* Time and the eviction of partial tuples, which the bench does and the windows do not.
-/

namespace Retry
namespace Landing

open WC (Tape tag)
open AuthRound (Edit)
open Multipath (combine observe)
open Retry.Pilot (Raw Material derive receiveVeiled)
open Retry.Veil (VFlight vAcc vTheir vReply)
open Retry.Receiver
open Retry.Frames (Frame firstOn gather)

/-- The width in bits of the round value of a profile with `dB`-byte blocks and `wB`-byte tags:
the width of `Receiver.RawB dB wB`. -/
abbrev Wd (dB wB : Nat) : Nat := ((8 * dB + 8 * wB) + 8 * wB) + (8 * wB + 8 * wB)

/-- A closed attempt of the game at the widths of such a profile. -/
abbrev Flight (dB wB m : Nat) := VFlight (Wd dB wB) (8 * wB) m

/-! ## Tapes by position -/

section Positions

variable {X : Type}

/-- The element at position `k` of a tape, if any. -/
def nthT : {n : Nat} → Tape X n → Nat → Option X
  | _, .nil, _ => none
  | _, .cons x _, 0 => some x
  | _, .cons _ rest, j + 1 => nthT rest j

/-- The tape of `n` elements `g j, g (j + 1), …`. -/
def tabulate (g : Nat → X) : (n : Nat) → Nat → Tape X n
  | 0, _ => .nil
  | n + 1, j => .cons (g j) (tabulate g n (j + 1))

theorem nthT_lt : ∀ {n : Nat} (t : Tape X n) (k : Nat), k < n → ∃ x, nthT t k = some x
  | _, .nil, _, h => absurd h (Nat.not_lt_zero _)
  | _, .cons x _, 0, _ => ⟨x, rfl⟩
  | _, .cons _ rest, k + 1, h => nthT_lt rest k (by omega)

theorem nthT_ge : ∀ {n : Nat} (t : Tape X n) (k : Nat), n ≤ k → nthT t k = none
  | _, .nil, _, _ => rfl
  | _, .cons _ _, 0, h => absurd h (by omega)
  | _, .cons _ rest, k + 1, h => nthT_ge rest k (by omega)

/-- Two tapes with the same elements are equal. -/
theorem tape_ext : ∀ {n : Nat} (a b : Tape X n), (∀ k, k < n → nthT a k = nthT b k) → a = b
  | _, .nil, .nil, _ => rfl
  | _, .cons x xs, .cons y ys, h => by
    have h0 : some x = some y := h 0 (by omega)
    obtain rfl : x = y := Option.some.inj h0
    rw [tape_ext xs ys (fun k hk => h (k + 1) (by omega))]

theorem nthT_tabulate (g : Nat → X) : ∀ (n j k : Nat), k < n →
    nthT (tabulate g n j) k = some (g (j + k))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, j, k + 1, h => by
    show nthT (tabulate g n (j + 1)) k = some (g (j + (k + 1)))
    rw [nthT_tabulate g n (j + 1) k (by omega), show j + 1 + k = j + (k + 1) by omega]

theorem nthT_zipT {A B : Type} : ∀ {n : Nat} (as : Tape A n) (bs : Tape B n) (k : Nat),
    nthT (zipT as bs) k = (nthT as k).bind fun a => (nthT bs k).map fun b => (a, b)
  | _, .nil, .nil, _ => rfl
  | _, .cons _ _, .cons _ _, 0 => rfl
  | _, .cons _ as, .cons _ bs, k + 1 => nthT_zipT as bs k

theorem nthT_deliver {L : Nat} : ∀ {n : Nat} (E : Tape (Edit L) n) (P : Tape (BitVec L) n)
    (k : Nat), nthT (AuthRound.deliver E P) k = (nthT E k).bind fun e => (nthT P k).map e.apply
  | _, .nil, .nil, _ => rfl
  | _, .cons _ _, .cons _ _, 0 => rfl
  | _, .cons _ E, .cons _ P, k + 1 => nthT_deliver E P k

theorem nthT_untouched (L : Nat) : ∀ (n k : Nat), k < n →
    nthT (AuthRound.untouched L n) k = some (.shift 0)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, h => nthT_untouched L n k (by omega)

/-- The element at position `k` of an assembled tuple is the first frame on route `j + k`. -/
theorem gather_nth (i : Nat) (fs : List (Frame X)) : ∀ (n j : Nat) (t : Tape X n),
    gather i n j fs = some t → ∀ k, k < n → nthT t k = firstOn i (j + k) fs
  | 0, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, j, t, h, k, hk => by
    have hg : Frames.pairUp (firstOn i j fs) (gather i n (j + 1) fs) = some t := h
    cases h1 : firstOn i j fs with
    | none => rw [h1] at hg; simp [Frames.pairUp] at hg
    | some x =>
      cases h2 : gather i n (j + 1) fs with
      | none => rw [h1, h2] at hg; simp [Frames.pairUp] at hg
      | some ts =>
        rw [h1, h2] at hg
        obtain rfl : Tape.cons x ts = t := Option.some.inj hg
        cases k with
        | zero => exact h1.symm
        | succ k =>
          show nthT ts k = firstOn i (j + (k + 1)) fs
          rw [gather_nth i fs n (j + 1) ts h2 k (by omega), show j + 1 + k = j + (k + 1) by omega]

/-- An assembled tuple depends only on the first frames on its own routes. -/
theorem gather_congr_lt (i : Nat) (fs gs : List (Frame X)) : ∀ (n j : Nat),
    (∀ t, j ≤ t → t < j + n → firstOn i t fs = firstOn i t gs) →
      gather i n j fs = gather i n j gs
  | 0, _, _ => rfl
  | n + 1, j, same => by
    show Frames.pairUp (firstOn i j fs) (gather i n (j + 1) fs) =
      Frames.pairUp (firstOn i j gs) (gather i n (j + 1) gs)
    rw [same j (Nat.le_refl j) (by omega),
      gather_congr_lt i fs gs n (j + 1) (fun t h1 h2 => same t (by omega) (by omega))]

theorem firstOn_append (i j : Nat) : ∀ (as bs : List (Frame X)),
    firstOn i j (as ++ bs) = (firstOn i j as).or (firstOn i j bs)
  | [], bs => by simp [firstOn]
  | a :: as, bs => by
    by_cases c : a.name = i ∧ a.route = j
    · simp [firstOn, c]
    · simp only [List.cons_append, firstOn, c, ite_false]
      exact firstOn_append i j as bs

end Positions

variable {dB wB m : Nat}

/-! ## The decision on a tuple of the game -/

section Local

/-- The tuple Bob's device assembles when the route frames of the attempt `f` arrive after the
edits of the game: on each route the value share and the tag share, each after its edit. -/
def landed (f : Flight dB wB m) (edits : Tape (Edit (Wd dB wB)) (m + 1))
    (tagEdits : Tape (Edit (8 * wB)) (m + 1)) : Tape (Body dB wB) (m + 1) :=
  zipT (AuthRound.deliver edits f.packets) (AuthRound.deliver tagEdits f.tags)

/-- The answer of the step `land` of the game with Bob's mask `ob`, written as a decision of the
device. Without a mask: `noMask`. With mask `b`: if `Veil.vAcc` accepts, the material is
`derive` of Bob's key `Veil.vTheir` and the confirmation frame is the name followed by the string
that `Veil.vReply` returns; otherwise `badTag`. -/
def landAnswer {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (ob : Option (BitVec (8 * wB))) (f : Flight dB wB m) (edits : Tape (Edit (Wd dB wB)) (m + 1))
    (tagEdits : Tape (Edit (8 * wB)) (m + 1)) (i : Nat) : Decision dB wB :=
  match ob with
  | none => .noMask
  | some b =>
    match vReply (vAcc hash k (some b) f edits tagEdits)
        (KeyGrowth.outOf (vTheir hash k (some b) f edits tagEdits)) with
    | some z => .accepted (derive (vTheir hash k (some b) f edits tagEdits))
        (bigBytes 4 i ++ toBytes wB z)
    | none => .badTag

/-- Whether a decision is an acceptance. -/
def accepts : Decision dB wB → Bool
  | .accepted _ _ => true
  | _ => false

/-- The answer of `land` is an acceptance exactly when `Veil.vAcc` accepts. -/
theorem landAnswer_accepts {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (ob : Option (BitVec (8 * wB))) (f : Flight dB wB m) (edits : Tape (Edit (Wd dB wB)) (m + 1))
    (tagEdits : Tape (Edit (8 * wB)) (m + 1)) (i : Nat) :
    accepts (landAnswer hash k ob f edits tagEdits i) = vAcc hash k ob f edits tagEdits := by
  cases ob with
  | none => rfl
  | some b =>
    cases h : vAcc hash k (some b) f edits tagEdits <;> simp [landAnswer, h, vReply, accepts]

/-- When the check is reached, Bob's decision on the tuple of the attempt `f` after the edits is
the answer of the step `land` with the mask Bob holds under the name. The new state is that of
`Receiver.decide_check`. -/
theorem decide_land {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K) (cfg : Config)
    (st : State wB) (i : Nat) (f : Flight dB wB m) (edits : Tape (Edit (Wd dB wB)) (m + 1))
    (tagEdits : Tape (Edit (8 * wB)) (m + 1)) (hi : i < 2 ^ 31)
    (room : atLimit cfg st.checks = false) :
    (decideRound (m := m) (hash k) cfg st i (landed f edits tagEdits)).1 =
      landAnswer hash k (maskOf st.masks i) f edits tagEdits i := by
  cases hp : maskOf st.masks i with
  | none =>
    rw [decide_noMask (hash k) cfg st i (landed f edits tagEdits) hi (by simp [room]) hp]
    rfl
  | some b =>
    rw [decide_check (hash k) cfg st i (landed f edits tagEdits) hi room b hp]
    simp only [landed, firsts_zipT, seconds_zipT]
    by_cases acc : vAcc hash k (some b) f edits tagEdits = true
    · rw [Frames.receive_material hash k b f edits tagEdits acc]
      simp [landAnswer, acc, vReply, derive]
    · have hn : receiveVeiled (hash k) b (AuthRound.deliver edits f.packets)
          (AuthRound.deliver tagEdits f.tags) = none := by
        have e := Frames.receive_accepts hash k b f edits tagEdits
        cases h : receiveVeiled (hash k) b (AuthRound.deliver edits f.packets)
            (AuthRound.deliver tagEdits f.tags) with
        | none => rfl
        | some _ => rw [h] at e; exact absurd e.symm (by simpa using acc)
      rw [hn]
      simp [landAnswer, acc, vReply]

/-- Every case of Bob's decision on the tuple of the attempt `f` after the edits. A name from
`2^31` is refused without a check. At the limit the tuple is refused without a check: with
strict counting always, with loose counting when Bob holds the mask. Otherwise the decision is
the answer of the step `land` with the mask Bob holds, and without a mask it is `noMask`. -/
theorem decide_land_cases {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (st : State wB) (i : Nat) (f : Flight dB wB m)
    (edits : Tape (Edit (Wd dB wB)) (m + 1)) (tagEdits : Tape (Edit (8 * wB)) (m + 1)) :
    (decideRound (m := m) (hash k) cfg st i (landed f edits tagEdits)).1 =
      if 2 ^ 31 ≤ i then .noChildren
      else if atLimit cfg st.checks = true ∧
          (cfg.strict = true ∨ (maskOf st.masks i).isSome = true) then .limit
      else landAnswer hash k (maskOf st.masks i) f edits tagEdits i := by
  by_cases h31 : 2 ^ 31 ≤ i
  · rw [ite_eq_left h31, decide_noChildren (hash k) cfg st i _ h31]
  · rw [ite_eq_right h31]
    have hi : i < 2 ^ 31 := by omega
    cases hl : atLimit cfg st.checks
    · rw [ite_eq_right (by simp), decide_land hash k cfg st i f edits tagEdits hi hl]
    · cases hs : cfg.strict
      · cases hp : maskOf st.masks i with
        | none =>
          rw [ite_eq_right (by simp), decide_noMask (hash k) cfg st i _ hi (by simp [hs]) hp]
          rfl
        | some pad =>
          rw [ite_eq_left (by simp), decide_limit_loose (hash k) cfg st i _ hi hs hl pad hp]
      · rw [ite_eq_left (by simp), decide_limit_strict (hash k) cfg st i _ hi hs hl]

/-- Bob's check of a tuple is the tag check of the game's own sending `solo` with the sum of the
value shares and the sum of the tag shares. -/
theorem solo_check (hash : RawB dB wB → BitVec (8 * wB)) (b : BitVec (8 * wB))
    (t : Tape (Body dB wB) (m + 1)) :
    (receiveVeiled hash b (firsts t) (seconds t)).isSome =
      decide (tag hash b (combine (firsts t)) = combine (seconds t)) := by
  show (if tag hash b (combine (firsts t)) = combine (seconds t) then
      some (derive (combine (firsts t))) else none).isSome = _
  by_cases e : tag hash b (combine (firsts t)) = combine (seconds t)
  · rw [ite_eq_left e, decide_eq_true e]; rfl
  · rw [ite_eq_right e, decide_eq_false e]; rfl

end Local

/-! ## The adversary at the level of envelopes -/

section Origin

/-- What the adversary sees of an attempt: the value shares and the tag shares on the routes it
reads. -/
abbrev View (dB wB m : Nat) :=
  Tape (Option (RawB dB wB)) (m + 1) × Tape (Option (BitVec (8 * wB))) (m + 1)

/-- The view of the attempt `f`: what the step `start` of the game gives to a plan. -/
def viewOf (f : Flight dB wB m) : View dB wB m :=
  (observe f.taps f.packets, observe f.taps f.tags)

/-- The view of the attempt the step `start` stores is the pair it passes to the plan. -/
theorem viewOf_stored (pad : BitVec (8 * wB)) (taps : Tape Bool (m + 1))
    (P : Tape (BitVec (Wd dB wB)) (m + 1)) (T : Tape (BitVec (8 * wB)) (m + 1)) :
    viewOf (⟨pad, taps, P, T⟩ : Flight dB wB m) = (observe taps P, observe taps T) := rfl

/-- One move of the adversary on the network. -/
inductive Move (dB wB : Nat) where
  /-- The honest frame of route `j` on its own input `j`, its value share after the edit `value`
  and its tag share after the edit `tag`. -/
  | pass (j : Nat) (value : Edit (Wd dB wB)) (tag : Edit (8 * wB))
  /-- Bytes of the adversary's own, on any input. -/
  | own (x : Nat × Bytes)

/-- The input a move puts at Bob when the attempt `f` under the name `i` is in flight. A `pass`
of a route the session does not have puts nothing. -/
def realize (label : Bytes) (i : Nat) (f : Flight dB wB m) : Move dB wB → Option (Nat × Bytes)
  | .pass j ev et =>
    match nthT f.packets j, nthT f.tags j with
    | some p, some t => some (j, encodeEnvelope dB wB label ⟨i, j, (ev.apply p, et.apply t)⟩)
    | _, _ => none
  | .own x => some x

/-- The inputs at Bob, in order, for the moves `moves`. -/
def inputsOf (label : Bytes) (i : Nat) (f : Flight dB wB m) (moves : List (Move dB wB)) :
    List (Nat × Bytes) :=
  moves.filterMap (realize label i f)

/-- The adversary's own bytes among the moves, in order. -/
def ownInputs : List (Move dB wB) → List (Nat × Bytes)
  | [] => []
  | .pass _ _ _ :: rest => ownInputs rest
  | .own x :: rest => x :: ownInputs rest

/-- The edits of route `j` under name `i` that the moves make: the first move that puts a frame
of name `i` on route `j` decides. A `pass` gives its two edits; an own frame gives the
replacement of both shares by its content. -/
def pick (m : Nat) (label : Bytes) (i j : Nat) :
    List (Move dB wB) → Option (Edit (Wd dB wB) × Edit (8 * wB))
  | [] => none
  | .pass j' ev et :: rest => if j' = j then some (ev, et) else pick m label i j rest
  | .own x :: rest =>
    match (parseEnvelope dB wB m label x).frame? with
    | some g =>
      if g.name = i ∧ g.route = j then some (.overwrite g.body.1, .overwrite g.body.2)
      else pick m label i j rest
    | none => pick m label i j rest

/-- The edits of all routes that the moves make; a route without a frame of name `i` gets
`shift 0`. They are computed from the moves and the public parameters only. -/
def chooseEdits (m : Nat) (label : Bytes) (i : Nat) (moves : List (Move dB wB)) :
    Tape (Edit (Wd dB wB)) (m + 1) × Tape (Edit (8 * wB)) (m + 1) :=
  (tabulate (fun j => ((pick m label i j moves).getD (.shift 0, .shift 0)).1) (m + 1) 0,
    tabulate (fun j => ((pick m label i j moves).getD (.shift 0, .shift 0)).2) (m + 1) 0)

theorem parsed_append (label : Bytes) (as bs : List (Nat × Bytes)) :
    parsed dB wB m label (as ++ bs) = parsed dB wB m label as ++ parsed dB wB m label bs := by
  simp [parsed, List.filterMap_append]

variable (label : Bytes) (i : Nat) (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2 ^ 32)
  (routes : m + 1 ≤ 256)

include hl lo hi routes in
/-- The input a `pass` of a route of the session puts at Bob parses to the frame of name `i` on
that route with the edited shares. -/
theorem realize_pass (f : Flight dB wB m) (j : Nat) (hj : j < m + 1) (ev : Edit (Wd dB wB))
    (et : Edit (8 * wB)) (p : RawB dB wB) (t : BitVec (8 * wB))
    (hp : nthT f.packets j = some p) (ht : nthT f.tags j = some t) :
    realize label i f (.pass j ev et) =
        some (j, encodeEnvelope dB wB label ⟨i, j, (ev.apply p, et.apply t)⟩) ∧
      (parseEnvelope dB wB m label
          (j, encodeEnvelope dB wB label ⟨i, j, (ev.apply p, et.apply t)⟩)).frame?
        = some ⟨i, j, (ev.apply p, et.apply t)⟩ := by
  refine ⟨by simp [realize, hp, ht], ?_⟩
  rw [parse_encode (m := m) label ⟨i, j, (ev.apply p, et.apply t)⟩ hl lo hi hj
    (show j < 256 by omega)]
  rfl

include hl lo hi routes in
/-- Under name `i` and route `j` Bob takes the share of route `j` after the edits `pick` gives,
or nothing if no move puts a frame of name `i` on route `j`. -/
theorem firstOn_inputs (f : Flight dB wB m) (j : Nat) (hj : j < m + 1) (p : RawB dB wB)
    (t : BitVec (8 * wB)) (hp : nthT f.packets j = some p) (ht : nthT f.tags j = some t) :
    ∀ moves : List (Move dB wB),
      firstOn i j (parsed dB wB m label (inputsOf label i f moves)) =
        (pick m label i j moves).map fun e => (e.1.apply p, e.2.apply t) := by
  intro moves
  induction moves with
  | nil => rfl
  | cons mv rest ih =>
    cases mv with
    | pass j' ev et =>
      by_cases hj' : j' < m + 1
      · obtain ⟨p', hp'⟩ := nthT_lt f.packets j' hj'
        obtain ⟨t', ht'⟩ := nthT_lt f.tags j' hj'
        obtain ⟨hx, hparse⟩ := realize_pass label i hl lo hi routes f j' hj' ev et p' t' hp' ht'
        have hin : inputsOf label i f (.pass j' ev et :: rest) =
            (j', encodeEnvelope dB wB label ⟨i, j', (ev.apply p', et.apply t')⟩) ::
              inputsOf label i f rest := by
          simp [inputsOf, hx]
        rw [hin, parsed_cons_some m label _ hparse]
        by_cases e : j' = j
        · subst e
          rw [hp] at hp'
          rw [ht] at ht'
          obtain rfl := Option.some.inj hp'
          obtain rfl := Option.some.inj ht'
          simp [firstOn, pick]
        · rw [Frames.firstOn_skip _ _ _ _ (by simp [e]), ih]
          simp [pick, e]
      · have hx : realize label i f (.pass j' ev et) = none := by
          simp [realize, nthT_ge f.packets j' (by omega)]
        have hin : inputsOf label i f (.pass j' ev et :: rest) = inputsOf label i f rest := by
          simp [inputsOf, hx]
        have e : j' ≠ j := by omega
        rw [hin, ih]
        simp [pick, e]
    | own x =>
      have hin : inputsOf label i f (.own x :: rest) = x :: inputsOf label i f rest := by
        simp [inputsOf, realize]
      rw [hin]
      cases hx : (parseEnvelope dB wB m label x).frame? with
      | none =>
        rw [parsed_cons_none m label _ hx, ih]
        simp [pick, hx]
      | some g =>
        rw [parsed_cons_some m label _ hx]
        by_cases c : g.name = i ∧ g.route = j
        · simp [firstOn, pick, hx, c, Edit.apply]
        · rw [Frames.firstOn_skip _ _ _ _ c, ih]
          simp [pick, hx, c]

include hl lo hi routes in
/-- A full tuple of name `i` among the inputs is the tuple of the attempt after the edits that
`chooseEdits` computes from the moves. -/
theorem gather_inputs (f : Flight dB wB m) (moves : List (Move dB wB))
    (t : Tape (Body dB wB) (m + 1))
    (h : gather i (m + 1) 0 (parsed dB wB m label (inputsOf label i f moves)) = some t) :
    t = landed f (chooseEdits m label i moves).1 (chooseEdits m label i moves).2 := by
  apply tape_ext
  intro k hk
  obtain ⟨p, hp⟩ := nthT_lt f.packets k hk
  obtain ⟨tg, ht⟩ := nthT_lt f.tags k hk
  have e1 := gather_nth i _ (m + 1) 0 t h k hk
  rw [Nat.zero_add, firstOn_inputs label i hl lo hi routes f k hk p tg hp ht moves] at e1
  obtain ⟨x, hx⟩ := nthT_lt t k hk
  rw [e1]
  cases hpk : pick m label i k moves with
  | none => rw [hpk, hx] at e1; simp at e1
  | some e =>
    simp only [landed, chooseEdits, nthT_zipT, nthT_deliver, nthT_tabulate _ _ _ _ hk, hp, ht,
      hpk, Nat.zero_add, Option.map_some, Option.bind_some, Option.getD_some]

include hl lo hi routes in
/-- Frames of other names among the inputs are the adversary's own frames: they do not depend on
the attempt. -/
theorem others_own (f : Flight dB wB m) : ∀ moves : List (Move dB wB),
    (parsed dB wB m label (inputsOf label i f moves)).filter (fun g => g.name != i) =
      (parsed dB wB m label (ownInputs moves)).filter (fun g => g.name != i) := by
  intro moves
  induction moves with
  | nil => rfl
  | cons mv rest ih =>
    cases mv with
    | pass j' ev et =>
      show _ = (parsed dB wB m label (ownInputs rest)).filter (fun g => g.name != i)
      by_cases hj' : j' < m + 1
      · obtain ⟨p', hp'⟩ := nthT_lt f.packets j' hj'
        obtain ⟨t', ht'⟩ := nthT_lt f.tags j' hj'
        obtain ⟨hx, hparse⟩ := realize_pass label i hl lo hi routes f j' hj' ev et p' t' hp' ht'
        have hin : inputsOf label i f (.pass j' ev et :: rest) =
            (j', encodeEnvelope dB wB label ⟨i, j', (ev.apply p', et.apply t')⟩) ::
              inputsOf label i f rest := by
          simp [inputsOf, hx]
        rw [hin, parsed_cons_some m label _ hparse, ← ih]
        simp
      · have hx : realize label i f (.pass j' ev et) = none := by
          simp [realize, nthT_ge f.packets j' (by omega)]
        have hin : inputsOf label i f (.pass j' ev et :: rest) = inputsOf label i f rest := by
          simp [inputsOf, hx]
        rw [hin, ih]
    | own x =>
      have hin : inputsOf label i f (.own x :: rest) = x :: inputsOf label i f rest := by
        simp [inputsOf, realize]
      show _ = (parsed dB wB m label (x :: ownInputs rest)).filter (fun g => g.name != i)
      rw [hin]
      cases hx : (parseEnvelope dB wB m label x).frame? with
      | none => rw [parsed_cons_none m label _ hx, parsed_cons_none m label _ hx, ih]
      | some g =>
        rw [parsed_cons_some m label _ hx, parsed_cons_some m label _ hx, List.filter_cons,
          List.filter_cons, ih]

/-! ### Windows -/

variable {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K) (cfg : Config)

/-- The buffer `buf` comes from the earlier inputs `before` of the same execution: it represents
frames among which no tuple is full, and under name `i` these frames hold on each route the first
frame among `before`. -/
def KeptFrom (m : Nat) (label : Bytes) (i : Nat) (buf : Buffer (Body dB wB))
    (before : List (Nat × Bytes)) : Prop :=
  ∃ fs, Represents (m + 1) buf fs ∧ NoneFull (m + 1) fs ∧
    ∀ j, j < m + 1 → firstOn i j fs = firstOn i j (parsed dB wB m label before)

/-- The empty buffer comes from no inputs. -/
theorem kept_nil : KeptFrom m label i ([] : Buffer (Body dB wB)) [] :=
  ⟨[], represents_nil _, nonefull_nil _ (by omega), fun _ _ => rfl⟩

/-- A window that decides on another name leaves a buffer that comes from the inputs so far. -/
theorem kept_step (st : State wB) (buf : Buffer (Body dB wB)) (before rest : List (Nat × Bytes))
    (r : Result dB wB) (i' : Nat) (d : Decision dB wB) (hne : i' ≠ i)
    (kept : KeptFrom m label i buf before)
    (hr : window m (hash k) cfg label buf st rest = r) (ho : r.outcome = .complete i' d) :
    KeptFrom m label i r.buffer (before ++ rest.take r.used) := by
  obtain ⟨fs, rep, nf, same⟩ := kept
  obtain ⟨-, -, -, -, -, -, -, rep', nf'⟩ := window_complete rest buf st fs r i' d rep nf hr ho
  refine ⟨_, rep', nf', fun j hj => ?_⟩
  rw [firstOn_filter, ite_eq_right (fun h => hne h.symm), firstOn_append, same j hj,
    ← firstOn_append, parsed_append]

include hl lo hi routes in
/-- From a buffer that comes from the earlier inputs of the same execution, a window that decides
on name `i` decides on the tuple of the attempt after the edits chosen from all the moves. -/
theorem window_kept_lands (st : State wB) (S : View dB wB m → List (Move dB wB))
    (f : Flight dB wB m) (before rest : List (Nat × Bytes)) (buf : Buffer (Body dB wB))
    (r : Result dB wB) (d : Decision dB wB)
    (split : before ++ rest = inputsOf label i f (S (viewOf f)))
    (kept : KeptFrom m label i buf before)
    (hr : window m (hash k) cfg label buf st rest = r) (ho : r.outcome = .complete i d) :
    decideRound (m := m) (hash k) cfg st i
        (landed f (chooseEdits m label i (S (viewOf f))).1
          (chooseEdits m label i (S (viewOf f))).2) = (d, r.state) := by
  obtain ⟨fs, rep, nf, same⟩ := kept
  obtain ⟨-, -, -, -, t, hg, hd, -⟩ := window_complete rest buf st fs r i d rep nf hr ho
  have hg' : gather i (m + 1) 0 (parsed dB wB m label (before ++ rest.take r.used)) = some t := by
    rw [← hg]
    apply gather_congr_lt
    intro j _ hj
    rw [parsed_append, firstOn_append, firstOn_append, same j (by omega)]
  have hfull : gather i (m + 1) 0 (parsed dB wB m label (inputsOf label i f (S (viewOf f)))) =
      some t := by
    have e := gather_append_some i (parsed dB wB m label (before ++ rest.take r.used))
      (parsed dB wB m label (rest.drop r.used)) (m + 1) 0 t hg'
    rwa [← parsed_append, List.append_assoc, List.take_append_drop, split] at e
  rw [← gather_inputs label i hl lo hi routes f _ t hfull]
  exact hd

include hl lo hi routes in
/-- From an empty buffer: a window that decides on name `i` decides on the tuple of the attempt
after the edits chosen from the moves. -/
theorem window_lands (st : State wB) (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m)
    (r : Result dB wB) (d : Decision dB wB)
    (hr : window m (hash k) cfg label [] st (inputsOf label i f (S (viewOf f))) = r)
    (ho : r.outcome = .complete i d) :
    decideRound (m := m) (hash k) cfg st i
        (landed f (chooseEdits m label i (S (viewOf f))).1
          (chooseEdits m label i (S (viewOf f))).2) = (d, r.state) :=
  window_kept_lands label i hl lo hi routes hash k cfg st S f [] _ [] r d rfl (kept_nil label i) hr
    ho

include hl lo hi routes in
/-- From an empty buffer, when the check is reached: Bob's decision on name `i` is `landAnswer`,
the answer the step `land` computes with the edits chosen from the moves and with the mask Bob's
device holds: acceptance by `Veil.vAcc`, the material from `Veil.vTheir`, the confirmation from
`Veil.vReply`. -/
theorem window_land_answer (st : State wB) (S : View dB wB m → List (Move dB wB))
    (f : Flight dB wB m) (r : Result dB wB) (d : Decision dB wB) (hc : i < 2 ^ 31)
    (room : atLimit cfg st.checks = false)
    (hr : window m (hash k) cfg label [] st (inputsOf label i f (S (viewOf f))) = r)
    (ho : r.outcome = .complete i d) :
    d = landAnswer hash k (maskOf st.masks i) f (chooseEdits m label i (S (viewOf f))).1
      (chooseEdits m label i (S (viewOf f))).2 i := by
  have e := window_lands label i hl lo hi routes hash k cfg st S f r d hr ho
  rw [← decide_land hash k cfg st i f _ _ hc room, e]

include hl lo hi routes in
/-- From an empty buffer, every case of a decision on name `i`: the cases of
`decide_land_cases`, with the edits chosen from the moves. -/
theorem window_land_cases (st : State wB) (S : View dB wB m → List (Move dB wB))
    (f : Flight dB wB m) (r : Result dB wB) (d : Decision dB wB)
    (hr : window m (hash k) cfg label [] st (inputsOf label i f (S (viewOf f))) = r)
    (ho : r.outcome = .complete i d) :
    d = if 2 ^ 31 ≤ i then .noChildren
      else if atLimit cfg st.checks = true ∧
          (cfg.strict = true ∨ (maskOf st.masks i).isSome = true) then .limit
      else landAnswer hash k (maskOf st.masks i) f (chooseEdits m label i (S (viewOf f))).1
        (chooseEdits m label i (S (viewOf f))).2 i := by
  have e := window_lands label i hl lo hi routes hash k cfg st S f r d hr ho
  rw [← decide_land_cases hash k cfg st i f _ _, e]

include hl lo hi routes in
/-- The order of quantifiers spelled out: for every strategy of the adversary there is one
function from views to edits such that, for every attempt, a window from an empty buffer that
decides on name `i` decides on the tuple of the attempt after the edits that function gives for
the view of that attempt. -/
theorem strategy_edits_from_view (st : State wB) (S : View dB wB m → List (Move dB wB)) :
    ∃ choose : View dB wB m → Tape (Edit (Wd dB wB)) (m + 1) × Tape (Edit (8 * wB)) (m + 1),
      ∀ (f : Flight dB wB m) (r : Result dB wB) (d : Decision dB wB),
        window m (hash k) cfg label [] st (inputsOf label i f (S (viewOf f))) = r →
        r.outcome = .complete i d →
        decideRound (m := m) (hash k) cfg st i
          (landed f (choose (viewOf f)).1 (choose (viewOf f)).2) = (d, r.state) :=
  ⟨fun v => chooseEdits m label i (S v), fun f r d hr ho =>
    window_lands label i hl lo hi routes hash k cfg st S f r d hr ho⟩

include hl lo hi routes in
/-- The earlier name of `strategy_edits_from_view`, kept for compatibility, with the same
statement: one function from views to edits such that a window from an empty buffer that decides
on name `i` decides on the tuple of the attempt after those edits. It says nothing about whether
the game reaches its step `land`. -/
theorem device_strategy_is_land (st : State wB) (S : View dB wB m → List (Move dB wB)) :
    ∃ choose : View dB wB m → Tape (Edit (Wd dB wB)) (m + 1) × Tape (Edit (8 * wB)) (m + 1),
      ∀ (f : Flight dB wB m) (r : Result dB wB) (d : Decision dB wB),
        window m (hash k) cfg label [] st (inputsOf label i f (S (viewOf f))) = r →
        r.outcome = .complete i d →
        decideRound (m := m) (hash k) cfg st i
          (landed f (choose (viewOf f)).1 (choose (viewOf f)).2) = (d, r.state) :=
  ⟨fun v => chooseEdits m label i (S v), fun f r d hr ho =>
    window_lands label i hl lo hi routes hash k cfg st S f r d hr ho⟩

include hl lo hi routes in
/-- A window from an empty buffer that stops at another name decides on a tuple of the
adversary's own frames: the first full tuple of that name among its own bytes. -/
theorem window_solo (st : State wB) (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m)
    (r : Result dB wB) (i' : Nat) (d : Decision dB wB) (hne : i' ≠ i)
    (hr : window m (hash k) cfg label [] st (inputsOf label i f (S (viewOf f))) = r)
    (ho : r.outcome = .complete i' d) :
    ∃ t, gather i' (m + 1) 0 (parsed dB wB m label (ownInputs (S (viewOf f)))) = some t ∧
      decideRound (m := m) (hash k) cfg st i' t = (d, r.state) := by
  obtain ⟨-, -, -, -, t, hg, hd, -⟩ :=
    window_complete _ [] st [] r i' d (represents_nil _) (nonefull_nil _ (by omega)) hr ho
  refine ⟨t, ?_, hd⟩
  have other : ∀ (fs : List (Frame (Body dB wB))),
      gather i' (m + 1) 0 (fs.filter (fun g => g.name != i)) = gather i' (m + 1) 0 fs := by
    intro fs
    apply gather_congr_lt
    intro j _ _
    rw [firstOn_filter, ite_eq_right hne]
  have e := gather_append_some i' (parsed dB wB m label
      ((inputsOf label i f (S (viewOf f))).take r.used))
    (parsed dB wB m label ((inputsOf label i f (S (viewOf f))).drop r.used)) (m + 1) 0 t
    (by simpa using hg)
  rw [← parsed_append, List.take_append_drop, ← other,
    others_own label i hl lo hi routes f, other] at e
  exact e

/-! ### The stream of windows -/

/-- Whether the bench runs another window after `r` on `inputs`: the window decided and inputs
remain. -/
def goesOn (r : Result dB wB) (inputs : List (Nat × Bytes)) : Bool :=
  match r.outcome with
  | .complete _ _ => !(inputs.drop r.used).isEmpty
  | .incomplete => false

/-- Windows one after another from the buffer `buf`, as long as a window decides and inputs
remain, at most `fuel` windows. This is what `pilot/Receiver.lean` runs. -/
def windows (m : Nat) (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes) :
    Nat → Buffer (Body dB wB) → State wB → List (Nat × Bytes) → List (Result dB wB)
  | 0, _, _, _ => []
  | fuel + 1, buf, st, inputs =>
    if goesOn (window m hash cfg label buf st inputs) inputs then
      window m hash cfg label buf st inputs ::
        windows m hash cfg label fuel (window m hash cfg label buf st inputs).buffer
          (window m hash cfg label buf st inputs).state
          (inputs.drop (window m hash cfg label buf st inputs).used)
    else [window m hash cfg label buf st inputs]

/-- Bob's state after the windows `pre`, starting from `st`. -/
def stateAfter (st : State wB) : List (Result dB wB) → State wB
  | [] => st
  | r :: rest => stateAfter r.state rest

include hl lo hi routes in
theorem stream_kept (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m) :
    ∀ (fuel : Nat) (buf : Buffer (Body dB wB)) (st : State wB) (before rest : List (Nat × Bytes)),
      before ++ rest = inputsOf label i f (S (viewOf f)) → KeptFrom m label i buf before →
      ∀ (pre post : List (Result dB wB)) (r : Result dB wB) (d : Decision dB wB),
        windows m (hash k) cfg label fuel buf st rest = pre ++ r :: post →
        (∀ q ∈ pre, ∀ d', q.outcome ≠ .complete i d') → r.outcome = .complete i d →
        decideRound (m := m) (hash k) cfg (stateAfter st pre) i
          (landed f (chooseEdits m label i (S (viewOf f))).1
            (chooseEdits m label i (S (viewOf f))).2) = (d, r.state) := by
  intro fuel
  induction fuel with
  | zero =>
    intro buf st before rest _ _ pre post r d hw
    simp [windows] at hw
  | succ fuel ih =>
    intro buf st before rest split kept pre post r d hw none_before ho
    have hw0 : windows m (hash k) cfg label (fuel + 1) buf st rest =
        if goesOn (window m (hash k) cfg label buf st rest) rest = true then
          window m (hash k) cfg label buf st rest ::
            windows m (hash k) cfg label fuel (window m (hash k) cfg label buf st rest).buffer
              (window m (hash k) cfg label buf st rest).state
              (rest.drop (window m (hash k) cfg label buf st rest).used)
        else [window m (hash k) cfg label buf st rest] := rfl
    rw [hw0] at hw
    generalize hq : window m (hash k) cfg label buf st rest = q at hw
    cases pre with
    | nil =>
      rw [List.nil_append] at hw
      have hr : q = r := by
        by_cases g : goesOn q rest = true
        · rw [ite_eq_left g] at hw; exact (List.cons.inj hw).1
        · rw [ite_eq_right g] at hw; exact (List.cons.inj hw).1
      subst hr
      exact window_kept_lands label i hl lo hi routes hash k cfg st S f before rest buf q d
        split kept hq ho
    | cons q' pre' =>
      rw [List.cons_append] at hw
      by_cases g : goesOn q rest = true
      · rw [ite_eq_left g] at hw
        obtain ⟨hqq, hw'⟩ := List.cons.inj hw
        subst hqq
        have hc : ∃ i'' d'', q.outcome = .complete i'' d'' := by
          revert g
          unfold goesOn
          split
          · intro _; exact ⟨_, _, by assumption⟩
          · intro g; simp at g
        obtain ⟨i'', d'', hc⟩ := hc
        have hne : i'' ≠ i := by
          intro e
          subst e
          exact none_before q (by simp) d'' hc
        have kept' := kept_step label i hash k cfg st buf before rest q i'' d'' hne kept hq hc
        exact ih q.buffer q.state (before ++ rest.take q.used) (rest.drop q.used)
          (by rw [List.append_assoc, List.take_append_drop, split]) kept' pre' post r d hw'
          (fun x hx d' => none_before x (by simp [hx]) d') ho
      · rw [ite_eq_right g] at hw
        simp at hw

include hl lo hi routes in
/-- The stream of windows the bench runs, from an empty buffer: the first window that decides on
name `i` decides, with Bob's state at that point, on the tuple of the attempt after the edits
chosen from the moves. Windows before it decide on other names (`window_solo` for the first). -/
theorem stream_lands (st : State wB) (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m)
    (fuel : Nat) (pre post : List (Result dB wB)) (r : Result dB wB) (d : Decision dB wB)
    (hw : windows m (hash k) cfg label fuel [] st (inputsOf label i f (S (viewOf f))) =
      pre ++ r :: post)
    (first : ∀ q ∈ pre, ∀ d', q.outcome ≠ .complete i d') (ho : r.outcome = .complete i d) :
    decideRound (m := m) (hash k) cfg (stateAfter st pre) i
        (landed f (chooseEdits m label i (S (viewOf f))).1
          (chooseEdits m label i (S (viewOf f))).2) = (d, r.state) :=
  stream_kept label i hl lo hi routes hash k cfg S f fuel [] st [] _ rfl (kept_nil label i) pre
    post r d hw first ho

end Origin

/-! ## The plan of the game -/

section Plan

/-- A template of two nodes for one attempt: start under the number `i` reading the routes
`taps`, then land under the same number with the edits chosen for the name `i` from the moves for
the view `start` passes. It uses `i` both as the place in the pool and as the name on the wire,
and lands after every start. The plan for the devices, with the place and the name separate and
a branch `quiet` when the moves give no full tuple of the name, is `Attempt.attemptPlan`. -/
def planOf {e r q : Nat} (label : Bytes) (i : Nat) (taps : Tape Bool (m + 1))
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent : View dB wB m → Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (refused : Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q) :
    Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q :=
  .start i taps (fun po to =>
    .land i (chooseEdits m label i (S (po, to))).1 (chooseEdits m label i (S (po, to))).2
      (echo (po, to)) (next (po, to)) (absent (po, to))) refused

/-- The plan reads at most `m` routes when the taps do and the other branches do. -/
theorem planOf_incomplete {e r q : Nat} (label : Bytes) (i : Nat) (taps : Tape Bool (m + 1))
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent : View dB wB m → Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (refused : Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m (e + 1) (r + 1) q)
    (ht : Multipath.tapped taps ≤ m) (hn : ∀ v acc rp, (next v acc rp).Incomplete)
    (ha : ∀ v, (absent v).Incomplete) (hr : refused.Incomplete) :
    (planOf label i taps S echo next absent refused).Incomplete :=
  ⟨ht, fun po to => ⟨fun acc rp => hn (po, to) acc rp, ha (po, to)⟩, hr⟩

end Plan

/-! ## Examples -/

section Examples

/-- The honest delivery: the frame of each route `j, j + 1, …` once, unchanged. -/
def honestMoves : Nat → Nat → List (Move dB wB)
  | 0, _ => []
  | n + 1, j => .pass j (.shift 0) (.shift 0) :: honestMoves n (j + 1)

theorem pick_honest (label : Bytes) (i : Nat) : ∀ (n j r : Nat), j ≤ r → r < j + n →
    pick m label i r (honestMoves (dB := dB) (wB := wB) n j) = some (.shift 0, .shift 0)
  | 0, _, _, h1, h2 => absurd h2 (by omega)
  | n + 1, j, r, h1, h2 => by
    by_cases e : j = r
    · simp [honestMoves, pick, e]
    · simp only [honestMoves, pick, e, ite_false]
      exact pick_honest label i n (j + 1) r (by omega) (by omega)

/-- The honest delivery chooses no edit: the edits are those of the adversary that only reads
(`AuthRound.untouched`), and the tuple is the attempt's own. -/
theorem honest_choose (label : Bytes) (i : Nat) :
    chooseEdits m label i (honestMoves (dB := dB) (wB := wB) (m + 1) 0) =
      (AuthRound.untouched (Wd dB wB) (m + 1), AuthRound.untouched (8 * wB) (m + 1)) := by
  have e : ∀ r, r < m + 1 → pick m label i r (honestMoves (dB := dB) (wB := wB) (m + 1) 0) =
      some (.shift 0, .shift 0) := fun r hr => pick_honest label i (m + 1) 0 r (by omega) (by omega)
  simp only [chooseEdits, Prod.mk.injEq]
  constructor
  · apply tape_ext
    intro r hr
    rw [nthT_tabulate _ _ _ _ hr, nthT_untouched _ _ _ hr, Nat.zero_add, e r hr]
    rfl
  · apply tape_ext
    intro r hr
    rw [nthT_tabulate _ _ _ _ hr, nthT_untouched _ _ _ hr, Nat.zero_add, e r hr]
    rfl

theorem landed_untouched (f : Flight dB wB m) :
    landed f (AuthRound.untouched (Wd dB wB) (m + 1)) (AuthRound.untouched (8 * wB) (m + 1)) =
      zipT f.packets f.tags := by
  simp [landed, Veil.deliver_same]

/-- A frame of the adversary's own that arrives first at its place fixes the edit of that route:
the replacement of both shares by its content. This is the case of a frame kept from an earlier
window. -/
theorem pick_own_first (label : Bytes) (i : Nat) (hl : label.length = 8) (lo : 8 ≤ i)
    (hi : i < 2 ^ 32) (routes : m + 1 ≤ 256) (j : Nat) (hj : j < m + 1) (b : Body dB wB)
    (rest : List (Move dB wB)) :
    pick m label i j (.own (j, encodeEnvelope dB wB label ⟨i, j, b⟩) :: rest) =
      some (.overwrite b.1, .overwrite b.2) := by
  have e := parse_encode (m := m) label ⟨i, j, b⟩ hl lo hi hj (show j < 256 by omega)
  simp [pick, e, Arrival.frame?]

end Examples

/-! ## The reference receiver of `IC-PILOT-3` -/

section Pilot3

/-- `window_land_answer` for the reference receiver of `IC-PILOT-3`. -/
theorem pilot3_land_answer (roundKey : Bytes) (cfg : Config) (label : Bytes) (st : State 8)
    (i : Nat) (S : View 1024 8 2 → List (Move 1024 8)) (f : Flight 1024 8 2)
    (r : Result 1024 8) (d : Decision 1024 8) (hl : label.length = 8) (lo : 8 ≤ i)
    (hc : i < 2 ^ 31) (room : atLimit cfg st.checks = false)
    (hr : pilot3Receiver roundKey cfg label [] st (inputsOf label i f (S (viewOf f))) = r)
    (ho : r.outcome = .complete i d) :
    d = landAnswer (fun key => pilot3Hash key) roundKey (maskOf st.masks i) f
      (chooseEdits 2 label i (S (viewOf f))).1 (chooseEdits 2 label i (S (viewOf f))).2 i :=
  window_land_answer label i hl lo (Nat.lt_trans hc (by decide)) (by decide)
    (fun key => pilot3Hash key) roundKey cfg st S f r d hc room hr ho

/-- `stream_lands` for the stream of windows the bench runs with the reference receiver of
`IC-PILOT-3`. -/
theorem pilot3_stream (roundKey : Bytes) (cfg : Config) (label : Bytes) (st : State 8) (i : Nat)
    (S : View 1024 8 2 → List (Move 1024 8)) (f : Flight 1024 8 2) (fuel : Nat)
    (pre post : List (Result 1024 8)) (r : Result 1024 8) (d : Decision 1024 8)
    (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2 ^ 32)
    (hw : windows 2 (pilot3Hash roundKey) cfg label fuel [] st
      (inputsOf label i f (S (viewOf f))) = pre ++ r :: post)
    (first : ∀ q ∈ pre, ∀ d', q.outcome ≠ .complete i d') (ho : r.outcome = .complete i d) :
    decideRound (m := 2) (pilot3Hash roundKey) cfg (stateAfter st pre) i
        (landed f (chooseEdits 2 label i (S (viewOf f))).1
          (chooseEdits 2 label i (S (viewOf f))).2) = (d, r.state) :=
  stream_lands label i hl lo hi (by decide) (fun key => pilot3Hash key) roundKey cfg st S f fuel
    pre post r d hw first ho

end Pilot3

end Landing
end Retry
