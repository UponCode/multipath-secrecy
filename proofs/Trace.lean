import Stray

set_option autoImplicit false

/-!
# The stream of windows as a scan of frames (stage A3.2a)

`Stray.lean` relates one own window of the adversary, before the first decision on the attempt, to
the game. Here any finite number of windows is followed on the device's side: what each window
decides on, which frames stay in the buffer, how the inputs consumed and the inputs left relate, and
what the adversary can compute of it from its moves. From its moves and the public parameters, the
adversary can compute the ordered names of completed sets and the contents of every non-target set.
Bob's decisions on those sets are reproduced by `runDecide` given his initial state, hash function
and configuration. Nothing here is about the game or its plan (stage A3.2b), and no check limit is
needed for these results.

## The scan

`tuplesFrom n kept fs` scans the frames `fs` after the kept frames `kept`: at the first frame with
which the tuple of its name is full, it records that name and tuple, drops the frames of that name
from the kept list, and goes on. Frames still to come are not touched, so a later set of the same
name is scanned again.

* `tuples_step` — one window that decides, from a buffer that represents frames none of whose tuples
  is full: it consumes at least one and at most all inputs, the scan begins with its name and tuple,
  on which Bob decides, and goes on from the kept frames without that name and the inputs not
  consumed; the buffer left represents those kept frames. The count of consumed inputs includes
  inputs that do not parse.
* `windows_trace`, `stream_trace` — the names, decisions and Bob's states of the completed
  windows, in order, are Bob's decisions one after another on the tuples of the scan
  (`decisions`, `runDecide`), from any such buffer and from the empty one.

Each completed window consumes at least one input and contributes one decision. A final
incomplete window contributes none. The buffer retains partial sets from consumed inputs. The
unconsumed suffix is passed separately to the next window.

## The scan from the view

`viewTuples m label i moves` is the scan of the frames the moves put at Bob with a flight of zero
shares, each decided name kept, its tuple kept when the name is not the attempt's `i`. It reads the
moves and the public parameters only.

* `tuples_from_view` — for every flight, the decided names of the scan and the tuples of every
  name other than `i` are those of `viewTuples` (`tuplesFrom_blank`, `parsed_blank`).
* `names_from_view` — the names the windows of the stream decide on are those of `viewTuples`.

## Before the decision on the attempt

* `before_target` — when the windows `pre` decide on other names and the next window decides first
  on `i`: the scan splits at an entry of `i`; its part before has one entry per window of `pre`,
  none of the name `i`; the windows of `pre` are Bob's decisions on those tuples; the adversary
  computes the names and the tuples from its moves, not the decisions; `ready` holds; and the
  decision on `i` is on the tuple of the attempt after the edits chosen from the moves, with Bob's
  state after `pre`.
* `no_target`, `no_target_quiet`, `no_target_done` — when `ready` fails, no window decides on `i`,
  every name and tuple of the scan is computable from the moves, and `afterStart` returns
  `quiet v`. With `quiet` fixed to `fun _ => .done`, the single-attempt plan ends there; a free
  `quiet` may still land.

## Examples

9 → 9 → 8 (the second set of 9 finds no mask), 32 → 9 → 8, 9 → 32 → 8, partial sets of 8 and 9 kept
while 32 decides (the windows consume 4, 1 and 1 inputs), two frames of one route of the attempt on
both sides of a window (the first one counts), the attempt not delivered, and an own set accepted
before the decision on the attempt. `repeat_before_target` applies `before_target` to 9 → 9 → 8.

## What is not here

* The game: own sendings for these windows, one plan for all views with a budget fixed in
  advance, the stop at an accepted own set, and the agreement of the masks (stage A3.2b).
* Windows after the decision on the attempt, between attempts, the check limit, confirmations,
  restarts and Alice's masks.
* The transfer of the game's bounds to the executions of the devices.
-/

namespace Retry
namespace Trace

open WC (Tape)
open AuthRound (Edit)
open Multipath (combine)
open Retry.Receiver
open Retry.Landing
open Retry.Attempt
open Retry.Stray (spot gather_isSome)
open Retry.Frames (Frame firstOn gather pairUp)

/-! ## The scan of the frames -/

section Scan

variable {X : Type}

/-- The tuples the windows decide on, in order, when the frames `fs` arrive after the kept frames
`kept`: at the first frame with which the tuple of its name is full among the kept frames and the
frames so far, that name and tuple; the frames of that name leave the kept list, the frames still
to come stay as they are, and the scan goes on. -/
def tuplesFrom (n : Nat) : List (Frame X) → List (Frame X) → List (Nat × Tape X n)
  | _, [] => []
  | kept, g :: rest =>
    (gather g.name n 0 (kept ++ [g])).elim (tuplesFrom n (kept ++ [g]) rest)
      (fun t => (g.name, t) ::
        tuplesFrom n ((kept ++ [g]).filter (fun h => h.name != g.name)) rest)

theorem tuplesFrom_skip (n : Nat) (rest : List (Frame X)) : ∀ (A kept : List (Frame X)),
    (∀ y, gather y n 0 (kept ++ A) = none) →
      tuplesFrom n kept (A ++ rest) = tuplesFrom n (kept ++ A) rest
  | [], kept, _ => by simp
  | a :: A, kept, h => by
    have ha : gather a.name n 0 (kept ++ [a]) = none := by
      cases e : gather a.name n 0 (kept ++ [a]) with
      | none => rfl
      | some t =>
        have := gather_append_some a.name (kept ++ [a]) A n 0 t e
        rw [List.append_assoc, List.singleton_append, h a.name] at this
        cases this
    have h' : ∀ y, gather y n 0 ((kept ++ [a]) ++ A) = none := by
      intro y; rw [List.append_assoc, List.singleton_append]; exact h y
    show (gather a.name n 0 (kept ++ [a])).elim (tuplesFrom n (kept ++ [a]) (A ++ rest)) _ = _
    rw [ha, Option.elim_none, tuplesFrom_skip n rest A (kept ++ [a]) h', List.append_assoc,
      List.singleton_append]

theorem tuplesFrom_none (n : Nat) (A kept : List (Frame X))
    (h : ∀ y, gather y n 0 (kept ++ A) = none) : tuplesFrom n kept A = [] := by
  have e := tuplesFrom_skip n [] A kept h
  rw [List.append_nil] at e
  rw [e]
  rfl

/-- A frame of the name `i` with its content replaced by `c`; other frames unchanged. -/
def blank (i : Nat) (c : X) (g : Frame X) : Frame X :=
  if g.name = i then ⟨g.name, g.route, c⟩ else g

theorem blank_name (i : Nat) (c : X) (g : Frame X) : (blank i c g).name = g.name := by
  unfold blank; split <;> rfl

theorem blank_spot (i : Nat) (c : X) (g : Frame X) : spot (blank i c g) = spot g := by
  unfold blank spot; split <;> rfl

theorem firstOn_blank_ne (i : Nat) (c : X) (y j : Nat) (hy : y ≠ i) :
    ∀ fs : List (Frame X), firstOn y j (fs.map (blank i c)) = firstOn y j fs
  | [] => rfl
  | g :: gs => by
    rw [List.map_cons]
    by_cases e : g.name = y ∧ g.route = j
    · have hb : blank i c g = g := by
        unfold blank; rw [ite_eq_right (by rw [e.1]; exact hy)]
      rw [hb]
      show (if g.name = y ∧ g.route = j then some g.body else _) =
        (if g.name = y ∧ g.route = j then some g.body else _)
      rw [ite_eq_left e, ite_eq_left e]
    · have e' : ¬ ((blank i c g).name = y ∧ (blank i c g).route = j) := by
        have := blank_spot i c g
        simp only [spot, Prod.mk.injEq] at this
        rw [this.1, this.2]; exact e
      rw [Frames.firstOn_skip y j _ _ e', Frames.firstOn_skip y j _ _ e,
        firstOn_blank_ne i c y j hy gs]

theorem gather_blank_ne (i : Nat) (c : X) (y : Nat) (hy : y ≠ i) (fs : List (Frame X))
    (n j : Nat) : gather y n j (fs.map (blank i c)) = gather y n j fs :=
  Frames.gather_congr y _ _ n j (fun t _ => firstOn_blank_ne i c y t hy fs)

theorem gather_blank_isSome (i : Nat) (c : X) (y : Nat) (fs : List (Frame X)) (n j : Nat) :
    (gather y n j (fs.map (blank i c))).isSome = (gather y n j fs).isSome := by
  rw [gather_isSome, gather_isSome, List.map_map]
  congr 2
  funext g
  exact blank_spot i c g

/-- The name of a decided tuple, with the tuple itself when the name is not `i`. -/
def hide (i : Nat) {n : Nat} (p : Nat × Tape X n) : Nat × Option (Tape X n) :=
  (p.1, if p.1 = i then none else some p.2)

/-- Blanking the frames of the name `i` changes no name of the scan and no tuple of another
name. -/
theorem tuplesFrom_blank (i : Nat) (c : X) (n : Nat) : ∀ (fs kept : List (Frame X)),
    (tuplesFrom n (kept.map (blank i c)) (fs.map (blank i c))).map (hide i) =
      (tuplesFrom n kept fs).map (hide i)
  | [], _ => rfl
  | g :: rest, kept => by
    have app : kept.map (blank i c) ++ [blank i c g] = (kept ++ [g]).map (blank i c) := by simp
    have filt : ((kept ++ [g]).map (blank i c)).filter (fun h => h.name != (blank i c g).name) =
        ((kept ++ [g]).filter (fun h => h.name != g.name)).map (blank i c) := by
      rw [List.filter_map, blank_name]
      congr 1
      apply List.filter_congr
      intro h _
      simp [blank_name]
    have ih1 := tuplesFrom_blank i c n rest (kept ++ [g])
    have ih2 := tuplesFrom_blank i c n rest ((kept ++ [g]).filter (fun h => h.name != g.name))
    show List.map (hide i) (Option.elim (gather (blank i c g).name n 0
        (kept.map (blank i c) ++ [blank i c g])) _ _) =
      List.map (hide i) (Option.elim (gather g.name n 0 (kept ++ [g])) _ _)
    rw [app, blank_name]
    have same := gather_blank_isSome i c g.name (kept ++ [g]) n 0
    cases h1 : gather g.name n 0 (kept ++ [g]) with
    | none =>
      cases h2 : gather g.name n 0 ((kept ++ [g]).map (blank i c)) with
      | none =>
        simp only [Option.elim_none]
        rw [← app] at ih1 ⊢
        exact ih1
      | some t => rw [h1, h2] at same; cases same
    | some t =>
      cases h2 : gather g.name n 0 ((kept ++ [g]).map (blank i c)) with
      | none => rw [h1, h2] at same; cases same
      | some t' =>
        simp only [Option.elim_some, List.map_cons]
        rw [blank_name] at filt
        rw [filt, ih2]
        congr 1
        by_cases e : g.name = i
        · simp [hide, e]
        · rw [gather_blank_ne i c g.name e, h1] at h2
          cases h2
          rfl

end Scan

/-! ## The windows of the bench as the scan -/

section Device

variable {dB wB m : Nat}

/-- **One window as one step of the scan.** From a buffer that represents the frames `fs`, none of
whose tuples is full, a window that decides on `n` consumes `r.used` inputs, at least one and at
most all; the scan of `fs` and the frames of the inputs begins with `n` and a tuple `t` on which
Bob decides; it goes on from the kept frames without those of `n` and the frames of the inputs not
consumed, which the window leaves for the next one; the buffer left represents those kept frames
and none of their tuples is full. Frames of `n` among the inputs not consumed stay. -/
theorem tuples_step (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes)
    (buf : Buffer (Body dB wB)) (st : State wB) (fs : List (Frame (Body dB wB)))
    (xs : List (Nat × Bytes)) (r : Result dB wB) (n : Nat) (d : Decision dB wB)
    (rep : Represents (m + 1) buf fs) (nf : NoneFull (m + 1) fs)
    (hr : window m hash cfg label buf st xs = r) (ho : r.outcome = .complete n d) :
    ∃ t, tuplesFrom (m + 1) fs (parsed dB wB m label xs) =
        (n, t) :: tuplesFrom (m + 1)
          ((fs ++ parsed dB wB m label (xs.take r.used)).filter (fun g => g.name != n))
          (parsed dB wB m label (xs.drop r.used)) ∧
      decideRound (m := m) hash cfg st n t = (d, r.state) ∧ 0 < r.used ∧ r.used ≤ xs.length ∧
      Represents (m + 1) r.buffer
        ((fs ++ parsed dB wB m label (xs.take r.used)).filter (fun g => g.name != n)) ∧
      NoneFull (m + 1)
        ((fs ++ parsed dB wB m label (xs.take r.used)).filter (fun g => g.name != n)) := by
  obtain ⟨pos, le, nf1, ⟨x, g, hx, hg, gn⟩, t, ht, hd, hb, hn⟩ :=
    window_complete xs buf st fs r n d rep nf hr ho
  refine ⟨t, ?_, hd, pos, le, hb, hn⟩
  obtain ⟨u, hu⟩ : ∃ u, r.used = u + 1 := ⟨r.used - 1, by omega⟩
  rw [hu, Nat.add_sub_cancel] at nf1 hx
  rw [hu] at ht ⊢
  have take1 : xs.take (u + 1) = xs.take u ++ [x] := by
    rw [List.take_add_one, hx]; rfl
  have whole : xs = xs.take u ++ x :: xs.drop (u + 1) := by
    conv => lhs; rw [← List.take_append_drop (u + 1) xs]
    rw [take1, List.append_assoc]; rfl
  have pxs : parsed dB wB m label xs = parsed dB wB m label (xs.take u) ++
      g :: parsed dB wB m label (xs.drop (u + 1)) := by
    conv => lhs; rw [whole]
    rw [parsed_append, parsed_cons_some m label _ hg]
  have pn : parsed dB wB m label [] = [] := rfl
  have p1 : parsed dB wB m label (xs.take (u + 1)) = parsed dB wB m label (xs.take u) ++ [g] := by
    rw [take1, parsed_append, parsed_cons_some m label _ hg, pn]
  rw [pxs, tuplesFrom_skip _ _ _ fs nf1]
  show Option.elim (gather g.name (m + 1) 0 ((fs ++ parsed dB wB m label (xs.take u)) ++ [g]))
    _ _ = _
  rw [List.append_assoc, ← p1, gn, ht, Option.elim_some]

/-- A window without a full tuple leaves the scan empty. -/
theorem tuples_incomplete (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes)
    (buf : Buffer (Body dB wB)) (st : State wB) (fs : List (Frame (Body dB wB)))
    (xs : List (Nat × Bytes)) (r : Result dB wB)
    (rep : Represents (m + 1) buf fs) (nf : NoneFull (m + 1) fs)
    (hr : window m hash cfg label buf st xs = r) (ho : r.outcome = .incomplete) :
    tuplesFrom (m + 1) fs (parsed dB wB m label xs) = [] :=
  tuplesFrom_none _ _ _ (window_incomplete xs buf st fs r rep nf hr ho).2.2.2

/-- The decided names, decisions and Bob's states after them, in order. -/
def decisions (rs : List (Result dB wB)) : List (Nat × Decision dB wB × State wB) :=
  rs.filterMap fun r => match r.outcome with
    | .complete n d => some (n, d, r.state)
    | .incomplete => none

/-- Bob's decisions on the tuples one after another from the state `st`. -/
def runDecide (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) :
    State wB → List (Nat × Tape (Body dB wB) (m + 1)) → List (Nat × Decision dB wB × State wB)
  | _, [] => []
  | st, p :: rest =>
    (p.1, (decideRound (m := m) hash cfg st p.1 p.2).1,
      (decideRound (m := m) hash cfg st p.1 p.2).2) ::
      runDecide hash cfg (decideRound (m := m) hash cfg st p.1 p.2).2 rest

theorem decisions_complete (r : Result dB wB) (rest : List (Result dB wB)) (n : Nat)
    (d : Decision dB wB) (ho : r.outcome = .complete n d) :
    decisions (r :: rest) = (n, d, r.state) :: decisions rest := by
  simp [decisions, ho]

theorem decisions_incomplete (r : Result dB wB) (rest : List (Result dB wB))
    (ho : r.outcome = .incomplete) : decisions (r :: rest) = decisions rest := by
  simp [decisions, ho]

/-- **The windows of the bench are the scan.** From a buffer that represents the frames `fs`, none
of whose tuples is full, with fuel above the number of inputs, the names, decisions and states of
the windows are Bob's decisions, one after another, on the tuples of the scan of `fs` and the
frames of the inputs. Any number of windows, repeated names and kept frames of several names are
included. -/
theorem windows_trace (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes) :
    ∀ (fuel : Nat) (buf : Buffer (Body dB wB)) (st : State wB) (fs : List (Frame (Body dB wB)))
      (xs : List (Nat × Bytes)), Represents (m + 1) buf fs → NoneFull (m + 1) fs →
      xs.length < fuel →
      decisions (windows m hash cfg label fuel buf st xs) =
        runDecide (m := m) hash cfg st (tuplesFrom (m + 1) fs (parsed dB wB m label xs))
  | 0, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, buf, st, fs, xs, rep, nf, enough => by
    rw [windows]
    generalize hr : window m hash cfg label buf st xs = r
    cases ho : r.outcome with
    | incomplete =>
      have stop : goesOn r xs = false := by simp [goesOn, ho]
      rw [ite_eq_right (by simp [stop]), decisions_incomplete r [] ho,
        tuples_incomplete hash cfg label buf st fs xs r rep nf hr ho]
      rfl
    | complete n d =>
      obtain ⟨t, ht, hd, pos, _, rep', nf'⟩ :=
        tuples_step hash cfg label buf st fs xs r n d rep nf hr ho
      rw [ht]
      have head : runDecide (m := m) hash cfg st ((n, t) :: tuplesFrom (m + 1)
          ((fs ++ parsed dB wB m label (xs.take r.used)).filter (fun g => g.name != n))
          (parsed dB wB m label (xs.drop r.used))) =
          (n, d, r.state) :: runDecide (m := m) hash cfg r.state (tuplesFrom (m + 1)
            ((fs ++ parsed dB wB m label (xs.take r.used)).filter (fun g => g.name != n))
            (parsed dB wB m label (xs.drop r.used))) := by
        simp only [runDecide, hd]
      rw [head]
      by_cases empty : xs.drop r.used = []
      · have stop : goesOn r xs = false := by simp [goesOn, ho, empty]
        rw [ite_eq_right (by simp [stop]), decisions_complete r [] n d ho, empty]
        rfl
      · have more : goesOn r xs = true := by simp [goesOn, ho, empty]
        rw [ite_eq_left more, decisions_complete r _ n d ho]
        have len : (xs.drop r.used).length < fuel := by rw [List.length_drop]; omega
        rw [windows_trace hash cfg label fuel r.buffer r.state _ _ rep' nf' len]

/-- The stream the bench runs from an empty buffer is the scan of the frames of its inputs. -/
theorem stream_trace (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes)
    (st : State wB) (xs : List (Nat × Bytes)) :
    decisions (stream m hash cfg label st xs) =
      runDecide (m := m) hash cfg st (tuplesFrom (m + 1) [] (parsed dB wB m label xs)) :=
  windows_trace hash cfg label _ [] st [] xs (represents_nil _) (nonefull_nil _ (by omega))
    (Nat.lt_succ_self _)

end Device

/-! ## The scan from the view -/

section View

variable {dB wB m : Nat}

/-- A flight with zero shares, for the scan the adversary computes. -/
def zeroFlight : Flight dB wB m :=
  ⟨0, tabulate (fun _ => false) (m + 1) 0, tabulate (fun _ => 0) (m + 1) 0,
    tabulate (fun _ => 0) (m + 1) 0⟩

/-- The frames of the inputs of the moves for two flights differ only in the contents of frames of
the attempt's name `i`. -/
theorem parsed_blank (label : Bytes) (i : Nat) (hl : label.length = 8) (lo : 8 ≤ i)
    (hi : i < 2 ^ 32) (routes : m + 1 ≤ 256) (c : Body dB wB) (f f' : Flight dB wB m) :
    ∀ moves : List (Move dB wB),
      (parsed dB wB m label (inputsOf label i f moves)).map (blank i c) =
        (parsed dB wB m label (inputsOf label i f' moves)).map (blank i c)
  | [] => rfl
  | .pass j ev et :: rest => by
    have ih := parsed_blank label i hl lo hi routes c f f' rest
    by_cases hj : j < m + 1
    · obtain ⟨p, hp⟩ := nthT_lt f.packets j hj
      obtain ⟨t, ht⟩ := nthT_lt f.tags j hj
      obtain ⟨p', hp'⟩ := nthT_lt f'.packets j hj
      obtain ⟨t', ht'⟩ := nthT_lt f'.tags j hj
      obtain ⟨e1, e2⟩ := realize_pass label i hl lo hi routes f j hj ev et p t hp ht
      obtain ⟨e1', e2'⟩ := realize_pass label i hl lo hi routes f' j hj ev et p' t' hp' ht'
      have c1 : inputsOf label i f (.pass j ev et :: rest) =
          (j, encodeEnvelope dB wB label ⟨i, j, (ev.apply p, et.apply t)⟩) ::
            inputsOf label i f rest := by
        simp only [inputsOf, List.filterMap_cons, e1]
      have c2 : inputsOf label i f' (.pass j ev et :: rest) =
          (j, encodeEnvelope dB wB label ⟨i, j, (ev.apply p', et.apply t')⟩) ::
            inputsOf label i f' rest := by
        simp only [inputsOf, List.filterMap_cons, e1']
      rw [c1, c2, parsed_cons_some m label _ e2, parsed_cons_some m label _ e2', List.map_cons,
        List.map_cons, ih]
      simp [blank]
    · have n1 : realize label i f (.pass j ev et) = none := by
        simp [realize, nthT_ge f.packets j (by omega)]
      have n2 : realize label i f' (.pass j ev et) = none := by
        simp [realize, nthT_ge f'.packets j (by omega)]
      have c1 : inputsOf label i f (.pass j ev et :: rest) = inputsOf label i f rest := by
        simp only [inputsOf, List.filterMap_cons, n1]
      have c2 : inputsOf label i f' (.pass j ev et :: rest) = inputsOf label i f' rest := by
        simp only [inputsOf, List.filterMap_cons, n2]
      rw [c1, c2, ih]
  | .own x :: rest => by
    have ih := parsed_blank label i hl lo hi routes c f f' rest
    have c1 : inputsOf label i f (.own x :: rest) = x :: inputsOf label i f rest := by
      simp [inputsOf, realize]
    have c2 : inputsOf label i f' (.own x :: rest) = x :: inputsOf label i f' rest := by
      simp [inputsOf, realize]
    rw [c1, c2]
    cases hp : (parseEnvelope dB wB m label x).frame? with
    | none => rw [parsed_cons_none m label _ hp, parsed_cons_none m label _ hp, ih]
    | some g => rw [parsed_cons_some m label _ hp, parsed_cons_some m label _ hp, List.map_cons,
        List.map_cons, ih]

/-- What the adversary computes of the windows from its moves: the scan of the frames of the inputs
with the zero flight, each decided name with its tuple when the name is not the attempt's `i`. -/
def viewTuples (m : Nat) (label : Bytes) (i : Nat) (moves : List (Move dB wB)) :
    List (Nat × Option (Tape (Body dB wB) (m + 1))) :=
  (tuplesFrom (m + 1) [] (parsed dB wB m label
    (inputsOf label i (zeroFlight (dB := dB) (wB := wB) (m := m)) moves))).map (hide i)

/-- **The scan, from the view.** For every flight, the decided names of the scan of the frames of
the inputs of the moves, and the tuples of every name other than the attempt's, are what the
adversary computes from its moves (`viewTuples`). -/
theorem tuples_from_view (label : Bytes) (i : Nat) (hl : label.length = 8) (lo : 8 ≤ i)
    (hi : i < 2 ^ 32) (routes : m + 1 ≤ 256) (f : Flight dB wB m) (moves : List (Move dB wB)) :
    (tuplesFrom (m + 1) [] (parsed dB wB m label (inputsOf label i f moves))).map (hide i) =
      viewTuples m label i moves := by
  have e := parsed_blank label i hl lo hi routes ((0 : RawB dB wB), (0 : BitVec (8 * wB))) f
    zeroFlight moves
  calc _ = (tuplesFrom (m + 1) (([] : List (Frame (Body dB wB))).map
          (blank i ((0 : RawB dB wB), (0 : BitVec (8 * wB)))))
        ((parsed dB wB m label (inputsOf label i f moves)).map
          (blank i ((0 : RawB dB wB), (0 : BitVec (8 * wB)))))).map (hide i) :=
        (tuplesFrom_blank i _ (m + 1) _ []).symm
    _ = _ := by rw [e]; exact tuplesFrom_blank i _ (m + 1) _ []

end View

/-! ## Windows before the decision on the attempt -/

section Before

variable {dB wB m : Nat}

theorem runDecide_length (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) :
    ∀ (st : State wB) (T : List (Nat × Tape (Body dB wB) (m + 1))),
      (runDecide (m := m) hash cfg st T).length = T.length
  | _, [] => rfl
  | st, _ :: rest => by simp [runDecide, runDecide_length hash cfg _ rest]

theorem runDecide_names (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) :
    ∀ (st : State wB) (T : List (Nat × Tape (Body dB wB) (m + 1))),
      (runDecide (m := m) hash cfg st T).map (·.1) = T.map (·.1)
  | _, [] => rfl
  | st, _ :: rest => by simp [runDecide, runDecide_names hash cfg _ rest]

/-- A run of decisions split at an entry splits the tuples at an entry of the same name. -/
theorem runDecide_split (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (x : Nat × Decision dB wB × State wB) (L₂ : List (Nat × Decision dB wB × State wB)) :
    ∀ (L₁ : List (Nat × Decision dB wB × State wB)) (st : State wB)
      (T : List (Nat × Tape (Body dB wB) (m + 1))),
      runDecide (m := m) hash cfg st T = L₁ ++ x :: L₂ →
      ∃ T₁ p T₂, T = T₁ ++ p :: T₂ ∧ runDecide (m := m) hash cfg st T₁ = L₁ ∧ p.1 = x.1
  | [], st, [], h => by simp [runDecide] at h
  | [], st, p :: T₂, h => by
    simp only [runDecide, List.nil_append, List.cons.injEq] at h
    exact ⟨[], p, T₂, rfl, rfl, by rw [← h.1]⟩
  | _ :: _, st, [], h => by simp [runDecide] at h
  | y :: L₁, st, p :: T, h => by
    simp only [runDecide, List.cons_append, List.cons.injEq] at h
    obtain ⟨T₁, p', T₂, hT, hr, hp⟩ := runDecide_split hash cfg x L₂ L₁ _ T h.2
    refine ⟨p :: T₁, p', T₂, by rw [hT]; rfl, ?_, hp⟩
    simp only [runDecide, List.cons.injEq]
    exact ⟨h.1, hr⟩

/-- Every window before the last one of a run decides. -/
theorem windows_decide_before (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (label : Bytes) : ∀ (fuel : Nat) (buf : Buffer (Body dB wB)) (st : State wB)
      (xs : List (Nat × Bytes)) (pre post : List (Result dB wB)) (r : Result dB wB),
      windows m hash cfg label fuel buf st xs = pre ++ r :: post →
      ∀ q ∈ pre, ∃ n d, q.outcome = .complete n d
  | 0, _, _, _, pre, post, r, h => by simp [windows] at h
  | fuel + 1, buf, st, xs, pre, post, r, h => by
    intro q hq
    cases pre with
    | nil => cases hq
    | cons q0 pre' =>
      rw [windows] at h
      by_cases g : goesOn (window m hash cfg label buf st xs) xs = true
      · rw [ite_eq_left g] at h
        obtain ⟨h1, h2⟩ := List.cons.inj h
        rcases List.mem_cons.mp hq with e | mem
        · subst e
          rw [← h1]
          cases ho : (window m hash cfg label buf st xs).outcome with
          | incomplete => simp [goesOn, ho] at g
          | complete n d => exact ⟨n, d, rfl⟩
        · exact windows_decide_before hash cfg label fuel _ _ _ pre' post r h2 q mem
      · rw [ite_eq_right g] at h
        have := congrArg List.length h
        simp at this

theorem decisions_length (pre : List (Result dB wB))
    (all : ∀ q ∈ pre, ∃ n d, q.outcome = .complete n d) : (decisions pre).length = pre.length := by
  induction pre with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨n, d, ho⟩ := all q (List.mem_cons_self ..)
    rw [decisions_complete q rest n d ho, List.length_cons, List.length_cons,
      ih (fun q' h' => all q' (List.mem_cons_of_mem _ h'))]

theorem decisions_mem (rs : List (Result dB wB)) (x : Nat × Decision dB wB × State wB)
    (h : x ∈ decisions rs) : ∃ q ∈ rs, q.outcome = .complete x.1 x.2.1 := by
  obtain ⟨q, hq, hx⟩ := List.mem_filterMap.mp h
  refine ⟨q, hq, ?_⟩
  cases ho : q.outcome with
  | incomplete => rw [ho] at hx; cases hx
  | complete n d => rw [ho] at hx; cases hx; rfl

theorem appears_mem (i : Nat) (d : Decision dB wB) :
    ∀ (xs : List (Result dB wB)) (r : Result dB wB),
    r ∈ xs → r.outcome = .complete i d → appears i xs = true
  | [], _, h, _ => by cases h
  | q :: rest, r, h, ho => by
    rcases List.mem_cons.mp h with e | mem
    · subst e; simp [appears, ho]
    · have := appears_mem i d rest r mem ho
      cases hq : q.outcome with
      | incomplete => simp [appears, hq, this]
      | complete j a => simp [appears, hq, this]

end Before

/-! ## Any number of own windows before the decision on the attempt -/

section Main

variable {dB wB m : Nat}

/-- **The names of the windows, from the view.** In the stream from an empty buffer on the inputs
of the moves, the names the windows decide on, in order, are those of `viewTuples`, which the
adversary computes from its moves. -/
theorem names_from_view (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (label : Bytes)
    (i : Nat) (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2 ^ 32) (routes : m + 1 ≤ 256)
    (st : State wB) (f : Flight dB wB m) (moves : List (Move dB wB)) :
    (decisions (stream m hash cfg label st (inputsOf label i f moves))).map (·.1) =
      (viewTuples m label i moves).map (·.1) := by
  rw [stream_trace, runDecide_names, ← tuples_from_view label i hl lo hi routes f moves,
    List.map_map]
  rfl

/-- **Own windows before the decision on the attempt.** In the stream from an empty buffer on the
inputs of the moves of the strategy `S`, while the attempt under the name `i` is in flight, let the
windows `pre` decide on other names and the window `r` decide first on `i`. Then the scan of the
frames splits as `T₁`, an entry of `i`, and the rest, where:

* `T₁` has one entry for each window of `pre`, in order, none of the name `i`, and the windows of
  `pre` are Bob's decisions on the tuples of `T₁`, one after another from his state at the start;
* names and tuples of `T₁` are the start of `viewTuples`, which the adversary computes from its
  moves: every tuple of an own window before the decision is computable from the view;
* `ready` holds for `i`, and `r` decides, with Bob's state after `pre`, on the tuple of the attempt
  after the edits chosen from the moves (`Landing.stream_lands`).

Any number of windows, repeated names, kept frames of several names and frames of `i` that arrive
before or between the windows are included. No check limit is assumed. -/
theorem before_target {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (label : Bytes) (hl : label.length = 8) (routes : m + 1 ≤ 256)
    (st : State wB) (i : Nat) (lo : 8 ≤ i) (hi : i < 2 ^ 32)
    (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m)
    (pre post : List (Result dB wB)) (r : Result dB wB) (d : Decision dB wB)
    (hs : stream m (hash k) cfg label st (inputsOf label i f (S (viewOf f))) = pre ++ r :: post)
    (first : ∀ q ∈ pre, ∀ d', q.outcome ≠ .complete i d') (ho : r.outcome = .complete i d) :
    ∃ (T₁ : List (Nat × Tape (Body dB wB) (m + 1))) (t : Tape (Body dB wB) (m + 1))
      (T₂ : List (Nat × Tape (Body dB wB) (m + 1))),
      tuplesFrom (m + 1) [] (parsed dB wB m label (inputsOf label i f (S (viewOf f)))) =
        T₁ ++ (i, t) :: T₂ ∧
      T₁.length = pre.length ∧
      decisions pre = runDecide (m := m) (hash k) cfg st T₁ ∧
      (∀ p ∈ T₁, p.1 ≠ i) ∧
      (viewTuples m label i (S (viewOf f))).take pre.length =
        T₁.map (fun p => (p.1, some p.2)) ∧
      ready m label i (S (viewOf f)) (m + 1) 0 = true ∧
      decideRound (m := m) (hash k) cfg (stateAfter st pre) i
        (landed f (chooseEdits m label i (S (viewOf f))).1
          (chooseEdits m label i (S (viewOf f))).2) = (d, r.state) := by
  have tr := stream_trace (m := m) (hash k) cfg label st (inputsOf label i f (S (viewOf f)))
  rw [hs, decisions, List.filterMap_append, ← decisions, List.filterMap_cons] at tr
  simp only [ho] at tr
  rw [← decisions] at tr
  obtain ⟨T₁, ⟨pi, t⟩, T₂, hT, hr, hp⟩ := runDecide_split (hash k) cfg _ _ _ st _ tr.symm
  change pi = i at hp
  subst hp
  have all := windows_decide_before (hash k) cfg label _ [] st _ pre post r hs
  have len : T₁.length = pre.length := by
    rw [← runDecide_length (hash k) cfg st T₁, hr, decisions_length pre all]
  have other : ∀ p ∈ T₁, p.1 ≠ pi := by
    intro p hp e
    have mem : p.1 ∈ (runDecide (m := m) (hash k) cfg st T₁).map (·.1) := by
      rw [runDecide_names]; exact List.mem_map_of_mem hp
    rw [hr] at mem
    obtain ⟨x, hx, hx1⟩ := List.mem_map.mp mem
    obtain ⟨q, hq, hqo⟩ := decisions_mem pre x hx
    rw [hx1, e] at hqo
    exact first q hq _ hqo
  refine ⟨T₁, t, T₂, hT, len, hr.symm, other, ?_, ?_, ?_⟩
  · rw [← tuples_from_view label pi hl lo hi routes f, hT, List.map_append, ← len,
      List.take_left' (by rw [List.length_map])]
    apply List.map_congr_left
    intro p hp
    simp [hide, other p hp]
  · rw [← decision_from_view (hash k) cfg label st pi hl lo hi routes S f]
    have hs' := hs
    unfold stream at hs'
    rw [hs']
    exact appears_mem pi d _ r (List.mem_append_right _ (List.mem_cons_self ..)) ho
  · exact stream_lands label pi hl lo hi routes hash k cfg st S f _ pre post r d hs first ho

/-- **The attempt not delivered.** When `ready` fails for the moves, no window of the stream
decides on the attempt's name `i`; every decided name of the scan is another one, and the names
and tuples of the scan are what the adversary computes from its moves; Bob's decisions on them
also depend on his state. `afterStart` then returns `quiet v` (`no_target_quiet`). -/
theorem no_target {K : Type} (hash : K → RawB dB wB → BitVec (8 * wB)) (k : K)
    (cfg : Config) (label : Bytes) (hl : label.length = 8) (routes : m + 1 ≤ 256)
    (st : State wB) (i : Nat) (lo : 8 ≤ i) (hi : i < 2 ^ 32)
    (S : View dB wB m → List (Move dB wB)) (f : Flight dB wB m)
    (none : ready m label i (S (viewOf f)) (m + 1) 0 = false) :
    decisions (stream m (hash k) cfg label st (inputsOf label i f (S (viewOf f)))) =
      runDecide (m := m) (hash k) cfg st
        (tuplesFrom (m + 1) [] (parsed dB wB m label (inputsOf label i f (S (viewOf f))))) ∧
    (∀ p ∈ tuplesFrom (m + 1) [] (parsed dB wB m label (inputsOf label i f (S (viewOf f)))),
      p.1 ≠ i) ∧
    viewTuples m label i (S (viewOf f)) =
      (tuplesFrom (m + 1) [] (parsed dB wB m label (inputsOf label i f (S (viewOf f))))).map
        (fun p => (p.1, some p.2)) := by
  have tr := stream_trace (m := m) (hash k) cfg label st (inputsOf label i f (S (viewOf f)))
  have app := decision_from_view (hash k) cfg label st i hl lo hi routes S f
  rw [none] at app
  have never := appears_false i _ app
  have other : ∀ p ∈ tuplesFrom (m + 1) [] (parsed dB wB m label
      (inputsOf label i f (S (viewOf f)))), p.1 ≠ i := by
    intro p hp e
    have mem : p.1 ∈ (decisions (stream m (hash k) cfg label st
        (inputsOf label i f (S (viewOf f))))).map (·.1) := by
      rw [tr, runDecide_names]; exact List.mem_map_of_mem hp
    obtain ⟨x, hx, hx1⟩ := List.mem_map.mp mem
    obtain ⟨q, hq, hqo⟩ := decisions_mem _ x hx
    rw [hx1, e] at hqo
    exact never q hq _ hqo
  refine ⟨tr, other, ?_⟩
  rw [← tuples_from_view label i hl lo hi routes f]
  apply List.map_congr_left
  intro p hp
  simp [hide, other p hp]

/-- Without delivery the node of the plan of one attempt after the start is `quiet`. -/
theorem no_target_quiet {e r q : Nat} (label : Bytes) (wire place : Nat)
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent quiet : View dB wB m → Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (v : View dB wB m) (none : ready m label wire (S v) (m + 1) 0 = false) :
    afterStart label wire place S echo next absent quiet v = quiet v := by
  unfold afterStart
  rw [none]
  rfl

/-- Without delivery and with `quiet` fixed to `fun _ => .done`, the plan of one attempt ends
after the start. -/
theorem no_target_done {e r q : Nat} (label : Bytes) (wire place : Nat)
    (S : View dB wB m → List (Move dB wB))
    (echo : View dB wB m → Bool → Option (BitVec (8 * wB)) → Option (BitVec (8 * wB)))
    (next : View dB wB m → Bool → Option (BitVec (8 * wB)) →
      Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e r q)
    (absent : View dB wB m → Veil.VPlan (8 * dB) (8 * wB) (8 * wB) (8 * wB) m e (r + 1) q)
    (v : View dB wB m) (none : ready m label wire (S v) (m + 1) 0 = false) :
    afterStart label wire place S echo next absent (fun _ => .done) v = .done :=
  no_target_quiet label wire place S echo next absent _ v none

end Main

/-! ## Examples -/

section Examples

open Retry.Stray (mid code_outcome)

/-- The device's stream for the small examples: the attempt 8 at the place 0 in flight, `pads8`,
no limit, strict counting. -/
def run (moves : List (Move 1 1)) : List (Result 1 1) :=
  stream 1 zeroHash ⟨none, true⟩ lab ⟨numbered 8 pads8, 0⟩ (inputsOf lab 8 toy moves)

/-- What the adversary computes from its moves: each decided name, and whether the tuple is a
non-target one it knows. -/
def seen (moves : List (Move 1 1)) : List (Nat × Bool) :=
  (viewTuples 1 lab 8 moves).map fun p => (p.1, p.2.isSome)

/-- The honest frame of route 0, the honest frame of route 1. -/
def h0 : List (Move 1 1) := (honestMoves 2 0).take 1
def h1 : List (Move 1 1) := (honestMoves 2 0).drop 1

-- 9 → 9 → 8: the second set of 9 finds no mask; the frames of 9 after the first window stay.
example : (run (mid 9 ++ mid 9 ++ honestMoves 2 0)).map code = [(9, 3), (9, 2), (8, 4)] := by
  decide
example : seen (mid 9 ++ mid 9 ++ honestMoves 2 0) = [(9, true), (9, true), (8, false)] := by
  decide
-- 32 → 9 → 8 and 9 → 32 → 8.
example : (run (mid 32 ++ mid 9 ++ honestMoves 2 0)).map code = [(32, 2), (9, 3), (8, 4)] := by
  decide
example : (run (mid 9 ++ mid 32 ++ honestMoves 2 0)).map code = [(9, 3), (32, 2), (8, 4)] := by
  decide
example : seen (mid 32 ++ mid 9 ++ honestMoves 2 0) = [(32, true), (9, true), (8, false)] := by
  decide

/-- Partial sets of 8 and 9 kept while the window of 32 decides. -/
def crowded : List (Move 1 1) := h0 ++ (mid 9).take 1 ++ mid 32 ++ (mid 9).drop 1 ++ h1

example : (run crowded).map code = [(32, 2), (9, 3), (8, 4)] := by decide
example : (run crowded).map (·.used) = [4, 1, 1] := by decide
example : seen crowded = [(32, true), (9, true), (8, false)] := by decide

/-- Two frames of route 0 of the attempt on both sides of a window: the first one, honest,
counts; an own frame of 8 with another tag share after the window is ignored. -/
def twoCopies : List (Move 1 1) :=
  h0 ++ mid 9 ++ [.own (0, encodeEnvelope 1 1 lab ⟨8, 0, (0, 1)⟩)] ++ h1
/-- The same frames with the own copy first: it counts, and the tag fails. -/
def twoCopiesBad : List (Move 1 1) :=
  [.own (0, encodeEnvelope 1 1 lab ⟨8, 0, (0, 1)⟩)] ++ mid 9 ++ honestMoves 2 0

example : (run twoCopies).map code = [(9, 3), (8, 4)] := by decide
example : (run twoCopiesBad).map code = [(9, 3), (8, 3)] := by decide
example : seen twoCopies = seen twoCopiesBad := by decide

-- The attempt not delivered: one window of 9, then no decision; `ready` fails.
example : (run (mid 9 ++ h0)).map code = [(9, 3), (0, 0)] := by decide
example : ready 1 lab 8 (mid 9 ++ h0) 2 0 = false := by decide
example : seen (mid 9 ++ h0) = [(9, true)] := by decide

-- An own set accepted before the decision on the attempt: the mask of 10 is zero and the zero
-- shares pass; the device goes on to decide on 8.
example : (run (mid 10 ++ honestMoves 2 0)).map code = [(10, 4), (8, 4)] := by decide
example : (run (mid 10 ++ mid 9 ++ honestMoves 2 0)).map code = [(10, 4), (9, 3), (8, 4)] := by
  decide

/-- **9 → 9 → 8 through `before_target`.** The two windows of 9 before the decision on 8 are the
first two entries of the scan, both of the name 9, and what the adversary computes from its moves
gives both tuples. -/
theorem repeat_before_target :
    ∃ (T₁ : List (Nat × Tape (Body 1 1) 2)),
      T₁.map (·.1) = [9, 9] ∧
      (viewTuples 1 lab 8 (mid 9 ++ mid 9 ++ honestMoves 2 0)).take 2 =
        T₁.map (fun p => (p.1, some p.2)) := by
  have hc : (run (mid 9 ++ mid 9 ++ honestMoves 2 0)).map code = [(9, 3), (9, 2), (8, 4)] := by
    decide
  obtain ⟨r1, r2, r3, hs, c1, c2, c3⟩ : ∃ r1 r2 r3, run (mid 9 ++ mid 9 ++ honestMoves 2 0) =
      [r1, r2, r3] ∧ code r1 = (9, 3) ∧ code r2 = (9, 2) ∧ code r3 = (8, 4) := by
    generalize run (mid 9 ++ mid 9 ++ honestMoves 2 0) = xs at hc
    rcases xs with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, rest⟩⟩⟩⟩ <;> simp at hc
    exact ⟨r1, r2, r3, rfl, hc.1, hc.2.1, hc.2.2⟩
  obtain ⟨d3, h3⟩ := (code_outcome r3 8).2.2 c3
  have o1 := (code_outcome r1 9).2.1 c1
  have o2 := (code_outcome r2 9).1 c2
  obtain ⟨T₁, _, _, _, len, dec, _, view, _⟩ := before_target (fun _ : Unit => zeroHash) ()
    ⟨none, true⟩ lab rfl (by decide) ⟨numbered 8 pads8, 0⟩ 8 (by decide) (by decide)
    (fun _ => mid 9 ++ mid 9 ++ honestMoves 2 0) toy [r1, r2] [] r3 d3 hs
    (by
      intro q hq d' e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [o1] at e; cases e
      · rw [o2] at e; cases e)
    h3
  refine ⟨T₁, ?_, view⟩
  have names := congrArg (List.map (·.1)) dec
  rw [runDecide_names, decisions_complete r1 _ 9 _ o1, decisions_complete r2 _ 9 _ o2] at names
  exact names.symm

end Examples

end Trace
end Retry
