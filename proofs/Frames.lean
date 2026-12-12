import Veil
import PilotWire

set_option autoImplicit false

/-!
# Frames of the `IC-PILOT-3` profile and the steps of the game (stage M27)

The game `Veil.veilX` delivers an attempt to the receiver in one step `land` and specifies the
adversary's interference by an edit of each route. The device receives separate frames: each
has the open name of the attempt and a route number; frames arrive in any order, with repeats
and interleaved with frames of other attempts. Here it is recorded what of this is reduced to
steps of the game by a theorem.

* `receive_accepts`, `receive_material` — the device's step over a full set of frames
  (`Pilot.receiveVeiled`: add the value shares, add the tag shares, check the tag with its own
  mask) gives the same answer as the step `land` of the game (`Veil.vAcc`), and if the attempt
  is accepted, the fields of the same key (`Veil.vTheir`). Conditions: Bob has the mask; the
  frames that arrived are the packets of the attempt after the edits. The answer also coincides
  for a rejected attempt; nothing is stated about the key for it or about Bob without the mask.
* `deliver_setAll` — any set of arrived frames is expressed by "replace entirely" edits. Which
  values the adversary is able to name is not asserted by this: that is a restriction of the
  game (the value on an unread route it names itself, without knowing the packet).
* `receive_by_sums` — the device's step depends only on the sum of the value shares and the sum
  of the tag shares. `combine_swap`, `combine_under` — the sum does not change under swapping two
  adjacent packets of the tuple: the first two and, under a common beginning, any adjacent ones.
  For an arbitrary permutation of the packets between routes there is no separate theorem.
* `firstOn`, `firstOn_head`, `firstOn_skip`, `firstOn_mid`, `firstOn_dup`, `firstOn_swap`,
  `firstOn_perm` — the assembly rule "under each name and route the first frame that arrived is
  taken". The first frame occupies its place whatever arrives later (`firstOn_head`), so for two
  frames with different content at the same place the order matters. A frame at another place
  does not change the result whenever it arrives; a repeat at an occupied place does not change
  it; any permutation of frames that stand at pairwise different places (`Apart`) does not
  change it.
* `gather`, `gather_perm`, `gather_skip`, `gather_dup`, `gather_whole` — the assembled tuple of
  an attempt: under each route the first frame that arrived, and as long as at least one is
  missing, there is no tuple. Any permutation of frames at pairwise different places gives the
  same assembled tuple; a frame of another attempt and a repeat at an occupied place do not
  change it; a tuple that arrived whole and in route order is assembled into itself, whatever
  arrives afterwards.

How to read this together, and what is missing for it. `gather` gives one tuple of frame
contents; `receive_accepts` takes two tuples, the value shares and the tag shares. The gluing
between them is not stated as a theorem: that the content of a frame is a pair (value share, tag
share), that the tuple is assembled for the routes `0 … m`, and which place of the game's pool
the open name of the attempt stands for. This is the frame layout from `pilot/SPEC.md`; it has
been checked against Lean only with reference bytes. `Landing.lean` states the first two for the
executable receiver of `Receiver.lean` and an adversary at the level of envelopes; `Attempt.lean`
relates the name to the place through the dictionary of `Devices.lean`, for the first attempts
of a session. Under this gluing: if the assembled tuple equals the packets of the attempt after
the edits, the device's step over it gives the answer that the step `land` computes. That the assembled tuple is exactly such is not asserted by a theorem: it is a
description of what the adversary did (`deliver_setAll` says only that edits exist for any
tuple).

What is not here. That the Python bench program executes exactly the rule `firstOn` is checked
by the scenarios of `pilot/test_link.py` and by the comparison with the executable reference
receiver of `Receiver.lean`, which is proved to execute it; not by a theorem about Python. An incomplete tuple is not a step of the
game: in the game an attempt is delivered whole or not delivered. The storage time of an
incomplete tuple and the eviction of tuples from the receiver's memory are not part of the rule:
after an incomplete tuple is discarded, the next frames of the same name start the tuple anew,
and this is a separate input of the step. A frame carried over from one attempt to another by
changing the open name on a route that the adversary did not read is not expressible by the
edits of the game (see `Veil.lean`, "What is not here"). Time is not modeled in the game.
-/

namespace Retry
namespace Frames

open WC (Tape tag)
open AuthRound
open Multipath (combine)
open Retry.Pilot (Raw Material derive receive receiveVeiled)
open Retry.Veil

/-! ## The device's step and the game's step -/

section Receive

variable {K : Type} {d v c w m : Nat}

/-- Bob's device step depends only on the sum of the value shares and the sum of the tag
shares. -/
theorem receive_by_sums (hash : Raw d v c w → BitVec w) (pad : BitVec w)
    (s1 s2 : Tape (Raw d v c w) (m+1)) (t1 t2 : Tape (BitVec w) (m+1))
    (hs : combine s1 = combine s2) (ht : combine t1 = combine t2) :
    receiveVeiled hash pad s1 t1 = receiveVeiled hash pad s2 t2 := by
  show (if tag hash pad (combine s1) = combine t1 then some (derive (combine s1)) else none) =
    (if tag hash pad (combine s2) = combine t2 then some (derive (combine s2)) else none)
  rw [hs, ht]

/-- The answer of Bob's device to a full set of frames is Bob's answer in the game `Veil.veilX`.
The frames that arrived are the key packets and the tag shares of the closed attempt `f` after
the edits; Bob has the mask. -/
theorem receive_accepts (hash : K → Raw d v c w → BitVec w) (k : K) (b : BitVec w)
    (f : VFlight (((d + v) + c) + (w + w)) w m)
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1)) (tagEdits : Tape (Edit w) (m+1)) :
    (receiveVeiled (hash k) b (AuthRound.deliver edits f.packets)
        (AuthRound.deliver tagEdits f.tags)).isSome =
      vAcc hash k (some b) f edits tagEdits := by
  show (if tag (hash k) b (combine (AuthRound.deliver edits f.packets)) =
        combine (AuthRound.deliver tagEdits f.tags) then
      some (derive (combine (AuthRound.deliver edits f.packets))) else none).isSome =
    decide (tag (hash k) b (combine (AuthRound.deliver edits f.packets)) =
      combine (AuthRound.deliver tagEdits f.tags))
  by_cases e : tag (hash k) b (combine (AuthRound.deliver edits f.packets)) =
      combine (AuthRound.deliver tagEdits f.tags)
  · rw [ite_eq_left e, decide_eq_true e]
    rfl
  · rw [ite_eq_right e, decide_eq_false e]
    rfl

/-- If Bob accepted the attempt, the device issues the fields of the key that stands on Bob's
side in the game (`Veil.vTheir`): the piece, the confirmation string and two new masks. -/
theorem receive_material (hash : K → Raw d v c w → BitVec w) (k : K) (b : BitVec w)
    (f : VFlight (((d + v) + c) + (w + w)) w m)
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1)) (tagEdits : Tape (Edit w) (m+1))
    (acc : vAcc hash k (some b) f edits tagEdits = true) :
    receiveVeiled (hash k) b (AuthRound.deliver edits f.packets)
        (AuthRound.deliver tagEdits f.tags) =
      some (derive (vTheir hash k (some b) f edits tagEdits)) := by
  have e : tag (hash k) b (combine (AuthRound.deliver edits f.packets)) =
      combine (AuthRound.deliver tagEdits f.tags) := of_decide_eq_true acc
  show (if tag (hash k) b (combine (AuthRound.deliver edits f.packets)) =
        combine (AuthRound.deliver tagEdits f.tags) then
      some (derive (combine (AuthRound.deliver edits f.packets))) else none) =
    some (derive (if vAcc hash k (some b) f edits tagEdits = true then
      combine (AuthRound.deliver edits f.packets) else combine f.packets))
  rw [ite_eq_left e, acc]
  rfl

end Receive

/-! ## Edits and permutations -/

section Edits

variable {L : Nat}

/-- The set of edits "replace the packet of each route by the given value". -/
def setAll : {n : Nat} → Tape (BitVec L) n → Tape (Edit L) n
  | _, .nil => .nil
  | _, .cons x xs => .cons (.overwrite x) (setAll xs)

/-- Any set of arrived values is obtained by "replace entirely" edits. -/
theorem deliver_setAll : ∀ {n : Nat} (xs P : Tape (BitVec L) n),
    AuthRound.deliver (setAll xs) P = xs
  | _, .nil, .nil => rfl
  | _, .cons x xs, .cons _ P => by
    show Tape.cons x (AuthRound.deliver (setAll xs) P) = Tape.cons x xs
    rw [deliver_setAll xs P]

/-- The sum does not change when the first two packets are swapped. -/
theorem combine_swap {n : Nat} (a b : BitVec L) (rest : Tape (BitVec L) n) :
    combine (.cons a (.cons b rest)) = combine (.cons b (.cons a rest)) := by
  show a ^^^ (b ^^^ combine rest) = b ^^^ (a ^^^ combine rest)
  ac_rfl

/-- Equal sums remain equal if the same packet is put in front of the tuples. -/
theorem combine_under {n : Nat} (x : BitVec L) (P Q : Tape (BitVec L) n)
    (h : combine P = combine Q) : combine (.cons x P) = combine (.cons x Q) := by
  show x ^^^ combine P = x ^^^ combine Q
  rw [h]

end Edits

/-! ## Assembling a tuple from separate frames -/

section Assemble

/-- A route frame at the receiver's input: the open name of the attempt, the route number, the
content. -/
structure Frame (X : Type) where
  name : Nat
  route : Nat
  body : X

variable {X : Type}

/-- The assembly rule: the content of the first frame of attempt `i` on route `j` that arrived. -/
def firstOn (i j : Nat) : List (Frame X) → Option X
  | [] => none
  | f :: fs => if f.name = i ∧ f.route = j then some f.body else firstOn i j fs

/-- A frame of another attempt or another route does not affect the result. -/
theorem firstOn_skip (i j : Nat) (f : Frame X) (fs : List (Frame X))
    (other : ¬(f.name = i ∧ f.route = j)) : firstOn i j (f :: fs) = firstOn i j fs := by
  show (if f.name = i ∧ f.route = j then some f.body else firstOn i j fs) = _
  rw [ite_eq_right other]

/-- A repeated frame at an already occupied place changes nothing. -/
theorem firstOn_dup (i j : Nat) : ∀ (pre : List (Frame X)) (f : Frame X)
    (post : List (Frame X)), firstOn i j pre ≠ none →
    firstOn i j (pre ++ f :: post) = firstOn i j (pre ++ post)
  | [], _, _, h => absurd rfl h
  | g :: pre, f, post, h => by
    show (if g.name = i ∧ g.route = j then some g.body
        else firstOn i j (pre ++ f :: post)) =
      (if g.name = i ∧ g.route = j then some g.body else firstOn i j (pre ++ post))
    by_cases e : g.name = i ∧ g.route = j
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e]
      have h' : firstOn i j pre ≠ none := by
        intro hn
        apply h
        show (if g.name = i ∧ g.route = j then some g.body else firstOn i j pre) = none
        rw [ite_eq_right e]
        exact hn
      exact firstOn_dup i j pre f post h'

/-- Two adjacent frames at different places can be swapped: the order of arrival of frames of
different routes and different attempts does not matter. -/
theorem firstOn_swap (i j : Nat) (f g : Frame X) (fs : List (Frame X))
    (apart : ¬(f.name = g.name ∧ f.route = g.route)) :
    firstOn i j (f :: g :: fs) = firstOn i j (g :: f :: fs) := by
  show (if f.name = i ∧ f.route = j then some f.body
      else if g.name = i ∧ g.route = j then some g.body else firstOn i j fs) =
    (if g.name = i ∧ g.route = j then some g.body
      else if f.name = i ∧ f.route = j then some f.body else firstOn i j fs)
  by_cases ef : f.name = i ∧ f.route = j
  · have eg : ¬(g.name = i ∧ g.route = j) := fun hg =>
      apart ⟨ef.1.trans hg.1.symm, ef.2.trans hg.2.symm⟩
    rw [ite_eq_left ef, ite_eq_right eg, ite_eq_left ef]
  · rw [ite_eq_right ef]
    by_cases eg : g.name = i ∧ g.route = j
    · rw [ite_eq_left eg, ite_eq_left eg]
    · rw [ite_eq_right eg, ite_eq_right eg, ite_eq_right ef]

/-- The first frame that arrived occupies its place whatever arrives later. -/
theorem firstOn_head (f : Frame X) (fs : List (Frame X)) :
    firstOn f.name f.route (f :: fs) = some f.body := by
  show (if f.name = f.name ∧ f.route = f.route then some f.body
    else firstOn f.name f.route fs) = some f.body
  rw [ite_eq_left ⟨rfl, rfl⟩]

/-- A frame at another place does not change the result whenever it arrives. -/
theorem firstOn_mid (i j : Nat) (f : Frame X) (post : List (Frame X))
    (other : ¬(f.name = i ∧ f.route = j)) : ∀ pre : List (Frame X),
    firstOn i j (pre ++ f :: post) = firstOn i j (pre ++ post)
  | [] => firstOn_skip i j f post other
  | g :: pre => by
    show (if g.name = i ∧ g.route = j then some g.body
        else firstOn i j (pre ++ f :: post)) =
      (if g.name = i ∧ g.route = j then some g.body else firstOn i j (pre ++ post))
    rw [firstOn_mid i j f post other pre]

/-- Two frames are at different places: they have different attempt names or different routes. -/
def Apart (f g : Frame X) : Prop := ¬(f.name = g.name ∧ f.route = g.route)

/-- The relation "at different places" is symmetric. -/
theorem apart_symm {f g : Frame X} (h : Apart f g) : Apart g f :=
  fun e => h ⟨e.1.symm, e.2.symm⟩

/-- The order of arrival does not matter for frames at pairwise different places: any permutation
of such a list gives the same content under each name and route. The condition is needed: of two
frames at the same place the first is taken. -/
theorem firstOn_perm (i j : Nat) {l1 l2 : List (Frame X)} (p : l1.Perm l2)
    (distinct : l1.Pairwise Apart) : firstOn i j l1 = firstOn i j l2 := by
  induction p with
  | nil => rfl
  | cons f _ ih =>
    have d := List.pairwise_cons.mp distinct
    show (if f.name = i ∧ f.route = j then some f.body else firstOn i j _) =
      (if f.name = i ∧ f.route = j then some f.body else firstOn i j _)
    rw [ih d.2]
  | swap f g l =>
    have d := List.pairwise_cons.mp distinct
    exact firstOn_swap i j g f l (d.1 f (List.Mem.head _))
  | trans p1 _ ih1 ih2 =>
    exact (ih1 distinct).trans
      (ih2 ((List.Perm.pairwise_iff (fun h => apart_symm h) p1).mp distinct))

/-- Prepend the content of a route to the assembled remainder of the tuple; if something is
missing, there is no tuple. -/
def pairUp {n : Nat} : Option X → Option (Tape X n) → Option (Tape X (n+1))
  | some x, some xs => some (.cons x xs)
  | _, _ => none

/-- The assembled tuple of attempt `i`: under each of the `n` routes, starting from `j`, the
first frame that arrived. If at least under one route there is no frame yet, there is no
tuple. -/
def gather (i : Nat) : (n : Nat) → Nat → List (Frame X) → Option (Tape X n)
  | 0, _, _ => some .nil
  | n+1, j, fs => pairUp (firstOn i j fs) (gather i n (j+1) fs)

/-- The assembled tuple depends on the arrived frames only through `firstOn` on its own
routes. -/
theorem gather_congr (i : Nat) (fs gs : List (Frame X)) :
    ∀ (n j : Nat), (∀ t, j ≤ t → firstOn i t fs = firstOn i t gs) →
      gather i n j fs = gather i n j gs
  | 0, _, _ => rfl
  | n+1, j, same => by
    show pairUp (firstOn i j fs) (gather i n (j+1) fs) =
      pairUp (firstOn i j gs) (gather i n (j+1) gs)
    rw [same j (Nat.le_refl j),
      gather_congr i fs gs n (j+1) (fun t ht => same t (Nat.le_of_succ_le ht))]

/-- Assembling a tuple in parts in any order: if the arrived frames stand at pairwise different
places, any permutation of them gives the same assembled tuple. -/
theorem gather_perm (i n j : Nat) {l1 l2 : List (Frame X)} (p : l1.Perm l2)
    (distinct : l1.Pairwise Apart) : gather i n j l1 = gather i n j l2 :=
  gather_congr i l1 l2 n j (fun t _ => firstOn_perm i t p distinct)

/-- A frame of another attempt does not change the assembled tuple whenever it arrives. -/
theorem gather_skip (i : Nat) (pre : List (Frame X)) (f : Frame X) (post : List (Frame X))
    (other : f.name ≠ i) (n j : Nat) :
    gather i n j (pre ++ f :: post) = gather i n j (pre ++ post) :=
  gather_congr i _ _ n j (fun t _ => firstOn_mid i t f post (fun h => other h.1) pre)

/-- A repeated frame at an already occupied place does not change the assembled tuple. -/
theorem gather_dup (i : Nat) (pre : List (Frame X)) (f : Frame X) (post : List (Frame X))
    (taken : firstOn f.name f.route pre ≠ none) (n j : Nat) :
    gather i n j (pre ++ f :: post) = gather i n j (pre ++ post) :=
  gather_congr i _ _ n j (fun t _ => by
    by_cases e : f.name = i ∧ f.route = t
    · have tk : firstOn i t pre ≠ none := by
        rw [← e.1, ← e.2]
        exact taken
      exact firstOn_dup i t pre f post tk
    · exact firstOn_mid i t f post e pre)

/-- The frames of the tuple of attempt `i` in route order, starting from `j`. -/
def framesOf (i : Nat) : {n : Nat} → Nat → Tape X n → List (Frame X)
  | _, _, .nil => []
  | _, j, .cons x xs => ⟨i, j, x⟩ :: framesOf i (j+1) xs

/-- A tuple that arrived whole and in route order is assembled into itself, whatever arrives
after it. -/
theorem gather_whole (i : Nat) : ∀ {n : Nat} (j : Nat) (xs : Tape X n) (rest : List (Frame X)),
    gather i n j (framesOf i j xs ++ rest) = some xs
  | _, _, .nil, _ => rfl
  | _, j, .cons x xs, rest => by
    rename_i n
    have skip : gather i n (j+1) (⟨i, j, x⟩ :: (framesOf i (j+1) xs ++ rest)) =
        gather i n (j+1) (framesOf i (j+1) xs ++ rest) :=
      gather_congr i _ _ n (j+1) (fun t ht =>
        firstOn_skip i t ⟨i, j, x⟩ _ (fun h => by
          have h2 : j = t := h.2
          omega))
    show pairUp (firstOn i j (⟨i, j, x⟩ :: (framesOf i (j+1) xs ++ rest)))
        (gather i n (j+1) (⟨i, j, x⟩ :: (framesOf i (j+1) xs ++ rest))) = some (.cons x xs)
    rw [skip, gather_whole i (j+1) xs rest]
    show pairUp (if i = i ∧ j = j then some x else firstOn i j (framesOf i (j+1) xs ++ rest))
      (some xs) = some (.cons x xs)
    rw [ite_eq_left ⟨rfl, rfl⟩]
    rfl

end Assemble

end Frames
end Retry
