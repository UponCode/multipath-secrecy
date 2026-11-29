import Fidelity

set_option autoImplicit false

/-!
# Deferred delivery of an attempt

In all games of the project from `Retry.lean` on, an attempt is atomic: Bob checks it
immediately after Alice's sending, before any other step. Here the attempt step is split into
sending (`emit`) and delivery (`deliver`), between which any other steps may occur. The
assumption of atomicity is lifted only for delay, loss and reordering of whole attempts, and
only for a tree that receives no observations of the attempt before its delivery.

The experiment is written as a tree `DExp` of steps of three kinds.

* `emit i`: Alice sends an attempt under the mask number `i`: it consumes her mask, chooses the
  round key and the split masks. The attempt is "in flight" (`Flight`). If Alice has no mask
  under this number, the step does nothing. The continuation is not told whether the sending
  took place.
* `deliver i`: the attempt under the mask number `i` is brought to Bob: the adversary reads
  channels, edits the packets and the tag, Bob checks with his mask and consumes it, and it is
  decided whether Alice receives the confirmation. If the attempt under this number is in
  flight, it is the one delivered; if not, the attempt is sent and delivered at the same
  moment, like the step `round` in `Retry.lean`; if Alice has no mask either, the experiment
  goes along the `idle` branch.
* `solo i`: an adversary's own sending to Bob under the mask number `i`, as in `Retry.lean`.

The real game (`flyX`) chooses the randomness of an attempt at sending and keeps it until
delivery. The settled tree (`settle`) is the same tree without the sending steps: every
delivery in it is an atomic attempt `Retry.Exp.round`.

What is proved.

* `defer_exact`: for any hash key and any pool of masks, the count of the real game equals the
  count of the atomic game of the settled tree, multiplied by the number of variants of the
  early sendings. The hash function is arbitrary. The equality is exact: if the tree receives
  no observations of the attempt before delivery (the step `emit` gives none), the count does
  not change from the attempt being sent earlier than it is delivered. This gives no new
  security: the earlier bounds are carried over to the new schedules. `flySum_exact` is the
  same for a uniform hash key and pool.
* `defer_upper`, `defer_lower`: the bounds `Retry.retry_upper` and `Retry.retry_lower` for an
  experiment with deferred delivery, with the same slack.
* `defer_forgery`, `defer_secret`, `defer_false_issue`: the bounds of authenticity, of data
  secrecy and of the actual false issue of a key from `Resume.lean` and `Fidelity.lean` for an
  experiment with deferred delivery whose settled tree is a game of a strategy from
  `Resume.lean` (deferred confirmation, restarts between deliveries). A restart between the
  sending and the delivery of an attempt and an answer before delivery are described with
  reservations below.
* `demoLate_counts`, `demoBurn_counts`, `demoLost_counts`, `demoNoMask_counts`: examples.

Which device schedules are now described (in the settled tree each corresponds to an atomic
experiment from `Retry.lean`).

* An attempt is delayed and brought to Bob after any other steps: other attempts (sent earlier
  or later, delivered in any order), the adversary's own sendings, steps with data.
* An attempt is not delivered at all: Alice's mask is consumed, and Bob's mask stays with him
  (`demoLost_counts`). The adversary in this model never sees the packets and the tag of such
  an attempt.
* The adversary brings Bob its own sending under the mask of an attempt that is in flight: Bob
  consumes the mask, and the real attempt is then rejected (`demoBurn_counts`). In the settled
  tree this is an own sending before the attempt.

Assumptions and what the types fix.

* Before the delivery of an attempt the tree receives no observations of it: the step `emit`
  has neither the packets read nor the tag. The adversary in this model cannot choose its
  actions between the sending and the delivery by what it saw of the attempt in flight. This
  assumption is essential: without it the equality `defer_exact` is not proved. At delivery
  the attack receives both the packets read and the tag, as in `Retry.lean`.
* The tree `DExp` expresses delay, loss and reordering of deliveries of whole attempts, chosen
  without relying on the content of the attempt in flight. Not expressed: moving the packets of
  one attempt into the delivery of another; observing an attempt that is never delivered; an
  answer to Alice before Bob's check; a restart of Alice between the sending and the delivery
  (the last two are discussed below).
* The attack at delivery edits only the packets of this attempt: by a shift by a chosen
  difference or by a replacement with a chosen value. The adversary in this model cannot move
  into a delivery a packet of another attempt, one that is in flight or has already been
  delivered.
* The channels that the adversary reads in an attempt are named at delivery (`Attack.taps`),
  not at sending. This only widens its choice.
* Delivery is one step: Bob checks the attempt when he has all the packets and the tag. The
  arrival of the packets one by one is not distinguished by the model; a device must collect
  them and check the full set.
* Repeated delivery of the same attempt is not expressed: a second `deliver` step under the
  same number goes along the `idle` branch. A real Bob on a repeat no longer has the mask and
  rejects without checking.
* The confirmation to Alice is decided at delivery (the rule `ack`), as in `Retry.lean`. In the
  settled game from `Resume.lean` Alice's ledger waits for the answer to an attempt only from
  its delivery: an answer brought earlier, including to an attempt that is never delivered,
  has no effect there. A real Alice waits for the answer from the moment of sending, and a
  guessed string would make her issue the key of an attempt that Bob did not receive. There is
  no such issue in the model, and the bounds do not cover it.
* A restart of Alice is not a node of `DExp`, and the position of `emit` relative to a restart
  is not fixed by the tree. The ledger of the settled game records the wait for an attempt at
  delivery, so `flyX` always describes an Alice who waits for the answer as if she sent the
  attempt after all the restarts before delivery. A real device restarted between the sending
  and the delivery will not accept the answer to this attempt. It corresponds to a strategy in
  which the answer to this attempt is not brought; the bounds for it are the same, but the
  correspondence between the device and such a strategy is not stated as a theorem.
* The mask number under which Bob checks the attempt is the same under which Alice sent it. The
  adversary in this model cannot replace the number in the open part of the attempt.
* The rest is as in `Retry.lean`: at most `m` channels of `m + 1` are read, a packet is
  shifted or replaced only as a whole, the tree receives neither the masks nor the hash key.

What is not here: an adversary that chooses intermediate actions by observing an attempt in
flight. An argument why the transfer of the bounds to it is to be expected is not proved here:
from `m` packets of `m + 1` the key of the attempt is not recovered, and the tag is covered by
a mask that the adversary does not have. But what is seen in flight is the same that the
adversary will see at delivery, only earlier, and with a free order of steps this changes the
game. The transfer of the bounds requires a separate proof.
-/

namespace Retry
namespace Defer

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open KeyGrowth (View roundSize outOf padOf)
open Confirm.Loss (modifyAt modifyAt_append modifyAt_ge modifyAt_length split_at cellsSum
  cellsSize)
open Retry.Data
open Retry.Resume
open Retry.Fidelity

/-- An attempt in flight: Alice's mask with which the tag is computed, the round key and the
split masks. These values are unknown to the adversary. -/
structure Flight (g w m : Nat) where
  pad : BitVec w
  key : BitVec (g + (w + w))
  masks : Tape (BitVec (g + (w + w))) m

/-- The attempts in flight by mask numbers; at most one under each number. -/
abbrev Flights (g w m : Nat) : Type := Nat → Option (Flight g w m)

/-- A table in which the value under the number `i` is replaced by `x`. -/
def upd {α : Type} (f : Nat → Option α) (i : Nat) (x : Option α) : Nat → Option α :=
  fun n => if n = i then x else f n

/-- Alice takes her mask from the cell for sending; Bob's mask stays. -/
def takeA {w : Nat} (cell : MCell w) : Option (BitVec w) × MCell w := (cell.1, (none, cell.2))

/-- Bob takes his mask from the cell at delivery of an attempt that was in flight; after the
delivery the cell is empty. -/
def takeFly {w : Nat} (cell : MCell w) : Option (BitVec w) × MCell w := (cell.2, (none, none))

/-- An experiment with deferred delivery: at most `e` early sendings and at most `r` deliveries
and the adversary's own sendings on every path. The step `emit` is the sending of an attempt under
the mask number `i`; the continuation receives no observations of it. The step `deliver` is the
delivery to Bob of the attempt under the mask number `i`: the attack, the rule `ack` and the
continuation are the same as in the step `Retry.Exp.round`; the `idle` branch is for the case
when there is nothing to deliver and Alice has no mask. The step `solo` is an adversary's own
sending. A leaf is a verdict. The continuation of the step `emit` is not told whether the sending
took place. A delivery without an attempt in flight is an atomic attempt: the step `emit i`
immediately before `deliver i` gives the same settled tree. -/
inductive DExp (g w m : Nat) : Nat → Nat → Type where
  | leaf {e r : Nat} (verdict : Bool) : DExp g w m e r
  | emit {e r : Nat} (i : Nat) (next : DExp g w m e r) : DExp g w m (e+1) r
  | deliver {e r : Nat} (i : Nat) (attack : Attack (g + (w + w)) m w)
      (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
      (next : View (g + (w + w)) m w → BitVec g → BitVec g → DExp g w m e r)
      (idle : DExp g w m e r) : DExp g w m e (r+1)
  | solo {e r : Nat} (i : Nat) (key : BitVec (g + (w + w))) (tg : BitVec w) (caught : Bool)
      (next : DExp g w m e r) : DExp g w m e (r+1)

/-- The settled tree: the sending steps are removed, every delivery became an atomic
attempt. -/
def settle {g w m : Nat} : {e r : Nat} → DExp g w m e r → Exp g w m r
  | _, _, .leaf b => .leaf b
  | _, _, .emit _ next => settle next
  | _, _, .deliver i attack ack next idle =>
    .round i attack ack (fun v a b => settle (next v a b)) (settle idle)
  | _, _, .solo i key tg caught next => .solo i key tg caught (settle next)

/-- The sum over the key and the split masks of one attempt. -/
def fsum (L m : Nat) (F : BitVec L → Tape (BitVec L) m → Nat) : Nat :=
  mass (words L) fun key => mass (tapes (words L) m) fun masks => F key masks

section Counters

variable {K : Type} {g w m : Nat}

/-- Sending from the cell from which Alice's mask is taken. If the mask is there, all variants
of the key and of the split masks are summed; if not, the count is `skip`. -/
def tryEmit (cont : BitVec w → List (MCell w) → BitVec (g + (w + w)) →
      Tape (BitVec (g + (w + w))) m → Nat) (skip : Nat) :
    Option (BitVec w) → List (MCell w) → Nat
  | some a, rest => fsum (g + (w + w)) m (fun key masks => cont a rest key masks)
  | none, _ => skip

/-- Delivery: the count `flown` for an attempt that is in flight, or the count `atomic` if
nothing is in flight under this number. -/
def flyStep (flown : Flight g w m → Nat) (atomic : Nat) : Option (Flight g w m) → Nat
  | some f => flown f
  | none => atomic

/-- The real game with deferred delivery. The number of variants of Alice's private randomness
in all attempts for which the experiment ends with the verdict "yes"; the hash key, the pool of
masks and the attempts in flight are given. The randomness of an attempt is chosen at sending
and kept in `fl` until delivery. At delivery of an attempt from flight Bob takes his mask from
the pool as it is at that moment: if it is no longer there, he rejects. A delivery under a
number under which nothing is in flight is an atomic attempt from `Retry.lean`, and if Alice
has no mask either, it is the `idle` branch. Steps without a choice of randomness multiply the
count by the number of variants of one attempt, a leaf by the number of variants of the
remaining steps, so that all paths have the same number of variants: `roundSize^(e + r)`. -/
def flyX (hash : K → BitVec (g + (w + w)) → BitVec w) :
    {e r : Nat} → DExp g w m e r → K → List (MCell w) → Flights g w m → Nat
  | e, r, .leaf b, _, _, _ => (if b then 1 else 0) * (roundSize (g + (w + w)) m)^(e + r)
  | _, _, .emit i next, k, pool, fl =>
    tryEmit (fun a rest key masks => flyX hash next k rest (upd fl i (some ⟨a, key, masks⟩)))
      (roundSize (g + (w + w)) m * flyX hash next k pool fl)
      (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2
  | _, _, .deliver i attack ack next idle, k, pool, fl =>
    flyStep (fun f => roundSize (g + (w + w)) m *
        afterR ack (fun v a b ps => flyX hash (next v a b) k ps (upd fl i none))
          (modifyAt takeFly none i pool).2
          (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
          (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
      (tryRound (afterR ack (fun v a b ps => flyX hash (next v a b) k ps fl))
        (fun rest => roundSize (g + (w + w)) m * flyX hash idle k rest fl) hash attack k
        (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
      (fl i)
  | e, r+1, .solo i key tg caught next, k, pool, fl =>
    trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)))
      (fun rest => roundSize (g + (w + w)) m * flyX hash next k rest fl) (hash k) key tg
      (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2

end Counters

/-! ## Auxiliary lemmas -/

section Lists

variable {α β : Type}

/-- Under the replaced number stands the new value. -/
theorem upd_same (f : Nat → Option α) (i : Nat) (x : Option α) : upd f i x i = x := by
  simp [upd]

/-- Under another number the value is as before. -/
theorem upd_other (f : Nat → Option α) (i j : Nat) (x : Option α) (h : j ≠ i) :
    upd f i x j = f j := by
  simp [upd, h]

/-- Replacements under different numbers commute. -/
theorem upd_comm (f : Nat → Option α) (i j : Nat) (x y : Option α) (h : i ≠ j) :
    upd (upd f i x) j y = upd (upd f j y) i x := by
  funext n
  by_cases h1 : n = j
  · subst h1
    have h2 : n ≠ i := fun e => h e.symm
    simp [upd, h2]
  · by_cases h2 : n = i
    · subst h2
      simp [upd, h1]
    · simp [upd, h1, h2]

/-- Of two replacements under one number the last one takes effect. -/
theorem upd_idem (f : Nat → Option α) (i : Nat) (x y : Option α) :
    upd (upd f i x) i y = upd f i y := by
  funext n
  by_cases h : n = i <;> simp [upd, h]

/-- Removing what is not there changes nothing. -/
theorem upd_none (f : Nat → Option α) (i : Nat) (h : f i = none) : upd f i none = f := by
  funext n
  by_cases e : n = i
  · rw [e, upd_same, h]
  · exact upd_other f i n none e

/-- A step by a number inside the beginning of a list does not touch its continuation. -/
theorem modifyAt_left (f : α → β × α) (d : β) : ∀ (pre : List α) (j : Nat) (t : List α),
    j < pre.length →
    modifyAt f d j (pre ++ t) = ((modifyAt f d j pre).1, (modifyAt f d j pre).2 ++ t)
  | [], _, _, h => absurd h (by simp)
  | _ :: _, 0, _, _ => rfl
  | b :: pre, j+1, t, h => by
    show ((modifyAt f d j (pre ++ t)).1, b :: (modifyAt f d j (pre ++ t)).2) = _
    rw [modifyAt_left f d pre j t (Nat.lt_of_succ_lt_succ h)]
    rfl

/-- A step by a number beyond the beginning of a list does not touch the beginning. -/
theorem modifyAt_right (f : α → β × α) (d : β) : ∀ (pre : List α) (j : Nat) (t : List α),
    modifyAt f d (pre.length + j) (pre ++ t) =
      ((modifyAt f d j t).1, pre ++ (modifyAt f d j t).2)
  | [], j, t => by
    show modifyAt f d (0 + j) t = _
    rw [Nat.zero_add]
    rfl
  | b :: pre, j, t => by
    have e : (b :: pre).length + j = (pre.length + j) + 1 := by
      show pre.length + 1 + j = pre.length + j + 1
      omega
    rw [e]
    show ((modifyAt f d (pre.length + j) (pre ++ t)).1,
      b :: (modifyAt f d (pre.length + j) (pre ++ t)).2) = _
    rw [modifyAt_right f d pre j t]
    rfl

end Lists

section Sums

variable {L m : Nat}

/-- Sums of pointwise equal functions are equal. -/
theorem fsum_congr {F G : BitVec L → Tape (BitVec L) m → Nat}
    (h : ∀ key masks, F key masks = G key masks) : fsum L m F = fsum L m G :=
  mass_congr _ (fun key => mass_congr _ (fun masks => h key masks))

/-- The sum of a constant: the number of variants of one attempt multiplied by this
constant. -/
theorem fsum_const (c : Nat) : fsum L m (fun _ _ => c) = roundSize L m * c := by
  unfold fsum
  rw [mass_congr _ (fun _ => mass_const _ c), mass_const, WC.words_length, WC.tapes_length,
    WC.words_length]
  show 2^L * ((2^L)^m * c) = 2^L * (2^L)^m * c
  rw [Nat.mul_assoc]

/-- A constant factor is taken out of the sum. -/
theorem fsum_scale (c : Nat) (F : BitVec L → Tape (BitVec L) m → Nat) :
    fsum L m (fun key masks => c * F key masks) = c * fsum L m F := by
  unfold fsum
  rw [mass_congr _ (fun key => mass_scale_left _ (fun masks => F key masks) c),
    mass_scale_left]

/-- Sums over the randomness of two attempts commute. -/
theorem fsum_swap (F : BitVec L → Tape (BitVec L) m → BitVec L → Tape (BitVec L) m → Nat) :
    fsum L m (fun x y => fsum L m (fun x' y' => F x y x' y')) =
      fsum L m (fun x' y' => fsum L m (fun x y => F x y x' y')) := by
  unfold fsum
  rw [mass_congr _ (fun x => mass_swap (tapes (words L) m) (words L)
    (fun y x' => mass (tapes (words L) m) (fun y' => F x y x' y')))]
  rw [mass_swap (words L) (words L)]
  apply mass_congr
  intro x'
  rw [mass_congr _ (fun x => mass_congr _ (fun y => rfl))]
  rw [mass_congr _ (fun x => mass_swap (tapes (words L) m) (tapes (words L) m)
    (fun y y' => F x y x' y'))]
  exact mass_swap (words L) (tapes (words L) m) _

end Sums

section Pools

variable {w : Nat}

/-- The pool `Q` differs from `P` only in that in the cell number `i` Alice has the mask
`a`. -/
def Lifted (a : BitVec w) (i : Nat) (P Q : List (MCell w)) : Prop :=
  ∃ pre ob post, P = pre ++ (none, ob) :: post ∧ Q = pre ++ (some a, ob) :: post ∧
    pre.length = i

/-- The pool after Alice took the mask `a` from the cell number `i`, and the pool before
that. -/
theorem lifted_of_take (a : BitVec w) (i : Nat) (Q : List (MCell w))
    (h : (modifyAt takeA none i Q).1 = some a) : Lifted a i (modifyAt takeA none i Q).2 Q := by
  have lt : i < Q.length := by
    apply Nat.lt_of_not_le
    intro le
    rw [modifyAt_ge takeA none i Q le] at h
    exact nomatch h
  obtain ⟨pre, c, post, e, len⟩ := split_at Q i lt
  rw [e, ← len, modifyAt_append] at h
  rw [e, ← len, modifyAt_append]
  have hc : c = (some a, c.2) := by
    have h1 : c.1 = some a := h
    cases c with
    | mk c1 c2 =>
      have h2 : c1 = some a := h1
      rw [h2]
  exact ⟨pre, c.2, post, rfl, by rw [hc], rfl⟩

/-- A step by another number gives one result in the two pools and preserves their
relation. -/
theorem lifted_other {β : Type} (f : MCell w → β × MCell w) (d : β) (a : BitVec w)
    (i j : Nat) (P Q : List (MCell w)) (lf : Lifted a i P Q) (ne : j ≠ i) :
    (modifyAt f d j P).1 = (modifyAt f d j Q).1 ∧
      Lifted a i (modifyAt f d j P).2 (modifyAt f d j Q).2 := by
  obtain ⟨pre, ob, post, eP, eQ, len⟩ := lf
  rw [eP, eQ]
  by_cases lt : j < pre.length
  · rw [modifyAt_left f d pre j _ lt, modifyAt_left f d pre j _ lt]
    exact ⟨rfl, (modifyAt f d j pre).2, ob, post, rfl, rfl,
      (modifyAt_length f d j pre).trans len⟩
  · obtain ⟨j', ej⟩ : ∃ j', j = pre.length + (j' + 1) := ⟨j - pre.length - 1, by omega⟩
    rw [ej, modifyAt_right f d pre (j'+1) _, modifyAt_right f d pre (j'+1) _]
    exact ⟨rfl, pre, ob, (modifyAt f d j' post).2, rfl, rfl, len⟩

/-- Appending cells at the end preserves the relation of the pools. -/
theorem lifted_app (a : BitVec w) (i : Nat) (P Q t : List (MCell w)) (lf : Lifted a i P Q) :
    Lifted a i (P ++ t) (Q ++ t) := by
  obtain ⟨pre, ob, post, eP, eQ, len⟩ := lf
  exact ⟨pre, ob, post ++ t, by rw [eP, List.append_assoc]; rfl,
    by rw [eQ, List.append_assoc]; rfl, len⟩

/-- Sending under the number `i`: in the pool without the mask there is nothing to take, in
the pool with the mask it is taken and the pool becomes the pool without the mask. -/
theorem lifted_takeA (a : BitVec w) (i : Nat) (P Q : List (MCell w)) (lf : Lifted a i P Q) :
    modifyAt takeA none i P = (none, P) ∧ modifyAt takeA none i Q = (some a, P) := by
  obtain ⟨pre, ob, post, eP, eQ, len⟩ := lf
  rw [eP, eQ, ← len, modifyAt_append, modifyAt_append]
  exact ⟨rfl, rfl⟩

/-- Delivery from flight in the pool without Alice's mask and an atomic attempt in the pool
with her mask take the same Bob's mask and leave the same pool. -/
theorem lifted_round (a : BitVec w) (i : Nat) (P Q : List (MCell w)) (lf : Lifted a i P Q) :
    ∃ ob rest, modifyAt takeFly none i P = (ob, rest) ∧
      modifyAt takeRound (none, none) i Q = ((some a, ob), rest) := by
  obtain ⟨pre, ob, post, eP, eQ, len⟩ := lf
  rw [eP, eQ, ← len, modifyAt_append, modifyAt_append]
  exact ⟨ob, pre ++ (none, none) :: post, rfl, rfl⟩

/-- An adversary's own sending under the number `i` takes the same Bob's mask in the two pools
and preserves their relation. -/
theorem lifted_solo (a : BitVec w) (i : Nat) (P Q : List (MCell w)) (lf : Lifted a i P Q) :
    (modifyAt takeSolo none i P).1 = (modifyAt takeSolo none i Q).1 ∧
      Lifted a i (modifyAt takeSolo none i P).2 (modifyAt takeSolo none i Q).2 := by
  obtain ⟨pre, ob, post, eP, eQ, len⟩ := lf
  rw [eP, eQ, ← len, modifyAt_append, modifyAt_append]
  exact ⟨rfl, pre, none, post, rfl, rfl, rfl⟩

end Pools

section Absorb

variable {K : Type} {g w m : Nat}

/-- The count of a leaf. -/
theorem flyX_leaf (hash : K → BitVec (g + (w + w)) → BitVec w) {e r : Nat} (b : Bool) (k : K)
    (pool : List (MCell w)) (fl : Flights g w m) :
    flyX hash (.leaf b : DExp g w m e r) k pool fl =
      (if b then 1 else 0) * (roundSize (g + (w + w)) m)^(e + r) := rfl

/-- The count of a sending step. -/
theorem flyX_emit (hash : K → BitVec (g + (w + w)) → BitVec w) {e r : Nat} (i : Nat)
    (next : DExp g w m e r) (k : K) (pool : List (MCell w)) (fl : Flights g w m) :
    flyX hash (.emit i next) k pool fl =
      tryEmit (fun a rest key masks => flyX hash next k rest (upd fl i (some ⟨a, key, masks⟩)))
        (roundSize (g + (w + w)) m * flyX hash next k pool fl)
        (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2 := rfl

/-- The count of a delivery step. -/
theorem flyX_deliver (hash : K → BitVec (g + (w + w)) → BitVec w) {e r : Nat} (i : Nat)
    (attack : Attack (g + (w + w)) m w)
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → DExp g w m e r)
    (idle : DExp g w m e r) (k : K) (pool : List (MCell w)) (fl : Flights g w m) :
    flyX hash (.deliver i attack ack next idle) k pool fl =
      flyStep (fun f => roundSize (g + (w + w)) m *
          afterR ack (fun v a b ps => flyX hash (next v a b) k ps (upd fl i none))
            (modifyAt takeFly none i pool).2
            (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
            (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
        (tryRound (afterR ack (fun v a b ps => flyX hash (next v a b) k ps fl))
          (fun rest => roundSize (g + (w + w)) m * flyX hash idle k rest fl) hash attack k
          (modifyAt takeRound (none, none) i pool).1
          (modifyAt takeRound (none, none) i pool).2)
        (fl i) := rfl

/-- The count of an adversary's own sending. -/
theorem flyX_solo (hash : K → BitVec (g + (w + w)) → BitVec w) {e r : Nat} (i : Nat)
    (key : BitVec (g + (w + w))) (tg : BitVec w) (caught : Bool) (next : DExp g w m e r)
    (k : K) (pool : List (MCell w)) (fl : Flights g w m) :
    flyX hash (.solo i key tg caught next) k pool fl =
      trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)))
        (fun rest => roundSize (g + (w + w)) m * flyX hash next k rest fl) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2 := rfl

/-- An early sending is absorbed. Let the attempt under the number `i` be in flight, and let
the pool `P` differ from `Q` only in that Alice's mask under this number is already taken.
Then the sum of the counts of the tree over the randomness of this attempt equals the count of
the same tree without it in flight and with the mask at Alice's, multiplied by the number of
variants of one attempt. The tree, the hash key and the other attempts in flight are
arbitrary. -/
theorem absorb (hash : K → BitVec (g + (w + w)) → BitVec w) (i : Nat) (a : BitVec w) :
    ∀ {e r : Nat} (T : DExp g w m e r) (k : K) (P Q : List (MCell w)) (fl : Flights g w m),
      Lifted a i P Q → fl i = none →
      fsum (g + (w + w)) m (fun key masks =>
          flyX hash T k P (upd fl i (some ⟨a, key, masks⟩))) =
        roundSize (g + (w + w)) m * flyX hash T k Q fl
  | e, r, .leaf b, k, P, Q, fl, _, _ => by
    rw [fsum_congr (fun key masks => flyX_leaf hash b k P _), flyX_leaf, fsum_const]
  | _, _, .emit j next, k, P, Q, fl, lf, hn => by
    by_cases hj : j = i
    · rw [hj]
      have tk := lifted_takeA a i P Q lf
      have eL : ∀ key masks, flyX hash (.emit i next) k P (upd fl i (some ⟨a, key, masks⟩)) =
          roundSize (g + (w + w)) m * flyX hash next k P (upd fl i (some ⟨a, key, masks⟩)) := by
        intro key masks
        rw [flyX_emit, tk.1]
        rfl
      rw [fsum_congr eL, fsum_scale, absorb hash i a next k P Q fl lf hn, flyX_emit, tk.2]
      show _ = roundSize (g + (w + w)) m * fsum (g + (w + w)) m (fun key masks =>
        flyX hash next k P (upd fl i (some ⟨a, key, masks⟩)))
      rw [absorb hash i a next k P Q fl lf hn]
    · have ot := lifted_other takeA none a i j P Q lf hj
      rw [flyX_emit hash j next k Q fl]
      cases hq : (modifyAt takeA none j Q).1 with
      | none =>
        have hp : (modifyAt takeA none j P).1 = none := ot.1.trans hq
        have eL : ∀ key masks, flyX hash (.emit j next) k P (upd fl i (some ⟨a, key, masks⟩)) =
            roundSize (g + (w + w)) m *
              flyX hash next k P (upd fl i (some ⟨a, key, masks⟩)) := by
          intro key masks
          rw [flyX_emit, hp]
          rfl
        rw [fsum_congr eL, fsum_scale, absorb hash i a next k P Q fl lf hn]
        rfl
      | some aj =>
        have hp : (modifyAt takeA none j P).1 = some aj := ot.1.trans hq
        have eL : ∀ key masks, flyX hash (.emit j next) k P (upd fl i (some ⟨a, key, masks⟩)) =
            fsum (g + (w + w)) m (fun key' masks' =>
              flyX hash next k (modifyAt takeA none j P).2
                (upd (upd fl j (some ⟨aj, key', masks'⟩)) i (some ⟨a, key, masks⟩))) := by
          intro key masks
          rw [flyX_emit, hp]
          show fsum _ _ _ = _
          apply fsum_congr
          intro key' masks'
          show flyX hash next k (modifyAt takeA none j P).2
            (upd (upd fl i (some ⟨a, key, masks⟩)) j (some ⟨aj, key', masks'⟩)) = _
          rw [upd_comm fl i j _ _ (fun e => hj e.symm)]
        rw [fsum_congr eL, fsum_swap]
        show _ = roundSize (g + (w + w)) m * fsum (g + (w + w)) m (fun key' masks' =>
          flyX hash next k (modifyAt takeA none j Q).2 (upd fl j (some ⟨aj, key', masks'⟩)))
        rw [← fsum_scale]
        apply fsum_congr
        intro key' masks'
        exact absorb hash i a next k _ _ _ ot.2 ((upd_other fl j i _ (fun e => hj e.symm)).trans hn)
  | _, _, .deliver j attack ack next idle, k, P, Q, fl, lf, hn => by
    by_cases hj : j = i
    · rw [hj]
      obtain ⟨ob, rest, eP, eQ⟩ := lifted_round a i P Q lf
      have eL : ∀ key masks,
          flyX hash (.deliver i attack ack next idle) k P (upd fl i (some ⟨a, key, masks⟩)) =
            roundSize (g + (w + w)) m *
              afterR ack (fun v x y ps => flyX hash (next v x y) k ps fl) rest
                (tryView hash attack k a ob key masks) key
                (theirKey hash attack k a ob key masks) := by
        intro key masks
        rw [flyX_deliver, upd_same, eP, upd_idem, upd_none fl i hn]
        rfl
      rw [fsum_congr eL, fsum_scale, flyX_deliver, hn, eQ]
      rfl
    · have fj : ∀ key masks, upd fl i (some (⟨a, key, masks⟩ : Flight g w m)) j = fl j :=
        fun key masks => upd_other fl i j _ hj
      cases hf : fl j with
      | some f =>
        have ot := lifted_other takeFly none a i j P Q lf hj
        have eL : ∀ key masks,
            flyX hash (.deliver j attack ack next idle) k P (upd fl i (some ⟨a, key, masks⟩)) =
              roundSize (g + (w + w)) m *
                flyX hash (next (tryView hash attack k f.pad (modifyAt takeFly none j P).1
                    f.key f.masks) (outOf f.key)
                    (outOf (theirKey hash attack k f.pad (modifyAt takeFly none j P).1
                      f.key f.masks))) k
                  (grown (modifyAt takeFly none j P).2
                    (ack (tryView hash attack k f.pad (modifyAt takeFly none j P).1
                      f.key f.masks) (outOf f.key)
                      (outOf (theirKey hash attack k f.pad (modifyAt takeFly none j P).1
                        f.key f.masks)))
                    (tryView hash attack k f.pad (modifyAt takeFly none j P).1
                      f.key f.masks).2.2 f.key
                    (theirKey hash attack k f.pad (modifyAt takeFly none j P).1 f.key f.masks))
                  (upd (upd fl j none) i (some ⟨a, key, masks⟩)) := by
          intro key masks
          rw [flyX_deliver, fj key masks, hf, upd_comm fl i j _ _ (fun e => hj e.symm)]
          rfl
        rw [fsum_congr eL, fsum_scale, flyX_deliver, hf, ot.1]
        show roundSize (g + (w + w)) m * fsum _ _ _ = roundSize (g + (w + w)) m *
          (roundSize (g + (w + w)) m * flyX hash _ k (grown (modifyAt takeFly none j Q).2 _ _ _ _)
            (upd fl j none))
        rw [← ot.1]
        congr 1
        exact absorb hash i a _ k _ _ _ (lifted_app a i _ _ _ ot.2)
          ((upd_other fl j i _ (fun e => hj e.symm)).trans hn)
      | none =>
        have ot := lifted_other takeRound (none, none) a i j P Q lf hj
        rw [flyX_deliver hash j attack ack next idle k Q fl, hf, ← ot.1]
        cases hc : (modifyAt takeRound (none, none) j P).1 with
        | mk oa ob =>
          cases oa with
          | none =>
            have eL : ∀ key masks,
                flyX hash (.deliver j attack ack next idle) k P
                    (upd fl i (some ⟨a, key, masks⟩)) =
                  roundSize (g + (w + w)) m * flyX hash idle k
                    (modifyAt takeRound (none, none) j P).2
                    (upd fl i (some ⟨a, key, masks⟩)) := by
              intro key masks
              rw [flyX_deliver, fj key masks, hf, hc]
              rfl
            rw [fsum_congr eL, fsum_scale, absorb hash i a idle k _ _ fl ot.2 hn]
            rfl
          | some aj =>
            have eL : ∀ key masks,
                flyX hash (.deliver j attack ack next idle) k P
                    (upd fl i (some ⟨a, key, masks⟩)) =
                  fsum (g + (w + w)) m (fun key' masks' =>
                    afterR ack (fun v x y ps => flyX hash (next v x y) k ps
                        (upd fl i (some ⟨a, key, masks⟩)))
                      (modifyAt takeRound (none, none) j P).2
                      (tryView hash attack k aj ob key' masks') key'
                      (theirKey hash attack k aj ob key' masks')) := by
              intro key masks
              rw [flyX_deliver, fj key masks, hf, hc]
              rfl
            rw [fsum_congr eL, fsum_swap]
            show _ = roundSize (g + (w + w)) m * fsum (g + (w + w)) m (fun key' masks' =>
              afterR ack (fun v x y ps => flyX hash (next v x y) k ps fl)
                (modifyAt takeRound (none, none) j Q).2
                (tryView hash attack k aj ob key' masks') key'
                (theirKey hash attack k aj ob key' masks'))
            rw [← fsum_scale]
            apply fsum_congr
            intro key' masks'
            exact absorb hash i a _ k _ _ fl (lifted_app a i _ _ _ ot.2) hn
  | e, r+1, .solo j key tg caught next, k, P, Q, fl, lf, hn => by
    have ot : (modifyAt takeSolo none j P).1 = (modifyAt takeSolo none j Q).1 ∧
        Lifted a i (modifyAt takeSolo none j P).2 (modifyAt takeSolo none j Q).2 := by
      by_cases hj : j = i
      · rw [hj]
        exact lifted_solo a i P Q lf
      · exact lifted_other takeSolo none a i j P Q lf hj
    rw [flyX_solo hash j key tg caught next k Q fl, ← ot.1]
    cases hb : (modifyAt takeSolo none j P).1 with
    | none =>
      have eL : ∀ key' masks',
          flyX hash (.solo j key tg caught next) k P (upd fl i (some ⟨a, key', masks'⟩)) =
            roundSize (g + (w + w)) m * flyX hash next k (modifyAt takeSolo none j P).2
              (upd fl i (some ⟨a, key', masks'⟩)) := by
        intro key' masks'
        rw [flyX_solo, hb]
        rfl
      rw [fsum_congr eL, fsum_scale, absorb hash i a next k _ _ fl ot.2 hn]
      rfl
    | some b =>
      by_cases ok : tag (hash k) b key = tg
      · have eL : ∀ key' masks',
            flyX hash (.solo j key tg caught next) k P (upd fl i (some ⟨a, key', masks'⟩)) =
              (if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)) := by
          intro key' masks'
          rw [flyX_solo, hb]
          exact ite_eq_left ok
        rw [fsum_congr eL, fsum_const]
        show _ = roundSize (g + (w + w)) m * (if tag (hash k) b key = tg then _ else _)
        rw [ite_eq_left ok]
      · have eL : ∀ key' masks',
            flyX hash (.solo j key tg caught next) k P (upd fl i (some ⟨a, key', masks'⟩)) =
              roundSize (g + (w + w)) m * flyX hash next k (modifyAt takeSolo none j P).2
                (upd fl i (some ⟨a, key', masks'⟩)) := by
          intro key' masks'
          rw [flyX_solo, hb]
          exact ite_eq_right ok
        rw [fsum_congr eL, fsum_scale, absorb hash i a next k _ _ fl ot.2 hn]
        show _ = roundSize (g + (w + w)) m * (if tag (hash k) b key = tg then _ else _)
        rw [ite_eq_right ok]

end Absorb

section Main

variable {K : Type} {g w m : Nat}

/-- Nothing is in flight. -/
def noFlights (g w m : Nat) : Flights g w m := fun _ => none

/-- A constant factor is taken out of the count of an atomic attempt. -/
theorem tryRound_scale (c : Nat)
    (after : List (MCell w) → View (g + (w + w)) m w → BitVec (g + (w + w)) →
      BitVec (g + (w + w)) → Nat) (skip : List (MCell w) → Nat)
    (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w) (k : K)
    (cell : MCell w) (rest : List (MCell w)) :
    tryRound (fun ps v y z => c * after ps v y z) (fun ps => c * skip ps) hash attack k cell
        rest = c * tryRound after skip hash attack k cell rest := by
  cases cell with
  | mk oa ob =>
    cases oa with
    | none => rfl
    | some a =>
      show mass _ (fun key => mass _ (fun masks => c * _)) = c * mass _ (fun key => mass _ _)
      rw [mass_congr _ (fun key => mass_scale_left _ _ c), mass_scale_left]

/-- A constant factor is taken out of the count of an adversary's own sending. -/
theorem trySolo_scale (c accept : Nat) (cont : List (MCell w) → Nat)
    (h : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) :
    trySolo (c * accept) (fun ps => c * cont ps) h key tg ob rest =
      c * trySolo accept cont h key tg ob rest := by
  cases ob with
  | none => rfl
  | some b =>
    by_cases ok : tag h b key = tg
    · show (if tag h b key = tg then _ else _) = c * (if tag h b key = tg then _ else _)
      rw [ite_eq_left ok, ite_eq_left ok]
    · show (if tag h b key = tg then _ else _) = c * (if tag h b key = tg then _ else _)
      rw [ite_eq_right ok, ite_eq_right ok]

/-- In this model (before delivery the tree receives no observations of the attempt) deferred
delivery does not change the count. For any hash key `k` and any pool of masks the count of the
real game with deferred delivery (at the start nothing is in flight) equals the count of the
atomic game from `Retry.lean` on the settled tree, multiplied by `roundSize^e`, the number of
variants of the early sendings. The hash function is arbitrary, there are no conditions on the
tree. Between the sending of an attempt and its delivery the tree may do anything, but it
receives no observations of the attempt in flight: this is how the step `emit` is built. -/
theorem defer_exact (hash : K → BitVec (g + (w + w)) → BitVec w) :
    ∀ {e r : Nat} (D : DExp g w m e r) (k : K) (pool : List (MCell w)),
      flyX hash D k pool (noFlights g w m) =
        (roundSize (g + (w + w)) m)^e * realX hash (settle D) k pool
  | e, r, .leaf b, k, pool => by
    rw [flyX_leaf]
    show _ = (roundSize (g + (w + w)) m)^e * ((if b then 1 else 0) * (roundSize (g + (w + w)) m)^r)
    rw [Nat.pow_add]
    ac_rfl
  | e+1, _, .emit i next, k, pool => by
    rw [flyX_emit]
    show _ = (roundSize (g + (w + w)) m)^(e+1) * realX hash (settle next) k pool
    cases ha : (modifyAt takeA none i pool).1 with
    | none =>
      show roundSize (g + (w + w)) m * flyX hash next k pool (noFlights g w m) = _
      rw [defer_exact hash next k pool, Nat.pow_succ]
      ac_rfl
    | some a =>
      show fsum (g + (w + w)) m (fun key masks => flyX hash next k (modifyAt takeA none i pool).2
        (upd (noFlights g w m) i (some ⟨a, key, masks⟩))) = _
      rw [absorb hash i a next k _ pool (noFlights g w m) (lifted_of_take a i pool ha) rfl,
        defer_exact hash next k pool, Nat.pow_succ]
      ac_rfl
  | e, _, .deliver i attack ack next idle, k, pool => by
    rw [flyX_deliver]
    have e1 : afterR ack (fun v a b ps => flyX hash (next v a b) k ps (noFlights g w m)) =
        fun ps v y z => (roundSize (g + (w + w)) m)^e *
          afterR ack (fun v a b ps => realX hash (settle (next v a b)) k ps) ps v y z := by
      funext ps v y z
      exact defer_exact hash (next v (outOf y) (outOf z)) k _
    have e2 : (fun rest => roundSize (g + (w + w)) m * flyX hash idle k rest (noFlights g w m)) =
        fun rest => (roundSize (g + (w + w)) m)^e *
          (roundSize (g + (w + w)) m * realX hash (settle idle) k rest) := by
      funext rest
      rw [defer_exact hash idle k rest]
      ac_rfl
    show tryRound _ _ hash attack k _ _ = _
    rw [e1, e2, tryRound_scale]
    rfl
  | e, r+1, .solo i key tg caught next, k, pool => by
    rw [flyX_solo]
    have e3 : (if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)) =
        (roundSize (g + (w + w)) m)^e *
          ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(r+1)) := by
      rw [Nat.pow_add]
      ac_rfl
    have e4 : (fun rest => roundSize (g + (w + w)) m * flyX hash next k rest (noFlights g w m)) =
        fun rest => (roundSize (g + (w + w)) m)^e *
          (roundSize (g + (w + w)) m * realX hash (settle next) k rest) := by
      funext rest
      rw [defer_exact hash next k rest]
      ac_rfl
    rw [e3, e4, trySolo_scale]
    rfl

/-- The real game with deferred delivery for a uniform hash key and a pool of masks of the
form `S`. -/
def flySum (keys : List K) (hash : K → BitVec (g + (w + w)) → BitVec w) (S : List MSym)
    {e r : Nat} (D : DExp g w m e r) : Nat :=
  mass keys fun k => cellsSum (mconc w) S fun pool => flyX hash D k pool (noFlights g w m)

/-- The same equality for a uniform hash key and pool of masks. -/
theorem flySum_exact (keys : List K) (hash : K → BitVec (g + (w + w)) → BitVec w)
    (S : List MSym) {e r : Nat} (D : DExp g w m e r) :
    flySum keys hash S D = (roundSize (g + (w + w)) m)^e * realSum keys hash S (settle D) := by
  unfold flySum realSum
  rw [mass_congr _ (fun k => Confirm.Loss.cellsSum_congr (mconc w) S
    (fun pool => defer_exact hash D k pool))]
  rw [mass_congr _ (fun k => Confirm.Loss.cellsSum_scale_left (mconc w) S _ _), mass_scale_left]

end Main

/-! ## Embedding of atomic experiments -/

/-- In every delivery the adversary reads at most `m` channels of `m + 1`. -/
def DExp.Incomplete {g w m e r : Nat} (D : DExp g w m e r) : Prop := (settle D).Incomplete

/-- An atomic experiment from `Retry.lean` as an experiment with deferred delivery without early
sendings. -/
def lift {g w m : Nat} : {r : Nat} → Exp g w m r → DExp g w m 0 r
  | _, .leaf b => .leaf b
  | _, .round i attack ack next idle =>
    .deliver i attack ack (fun v a b => lift (next v a b)) (lift idle)
  | _, .solo i key tg caught next => .solo i key tg caught (lift next)

/-- The settled tree of an embedded atomic experiment is the experiment itself. -/
theorem settle_lift {g w m : Nat} : ∀ {r : Nat} (T : Exp g w m r), settle (lift T) = T
  | _, .leaf _ => rfl
  | _, .round i attack ack next idle => by
    show Exp.round i attack ack (fun v a b => settle (lift (next v a b))) (settle (lift idle)) = _
    rw [settle_lift idle, show (fun v a b => settle (lift (next v a b))) = next from
      funext fun v => funext fun a => funext fun b => settle_lift (next v a b)]
  | _, .solo i key tg caught next => by
    show Exp.solo i key tg caught (settle (lift next)) = _
    rw [settle_lift next]

/-- An early sending at the root of an experiment does not change the settled tree. Inserting a
step `emit` inside the continuations reduces to this by the definition of `settle`; this is how
experiments with deferred delivery are obtained from an atomic experiment. -/
theorem settle_emit {g w m e r : Nat} (i : Nat) (D : DExp g w m e r) :
    settle (.emit i D) = settle D := rfl

/-! ## Session bounds -/

section Bounds

variable {K : Type} {g w m share : Nat} {keys : List K}
  {hash : K → BitVec (g + (w + w)) → BitVec w}

/-- An upper bound for a session with deferred delivery. The model is `Retry.retry_upper`
without the assumption of atomicity as far as delay and loss are concerned: an attempt is
delivered after any other steps or not delivered at all; before delivery the tree receives no
observations of it. The number of variants of the real game with the verdict "yes" is not
greater than the number of such variants in the comparison world for the settled tree plus
`cellsSize · slack`, all multiplied by `roundSize^e`. In fractions the slack is the same as
without delay: `4r · (1 / 2^(g+2w) + share / keys.length)`, where `r` is the number of
deliveries and the adversary's own sendings; early sendings add no steps. -/
theorem defer_upper (xu : ExactXU keys hash share) (S : List MSym) {e r : Nat}
    (D : DExp g w m e r) (incomplete : D.Incomplete) :
    (keys.length * 2^(g + (w + w)))^r * (2^g)^r * flySum keys hash S D ≤
      (roundSize (g + (w + w)) m)^e *
        ((keys.length * 2^(g + (w + w)))^r * idealSum keys hash S (settle D) +
          cellsSize (mconc w) S * slack keys share g w m r) := by
  rw [flySum_exact]
  have up := Nat.mul_le_mul_left ((roundSize (g + (w + w)) m)^e)
    (retry_upper xu S (settle D) incomplete)
  have el : (keys.length * 2^(g + (w + w)))^r * (2^g)^r *
      ((roundSize (g + (w + w)) m)^e * realSum keys hash S (settle D)) =
      (roundSize (g + (w + w)) m)^e *
        ((keys.length * 2^(g + (w + w)))^r * (2^g)^r * realSum keys hash S (settle D)) := by
    ac_rfl
  rw [el]
  exact up

/-- The same in the other direction: in the comparison world for the settled tree the verdict
"yes" occurs no more often than in the real game with deferred delivery, with the same
slack. -/
theorem defer_lower (xu : ExactXU keys hash share) (S : List MSym) {e r : Nat}
    (D : DExp g w m e r) (incomplete : D.Incomplete) :
    (roundSize (g + (w + w)) m)^e *
        ((keys.length * 2^(g + (w + w)))^r * idealSum keys hash S (settle D)) ≤
      (keys.length * 2^(g + (w + w)))^r * (2^g)^r * flySum keys hash S D +
        (roundSize (g + (w + w)) m)^e * (cellsSize (mconc w) S * slack keys share g w m r) := by
  rw [flySum_exact]
  have lo := Nat.mul_le_mul_left ((roundSize (g + (w + w)) m)^e)
    (retry_lower xu S (settle D) incomplete)
  have er : (keys.length * 2^(g + (w + w)))^r * (2^g)^r *
        ((roundSize (g + (w + w)) m)^e * realSum keys hash S (settle D)) +
        (roundSize (g + (w + w)) m)^e * (cellsSize (mconc w) S * slack keys share g w m r) =
      (roundSize (g + (w + w)) m)^e *
        ((keys.length * 2^(g + (w + w)))^r * (2^g)^r * realSum keys hash S (settle D) +
          cellsSize (mconc w) S * slack keys share g w m r) := by
    rw [Nat.mul_add]
    congr 1
    ac_rfl
  rw [er]
  exact lo

end Bounds

/-! ## Bounds of the game with data -/

section Resume

variable {K KD : Type} {d v w c m : Nat}

/-- Authenticity under deferred delivery of an attempt. `D kd` is an experiment with deferred
delivery for the hash key of the data tag `kd`; its settled tree is the game of the strategy
`plan` from `Retry.Resume.resume_forgery_bound` with deferred confirmation and restarts
between deliveries (the condition `same`). In other words, `D kd` is obtained from this game
by some attempts being sent earlier than they are delivered: the sendings stand at any places
of the tree. The fraction of variants with a bad outcome is not greater than
`r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share / keys.length)`, the same bound as
without delay; the inequality is written multiplied by `roundSize^e`. The assumptions of
`resume_forgery_bound` remain, except atomicity as far as delay and loss of a whole attempt
are concerned; in addition: before the delivery of an attempt the adversary receives no
observations of it. The place of the step `emit` is not checked by Alice's ledger: a sending
may stand where a real Alice has not yet received this mask; this does not affect the count
(`defer_exact`). A restart of Alice between the sending and the delivery and an answer before
delivery are described with reservations in the header of the module. -/
theorem defer_forgery {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool)
    (p : Nat) {e r : Nat} (plan : APlan d v w c m r) (incomplete : plan.Incomplete)
    (D : KD → DExp ((d + v) + c) w m e r)
    (same : ∀ kd, settle (D kd) = compile (dhash kd) dir badV State.start (play dir p plan)) :
    (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        mass dkeys (fun kd => flySum keys hash (start p) (D kd)) ≤
      (roundSize (((d + v) + c) + (w + w)) m)^e *
        ((keys.length * 2^(((d + v) + c) + (w + w)))^r *
            (keys.length * (cellsSize (mconc w) (start p) * (r * bound * vol d v w c m r))) +
          dkeys.length *
            (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)) := by
  have eq : mass dkeys (fun kd => flySum keys hash (start p) (D kd)) =
      (roundSize (((d + v) + c) + (w + w)) m)^e * mass dkeys (fun kd =>
        realSum keys hash (start p)
          (compile (dhash kd) dir badV State.start (play dir p plan))) := by
    rw [← mass_scale_left]
    apply mass_congr
    intro kd
    rw [flySum_exact, same kd]
  rw [eq]
  have up := Nat.mul_le_mul_left ((roundSize (((d + v) + c) + (w + w)) m)^e)
    (resume_forgery_bound xu axu big dir p plan incomplete)
  have el : ∀ A B R X : Nat, A * B * (R * X) = R * (A * B * X) := by
    intro A B R X
    ac_rfl
  rw [el]
  exact up

/-- Data secrecy under deferred delivery of an attempt. The two strategies differ only in the
messages; `D0 kd` and `D1 kd` are experiments with deferred delivery whose settled trees are
the games of these strategies with the test `T` on the log, as in `Retry.Resume.resume_secrecy`.
The test fires on the first experiment no more often than on the second, with the same slack
`8r · (1 / 2^(d+v+c+2w) + share / keys.length)` in fractions. The guarantee refers to the log
of the game from `RetryData.lean`; the moments of the early sendings are not part of the log,
and the adversary in this model receives no observations of an attempt before its delivery.
The early sendings in `D0` and `D1` may stand at different places. -/
theorem defer_secret {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    (dhash : KD → BitVec d → BitVec v) (xu : ExactXU keys hash share) (dir : Nat → Bool)
    (p : Nat) {e r : Nat} (plan0 plan1 : APlan d v w c m r) (inc0 : plan0.Incomplete)
    (inc1 : plan1.Incomplete) (blank : plan0.blank = plan1.blank)
    (T : List (Event d v w c m) → Bool) (D0 D1 : KD → DExp ((d + v) + c) w m e r)
    (same0 : ∀ kd, settle (D0 kd) =
      compile (dhash kd) dir (logV T) State.start (play dir p plan0))
    (same1 : ∀ kd, settle (D1 kd) =
      compile (dhash kd) dir (logV T) State.start (play dir p plan1)) :
    (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        mass dkeys (fun kd => flySum keys hash (start p) (D0 kd)) ≤
      (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          mass dkeys (fun kd => flySum keys hash (start p) (D1 kd)) +
        (roundSize (((d + v) + c) + (w + w)) m)^e * (dkeys.length *
          (2 * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r))) := by
  have eq : ∀ (D : KD → DExp ((d + v) + c) w m e r) (plan : APlan d v w c m r),
      (∀ kd, settle (D kd) = compile (dhash kd) dir (logV T) State.start (play dir p plan)) →
      mass dkeys (fun kd => flySum keys hash (start p) (D kd)) =
        (roundSize (((d + v) + c) + (w + w)) m)^e * mass dkeys (fun kd =>
          realSum keys hash (start p)
            (compile (dhash kd) dir (logV T) State.start (play dir p plan))) := by
    intro D plan same
    rw [← mass_scale_left]
    apply mass_congr
    intro kd
    rw [flySum_exact, same kd]
  rw [eq D0 plan0 same0, eq D1 plan1 same1]
  have up := Nat.mul_le_mul_left ((roundSize (((d + v) + c) + (w + w)) m)^e)
    (resume_secrecy dkeys dhash xu dir p plan0 plan1 inc0 inc1 blank T)
  have el : ∀ A B R X : Nat, A * B * (R * X) = R * (A * B * X) := by
    intro A B R X
    ac_rfl
  rw [el, el, ← Nat.mul_add]
  exact up

/-- The actual false issue of a key under deferred delivery of an attempt. `D` is an
experiment with deferred delivery whose settled tree is the game `watch h dir wrongW p plan` from
`Retry.Fidelity.false_issue_bound`: at the delivery of an answer Alice issued the key of an
attempt that Bob rejected. The fraction of variants with this event is not greater than
`r / 2^c + 4r · (1 / 2^(d+v+c+2w) + share / keys.length)`; the inequality is written multiplied
by `2^c` and by `roundSize^e`. Alice's ledger in the settled game waits for the answer to an
attempt only from its delivery: an answer brought earlier, including to an attempt that is
never delivered, has no effect. A real Alice waits for the answer from the moment of sending,
and a guessed string would make her issue the key of an attempt that Bob did not receive. Such
an issue is neither in the model nor in the event `wrongW`, and the bound does not cover
it. -/
theorem defer_false_issue {share : Nat} {keys : List K}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w} (xu : ExactXU keys hash share)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (p : Nat) {e r : Nat}
    (plan : APlan d v w c m r) (incomplete : plan.Incomplete)
    (D : DExp ((d + v) + c) w m e r) (same : settle D = watch h dir wrongW p plan) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        flySum keys hash (start p) D) ≤
      (roundSize (((d + v) + c) + (w + w)) m)^e *
        ((keys.length * 2^(((d + v) + c) + (w + w)))^r *
            (keys.length * (cellsSize (mconc w) (start p) * (r * vol d v w c m r))) +
          2^c * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)) := by
  rw [flySum_exact, same]
  have up := Nat.mul_le_mul_left ((roundSize (((d + v) + c) + (w + w)) m)^e)
    (false_issue_bound xu h dir p plan incomplete)
  have el : ∀ C A B R X : Nat, C * (A * B * (R * X)) = R * (C * (A * B * X)) := by
    intro C A B R X
    ac_rfl
  rw [el]
  exact up

end Resume

/-! ## Examples -/

/-- Example: two attempts are sent one after another, delivered in the reverse order, without
interference. The verdict is "yes": both are accepted and the outputs of the sides at the
second delivery coincided. -/
def demoLate : DExp 1 1 0 2 2 :=
  .emit 0 (.emit 1 (.deliver 1 (Attack.passive (.cons false .nil)) demoAck
    (fun v _ _ => .deliver 0 (Attack.passive (.cons false .nil)) demoAck
      (fun v' a b => .leaf (v.2.2 && v'.2.2 && a == b)) (.leaf false))
    (.leaf false)))

theorem demoLate_incomplete : demoLate.Incomplete :=
  ⟨Nat.le_refl 0, fun _ _ _ => ⟨Nat.le_refl 0, fun _ _ _ => trivial, trivial⟩, trivial⟩

/-- The definitions are not empty: with two common masks in the pool, attempts delivered in the
reverse order are both accepted and the outputs of the sides at the second delivery coincided
in all 131072 variants of the real game. -/
theorem demoLate_counts :
    flySum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.both, .both] demoLate = 131072 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.both, .both] * (roundSize (1 + (1 + 1)) 0)^(2 + 2)) = 131072 := by
  decide

/-- An example on the boundary: an attempt is in flight, the adversary brings Bob its own sending
under its mask, then the attempt is delivered without edits. The verdict is "yes": Bob
accepted Alice's attempt. -/
def demoBurn : DExp 1 1 0 1 2 :=
  .emit 0 (.solo 0 5 1 false (.deliver 0 (Attack.passive (.cons false .nil)) demoAck
    (fun v _ _ => .leaf v.2.2) (.leaf false)))

/-- An adversary's own sending under the mask of an attempt in flight consumes Bob's mask whatever
the outcome. Alice's attempt after it is accepted in none of the 8192 variants: if the sending did
not pass, Bob rejects the attempt without a mask; if it passed (for `w = 1` this is half of
the variants), the experiment ends with the verdict `caught = false`. By delaying an attempt,
the adversary can deprive the sides of this mask. In the settled tree this corresponds to a
own sending before the atomic attempt, which was expressible in `Retry.lean` as well. -/
theorem demoBurn_counts :
    flySum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.both] demoBurn = 0 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.both] * (roundSize (1 + (1 + 1)) 0)^(1 + 2)) = 8192 := by
  decide

/-- An example on the boundary: an attempt is sent and not delivered, then the adversary
brings Bob its own sending under its mask. The verdict is "yes": Bob accepted the sending. -/
def demoLost : DExp 1 1 0 1 1 :=
  .emit 0 (.solo 0 5 1 true (.leaf false))

/-- A lost attempt leaves the mask with Bob: the adversary's own sending under it passes in 512
variants of 1024, that is, in the fraction `1 / 2^w` for `w = 1`, as under a mask that nobody
used. The adversary in this model did not see the tag of the lost attempt. -/
theorem demoLost_counts :
    flySum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.both] demoLost = 512 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.both] * (roundSize (1 + (1 + 1)) 0)^(1 + 1)) = 1024 := by
  decide

/-- An example on the boundary: a sending under a mask that Alice does not have, then a
delivery under the same number. The verdict is "yes": the delivery took place. -/
def demoNoMask : DExp 1 1 0 1 1 :=
  .emit 0 (.deliver 0 (Attack.passive (.cons false .nil)) demoAck
    (fun _ _ _ => .leaf true) (.leaf false))

/-- If the mask under this number is only at Bob's, the sending does nothing, and the delivery
goes along the `idle` branch in all 1024 variants. -/
theorem demoNoMask_counts :
    flySum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.bOnly] demoNoMask = 0 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.bOnly] * (roundSize (1 + (1 + 1)) 0)^(1 + 1)) = 1024 := by
  decide

end Defer
end Retry
