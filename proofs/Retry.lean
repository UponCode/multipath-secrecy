import PacketLoss
import Pairing

set_option autoImplicit false

/-!
# A session that survives the rejection of a round

In `KeyGrowth.lean`, `Reveal.lean` and all modules above them both parties stop at the first
rejection: one lost or corrupted round ends the key generation for good. Here this restriction is
lifted at the session level.

The tag mask becomes an addressable one-time resource. Each party has a reserve of masks under
numbers. Alice's attempt goes under the mask with a named number and consumes it; Bob checks the tag
with his mask under the same number and consumes it whatever the outcome. The round key is longer:
from it come an output of `g` bits and two new masks of `w` bits each, so an accepted and confirmed
attempt adds one shared mask to the reserve, and any other attempt reduces it by one. After a
rejection the session continues under another mask.

The experiment is written as a tree (`Exp`) of steps of two kinds.

* `round`: Alice's attempt under the mask with number `i`: the adversary's attack on the round, the
  rule `ack` (whether Alice received the confirmation) and the continuation. The rule and the
  continuation depend on the observation and on the outputs of both parties in an arbitrary way.
  This covers the use of the key until the end of the session, the denial of confirmation and a
  false confirmation.
* `solo`: the adversary's own sending, which it brings to Bob under the mask with number `i`.

A leaf of the tree is a verdict. It may stand before the last step: then the remaining steps are not
played.

What is proved.

* `retry_upper`, `retry_lower`: the numbers of variants with verdict "yes" in the real world and in
  the comparison world, brought to a common denominator (factors `D^r` and `(2^g)^r`), differ by at
  most `cellsSize · slack`; as a fraction this is `4r · (1 / 2^(g+2w) + share / keys.length)`, where
  `r` is the depth of the tree: attempts, steps without an attempt and own sendings together
  (`slack_closed`). In the comparison world the parties have one and the same independent uniform
  output, and Bob does not accept an adversary's own sending.
* `lone_send`: an attempt under a mask that Bob does not have reveals nothing about the hash key or
  the round key: the equality is exact.
* `solo_real_le`: an adversary's own sending passes on at most one value of the mask out of `2^w`.
* `honest_try`, `honest_round_step`: every attempt without interference under a shared mask is
  accepted and the parties' keys coincide, whatever happened before. There is no theorem about a
  whole honest session here.
* `realX_compl`, `idealX_compl`, `realSum_compl`, `idealSum_compl`: normalization of the counts.
* `demoRetry_counts`, `demoSolo_counts`, `demoSpy_counts`: examples.

What is assumed and where it is recorded.

* The hash is an exact XOR-universal family (`ExactXU`). The hash key, the reserve masks, the round
  keys and the split masks are uniform and independent (the sums in `realSum`).
* In every attempt the adversary reads at most `m` of the `m + 1` channels (`Exp.Incomplete`) and
  shifts or replaces a packet only as a whole (`AuthRound.Edit`).
* An attempt is atomic: Bob checks the tag immediately after Alice's sending, before any other step,
  and under the same mask number under which Alice sent it. This is given by the form of the step
  `round` and is an assumption about delivery. In this model the adversary cannot: delay the packets
  of an attempt and bring them to Bob after later steps; replace the mask number in the public part
  of an attempt; suppress an attempt so that Bob does not learn of it and keeps his mask. Bob learns
  of every attempt and consumes the mask.
* Each party uses the mask under one number at most once (`takeRound`, `takeSolo`).
* There is one hash key for the whole session. The channels that the adversary reads in an attempt
  are chosen before the attempt (`Attack.taps`), not during it; from attempt to attempt the choice
  may change.
* The initial reserve consists of independent uniform cells of five kinds (`MSym`). An initial
  reserve in which the parties' masks under one number have already diverged is not among them.

What is fixed by the types, and therefore what the adversary cannot do.

* The tree receives neither masks nor the hash key: only observations and outputs. This is
  essential: knowing the mask and the hash key, one forges the tag. This is not stated as a theorem
  in this module.
* Mask numbers are places in a list; the two new masks of an attempt go to its end, an adversary's
  own sending occupies no new places. A real protocol must name the new masks by the mask number of
  the attempt, for example `(i, 1)` and `(i, 2)`: an attempt counter does not do for this, because
  Bob does not distinguish a rejected attempt of Alice from an adversary's own sending. Within one
  move of the experiment such names correspond one-to-one to places in the list.
* After an accepted own sending the experiment ends with the verdict `caught`; there is no
  continuation.
* In an adversary's own sending the key that Bob will collect is given directly: it is an arbitrary
  value, as is the sum of arbitrary packets.
* If Alice has no mask under the named number, no attempt takes place and the experiment goes along
  the separate branch `idle`.
* When Bob rejects, Alice's output stands in place of his output; this adds nothing for the
  adversary, since the tree already has Alice's output. Whether Bob had an output is shown by the
  receipt bit in the observation.
* In the comparison world only the outputs are idealized. The mask reserve there is the same as in
  the real world, including the divergence of the parties' masks after an accepted forgery.

What is not here. Data: a game with data on top of this session is a separate stage. Deferred
delivery of a round (see the assumption on atomicity).
-/

namespace Retry

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped)
open Counting
open AuthRound
open KeyGrowth (View answer sessView roundSize outOf padOf joinKey mass_split
  outOf_joinKey padOf_joinKey)
open Confirm.Loss (modifyAt cellsSum cellsSize)

/-! ## The mask reserve -/

/-- A reserve cell: Alice's mask and Bob's mask under one number. `none` means that the party does
not have this mask: it never received it or has already consumed it. -/
abbrev MCell (w : Nat) : Type := Option (BitVec w) × Option (BitVec w)

/-- The first new mask from the round key. -/
def maskOne {g w : Nat} (key : BitVec (g + (w + w))) : BitVec w := outOf (padOf key)

/-- The second new mask from the round key. -/
def maskTwo {g w : Nat} (key : BitVec (g + (w + w))) : BitVec w := padOf (padOf key)

/-- The new cell after an attempt: Alice puts in her mask if she received the confirmation, Bob if
he accepted the round. -/
def newCell {w : Nat} (ackA accB : Bool) (a b : BitVec w) : MCell w :=
  (if ackA then some a else none, if accB then some b else none)

/-- The reserve after an attempt: two cells with masks from the parties' keys are appended. -/
def grown {g w : Nat} (pool : List (MCell w)) (ackA accB : Bool) (y z : BitVec (g + (w + w))) :
    List (MCell w) :=
  pool ++ [newCell ackA accB (maskOne y) (maskOne z), newCell ackA accB (maskTwo y) (maskTwo z)]

/-- Alice's attempt under a cell. If Alice has a mask, she consumes it, and Bob consumes his if he
has one: after the attempt the cell is empty. If Alice has no mask, there is no attempt and the cell
does not change. The first result: Alice's mask and Bob's mask with which the attempt goes. -/
def takeRound {w : Nat} (cell : MCell w) : MCell w × MCell w :=
  match cell.1 with
  | some a => ((some a, cell.2), (none, none))
  | none => ((none, none), cell)

/-- A lone check at Bob's under a cell: Bob consumes his mask, Alice's mask remains. -/
def takeSolo {w : Nat} (cell : MCell w) : Option (BitVec w) × MCell w :=
  (cell.2, (cell.1, none))

/-! ## The experiment tree -/

/-- An experiment over a session of `r` steps. The step `round` is Alice's attempt under the mask
with number `i`: the attack of the adversary, the rule `ack` (whether Alice received the
confirmation) and the continuation; both depend on the observation, Alice's output and Bob's output
in an arbitrary way. The step `solo` is an adversary's own sending to Bob under the mask with
number `i`: the key that Bob will collect, the tag and the verdict `caught` for the case that Bob
accepts it. After a rejection the experiment continues. The branch `idle` is the continuation for
the case that Alice has no mask under the number `i` and no attempt takes place. A leaf is a
verdict; it may stand before the last step. -/
inductive Exp (g w m : Nat) : Nat → Type where
  | leaf {r : Nat} (verdict : Bool) : Exp g w m r
  | round {r : Nat} (i : Nat) (attack : Attack (g + (w + w)) m w)
      (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
      (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r)
      (idle : Exp g w m r) : Exp g w m (r+1)
  | solo {r : Nat} (i : Nat) (key : BitVec (g + (w + w))) (tg : BitVec w) (caught : Bool)
      (next : Exp g w m r) : Exp g w m (r+1)

/-- In every attempt the adversary reads at most `m` of the `m + 1` channels. -/
def Exp.Incomplete {g w m : Nat} : {r : Nat} → Exp g w m r → Prop
  | _, .leaf _ => True
  | _, .round _ attack _ next idle =>
    tapped attack.taps ≤ m ∧ (∀ v a b, (next v a b).Incomplete) ∧ idle.Incomplete
  | _, .solo _ _ _ _ next => next.Incomplete

/-- The same experiment with the verdicts reversed. -/
def Exp.neg {g w m : Nat} : {r : Nat} → Exp g w m r → Exp g w m r
  | _, .leaf b => .leaf (!b)
  | _, .round i attack ack next idle =>
    .round i attack ack (fun v a b => (next v a b).neg) idle.neg
  | _, .solo i key tg caught next => .solo i key tg (!caught) next.neg

theorem Exp.neg_incomplete {g w m : Nat} : ∀ {r : Nat} (plan : Exp g w m r),
    plan.Incomplete → plan.neg.Incomplete
  | _, .leaf _, _ => trivial
  | _, .round _ _ _ next idle, inc =>
    ⟨inc.1, fun v a b => Exp.neg_incomplete (next v a b) (inc.2.1 v a b),
      Exp.neg_incomplete idle inc.2.2⟩
  | _, .solo _ _ _ _ next, inc => Exp.neg_incomplete next inc

section Counters

variable {K : Type} {g w m : Nat}

/-- Bob's answer to Alice's attempt: if Bob has no mask under this number, he rejects without
checking. -/
def bobAccepts (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w)
    (k : K) (a : BitVec w) (ob : Option (BitVec w)) (key : BitVec (g + (w + w)))
    (masks : Tape (BitVec (g + (w + w))) m) : Bool :=
  match ob with
  | some b => answer hash attack k a b key masks
  | none => false

/-- The adversary's observation of an attempt: the packets of the channels read, Alice's tag, Bob's
answer. -/
def tryView (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w)
    (k : K) (a : BitVec w) (ob : Option (BitVec w)) (key : BitVec (g + (w + w)))
    (masks : Tape (BitVec (g + (w + w))) m) : View (g + (w + w)) m w :=
  (observe attack.taps (split key masks), tag (hash k) a key,
    bobAccepts hash attack k a ob key masks)

/-- The key on Bob's side: the one he collected if he accepted the round, otherwise (by convention)
Alice's key. -/
def theirKey (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w)
    (k : K) (a : BitVec w) (ob : Option (BitVec w)) (key : BitVec (g + (w + w)))
    (masks : Tape (BitVec (g + (w + w))) m) : BitVec (g + (w + w)) :=
  if bobAccepts hash attack k a ob key masks then bobKey hash attack k a key masks else key

/-- Alice's attempt under a cell from which the parties' masks are taken. If Alice has no mask, the
count equals `skip`. Otherwise all variants of the key and of the split masks are summed; `after` is
the count of the continuation as a function of the rest of the reserve, the observation, Alice's key
and the key of Bob's side. -/
def tryRound (after : List (MCell w) → View (g + (w + w)) m w → BitVec (g + (w + w)) →
      BitVec (g + (w + w)) → Nat) (skip : List (MCell w) → Nat)
    (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w) (k : K) :
    MCell w → List (MCell w) → Nat
  | (none, _), rest => skip rest
  | (some a, ob), rest =>
    mass (words (g + (w + w))) fun key => mass (tapes (words (g + (w + w))) m) fun masks =>
      after rest (tryView hash attack k a ob key masks) key
        (theirKey hash attack k a ob key masks)

/-- The count of the continuation in the real world: the rule `ack` and the continuation receive the
parties' outputs, and new masks from the parties' keys are appended to the reserve. -/
def afterR (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (cont : View (g + (w + w)) m w → BitVec g → BitVec g → List (MCell w) → Nat)
    (rest : List (MCell w)) (v : View (g + (w + w)) m w) (y z : BitVec (g + (w + w))) : Nat :=
  cont v (outOf y) (outOf z) (grown rest (ack v (outOf y) (outOf z)) v.2.2 y z)

/-- The count of the continuation in the comparison world: instead of the parties' outputs all
values of one and the same independent output are substituted. The masks are taken from the parties'
keys, as in the real world. -/
def afterI (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (cont : View (g + (w + w)) m w → BitVec g → BitVec g → List (MCell w) → Nat)
    (rest : List (MCell w)) (v : View (g + (w + w)) m w) (y z : BitVec (g + (w + w))) : Nat :=
  mass (words g) fun u => cont v u u (grown rest (ack v u u) v.2.2 y z)

/-- An adversary's own sending to Bob: the key `key` and the tag `tg`. If Bob has a mask and the
tag matches, the count equals `accept`; otherwise it is the count of the continuation. -/
def trySolo (accept : Nat) (cont : List (MCell w) → Nat) (h : BitVec (g + (w + w)) → BitVec w)
    (key : BitVec (g + (w + w))) (tg : BitVec w) : Option (BitVec w) → List (MCell w) → Nat
  | some b, rest => if tag h b key = tg then accept else cont rest
  | none, rest => cont rest

/-- Real world. The number of variants of Alice's private randomness over all attempts for which the
experiment ends with the verdict "yes". The hash key and the mask reserve are fixed. A step without
an attempt (Alice has no mask) and an adversary's own sending multiply the count by the number of
variants of one attempt, and a leaf that stands before the end multiplies it by the number of
variants of the remaining steps: all paths have equally many variants. -/
def realX (hash : K → BitVec (g + (w + w)) → BitVec w) :
    {r : Nat} → Exp g w m r → K → List (MCell w) → Nat
  | r, .leaf b, _, _ => (if b then 1 else 0) * (roundSize (g + (w + w)) m)^r
  | _, .round i attack ack next idle, k, pool =>
    tryRound (afterR ack (fun v a b ps => realX hash (next v a b) k ps))
      (fun rest => roundSize (g + (w + w)) m *
        realX hash idle k rest)
      hash attack k (modifyAt takeRound (none, none) i pool).1
      (modifyAt takeRound (none, none) i pool).2
  | r+1, .solo i key tg caught next, k, pool =>
    trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(r+1))
      (fun rest => roundSize (g + (w + w)) m * realX hash next k rest) (hash k) key tg
      (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2

/-- Comparison world. The observations and the mask reserve are generated as in the real world, but
the rule `ack` and the continuation receive, instead of the outputs of the attempt, one and the same
independent uniform output for both parties, and Bob never accepts an adversary's own sending (he
does consume the mask under its number). -/
def idealX (hash : K → BitVec (g + (w + w)) → BitVec w) :
    {r : Nat} → Exp g w m r → K → List (MCell w) → Nat
  | r, .leaf b, _, _ => (if b then 1 else 0) * (roundSize (g + (w + w)) m * 2^g)^r
  | _, .round i attack ack next idle, k, pool =>
    tryRound (afterI ack (fun v a b ps => idealX hash (next v a b) k ps))
      (fun rest => roundSize (g + (w + w)) m * 2^g *
        idealX hash idle k rest)
      hash attack k (modifyAt takeRound (none, none) i pool).1
      (modifyAt takeRound (none, none) i pool).2
  | _, .solo i _ _ _ next, k, pool =>
    roundSize (g + (w + w)) m * 2^g * idealX hash next k (modifyAt takeSolo none i pool).2

end Counters

/-! ## Cell symbols and sums over the reserve -/

/-- The kind of a reserve cell: `both` is one and the same uniform mask at both parties; `aOnly`
only at Alice's; `bOnly` only at Bob's; `void` and `gone` at neither (`void` counts `2^w` variants,
`gone` one). -/
inductive MSym where
  | both | aOnly | bOnly | void | gone
deriving DecidableEq

/-- The values of a cell of the given kind. -/
def mconc (w : Nat) : MSym → List (MCell w)
  | .both => (words w).map fun x => (some x, some x)
  | .aOnly => (words w).map fun x => (some x, none)
  | .bOnly => (words w).map fun x => (none, some x)
  | .void => (words w).map fun _ => (none, none)
  | .gone => [(none, none)]

section Sums

variable {K : Type} {g w m : Nat}

/-- Real world with a uniform hash key and a mask reserve of kind `S`. -/
def realSum (keys : List K) (hash : K → BitVec (g + (w + w)) → BitVec w) (S : List MSym)
    {r : Nat} (plan : Exp g w m r) : Nat :=
  mass keys fun k => cellsSum (mconc w) S fun pool => realX hash plan k pool

/-- Comparison world with the same uniform choices. -/
def idealSum (keys : List K) (hash : K → BitVec (g + (w + w)) → BitVec w) (S : List MSym)
    {r : Nat} (plan : Exp g w m r) : Nat :=
  mass keys fun k => cellsSum (mconc w) S fun pool => idealX hash plan k pool

end Sums

/-! ## Normalization of the counts -/

private theorem round_count (L m : Nat) :
    (words L).length * (tapes (words L) m).length = roundSize L m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

private theorem bit_compl (b : Bool) :
    (if b = true then (1 : Nat) else 0) + (if (!b) = true then 1 else 0) = 1 := by
  cases b <;> rfl

section Totals

variable {K : Type} {g w m : Nat}

/-- In the real world the verdicts "yes" and "no" together give all `roundSize^r` variants. -/
theorem realX_compl (hash : K → BitVec (g + (w + w)) → BitVec w) {r : Nat}
    (plan : Exp g w m r) : ∀ (k : K) (pool : List (MCell w)),
      realX hash plan k pool + realX hash plan.neg k pool = (roundSize (g + (w + w)) m)^r := by
  induction plan with
  | @leaf r b =>
    intro k pool
    show (if b = true then 1 else 0) * (roundSize (g + (w + w)) m)^r +
      (if (!b) = true then 1 else 0) * (roundSize (g + (w + w)) m)^r = _
    rw [← Nat.add_mul, bit_compl, Nat.one_mul]
  | @round r i attack ack next idle ih ihIdle =>
    intro k pool
    show tryRound (afterR ack (fun v a b ps => realX hash (next v a b) k ps))
        (fun rest => roundSize (g + (w + w)) m *
          realX hash idle k rest)
        hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 +
      tryRound (afterR ack (fun v a b ps => realX hash (next v a b).neg k ps))
        (fun rest => roundSize (g + (w + w)) m *
          realX hash idle.neg k rest)
        hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 = _
    generalize modifyAt takeRound (none, none) i pool = c
    obtain ⟨⟨oa, ob⟩, rest⟩ := c
    cases oa with
    | none =>
      show roundSize (g + (w + w)) m * realX hash idle k rest +
        roundSize (g + (w + w)) m *
          realX hash idle.neg k rest = _
      rw [← Nat.mul_add, ihIdle, Nat.pow_succ, Nat.mul_comm]
    | some a =>
      show mass (words (g + (w + w))) (fun key => mass (tapes (words (g + (w + w))) m)
          (fun masks => afterR ack (fun v a b ps => realX hash (next v a b) k ps) rest
            (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks))) +
        mass (words (g + (w + w))) (fun key => mass (tapes (words (g + (w + w))) m)
          (fun masks => afterR ack (fun v a b ps => realX hash (next v a b).neg k ps) rest
            (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks))) = _
      refine Eq.trans (mass_add _ _ _).symm ?_
      refine Eq.trans (mass_congr _ (fun key =>
        (mass_add _ _ _).symm.trans (mass_congr _ (fun masks => ih _ _ _ k _)))) ?_
      rw [mass_congr _ (fun _ => mass_const _ _), mass_const, ← Nat.mul_assoc, round_count,
        Nat.pow_succ, Nat.mul_comm]
  | @solo r i key tg caught next ih =>
    intro k pool
    show trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(r+1))
        (fun rest => roundSize (g + (w + w)) m * realX hash next k rest) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2 +
      trySolo ((if (!caught) then 1 else 0) * (roundSize (g + (w + w)) m)^(r+1))
        (fun rest => roundSize (g + (w + w)) m * realX hash next.neg k rest) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2 = _
    generalize modifyAt takeSolo none i pool = c
    obtain ⟨ob, rest⟩ := c
    have cont : roundSize (g + (w + w)) m * realX hash next k rest +
        roundSize (g + (w + w)) m * realX hash next.neg k rest =
          (roundSize (g + (w + w)) m)^(r+1) := by
      rw [← Nat.mul_add, ih, Nat.pow_succ, Nat.mul_comm]
    cases ob with
    | none => exact cont
    | some b =>
      show (if tag (hash k) b key = tg then _ else _) + (if tag (hash k) b key = tg then _ else _)
        = _
      by_cases hit : tag (hash k) b key = tg
      · rw [ite_eq_left hit, ite_eq_left hit, ← Nat.add_mul, bit_compl, Nat.one_mul]
      · rw [ite_eq_right hit, ite_eq_right hit]
        exact cont

/-- In the comparison world the verdicts "yes" and "no" together give all `(roundSize · 2^g)^r`
variants. -/
theorem idealX_compl (hash : K → BitVec (g + (w + w)) → BitVec w) {r : Nat}
    (plan : Exp g w m r) : ∀ (k : K) (pool : List (MCell w)),
      idealX hash plan k pool + idealX hash plan.neg k pool =
        (roundSize (g + (w + w)) m * 2^g)^r := by
  induction plan with
  | @leaf r b =>
    intro k pool
    show (if b = true then 1 else 0) * (roundSize (g + (w + w)) m * 2^g)^r +
      (if (!b) = true then 1 else 0) * (roundSize (g + (w + w)) m * 2^g)^r = _
    rw [← Nat.add_mul, bit_compl, Nat.one_mul]
  | @round r i attack ack next idle ih ihIdle =>
    intro k pool
    show tryRound (afterI ack (fun v a b ps => idealX hash (next v a b) k ps))
        (fun rest => roundSize (g + (w + w)) m * 2^g *
          idealX hash idle k rest)
        hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 +
      tryRound (afterI ack (fun v a b ps => idealX hash (next v a b).neg k ps))
        (fun rest => roundSize (g + (w + w)) m * 2^g *
          idealX hash idle.neg k rest)
        hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 = _
    generalize modifyAt takeRound (none, none) i pool = c
    obtain ⟨⟨oa, ob⟩, rest⟩ := c
    cases oa with
    | none =>
      show roundSize (g + (w + w)) m * 2^g *
          idealX hash idle k rest +
        roundSize (g + (w + w)) m * 2^g *
          idealX hash idle.neg k rest = _
      rw [← Nat.mul_add, ihIdle, Nat.pow_succ, Nat.mul_comm]
    | some a =>
      have pt : ∀ (key : BitVec (g + (w + w))) (masks : Tape (BitVec (g + (w + w))) m),
          afterI ack (fun v a b ps => idealX hash (next v a b) k ps) rest
              (tryView hash attack k a ob key masks) key
              (theirKey hash attack k a ob key masks) +
            afterI ack (fun v a b ps => idealX hash (next v a b).neg k ps) rest
              (tryView hash attack k a ob key masks) key
              (theirKey hash attack k a ob key masks) =
            2^g * (roundSize (g + (w + w)) m * 2^g)^r := by
        intro key masks
        unfold afterI
        rw [← mass_add, mass_congr _ (fun u => ih _ u u k _), mass_const, WC.words_length]
      show mass (words (g + (w + w))) (fun key => mass (tapes (words (g + (w + w))) m)
          (fun masks => afterI ack (fun v a b ps => idealX hash (next v a b) k ps) rest
            (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks))) +
        mass (words (g + (w + w))) (fun key => mass (tapes (words (g + (w + w))) m)
          (fun masks => afterI ack (fun v a b ps => idealX hash (next v a b).neg k ps) rest
            (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks))) = _
      refine Eq.trans (mass_add _ _ _).symm ?_
      refine Eq.trans (mass_congr _ (fun key =>
        (mass_add _ _ _).symm.trans (mass_congr _ (fun masks => pt key masks)))) ?_
      rw [mass_congr _ (fun _ => mass_const _ _), mass_const, ← Nat.mul_assoc, round_count,
        Nat.pow_succ]
      ac_rfl
  | @solo r i key tg caught next ih =>
    intro k pool
    show roundSize (g + (w + w)) m * 2^g * idealX hash next k (modifyAt takeSolo none i pool).2 +
      roundSize (g + (w + w)) m * 2^g *
        idealX hash next.neg k (modifyAt takeSolo none i pool).2 = _
    rw [← Nat.mul_add, ih, Nat.pow_succ, Nat.mul_comm]

theorem realX_le (hash : K → BitVec (g + (w + w)) → BitVec w) {r : Nat} (plan : Exp g w m r)
    (k : K) (pool : List (MCell w)) : realX hash plan k pool ≤ (roundSize (g + (w + w)) m)^r :=
  Nat.le.intro (realX_compl hash plan k pool)

theorem idealX_le (hash : K → BitVec (g + (w + w)) → BitVec w) {r : Nat} (plan : Exp g w m r)
    (k : K) (pool : List (MCell w)) :
    idealX hash plan k pool ≤ (roundSize (g + (w + w)) m * 2^g)^r :=
  Nat.le.intro (idealX_compl hash plan k pool)

/-- Normalization of `realSum`: the total number of variants is
`keys.length · cellsSize · roundSize^r`. -/
theorem realSum_compl (keys : List K) (hash : K → BitVec (g + (w + w)) → BitVec w)
    (S : List MSym) {r : Nat} (plan : Exp g w m r) :
    realSum keys hash S plan + realSum keys hash S plan.neg =
      keys.length * (cellsSize (mconc w) S * (roundSize (g + (w + w)) m)^r) := by
  unfold realSum
  rw [← mass_add]
  have each : ∀ k : K,
      cellsSum (mconc w) S (fun pool => realX hash plan k pool) +
        cellsSum (mconc w) S (fun pool => realX hash plan.neg k pool) =
          cellsSize (mconc w) S * (roundSize (g + (w + w)) m)^r := by
    intro k
    rw [← Confirm.Loss.cellsSum_add,
      Confirm.Loss.cellsSum_congr _ S (fun pool => realX_compl hash plan k pool),
      Confirm.Loss.cellsSum_const]
  rw [mass_congr _ each, mass_const]

/-- Normalization of `idealSum`: the total number of variants is
`keys.length · cellsSize · (roundSize · 2^g)^r`. -/
theorem idealSum_compl (keys : List K) (hash : K → BitVec (g + (w + w)) → BitVec w)
    (S : List MSym) {r : Nat} (plan : Exp g w m r) :
    idealSum keys hash S plan + idealSum keys hash S plan.neg =
      keys.length * (cellsSize (mconc w) S * (roundSize (g + (w + w)) m * 2^g)^r) := by
  unfold idealSum
  rw [← mass_add]
  have each : ∀ k : K,
      cellsSum (mconc w) S (fun pool => idealX hash plan k pool) +
        cellsSum (mconc w) S (fun pool => idealX hash plan.neg k pool) =
          cellsSize (mconc w) S * (roundSize (g + (w + w)) m * 2^g)^r := by
    intro k
    rw [← Confirm.Loss.cellsSum_add,
      Confirm.Loss.cellsSum_congr _ S (fun pool => idealX_compl hash plan k pool),
      Confirm.Loss.cellsSum_const]
  rw [mass_congr _ each, mass_const]

end Totals

/-! ## Sums over the reserve: auxiliary lemmas -/

/-- The kind of the new cell by who received it: Alice (confirmation) and Bob (acceptance). -/
def kindOf : Bool → Bool → MSym
  | true, true => .both
  | true, false => .aOnly
  | false, true => .bOnly
  | false, false => .void

/-- The sum over the values of the new mask equals the sum over the values of a cell of the required
kind. -/
private theorem newCell_sum {w : Nat} (ackA accB : Bool) (Ψ : MCell w → Nat) :
    mass (words w) (fun p => Ψ (newCell ackA accB p p)) =
      mass (mconc w (kindOf ackA accB)) Ψ := by
  cases ackA <;> cases accB <;> exact (mass_map _ _ _).symm

private theorem mconc_length (w : Nat) (c : MSym) (h : c ≠ .gone) : (mconc w c).length = 2^w := by
  cases c
  · exact (List.length_map _).trans (WC.words_length w)
  · exact (List.length_map _).trans (WC.words_length w)
  · exact (List.length_map _).trans (WC.words_length w)
  · exact (List.length_map _).trans (WC.words_length w)
  · exact absurd rfl h

private theorem kindOf_ne_gone (a b : Bool) : kindOf a b ≠ .gone := by
  cases a <;> cases b <;> exact fun h => MSym.noConfusion h

/-- A pointwise bound carries over to the sum over the reserve. -/
private theorem cells_bound {S C : Type} (conc : S → List C) (ss : List S) (c e d : Nat)
    (F H : List C → Nat) (h : ∀ cells, c * F cells ≤ e * H cells + d) :
    c * cellsSum conc ss F ≤ e * cellsSum conc ss H + cellsSize conc ss * d := by
  rw [← Confirm.Loss.cellsSum_scale_left, ← Confirm.Loss.cellsSum_scale_left,
    ← Confirm.Loss.cellsSum_const conc ss d, ← Confirm.Loss.cellsSum_add]
  exact Confirm.Loss.cellsSum_mono conc ss h

section Compare

variable {K : Type} {g w m : Nat}

/-- After a fresh agreed round key the real continuation is the sum over the output `o` of the real
counts with a reserve to which two cells of the required kind are appended. -/
private theorem cmp_real (keys : List K) (hash : K → BitVec (g + (w + w)) → BitVec w) {r : Nat}
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r) (Sg : List MSym)
    (v : View (g + (w + w)) m w) :
    mass keys (fun k' => mass (words (g + (w + w))) (fun y' =>
        cellsSum (mconc w) Sg (fun rest =>
          afterR ack (fun v a b ps => realX hash (next v a b) k' ps) rest v y' y'))) =
      mass (words g) (fun o => realSum keys hash
        (Sg ++ [kindOf (ack v o o) v.2.2, kindOf (ack v o o) v.2.2]) (next v o o)) := by
  rw [mass_congr _ (fun k' => (Confirm.Loss.cellsSum_mass (mconc w) (words (g + (w + w))) Sg
    (fun y' rest => afterR ack (fun v a b ps => realX hash (next v a b) k' ps)
      rest v y' y')).symm)]
  have inner : ∀ (k' : K) (rest : List (MCell w)),
      mass (words (g + (w + w))) (fun y' =>
        afterR ack (fun v a b ps => realX hash (next v a b) k' ps) rest v y' y') =
      mass (words g) (fun o => mass (words w) (fun p1 => mass (words w) (fun p2 =>
        realX hash (next v o o) k'
          (rest ++ [newCell (ack v o o) v.2.2 p1 p1, newCell (ack v o o) v.2.2 p2 p2])))) := by
    intro k' rest
    rw [mass_split]
    apply mass_congr
    intro o
    rw [mass_split]
    apply mass_congr
    intro p1
    apply mass_congr
    intro p2
    unfold afterR grown maskOne maskTwo
    simp only [outOf_joinKey, padOf_joinKey]
  have tail : ∀ (k' : K) (o : BitVec g),
      cellsSum (mconc w) Sg (fun rest => mass (words w) (fun p1 => mass (words w) (fun p2 =>
        realX hash (next v o o) k'
          (rest ++ [newCell (ack v o o) v.2.2 p1 p1, newCell (ack v o o) v.2.2 p2 p2])))) =
      cellsSum (mconc w) (Sg ++ [kindOf (ack v o o) v.2.2, kindOf (ack v o o) v.2.2])
        (fun pool => realX hash (next v o o) k' pool) := by
    intro k' o
    rw [Confirm.Loss.cellsSum_append]
    apply Confirm.Loss.cellsSum_congr
    intro rest
    show _ = mass (mconc w (kindOf (ack v o o) v.2.2)) (fun c1 =>
      mass (mconc w (kindOf (ack v o o) v.2.2)) (fun c2 =>
        realX hash (next v o o) k' (rest ++ [c1, c2])))
    rw [← newCell_sum]
    apply mass_congr
    intro p1
    rw [← newCell_sum]
  unfold realSum
  rw [mass_congr _ (fun k' => Confirm.Loss.cellsSum_congr _ Sg (fun rest => inner k' rest))]
  rw [mass_congr _ (fun k' => Confirm.Loss.cellsSum_mass (mconc w) (words g) Sg _)]
  rw [mass_swap]
  apply mass_congr
  intro o
  apply mass_congr
  intro k'
  exact tail k' o

/-- The same for the comparison world: the factor `2^g` is the unused part of the fresh key. -/
private theorem cmp_ideal (keys : List K) (hash : K → BitVec (g + (w + w)) → BitVec w) {r : Nat}
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r) (Sg : List MSym)
    (v : View (g + (w + w)) m w) :
    mass keys (fun k' => mass (words (g + (w + w))) (fun y' =>
        cellsSum (mconc w) Sg (fun rest =>
          afterI ack (fun v a b ps => idealX hash (next v a b) k' ps) rest v y' y'))) =
      2^g * mass (words g) (fun u => idealSum keys hash
        (Sg ++ [kindOf (ack v u u) v.2.2, kindOf (ack v u u) v.2.2]) (next v u u)) := by
  rw [mass_congr _ (fun k' => (Confirm.Loss.cellsSum_mass (mconc w) (words (g + (w + w))) Sg
    (fun y' rest => afterI ack (fun v a b ps => idealX hash (next v a b) k' ps)
      rest v y' y')).symm)]
  have inner : ∀ (k' : K) (rest : List (MCell w)),
      mass (words (g + (w + w))) (fun y' =>
        afterI ack (fun v a b ps => idealX hash (next v a b) k' ps) rest v y' y') =
      2^g * mass (words g) (fun u => mass (words w) (fun p1 => mass (words w) (fun p2 =>
        idealX hash (next v u u) k'
          (rest ++ [newCell (ack v u u) v.2.2 p1 p1, newCell (ack v u u) v.2.2 p2 p2])))) := by
    intro k' rest
    rw [mass_split]
    have each : ∀ o : BitVec g,
        mass (words (w + w)) (fun q =>
          afterI ack (fun v a b ps => idealX hash (next v a b) k' ps) rest v
            (joinKey o q) (joinKey o q)) =
        mass (words g) (fun u => mass (words w) (fun p1 => mass (words w) (fun p2 =>
          idealX hash (next v u u) k'
            (rest ++ [newCell (ack v u u) v.2.2 p1 p1, newCell (ack v u u) v.2.2 p2 p2])))) := by
      intro o
      rw [mass_split]
      unfold afterI grown maskOne maskTwo
      simp only [padOf_joinKey, outOf_joinKey]
      rw [mass_congr _ (fun p1 => mass_swap (words w) (words g) _)]
      exact mass_swap (words w) (words g) _
    rw [mass_congr _ each, mass_const, WC.words_length]
  have tail : ∀ (k' : K) (u : BitVec g),
      cellsSum (mconc w) Sg (fun rest => mass (words w) (fun p1 => mass (words w) (fun p2 =>
        idealX hash (next v u u) k'
          (rest ++ [newCell (ack v u u) v.2.2 p1 p1, newCell (ack v u u) v.2.2 p2 p2])))) =
      cellsSum (mconc w) (Sg ++ [kindOf (ack v u u) v.2.2, kindOf (ack v u u) v.2.2])
        (fun pool => idealX hash (next v u u) k' pool) := by
    intro k' u
    rw [Confirm.Loss.cellsSum_append]
    apply Confirm.Loss.cellsSum_congr
    intro rest
    show _ = mass (mconc w (kindOf (ack v u u) v.2.2)) (fun c1 =>
      mass (mconc w (kindOf (ack v u u) v.2.2)) (fun c2 =>
        idealX hash (next v u u) k' (rest ++ [c1, c2])))
    rw [← newCell_sum]
    apply mass_congr
    intro p1
    rw [← newCell_sum]
  unfold idealSum
  rw [mass_congr _ (fun k' => Confirm.Loss.cellsSum_congr _ Sg (fun rest => inner k' rest))]
  rw [mass_congr _ (fun k' => Confirm.Loss.cellsSum_scale_left (mconc w) Sg _ (2^g))]
  rw [mass_scale_left]
  congr 1
  rw [mass_congr _ (fun k' => Confirm.Loss.cellsSum_mass (mconc w) (words g) Sg _)]
  rw [mass_swap]
  apply mass_congr
  intro u
  apply mass_congr
  intro k'
  exact tail k' u

end Compare

/-! ## A step of the experiment by cell kind -/

section Nodes

variable {K : Type} {g w m : Nat}

/-- An attempt under a cell of kind `both`: the mask is shared, after the attempt the cell is empty.
-/
private theorem round_at_both (after : List (MCell w) → View (g + (w + w)) m w →
      BitVec (g + (w + w)) → BitVec (g + (w + w)) → Nat) (skip : List (MCell w) → Nat)
    (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w) (k : K)
    (pre post : List MSym) :
    cellsSum (mconc w) (pre ++ .both :: post) (fun pool =>
        tryRound after skip hash attack k (modifyAt takeRound (none, none) pre.length pool).1
          (modifyAt takeRound (none, none) pre.length pool).2) =
      mass (words w) (fun x => cellsSum (mconc w) (pre ++ .gone :: post) (fun rest =>
        mass (words (g + (w + w))) (fun key => mass (tapes (words (g + (w + w))) m)
          (fun masks => after rest (tryView hash attack k x (some x) key masks) key
            (theirKey hash attack k x (some x) key masks))))) := by
  refine Confirm.Loss.cellsSum_step (mconc w) takeRound (none, none) pre .both post (words w)
    (fun _ => .gone) (fun x => (some x, some x)) ?_ (tryRound after skip hash attack k)
  intro Ψ
  show mass ((words w).map fun x => (some x, some x)) _ = _
  rw [mass_map]
  apply mass_congr
  intro x
  exact (Confirm.Loss.mass_single _ _).symm

/-- An attempt under a cell of kind `aOnly`: only Alice has the mask, Bob rejects without checking.
-/
private theorem round_at_aOnly (after : List (MCell w) → View (g + (w + w)) m w →
      BitVec (g + (w + w)) → BitVec (g + (w + w)) → Nat) (skip : List (MCell w) → Nat)
    (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w) (k : K)
    (pre post : List MSym) :
    cellsSum (mconc w) (pre ++ .aOnly :: post) (fun pool =>
        tryRound after skip hash attack k (modifyAt takeRound (none, none) pre.length pool).1
          (modifyAt takeRound (none, none) pre.length pool).2) =
      mass (words w) (fun x => cellsSum (mconc w) (pre ++ .gone :: post) (fun rest =>
        mass (words (g + (w + w))) (fun key => mass (tapes (words (g + (w + w))) m)
          (fun masks => after rest
            (observe attack.taps (split key masks), tag (hash k) x key, false) key key)))) := by
  refine Confirm.Loss.cellsSum_step (mconc w) takeRound (none, none) pre .aOnly post (words w)
    (fun _ => .gone) (fun x => (some x, none)) ?_ (tryRound after skip hash attack k)
  intro Ψ
  show mass ((words w).map fun x => (some x, none)) _ = _
  rw [mass_map]
  apply mass_congr
  intro x
  exact (Confirm.Loss.mass_single _ _).symm

/-- An attempt under a cell in which Alice has no mask: no attempt takes place, the reserve does not
change. -/
private theorem round_at_skip (after : List (MCell w) → View (g + (w + w)) m w →
      BitVec (g + (w + w)) → BitVec (g + (w + w)) → Nat) (skip : List (MCell w) → Nat)
    (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w) (k : K)
    (pre : List MSym) (c : MSym) (post : List MSym) (h1 : c ≠ .both) (h2 : c ≠ .aOnly) :
    cellsSum (mconc w) (pre ++ c :: post) (fun pool =>
        tryRound after skip hash attack k (modifyAt takeRound (none, none) pre.length pool).1
          (modifyAt takeRound (none, none) pre.length pool).2) =
      cellsSum (mconc w) (pre ++ c :: post) skip := by
  refine (Confirm.Loss.cellsSum_step (mconc w) takeRound (none, none) pre c post [()]
    (fun _ => c) (fun _ => (none, none)) ?_ (tryRound after skip hash attack k)).trans
    (Confirm.Loss.mass_single _ _)
  intro Ψ
  rw [Confirm.Loss.mass_single]
  cases c with
  | both => exact absurd rfl h1
  | aOnly => exact absurd rfl h2
  | bOnly =>
    show mass ((words w).map fun x => (none, some x)) _ =
      mass ((words w).map fun x => (none, some x)) _
    rw [mass_map, mass_map]
    rfl
  | void =>
    show mass ((words w).map fun _ => (none, none)) _ =
      mass ((words w).map fun _ => (none, none)) _
    rw [mass_map, mass_map]
    rfl
  | gone => rfl

/-- An attempt under a number past the end of the reserve: no attempt takes place. -/
private theorem round_at_out (after : List (MCell w) → View (g + (w + w)) m w →
      BitVec (g + (w + w)) → BitVec (g + (w + w)) → Nat) (skip : List (MCell w) → Nat)
    (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w) (k : K)
    (S : List MSym) (i : Nat) (h : S.length ≤ i) :
    cellsSum (mconc w) S (fun pool =>
        tryRound after skip hash attack k (modifyAt takeRound (none, none) i pool).1
          (modifyAt takeRound (none, none) i pool).2) =
      cellsSum (mconc w) S skip := by
  apply Confirm.Loss.cellsSum_len
  intro pool len
  rw [Confirm.Loss.modifyAt_ge takeRound (none, none) i pool (by rw [len]; exact h)]
  rfl

/-- The kind of a cell after Bob has consumed his mask. -/
def burnt : MSym → MSym
  | .both => .aOnly
  | .bOnly => .void
  | c => c

private theorem burnt_size (w : Nat) (c : MSym) :
    (mconc w (burnt c)).length = (mconc w c).length := by
  cases c
  · exact (List.length_map _).trans (List.length_map _).symm
  · rfl
  · exact (List.length_map _).trans (List.length_map _).symm
  · rfl
  · rfl

/-- The reserve after an adversary's own sending: Bob consumes the mask under its number. -/
private theorem solo_burn (G : List (MCell w) → Nat) (pre : List MSym) (c : MSym)
    (post : List MSym) :
    cellsSum (mconc w) (pre ++ c :: post) (fun pool =>
        G (modifyAt takeSolo none pre.length pool).2) =
      cellsSum (mconc w) (pre ++ burnt c :: post) G := by
  have e : ∀ pool : List (MCell w), (modifyAt takeSolo none pre.length pool).2 =
      (modifyAt (fun a => ((), (takeSolo a).2)) () pre.length pool).2 := fun pool =>
    (congrArg Prod.snd
      (Confirm.Loss.modifyAt_map takeSolo none (fun _ => ()) pre.length pool)).symm
  rw [Confirm.Loss.cellsSum_congr _ _ (fun pool => congrArg G (e pool))]
  refine (Confirm.Loss.cellsSum_step (mconc w) (fun a => ((), (takeSolo a).2)) () pre c post
    [()] (fun _ => burnt c) (fun _ => ()) ?_ (fun _ rest => G rest)).trans
    (Confirm.Loss.mass_single _ _)
  intro Ψ
  rw [Confirm.Loss.mass_single]
  cases c with
  | both =>
    show mass ((words w).map fun x => (some x, some x)) _ =
      mass ((words w).map fun x => (some x, none)) _
    rw [mass_map, mass_map]
    rfl
  | aOnly =>
    show mass ((words w).map fun x => (some x, none)) _ =
      mass ((words w).map fun x => (some x, none)) _
    rw [mass_map, mass_map]
    rfl
  | bOnly =>
    show mass ((words w).map fun x => (none, some x)) _ =
      mass ((words w).map fun _ => (none, none)) _
    rw [mass_map, mass_map]
    rfl
  | void =>
    show mass ((words w).map fun _ => (none, none)) _ =
      mass ((words w).map fun _ => (none, none)) _
    rw [mass_map, mass_map]
    rfl
  | gone => rfl

/-- An adversary's own sending under a number past the end of the reserve changes nothing. -/
private theorem solo_out (G : List (MCell w) → Nat) (S : List MSym) (i : Nat) (h : S.length ≤ i) :
    cellsSum (mconc w) S (fun pool => G (modifyAt takeSolo none i pool).2) =
      cellsSum (mconc w) S G := by
  apply Confirm.Loss.cellsSum_len
  intro pool len
  rw [Confirm.Loss.modifyAt_ge takeSolo none i pool (by rw [len]; exact h)]

end Nodes

/-! ## Auxiliary lemmas on sums -/

private theorem swap22 {A B C D : Type} (as : List A) (bs : List B) (cs : List C) (ds : List D)
    (f : A → B → C → D → Nat) :
    mass as (fun a => mass bs (fun b => mass cs (fun c => mass ds (fun d => f a b c d)))) =
      mass cs (fun c => mass ds (fun d => mass as (fun a => mass bs (fun b => f a b c d)))) := by
  calc mass as (fun a => mass bs (fun b => mass cs (fun c => mass ds (fun d => f a b c d))))
      = mass as (fun a => mass cs (fun c => mass bs (fun b => mass ds (fun d => f a b c d)))) :=
        mass_congr _ (fun a => mass_swap bs cs _)
    _ = mass cs (fun c => mass as (fun a => mass bs (fun b => mass ds (fun d => f a b c d)))) :=
        mass_swap as cs _
    _ = mass cs (fun c => mass as (fun a => mass ds (fun d => mass bs (fun b => f a b c d)))) :=
        mass_congr _ (fun c => mass_congr _ (fun a => mass_swap bs ds _))
    _ = _ := mass_congr _ (fun c => mass_swap as ds _)

private theorem sum_bound' {X : Type} (xs : List X) (c e d : Nat) (F H : X → Nat)
    (h : ∀ x, c * F x ≤ e * H x + d) : c * mass xs F ≤ e * mass xs H + xs.length * d := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs d, ← mass_add]
  exact mass_mono xs h

private theorem compl4 {A B C D : Type} (as : List A) (bs : List B) (cs : List C) (ds : List D)
    (c : Nat) (f : A → B → C → D → Nat) (h : ∀ a b x d, f a b x d ≤ c) :
    mass as (fun a => mass bs (fun b => mass cs (fun x => mass ds (fun d => c - f a b x d)))) +
      mass as (fun a => mass bs (fun b => mass cs (fun x => mass ds (fun d => f a b x d)))) =
      as.length * (bs.length * (cs.length * (ds.length * c))) := by
  have cancel : ∀ a b x d, c - f a b x d + f a b x d = c :=
    fun a b x d => Nat.sub_add_cancel (h a b x d)
  simp only [← mass_add, cancel, mass_const]

private theorem compl6 {A B C D E F : Type} (as : List A) (bs : List B) (cs : List C)
    (ds : List D) (es : List E) (fs : List F) (c : Nat) (f : A → B → C → D → E → F → Nat)
    (h : ∀ a b x d e y, f a b x d e y ≤ c) :
    mass as (fun a => mass bs (fun b => mass cs (fun x => mass ds (fun d => mass es (fun e =>
        mass fs (fun y => c - f a b x d e y)))))) +
      mass as (fun a => mass bs (fun b => mass cs (fun x => mass ds (fun d => mass es (fun e =>
        mass fs (fun y => f a b x d e y)))))) =
      as.length * (bs.length * (cs.length * (ds.length * (es.length * (fs.length * c))))) := by
  have cancel : ∀ a b x d e y, c - f a b x d e y + f a b x d e y = c :=
    fun a b x d e y => Nat.sub_add_cancel (h a b x d e y)
  simp only [← mass_add, cancel, mass_const]

private theorem rev_arith (D X R Y M S S' allow : Nat) (fwd : D * X ≤ Y + allow)
    (realC : X + R = S) (cmpC : Y + M = S') (size : D * S = S') : M ≤ D * R + allow := by
  have e1 : D * (X + R) = D * X + D * R := Nat.mul_add _ _ _
  rw [realC, size] at e1
  omega

/-- `AuthRound.round_refresh` in the reverse direction: the count after a fresh agreed state is at
most the real one plus the same tolerance. -/
private theorem refresh_rev {K : Type} {L m w share : Nat} {keys : List K}
    {hash : K → BitVec L → BitVec w} (xu : ExactXU keys hash share) (A : Attack L m w)
    (incomplete : tapped A.taps ≤ m) (C : Nat)
    (W : View L m w → K → BitVec L → BitVec L → Nat) (bounded : ∀ v k y z, W v k y z ≤ C) :
    (mass (words L) fun key => mass (tapes (words L) m) fun masks =>
        mass keys fun k => mass (words w) fun pad =>
          mass keys fun k' => mass (words L) fun y' => W (view hash A k pad key masks) k' y' y') ≤
      keys.length * 2^L *
        (mass (words L) fun key => mass (tapes (words L) m) fun masks =>
          mass keys fun k => mass (words w) fun pad =>
            W (view hash A k pad key masks) k key
              (if accepted hash A k pad key masks = true then bobKey hash A k pad key masks
                else key)) +
      2 * C * outcomes keys L m w * (keys.length + 2^L * share) := by
  have fwd := round_refresh xu A incomplete C (fun v k y z => C - W v k y z)
    (fun v k y z => Nat.sub_le _ _)
  have realC := compl4 (words L) (tapes (words L) m) keys (words w) C
    (fun key masks k pad => W (view hash A k pad key masks) k key
      (if accepted hash A k pad key masks = true then bobKey hash A k pad key masks else key))
    (fun key masks k pad => bounded _ _ _ _)
  have cmpC := compl6 (words L) (tapes (words L) m) keys (words w) keys (words L) C
    (fun key masks k pad k' y' => W (view hash A k pad key masks) k' y' y')
    (fun key masks k pad k' y' => bounded _ _ _ _)
  refine rev_arith _ _ _ _ _ _ _ _ fwd realC cmpC ?_
  rw [WC.words_length]
  ac_rfl

/-! ## An attempt under a mask that Bob does not have -/

/-- Sending without a check. Alice sends an attempt under a mask that Bob does not have; the
adversary reads at most `m` of the `m + 1` channels and sees the tag. The tag is covered by a
one-time mask, and the split hides the key, so the observation depends neither on the hash key nor
on the round key: the sum of any function of the observation and the round key, multiplied by `2^L`,
equals the sum in which the round key is replaced by an independent one and the tag by an
independent uniform string. The equality is exact. -/
theorem lone_send {K : Type} {L m w : Nat} (hash : K → BitVec L → BitVec w)
    (taps : Tape Bool (m+1)) (inc : tapped taps ≤ m) (k : K)
    (Φ : View L m w → BitVec L → Nat) :
    2^L * mass (words w) (fun x => mass (words L) (fun key =>
        mass (tapes (words L) m) (fun masks =>
          Φ (observe taps (split key masks), tag (hash k) x key, false) key))) =
      mass (words w) (fun t => mass (words L) (fun key =>
        mass (tapes (words L) m) (fun masks => mass (words L) (fun y' =>
          Φ (observe taps (split key masks), t, false) y')))) := by
  have left : mass (words w) (fun x => mass (words L) (fun key =>
        mass (tapes (words L) m) (fun masks =>
          Φ (observe taps (split key masks), tag (hash k) x key, false) key))) =
      mass (words w) (fun t => mass (tapes (words L) m) (fun masks =>
        mass (words L) (fun y => Φ (observe taps (split 0 masks), t, false) y))) := by
    rw [mass_swap (words w) (words L)]
    have e1 : ∀ key : BitVec L,
        mass (words w) (fun x => mass (tapes (words L) m) (fun masks =>
          Φ (observe taps (split key masks), tag (hash k) x key, false) key)) =
        mass (words w) (fun t => mass (tapes (words L) m) (fun masks =>
          Φ (observe taps (split 0 masks), t, false) key)) := by
      intro key
      have shift := xor_mass (hash k key) (fun t => mass (tapes (words L) m) (fun masks =>
        Φ (observe taps (split key masks), t, false) key))
      refine Eq.trans shift ?_
      apply mass_congr
      intro t
      exact Pairing.observe_sum_free taps inc key (fun o => Φ (o, t, false) key)
    rw [mass_congr _ e1, mass_swap (words L) (words w)]
    apply mass_congr
    intro t
    exact mass_swap (words L) (tapes (words L) m) _
  have right : mass (words w) (fun t => mass (words L) (fun key =>
        mass (tapes (words L) m) (fun masks => mass (words L) (fun y' =>
          Φ (observe taps (split key masks), t, false) y')))) =
      2^L * mass (words w) (fun t => mass (tapes (words L) m) (fun masks =>
        mass (words L) (fun y => Φ (observe taps (split 0 masks), t, false) y))) := by
    rw [← mass_scale_left]
    apply mass_congr
    intro t
    rw [mass_congr _ (fun key => Pairing.observe_sum_free taps inc key
      (fun o => mass (words L) (fun y' => Φ (o, t, false) y')))]
    rw [mass_const, WC.words_length]
  rw [left, right]

/-! ## An adversary's own sending -/

/-- Among all values of the mask the tag of an adversary's own sending matches on exactly one. -/
private theorem one_hit {w : Nat} {C : Type} (a tg : BitVec w) (c : BitVec w → C)
    (Ψ : Bool → C → Nat) (k₀ : Nat) (bound : ∀ o cell, Ψ o cell ≤ k₀) :
    mass (words w) (fun x => Ψ (decide (a ^^^ x = tg)) (c x)) ≤
      1 * k₀ + 1 * mass (words w) (fun x => Ψ false (c x)) := by
  have pt : ∀ x, Ψ (decide (a ^^^ x = tg)) (c x) ≤
      (if x = a ^^^ tg then k₀ else 0) + Ψ false (c x) := by
    intro x
    by_cases hx : a ^^^ x = tg
    · have e : x = a ^^^ tg := by rw [← hx, xor_cancel_left]
      rw [decide_eq_true hx, ite_eq_left e]
      exact Nat.le_trans (bound _ _) (Nat.le_add_right _ _)
    · have ne : ¬ x = a ^^^ tg := fun e => hx (by rw [e, xor_cancel_left])
      rw [decide_eq_false hx, ite_eq_right ne, Nat.zero_add]
      exact Nat.le_refl _
  calc mass (words w) (fun x => Ψ (decide (a ^^^ x = tg)) (c x))
      ≤ mass (words w) (fun x => (if x = a ^^^ tg then k₀ else 0) + Ψ false (c x)) :=
        mass_mono _ pt
    _ = _ := by rw [mass_add, mass_pick (a ^^^ tg) (fun _ => k₀), Nat.one_mul, Nat.one_mul]

section Solo

variable {g w : Nat}

/-- Whether the tag of an adversary's own sending matches Bob's mask. -/
private def hit (h : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w)))
    (tg : BitVec w) : Option (BitVec w) → Bool
  | some b => decide (h key ^^^ b = tg)
  | none => false

private theorem trySolo_hit (accept : Nat) (cont : List (MCell w) → Nat)
    (h : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) :
    trySolo accept cont h key tg ob rest =
      if hit h key tg ob then accept else cont rest := by
  cases ob with
  | none => rfl
  | some b =>
    show (if h key ^^^ b = tg then accept else cont rest) =
      if decide (h key ^^^ b = tg) = true then accept else cont rest
    by_cases hb : h key ^^^ b = tg
    · rw [ite_eq_left hb, ite_eq_left (decide_eq_true hb)]
    · rw [ite_eq_right hb, ite_eq_right (by rw [decide_eq_false hb]; exact Bool.false_ne_true)]

/-- An adversary's own sending under a cell of any kind. If Bob has a mask under this number (kinds
`both` and `bOnly`), the tag matches on exactly one of its `2^w` values; on the others Bob rejects
and consumes the mask. The count is at most the count of the continuation with the consumed mask
plus `k₀` for each set of values of the rest of the reserve. For a cell with Bob's mask this addend
is `1 / 2^w` of all variants; for a cell without Bob's mask the bound holds but is coarser than the
exact one. -/
theorem solo_real_le (accept : Nat) (cont : List (MCell w) → Nat)
    (h : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (pre : List MSym) (c : MSym) (post : List MSym) (k₀ : Nat) (hacc : accept ≤ k₀)
    (hcont : ∀ rest, cont rest ≤ k₀) :
    cellsSum (mconc w) (pre ++ c :: post) (fun pool =>
        trySolo accept cont h key tg (modifyAt takeSolo none pre.length pool).1
          (modifyAt takeSolo none pre.length pool).2) ≤
      1 * (cellsSize (mconc w) pre * (cellsSize (mconc w) post * k₀)) +
        1 * cellsSum (mconc w) (pre ++ burnt c :: post) cont := by
  have e : ∀ pool : List (MCell w),
      trySolo accept cont h key tg (modifyAt takeSolo none pre.length pool).1
          (modifyAt takeSolo none pre.length pool).2 =
        (fun (o : Bool) (rest : List (MCell w)) => if o then accept else cont rest)
          (modifyAt (fun a => (hit h key tg (takeSolo a).1, (takeSolo a).2)) false
            pre.length pool).1
          (modifyAt (fun a => (hit h key tg (takeSolo a).1, (takeSolo a).2)) false
            pre.length pool).2 := by
    intro pool
    have mm := Confirm.Loss.modifyAt_map takeSolo none (hit h key tg) pre.length pool
    rw [show hit h key tg none = false from rfl] at mm
    rw [mm]
    exact trySolo_hit accept cont h key tg _ _
  rw [Confirm.Loss.cellsSum_congr _ _ e]
  refine Confirm.Loss.cellsSum_step_le (mconc w)
    (fun a => (hit h key tg (takeSolo a).1, (takeSolo a).2)) false pre c post (burnt c) false
    1 1 ?_ (fun (o : Bool) (rest : List (MCell w)) => if o then accept else cont rest) k₀ ?_
  · intro Ψ k bound
    cases c with
    | both =>
      show mass ((words w).map fun x => (some x, some x)) _ ≤
        1 * k + 1 * mass ((words w).map fun x => (some x, none)) _
      rw [mass_map, mass_map]
      exact one_hit (h key) tg (fun x => (some x, none)) Ψ k bound
    | bOnly =>
      show mass ((words w).map fun x => (none, some x)) _ ≤
        1 * k + 1 * mass ((words w).map fun _ => (none, none)) _
      rw [mass_map, mass_map]
      exact one_hit (h key) tg (fun _ => (none, none)) Ψ k bound
    | aOnly =>
      show mass ((words w).map fun x => (some x, none)) _ ≤
        1 * k + 1 * mass ((words w).map fun x => (some x, none)) _
      rw [mass_map, mass_map, Nat.one_mul, Nat.one_mul]
      exact Nat.le_add_left _ _
    | void =>
      show mass ((words w).map fun _ => (none, none)) _ ≤
        1 * k + 1 * mass ((words w).map fun _ => (none, none)) _
      rw [mass_map, mass_map, Nat.one_mul, Nat.one_mul]
      exact Nat.le_add_left _ _
    | gone =>
      show mass [(none, none)] _ ≤ 1 * k + 1 * mass [(none, none)] _
      rw [Nat.one_mul, Nat.one_mul]
      exact Nat.le_add_left _ _
  · intro o cells
    cases o
    · exact hcont cells
    · exact hacc

/-- An adversary's own sending under a cell in which Bob has no mask: Bob rejects, the reserve does
not change. -/
private theorem solo_real_dead (accept : Nat) (cont : List (MCell w) → Nat)
    (h : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (pre : List MSym) (c : MSym) (post : List MSym) (h1 : c ≠ .both) (h2 : c ≠ .bOnly) :
    cellsSum (mconc w) (pre ++ c :: post) (fun pool =>
        trySolo accept cont h key tg (modifyAt takeSolo none pre.length pool).1
          (modifyAt takeSolo none pre.length pool).2) =
      cellsSum (mconc w) (pre ++ c :: post) cont := by
  refine (Confirm.Loss.cellsSum_step (mconc w) takeSolo none pre c post [()]
    (fun _ => c) (fun _ => none) ?_ (trySolo accept cont h key tg)).trans
    (Confirm.Loss.mass_single _ _)
  intro Ψ
  rw [Confirm.Loss.mass_single]
  cases c with
  | both => exact absurd rfl h1
  | bOnly => exact absurd rfl h2
  | aOnly =>
    show mass ((words w).map fun x => (some x, none)) _ =
      mass ((words w).map fun x => (some x, none)) _
    rw [mass_map, mass_map]
    rfl
  | void =>
    show mass ((words w).map fun _ => (none, none)) _ =
      mass ((words w).map fun _ => (none, none)) _
    rw [mass_map, mass_map]
    rfl
  | gone => rfl

/-- An adversary's own sending under a number past the end of the reserve: Bob rejects. -/
private theorem solo_real_out (accept : Nat) (cont : List (MCell w) → Nat)
    (h : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (S : List MSym) (i : Nat) (hi : S.length ≤ i) :
    cellsSum (mconc w) S (fun pool =>
        trySolo accept cont h key tg (modifyAt takeSolo none i pool).1
          (modifyAt takeSolo none i pool).2) =
      cellsSum (mconc w) S cont := by
  apply Confirm.Loss.cellsSum_len
  intro pool len
  rw [Confirm.Loss.modifyAt_ge takeSolo none i pool (by rw [len]; exact hi)]
  rfl

end Solo

/-! ## Tolerance -/

/-- The tolerance over `r` steps per unit of reserve size, as an absolute count. The closed form is
`slack_closed`; as a fraction this is `4r · (1 / 2^(g+2w) + share / keys.length)`. -/
def slack {K : Type} (keys : List K) (share g w m : Nat) : Nat → Nat
  | 0 => 0
  | r+1 =>
    (keys.length * 2^(g + (w + w)))^r *
        (2 * (2^g * (roundSize (g + (w + w)) m * 2^g)^r) *
          (roundSize (g + (w + w)) m * keys.length) *
          (keys.length + 2^(g + (w + w)) * share)) +
      (keys.length * 2^(g + (w + w)))^r * (2^g)^(r+1) *
        (2 * (roundSize (g + (w + w)) m)^r * (roundSize (g + (w + w)) m * keys.length) *
          (keys.length + 2^(g + (w + w)) * share)) +
      roundSize (g + (w + w)) m * keys.length * ((2^g)^2 * (2^w)^2 * slack keys share g w m r)

/-! ## Arithmetic of a step -/

private theorem point_arith (Dr Gr G A B σ W sr : Nat)
    (sm : Dr * Gr * A ≤ Dr * B + G * (σ * (W * (W * 1)) * sr)) :
    Dr * (Gr * G) * A ≤ Dr * (G * B) + G^2 * (W^2 * σ * sr) := by
  have h := Nat.mul_le_mul_left G sm
  have el : Dr * (Gr * G) * A = G * (Dr * Gr * A) := by ac_rfl
  have er : Dr * (G * B) + G^2 * (W^2 * σ * sr) =
      G * (Dr * B + G * (σ * (W * (W * 1)) * sr)) := by
    rw [Nat.mul_add, Nat.pow_two, Nat.pow_two, Nat.mul_one]
    congr 1 <;> ac_rfl
  rw [el, er]
  exact h

private theorem step_arith (D Gs Dr Rn In CmpR CmpI aR aI s4 : Nat)
    (hR : D * Rn ≤ CmpR + aR) (hI : CmpI ≤ D * In + aI)
    (summed : Dr * Gs * CmpR ≤ Dr * CmpI + s4) :
    Dr * D * Gs * Rn ≤ Dr * D * In + (Dr * aI + Dr * Gs * aR + s4) := by
  have e1 : Dr * D * Gs * Rn = Dr * Gs * (D * Rn) := by ac_rfl
  have s1 : Dr * Gs * (D * Rn) ≤ Dr * Gs * (CmpR + aR) := Nat.mul_le_mul_left _ hR
  have e2 : Dr * Gs * (CmpR + aR) = Dr * Gs * CmpR + Dr * Gs * aR := Nat.mul_add _ _ _
  have s2 : Dr * CmpI ≤ Dr * (D * In + aI) := Nat.mul_le_mul_left _ hI
  have e3 : Dr * (D * In + aI) = Dr * D * In + Dr * aI := by rw [Nat.mul_add, Nat.mul_assoc]
  omega

private theorem both_fin (Dr Gs σ CI Rr A B Kn W E G s : Nat) :
    Dr * (σ * (2 * CI * (A * B * Kn * W) * E)) +
        Dr * Gs * (σ * (2 * Rr * (A * B * Kn * W) * E)) +
        A * (B * (Kn * (W * (G^2 * (W^2 * σ * s))))) =
      W * σ * (Dr * (2 * CI * (A * B * Kn) * E) + Dr * Gs * (2 * Rr * (A * B * Kn) * E) +
        A * B * Kn * (G^2 * W^2 * s)) := by
  rw [Nat.mul_add, Nat.mul_add]
  congr 1
  · congr 1 <;> ac_rfl
  · ac_rfl

section Steps

variable {K : Type} {g w m share : Nat} {keys : List K}
  {hash : K → BitVec (g + (w + w)) → BitVec w}

private theorem afterI_le {r : Nat}
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r) (k : K)
    (rest : List (MCell w)) (v : View (g + (w + w)) m w) (y z : BitVec (g + (w + w))) :
    afterI ack (fun v a b ps => idealX hash (next v a b) k ps) rest v y z ≤
      2^g * (roundSize (g + (w + w)) m * 2^g)^r := by
  unfold afterI
  calc _ ≤ mass (words g) (fun _ => (roundSize (g + (w + w)) m * 2^g)^r) :=
        mass_mono _ (fun u => idealX_le hash _ k _)
    _ = _ := by rw [mass_const, WC.words_length]

private theorem size_both (pre post : List MSym) :
    cellsSize (mconc w) (pre ++ .both :: post) =
      2^w * cellsSize (mconc w) (pre ++ .gone :: post) := by
  rw [Confirm.Loss.cellsSize_at, Confirm.Loss.cellsSize_at]
  show (mconc w .both).length * _ = 2^w * (1 * _)
  rw [Nat.one_mul, mconc_length w .both (fun h => MSym.noConfusion h)]

private theorem size_aOnly (pre post : List MSym) :
    cellsSize (mconc w) (pre ++ .aOnly :: post) =
      2^w * cellsSize (mconc w) (pre ++ .gone :: post) := by
  rw [Confirm.Loss.cellsSize_at, Confirm.Loss.cellsSize_at]
  show (mconc w .aOnly).length * _ = 2^w * (1 * _)
  rw [Nat.one_mul, mconc_length w .aOnly (fun h => MSym.noConfusion h)]

/-- The node of an attempt under a shared mask in a form to which `round_refresh` applies: the sums
over the key, the split masks, the hash key and the shared mask stand under the sum over the rest of
the reserve. -/
private theorem both_form
    (after : K → List (MCell w) → View (g + (w + w)) m w → BitVec (g + (w + w)) →
      BitVec (g + (w + w)) → Nat) (skip : K → List (MCell w) → Nat)
    (attack : Attack (g + (w + w)) m w) (pre post : List MSym) :
    mass keys (fun k => cellsSum (mconc w) (pre ++ .both :: post) (fun pool =>
        tryRound (after k) (skip k) hash attack k
          (modifyAt takeRound (none, none) pre.length pool).1
          (modifyAt takeRound (none, none) pre.length pool).2)) =
      cellsSum (mconc w) (pre ++ .gone :: post) (fun rest =>
        mass (words (g + (w + w))) fun key => mass (tapes (words (g + (w + w))) m) fun masks =>
          mass keys fun k => mass (words w) fun x =>
            after k rest (view hash attack k x key masks) key
              (if accepted hash attack k x key masks = true
                then bobKey hash attack k x key masks else key)) := by
  rw [mass_congr _ (fun k => round_at_both (after k) (skip k) hash attack k pre post)]
  rw [mass_congr _ (fun k => (Confirm.Loss.cellsSum_mass (mconc w) (words w)
    (pre ++ .gone :: post) _).symm)]
  rw [← Confirm.Loss.cellsSum_mass]
  apply Confirm.Loss.cellsSum_congr
  intro rest
  exact swap22 keys (words w) (words (g + (w + w))) (tapes (words (g + (w + w))) m) _

/-- The bound for one observation: the induction hypothesis summed over the output. -/
private theorem point_step {r : Nat}
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r) (Sg : List MSym)
    (Dr Gr sr : Nat)
    (ih : ∀ v a b (S : List MSym), Dr * Gr * realSum keys hash S (next v a b) ≤
      Dr * idealSum keys hash S (next v a b) + cellsSize (mconc w) S * sr)
    (v : View (g + (w + w)) m w) :
    Dr * (Gr * 2^g) * mass (words g) (fun o => realSum keys hash
        (Sg ++ [kindOf (ack v o o) v.2.2, kindOf (ack v o o) v.2.2]) (next v o o)) ≤
      Dr * (2^g * mass (words g) (fun u => idealSum keys hash
        (Sg ++ [kindOf (ack v u u) v.2.2, kindOf (ack v u u) v.2.2]) (next v u u))) +
        (2^g)^2 * ((2^w)^2 * cellsSize (mconc w) Sg * sr) := by
  have size : ∀ o : BitVec g,
      cellsSize (mconc w) (Sg ++ [kindOf (ack v o o) v.2.2, kindOf (ack v o o) v.2.2]) =
        cellsSize (mconc w) Sg * (2^w * (2^w * 1)) := by
    intro o
    rw [Confirm.Loss.cellsSize_append]
    show _ * ((mconc w _).length * ((mconc w _).length * 1)) = _
    rw [mconc_length w _ (kindOf_ne_gone _ _)]
  have sm := sum_bound' (words g) (Dr * Gr) Dr (cellsSize (mconc w) Sg * (2^w * (2^w * 1)) * sr)
    (fun o => realSum keys hash
      (Sg ++ [kindOf (ack v o o) v.2.2, kindOf (ack v o o) v.2.2]) (next v o o))
    (fun u => idealSum keys hash
      (Sg ++ [kindOf (ack v u u) v.2.2, kindOf (ack v u u) v.2.2]) (next v u u))
    (fun o => by
      have h := ih v o o (Sg ++ [kindOf (ack v o o) v.2.2, kindOf (ack v o o) v.2.2])
      rw [size o] at h
      exact h)
  rw [WC.words_length] at sm
  exact point_arith _ _ _ _ _ _ _ _ sm

/-- Induction step: an attempt under a shared mask. Two applications of `round_refresh` (the real
continuation is moved to the comparison world, the ideal one is brought back from it), between them
the induction hypothesis for a fresh state; the rest of the reserve is a parameter. -/
private theorem step_both (xu : ExactXU keys hash share) {r : Nat}
    (attack : Attack (g + (w + w)) m w) (hA : tapped attack.taps ≤ m)
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r)
    (idle : Exp g w m r) (pre post : List MSym)
    (ih : ∀ v a b (S : List MSym),
      (keys.length * 2^(g + (w + w)))^r * (2^g)^r * realSum keys hash S (next v a b) ≤
        (keys.length * 2^(g + (w + w)))^r * idealSum keys hash S (next v a b) +
          cellsSize (mconc w) S * slack keys share g w m r) :
    (keys.length * 2^(g + (w + w)))^(r+1) * (2^g)^(r+1) *
        realSum keys hash (pre ++ .both :: post) (.round pre.length attack ack next idle) ≤
      (keys.length * 2^(g + (w + w)))^(r+1) *
        idealSum keys hash (pre ++ .both :: post) (.round pre.length attack ack next idle) +
        cellsSize (mconc w) (pre ++ .both :: post) * slack keys share g w m (r+1) := by
  have realForm : realSum keys hash (pre ++ .both :: post)
        (.round pre.length attack ack next idle) =
      cellsSum (mconc w) (pre ++ .gone :: post) (fun rest =>
        mass (words (g + (w + w))) fun key => mass (tapes (words (g + (w + w))) m) fun masks =>
          mass keys fun k => mass (words w) fun x =>
            afterR ack (fun v a b ps => realX hash (next v a b) k ps) rest
              (view hash attack k x key masks) key
              (if accepted hash attack k x key masks = true
                then bobKey hash attack k x key masks else key)) :=
    both_form (fun k => afterR ack (fun v a b ps => realX hash (next v a b) k ps))
      (fun k rest => roundSize (g + (w + w)) m *
        realX hash idle k rest) attack pre post
  have idealForm : idealSum keys hash (pre ++ .both :: post)
        (.round pre.length attack ack next idle) =
      cellsSum (mconc w) (pre ++ .gone :: post) (fun rest =>
        mass (words (g + (w + w))) fun key => mass (tapes (words (g + (w + w))) m) fun masks =>
          mass keys fun k => mass (words w) fun x =>
            afterI ack (fun v a b ps => idealX hash (next v a b) k ps) rest
              (view hash attack k x key masks) key
              (if accepted hash attack k x key masks = true
                then bobKey hash attack k x key masks else key)) :=
    both_form (fun k => afterI ack (fun v a b ps => idealX hash (next v a b) k ps))
      (fun k rest => roundSize (g + (w + w)) m * 2^g *
        idealX hash idle k rest) attack pre post
  have hR := cells_bound (mconc w) (pre ++ .gone :: post) (keys.length * 2^(g + (w + w))) 1
    (2 * (roundSize (g + (w + w)) m)^r * outcomes keys (g + (w + w)) m w *
      (keys.length + 2^(g + (w + w)) * share))
    (fun rest =>
      mass (words (g + (w + w))) fun key => mass (tapes (words (g + (w + w))) m) fun masks =>
        mass keys fun k => mass (words w) fun x =>
          afterR ack (fun v a b ps => realX hash (next v a b) k ps) rest
            (view hash attack k x key masks) key
            (if accepted hash attack k x key masks = true
              then bobKey hash attack k x key masks else key))
    (fun rest =>
      mass (words (g + (w + w))) fun key => mass (tapes (words (g + (w + w))) m) fun masks =>
        mass keys fun k => mass (words w) fun x =>
          mass keys fun k' => mass (words (g + (w + w))) fun y' =>
            afterR ack (fun v a b ps => realX hash (next v a b) k' ps) rest
              (view hash attack k x key masks) y' y')
    (fun rest => by
      rw [Nat.one_mul]
      exact round_refresh xu attack hA ((roundSize (g + (w + w)) m)^r)
        (fun v k y z => afterR ack (fun v a b ps => realX hash (next v a b) k ps) rest v y z)
        (fun v k y z => realX_le hash _ k _))
  rw [← realForm, Nat.one_mul] at hR
  simp only [Confirm.Loss.cellsSum_mass, cmp_real] at hR
  have hI := cells_bound (mconc w) (pre ++ .gone :: post) 1 (keys.length * 2^(g + (w + w)))
    (2 * (2^g * (roundSize (g + (w + w)) m * 2^g)^r) * outcomes keys (g + (w + w)) m w *
      (keys.length + 2^(g + (w + w)) * share))
    (fun rest =>
      mass (words (g + (w + w))) fun key => mass (tapes (words (g + (w + w))) m) fun masks =>
        mass keys fun k => mass (words w) fun x =>
          mass keys fun k' => mass (words (g + (w + w))) fun y' =>
            afterI ack (fun v a b ps => idealX hash (next v a b) k' ps) rest
              (view hash attack k x key masks) y' y')
    (fun rest =>
      mass (words (g + (w + w))) fun key => mass (tapes (words (g + (w + w))) m) fun masks =>
        mass keys fun k => mass (words w) fun x =>
          afterI ack (fun v a b ps => idealX hash (next v a b) k ps) rest
            (view hash attack k x key masks) key
            (if accepted hash attack k x key masks = true
              then bobKey hash attack k x key masks else key))
    (fun rest => by
      rw [Nat.one_mul]
      exact refresh_rev xu attack hA (2^g * (roundSize (g + (w + w)) m * 2^g)^r)
        (fun v k y z => afterI ack (fun v a b ps => idealX hash (next v a b) k ps) rest v y z)
        (fun v k y z => afterI_le ack next k rest v y z))
  rw [← idealForm, Nat.one_mul] at hI
  simp only [Confirm.Loss.cellsSum_mass, cmp_ideal] at hI
  have summed := sum_bound' (words (g + (w + w))) _ _ _ _ _ (fun key =>
    sum_bound' (tapes (words (g + (w + w))) m) _ _ _ _ _ (fun masks =>
      sum_bound' keys _ _ _ _ _ (fun k =>
        sum_bound' (words w) _ _ _ _ _ (fun x =>
          point_step ack next (pre ++ .gone :: post) ((keys.length * 2^(g + (w + w)))^r)
            ((2^g)^r) (slack keys share g w m r) ih (view hash attack k x key masks)))))
  have fin := step_arith (keys.length * 2^(g + (w + w))) ((2^g)^r * 2^g)
    ((keys.length * 2^(g + (w + w)))^r) _ _ _ _ _ _ _ hR hI summed
  rw [Nat.pow_succ, Nat.pow_succ]
  refine Nat.le_trans fin (Nat.add_le_add_left (Nat.le_of_eq ?_) _)
  rw [size_both, slack, WC.words_length, WC.tapes_length, WC.words_length, WC.words_length,
    Nat.pow_succ (2^g) r]
  unfold outcomes roundSize
  exact both_fin _ _ _ _ _ _ _ _ _ _ _ _


private theorem two_pow (g w : Nat) : (2 : Nat)^(g + (w + w)) = 2^g * (2^w * 2^w) := by
  rw [Nat.pow_add, Nat.pow_add]

private theorem aOnly_arith (Dr Gs Kn A X Y CR CI s3 : Nat) (hR : A * X = CR)
    (hI : A * Y = CI) (summed : Dr * Gs * CR ≤ Dr * CI + s3) :
    Dr * (Kn * A) * Gs * X ≤ Dr * (Kn * A) * Y + Kn * s3 := by
  have h := Nat.mul_le_mul_left Kn summed
  rw [← hR, ← hI] at h
  have el : Dr * (Kn * A) * Gs * X = Kn * (Dr * Gs * (A * X)) := by ac_rfl
  have er : Kn * (Dr * (A * Y) + s3) = Dr * (Kn * A) * Y + Kn * s3 := by
    rw [Nat.mul_add]
    congr 1
    ac_rfl
  rw [el, ← er]
  exact h

private theorem aOnly_fin (Kn W A B G σ s T1 T2 : Nat) :
    Kn * (W * (A * (B * (G^2 * (W^2 * σ * s))))) ≤
      W * σ * (T1 + T2 + A * B * Kn * (G^2 * W^2 * s)) := by
  rw [Nat.mul_add]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_left _ _)
  ac_rfl

private theorem skip_arith (Dr Gr G W Kn Rn X₀ Y₀ σ s T : Nat)
    (ih : Dr * Gr * X₀ ≤ Dr * Y₀ + σ * s) :
    Dr * (Kn * (G * (W * W))) * (Gr * G) * (Rn * X₀) ≤
      Dr * (Kn * (G * (W * W))) * (Rn * G * Y₀) + σ * (T + Rn * Kn * (G^2 * W^2 * s)) := by
  have h := Nat.mul_le_mul_left (Kn * (G * (W * W)) * G * Rn) ih
  have el : Dr * (Kn * (G * (W * W))) * (Gr * G) * (Rn * X₀) =
      Kn * (G * (W * W)) * G * Rn * (Dr * Gr * X₀) := by ac_rfl
  have er : Kn * (G * (W * W)) * G * Rn * (Dr * Y₀ + σ * s) =
      Dr * (Kn * (G * (W * W))) * (Rn * G * Y₀) + σ * (Rn * Kn * (G^2 * W^2 * s)) := by
    rw [Nat.mul_add, Nat.pow_two, Nat.pow_two]
    congr 1 <;> ac_rfl
  rw [el, Nat.mul_add σ]
  rw [er] at h
  omega

private theorem solo_arith (Dr Gr G W Kn Rn Rr share X X₀ Y₀ σ1 σ2 s T1 : Nat)
    (hK : Kn = share * W) (hX : X ≤ Kn * (σ1 * (σ2 * (Rr * Rn))) + Rn * X₀)
    (ih : Dr * Gr * X₀ ≤ Dr * Y₀ + W * (σ1 * σ2) * s) :
    Dr * (Kn * (G * (W * W))) * (Gr * G) * X ≤
      Dr * (Kn * (G * (W * W))) * (Rn * G * Y₀) +
        W * (σ1 * σ2) * (T1 + Dr * (Gr * G) *
          (2 * Rr * (Rn * Kn) * (Kn + G * (W * W) * share)) + Rn * Kn * (G^2 * W^2 * s)) := by
  have s1 := Nat.mul_le_mul_left (Dr * (Kn * (G * (W * W))) * (Gr * G)) hX
  rw [Nat.mul_add] at s1
  have main := skip_arith Dr Gr G W Kn Rn X₀ Y₀ (W * (σ1 * σ2)) s 0 ih
  rw [Nat.zero_add] at main
  have base : Kn * (G * (W * W)) ≤ W * (2 * (Kn + G * (W * W) * share)) := by
    subst hK
    have e : W * (2 * (share * W + G * (W * W) * share)) =
        2 * (W * (share * W)) + 2 * (share * W * (G * (W * W))) := by
      rw [Nat.mul_add, Nat.mul_add]
      congr 1 <;> ac_rfl
    rw [e]
    omega
  have err : Dr * (Kn * (G * (W * W))) * (Gr * G) * (Kn * (σ1 * (σ2 * (Rr * Rn)))) ≤
      W * (σ1 * σ2) * (Dr * (Gr * G) *
        (2 * Rr * (Rn * Kn) * (Kn + G * (W * W) * share))) := by
    have h := Nat.mul_le_mul_left (Dr * (Gr * G) * Rr * Rn * Kn * (σ1 * σ2)) base
    have el : Dr * (Kn * (G * (W * W))) * (Gr * G) * (Kn * (σ1 * (σ2 * (Rr * Rn)))) =
        Dr * (Gr * G) * Rr * Rn * Kn * (σ1 * σ2) * (Kn * (G * (W * W))) := by ac_rfl
    have er : W * (σ1 * σ2) * (Dr * (Gr * G) *
          (2 * Rr * (Rn * Kn) * (Kn + G * (W * W) * share))) =
        Dr * (Gr * G) * Rr * Rn * Kn * (σ1 * σ2) *
          (W * (2 * (Kn + G * (W * W) * share))) := by ac_rfl
    rw [el, er]
    exact h
  rw [Nat.mul_add (W * (σ1 * σ2)), Nat.mul_add (W * (σ1 * σ2))]
  omega

/-- The node of an attempt under a mask that only Alice has, after the exact replacement
`lone_send`: the sums over the tag, the key and the split masks stand outside. -/
private theorem aOnly_form
    (after : K → List (MCell w) → View (g + (w + w)) m w → BitVec (g + (w + w)) →
      BitVec (g + (w + w)) → Nat) (skip : K → List (MCell w) → Nat)
    (attack : Attack (g + (w + w)) m w) (hA : tapped attack.taps ≤ m) (pre post : List MSym) :
    2^(g + (w + w)) * mass keys (fun k =>
        cellsSum (mconc w) (pre ++ .aOnly :: post) (fun pool =>
          tryRound (after k) (skip k) hash attack k
            (modifyAt takeRound (none, none) pre.length pool).1
            (modifyAt takeRound (none, none) pre.length pool).2)) =
      mass (words w) (fun t => mass (words (g + (w + w))) (fun key =>
        mass (tapes (words (g + (w + w))) m) (fun masks =>
          mass keys (fun k => mass (words (g + (w + w))) (fun y' =>
            cellsSum (mconc w) (pre ++ .gone :: post) (fun rest =>
              after k rest (observe attack.taps (split key masks), t, false) y' y')))))) := by
  rw [← mass_scale_left]
  have each : ∀ k : K,
      2^(g + (w + w)) * cellsSum (mconc w) (pre ++ .aOnly :: post) (fun pool =>
        tryRound (after k) (skip k) hash attack k
          (modifyAt takeRound (none, none) pre.length pool).1
          (modifyAt takeRound (none, none) pre.length pool).2) =
      mass (words w) (fun t => mass (words (g + (w + w))) (fun key =>
        mass (tapes (words (g + (w + w))) m) (fun masks =>
          mass (words (g + (w + w))) (fun y' =>
            cellsSum (mconc w) (pre ++ .gone :: post) (fun rest =>
              after k rest (observe attack.taps (split key masks), t, false) y' y'))))) := by
    intro k
    rw [round_at_aOnly (after k) (skip k) hash attack k pre post,
      ← Confirm.Loss.cellsSum_mass, ← Confirm.Loss.cellsSum_scale_left,
      Confirm.Loss.cellsSum_congr _ _ (fun rest =>
        lone_send hash attack.taps hA k (fun v y => after k rest v y y))]
    simp only [Confirm.Loss.cellsSum_mass]
  rw [mass_congr _ each, mass_swap keys (words w)]
  apply mass_congr
  intro t
  rw [mass_swap keys (words (g + (w + w)))]
  apply mass_congr
  intro key
  exact mass_swap keys (tapes (words (g + (w + w))) m) _

/-- Induction step: an attempt under a mask that only Alice has. The tolerance does not grow: the
replacement of the round key by an independent one is exact here. -/
private theorem step_aOnly {r : Nat}
    (attack : Attack (g + (w + w)) m w) (hA : tapped attack.taps ≤ m)
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r)
    (idle : Exp g w m r) (pre post : List MSym)
    (ih : ∀ v a b (S : List MSym),
      (keys.length * 2^(g + (w + w)))^r * (2^g)^r * realSum keys hash S (next v a b) ≤
        (keys.length * 2^(g + (w + w)))^r * idealSum keys hash S (next v a b) +
          cellsSize (mconc w) S * slack keys share g w m r) :
    (keys.length * 2^(g + (w + w)))^(r+1) * (2^g)^(r+1) *
        realSum keys hash (pre ++ .aOnly :: post) (.round pre.length attack ack next idle) ≤
      (keys.length * 2^(g + (w + w)))^(r+1) *
        idealSum keys hash (pre ++ .aOnly :: post) (.round pre.length attack ack next idle) +
        cellsSize (mconc w) (pre ++ .aOnly :: post) * slack keys share g w m (r+1) := by
  have hR : 2^(g + (w + w)) * realSum keys hash (pre ++ .aOnly :: post)
        (.round pre.length attack ack next idle) = _ :=
    aOnly_form (fun k => afterR ack (fun v a b ps => realX hash (next v a b) k ps))
      (fun k rest => roundSize (g + (w + w)) m *
        realX hash idle k rest) attack hA pre post
  simp only [cmp_real] at hR
  have hI : 2^(g + (w + w)) * idealSum keys hash (pre ++ .aOnly :: post)
        (.round pre.length attack ack next idle) = _ :=
    aOnly_form (fun k => afterI ack (fun v a b ps => idealX hash (next v a b) k ps))
      (fun k rest => roundSize (g + (w + w)) m * 2^g *
        idealX hash idle k rest) attack hA pre post
  simp only [cmp_ideal] at hI
  have summed := sum_bound' (words w) _ _ _ _ _ (fun t =>
    sum_bound' (words (g + (w + w))) _ _ _ _ _ (fun key =>
      sum_bound' (tapes (words (g + (w + w))) m) _ _ _ _ _ (fun masks =>
        point_step ack next (pre ++ .gone :: post) ((keys.length * 2^(g + (w + w)))^r)
          ((2^g)^r) (slack keys share g w m r) ih
          (observe attack.taps (split key masks), t, false))))
  have fin := aOnly_arith ((keys.length * 2^(g + (w + w)))^r) ((2^g)^r * 2^g) keys.length
    (2^(g + (w + w))) _ _ _ _ _ hR hI summed
  rw [Nat.pow_succ, Nat.pow_succ]
  refine Nat.le_trans fin (Nat.add_le_add_left ?_ _)
  rw [size_aOnly, slack, WC.words_length, WC.tapes_length, WC.words_length]
  unfold roundSize
  exact aOnly_fin _ _ _ _ _ _ _ _ _

/-- Induction step: no attempt takes place (Alice has no mask under this number). -/
private theorem step_skip {r : Nat} (i : Nat)
    (attack : Attack (g + (w + w)) m w)
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r)
    (idle : Exp g w m r) (S : List MSym)
    (hskip : ∀ (after : List (MCell w) → View (g + (w + w)) m w → BitVec (g + (w + w)) →
        BitVec (g + (w + w)) → Nat) (skip : List (MCell w) → Nat) (k : K),
      cellsSum (mconc w) S (fun pool =>
        tryRound after skip hash attack k (modifyAt takeRound (none, none) i pool).1
          (modifyAt takeRound (none, none) i pool).2) = cellsSum (mconc w) S skip)
    (ih : (keys.length * 2^(g + (w + w)))^r * (2^g)^r *
        realSum keys hash S idle ≤
      (keys.length * 2^(g + (w + w)))^r *
        idealSum keys hash S idle +
        cellsSize (mconc w) S * slack keys share g w m r) :
    (keys.length * 2^(g + (w + w)))^(r+1) * (2^g)^(r+1) *
        realSum keys hash S (.round i attack ack next idle) ≤
      (keys.length * 2^(g + (w + w)))^(r+1) *
        idealSum keys hash S (.round i attack ack next idle) +
        cellsSize (mconc w) S * slack keys share g w m (r+1) := by
  have hX : realSum keys hash S (.round i attack ack next idle) =
      roundSize (g + (w + w)) m *
        realSum keys hash S idle := by
    refine Eq.trans (mass_congr _ (fun k =>
      hskip (afterR ack (fun v a b ps => realX hash (next v a b) k ps))
        (fun rest => roundSize (g + (w + w)) m *
          realX hash idle k rest) k)) ?_
    unfold realSum
    rw [mass_congr _ (fun k => Confirm.Loss.cellsSum_scale_left (mconc w) S _ _),
      mass_scale_left]
  have hY : idealSum keys hash S (.round i attack ack next idle) =
      roundSize (g + (w + w)) m * 2^g *
        idealSum keys hash S idle := by
    refine Eq.trans (mass_congr _ (fun k =>
      hskip (afterI ack (fun v a b ps => idealX hash (next v a b) k ps))
        (fun rest => roundSize (g + (w + w)) m * 2^g *
          idealX hash idle k rest) k)) ?_
    unfold idealSum
    rw [mass_congr _ (fun k => Confirm.Loss.cellsSum_scale_left (mconc w) S _ _),
      mass_scale_left]
  rw [hX, hY, Nat.pow_succ, Nat.pow_succ, slack, two_pow]
  rw [two_pow] at ih
  exact skip_arith _ _ _ _ _ _ _ _ _ _ _ ih

/-- An adversary's own sending in the comparison world: Bob consumes the mask and does not
accept. -/
private theorem solo_ideal {r : Nat} (key : BitVec (g + (w + w))) (tg : BitVec w)
    (caught : Bool) (next : Exp g w m r) (pre : List MSym) (c : MSym) (post : List MSym) :
    idealSum keys hash (pre ++ c :: post) (.solo pre.length key tg caught next) =
      roundSize (g + (w + w)) m * 2^g * idealSum keys hash (pre ++ burnt c :: post) next := by
  refine Eq.trans (mass_congr _ (fun k =>
    solo_burn (fun rest => roundSize (g + (w + w)) m * 2^g * idealX hash next k rest)
      pre c post)) ?_
  unfold idealSum
  rw [mass_congr _ (fun k => Confirm.Loss.cellsSum_scale_left (mconc w) _ _ _), mass_scale_left]

private theorem solo_accept_le (caught : Bool) (N : Nat) : (if caught then 1 else 0) * N ≤ N := by
  cases caught
  · exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul N)) (Nat.zero_le N)
  · exact Nat.le_of_eq (Nat.one_mul N)

/-- Induction step: an adversary's own sending under a cell in which Bob has a mask. -/
private theorem step_solo_live (xu : ExactXU keys hash share) {r : Nat}
    (key : BitVec (g + (w + w))) (tg : BitVec w) (caught : Bool) (next : Exp g w m r)
    (pre : List MSym) (c : MSym) (post : List MSym) (live : (mconc w c).length = 2^w)
    (ih : (keys.length * 2^(g + (w + w)))^r * (2^g)^r *
        realSum keys hash (pre ++ burnt c :: post) next ≤
      (keys.length * 2^(g + (w + w)))^r * idealSum keys hash (pre ++ burnt c :: post) next +
        cellsSize (mconc w) (pre ++ burnt c :: post) * slack keys share g w m r) :
    (keys.length * 2^(g + (w + w)))^(r+1) * (2^g)^(r+1) *
        realSum keys hash (pre ++ c :: post) (.solo pre.length key tg caught next) ≤
      (keys.length * 2^(g + (w + w)))^(r+1) *
        idealSum keys hash (pre ++ c :: post) (.solo pre.length key tg caught next) +
        cellsSize (mconc w) (pre ++ c :: post) * slack keys share g w m (r+1) := by
  have hX : realSum keys hash (pre ++ c :: post) (.solo pre.length key tg caught next) ≤
      keys.length * (cellsSize (mconc w) pre * (cellsSize (mconc w) post *
        ((roundSize (g + (w + w)) m)^r * roundSize (g + (w + w)) m))) +
      roundSize (g + (w + w)) m * realSum keys hash (pre ++ burnt c :: post) next := by
    have each : ∀ k : K,
        cellsSum (mconc w) (pre ++ c :: post) (fun pool =>
          realX hash (.solo pre.length key tg caught next) k pool) ≤
        cellsSize (mconc w) pre * (cellsSize (mconc w) post *
          ((roundSize (g + (w + w)) m)^r * roundSize (g + (w + w)) m)) +
        roundSize (g + (w + w)) m *
          cellsSum (mconc w) (pre ++ burnt c :: post) (fun rest => realX hash next k rest) := by
      intro k
      have h := solo_real_le ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(r+1))
        (fun rest => roundSize (g + (w + w)) m * realX hash next k rest) (hash k) key tg
        pre c post ((roundSize (g + (w + w)) m)^r * roundSize (g + (w + w)) m)
        (solo_accept_le caught _)
        (fun rest => by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (realX_le hash next k rest))
      rw [Nat.one_mul, Nat.one_mul, Confirm.Loss.cellsSum_scale_left] at h
      exact h
    unfold realSum
    refine Nat.le_trans (mass_mono _ each) (Nat.le_of_eq ?_)
    rw [mass_add, mass_const, mass_scale_left]
  have hY := solo_ideal (keys := keys) (hash := hash) key tg caught next pre c post
  have sizeC : cellsSize (mconc w) (pre ++ c :: post) =
      2^w * (cellsSize (mconc w) pre * cellsSize (mconc w) post) := by
    rw [Confirm.Loss.cellsSize_at, live]
  have sizeB : cellsSize (mconc w) (pre ++ burnt c :: post) =
      2^w * (cellsSize (mconc w) pre * cellsSize (mconc w) post) := by
    rw [Confirm.Loss.cellsSize_at, burnt_size, live]
  rw [sizeB] at ih
  rw [hY, sizeC, Nat.pow_succ, Nat.pow_succ, slack, Nat.pow_succ (2^g) r]
  unfold roundSize at hX ⊢
  rw [two_pow] at hX ih ⊢
  exact solo_arith _ _ _ _ _ _ _ share _ _ _ _ _ _ _ xu.1 hX ih

/-- Induction step: an adversary's own sending that Bob rejects without checking (he has no
mask). -/
private theorem step_solo_dead {r : Nat} (i : Nat)
    (key : BitVec (g + (w + w))) (tg : BitVec w) (caught : Bool) (next : Exp g w m r)
    (S : List MSym)
    (hreal : ∀ (accept : Nat) (cont : List (MCell w) → Nat) (k : K),
      cellsSum (mconc w) S (fun pool =>
        trySolo accept cont (hash k) key tg (modifyAt takeSolo none i pool).1
          (modifyAt takeSolo none i pool).2) = cellsSum (mconc w) S cont)
    (hideal : ∀ G : List (MCell w) → Nat,
      cellsSum (mconc w) S (fun pool => G (modifyAt takeSolo none i pool).2) =
        cellsSum (mconc w) S G)
    (ih : (keys.length * 2^(g + (w + w)))^r * (2^g)^r * realSum keys hash S next ≤
      (keys.length * 2^(g + (w + w)))^r * idealSum keys hash S next +
        cellsSize (mconc w) S * slack keys share g w m r) :
    (keys.length * 2^(g + (w + w)))^(r+1) * (2^g)^(r+1) *
        realSum keys hash S (.solo i key tg caught next) ≤
      (keys.length * 2^(g + (w + w)))^(r+1) *
        idealSum keys hash S (.solo i key tg caught next) +
        cellsSize (mconc w) S * slack keys share g w m (r+1) := by
  have hX : realSum keys hash S (.solo i key tg caught next) =
      roundSize (g + (w + w)) m * realSum keys hash S next := by
    refine Eq.trans (mass_congr _ (fun k =>
      hreal ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(r+1))
        (fun rest => roundSize (g + (w + w)) m * realX hash next k rest) k)) ?_
    unfold realSum
    rw [mass_congr _ (fun k => Confirm.Loss.cellsSum_scale_left (mconc w) S _ _),
      mass_scale_left]
  have hY : idealSum keys hash S (.solo i key tg caught next) =
      roundSize (g + (w + w)) m * 2^g * idealSum keys hash S next := by
    refine Eq.trans (mass_congr _ (fun k =>
      hideal (fun rest => roundSize (g + (w + w)) m * 2^g * idealX hash next k rest))) ?_
    unfold idealSum
    rw [mass_congr _ (fun k => Confirm.Loss.cellsSum_scale_left (mconc w) S _ _),
      mass_scale_left]
  rw [hX, hY, Nat.pow_succ, Nat.pow_succ, slack, two_pow]
  rw [two_pow] at ih
  exact skip_arith _ _ _ _ _ _ _ _ _ _ _ ih

end Steps

/-! ## Induction over steps -/

section Main

variable {K : Type} {g w m share : Nat} {keys : List K}
  {hash : K → BitVec (g + (w + w)) → BitVec w}

/-- Induction over the experiment tree. The statement is taken at once for any kind of reserve `S`:
after a step the reserve changes, and the induction hypothesis is applied to the new kind. -/
private theorem retry_step (xu : ExactXU keys hash share) {r : Nat} (plan : Exp g w m r) :
    ∀ (S : List MSym), plan.Incomplete →
      (keys.length * 2^(g + (w + w)))^r * (2^g)^r * realSum keys hash S plan ≤
        (keys.length * 2^(g + (w + w)))^r * idealSum keys hash S plan +
          cellsSize (mconc w) S * slack keys share g w m r := by
  induction plan with
  | @leaf r b =>
    intro S _
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_right _ _)
    show _ * mass keys (fun _ => cellsSum (mconc w) S (fun _ =>
        (if b then 1 else 0) * (roundSize (g + (w + w)) m)^r)) =
      _ * mass keys (fun _ => cellsSum (mconc w) S (fun _ =>
        (if b then 1 else 0) * (roundSize (g + (w + w)) m * 2^g)^r))
    rw [mass_congr _ (fun _ => Confirm.Loss.cellsSum_const _ _ _),
      mass_congr _ (fun _ => Confirm.Loss.cellsSum_const _ _ _), mass_const, mass_const,
      Nat.mul_pow (roundSize (g + (w + w)) m) (2^g) r]
    ac_rfl
  | @round r i attack ack next idle ih ihIdle =>
    intro S inc
    obtain ⟨hA, hnext, hidle⟩ := inc
    have ih' : ∀ v a b (S : List MSym),
        (keys.length * 2^(g + (w + w)))^r * (2^g)^r * realSum keys hash S (next v a b) ≤
          (keys.length * 2^(g + (w + w)))^r * idealSum keys hash S (next v a b) +
            cellsSize (mconc w) S * slack keys share g w m r :=
      fun v a b S => ih v a b S (hnext v a b)
    by_cases hi : i < S.length
    · obtain ⟨pre, c, post, rfl, rfl⟩ := Confirm.Loss.split_at S i hi
      cases c with
      | both => exact step_both xu attack hA ack next idle pre post ih'
      | aOnly => exact step_aOnly attack hA ack next idle pre post ih'
      | bOnly =>
        exact step_skip pre.length attack ack next idle _ (fun after skip k =>
          round_at_skip after skip hash attack k pre .bOnly post
            (fun h => MSym.noConfusion h) (fun h => MSym.noConfusion h)) (ihIdle _ hidle)
      | void =>
        exact step_skip pre.length attack ack next idle _ (fun after skip k =>
          round_at_skip after skip hash attack k pre .void post
            (fun h => MSym.noConfusion h) (fun h => MSym.noConfusion h)) (ihIdle _ hidle)
      | gone =>
        exact step_skip pre.length attack ack next idle _ (fun after skip k =>
          round_at_skip after skip hash attack k pre .gone post
            (fun h => MSym.noConfusion h) (fun h => MSym.noConfusion h)) (ihIdle _ hidle)
    · exact step_skip i attack ack next idle S (fun after skip k =>
        round_at_out after skip hash attack k S i (Nat.le_of_not_lt hi)) (ihIdle _ hidle)
  | @solo r i key tg caught next ih =>
    intro S inc
    by_cases hi : i < S.length
    · obtain ⟨pre, c, post, rfl, rfl⟩ := Confirm.Loss.split_at S i hi
      cases c with
      | both =>
        exact step_solo_live xu key tg caught next pre .both post
          (mconc_length w .both (fun h => MSym.noConfusion h)) (ih _ inc)
      | bOnly =>
        exact step_solo_live xu key tg caught next pre .bOnly post
          (mconc_length w .bOnly (fun h => MSym.noConfusion h)) (ih _ inc)
      | aOnly =>
        exact step_solo_dead pre.length key tg caught next _ (fun accept cont k =>
          solo_real_dead accept cont (hash k) key tg pre .aOnly post
            (fun h => MSym.noConfusion h) (fun h => MSym.noConfusion h))
          (fun G => solo_burn G pre .aOnly post) (ih _ inc)
      | void =>
        exact step_solo_dead pre.length key tg caught next _ (fun accept cont k =>
          solo_real_dead accept cont (hash k) key tg pre .void post
            (fun h => MSym.noConfusion h) (fun h => MSym.noConfusion h))
          (fun G => solo_burn G pre .void post) (ih _ inc)
      | gone =>
        exact step_solo_dead pre.length key tg caught next _ (fun accept cont k =>
          solo_real_dead accept cont (hash k) key tg pre .gone post
            (fun h => MSym.noConfusion h) (fun h => MSym.noConfusion h))
          (fun G => solo_burn G pre .gone post) (ih _ inc)
    · exact step_solo_dead i key tg caught next S (fun accept cont k =>
        solo_real_out accept cont (hash k) key tg S i (Nat.le_of_not_lt hi))
        (fun G => solo_out G S i (Nat.le_of_not_lt hi)) (ih S inc)

/-! ## Main theorems -/

/-- A session that survives the rejection of a round, upper bound. The parties hold a reserve of
one-time tag masks of kind `S`; each attempt consumes one mask, an accepted attempt yields an output
of `g` bits and two new masks. After a rejection the session continues under another mask. In every
attempt the adversary reads at most `m` of the `m + 1` channels, shifts or replaces packets only as
a whole, itself chooses the mask number for Alice's attempt, decides whether Alice receives the
confirmation, and at any moment between attempts sends Bob its own sendings under any number. The
continuation of the experiment depends on the observations and on the outputs of the parties in an
arbitrary way.

The numbers of variants with verdict "yes" are compared after bringing them to a common denominator:
the factor on the left is `D^r · (2^g)^r`, on the right `D^r`, where `D = keys.length · 2^(g+2w)`.
In the real world there are at most as many such variants as in the comparison world plus
`cellsSize · slack`. In the comparison world the parties have one and the same independent uniform
output, and Bob does not accept own sendings; the mask reserve there is the same as in the real
world. As a fraction the tolerance equals `4r · (1 / 2^(g+2w) + share / keys.length)`
(`slack_closed`), where `r` is the depth of the tree: attempts, steps without an attempt and own
sendings together. The total number of variants is `keys.length · cellsSize · roundSize^r` in the
real world and `(2^g)^r` times larger in the comparison world.

What the model does not cover: an attempt is atomic. Bob checks the attempt immediately after
Alice's sending, before any other step, and under the same mask number. In this model the adversary
cannot delay the packets of an attempt and deliver them after later steps, replace the mask number
in the public part of an attempt, or suppress an attempt so that Bob keeps his mask. -/
theorem retry_upper (xu : ExactXU keys hash share) (S : List MSym) {r : Nat}
    (plan : Exp g w m r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + (w + w)))^r * (2^g)^r * realSum keys hash S plan ≤
      (keys.length * 2^(g + (w + w)))^r * idealSum keys hash S plan +
        cellsSize (mconc w) S * slack keys share g w m r :=
  retry_step xu plan S incomplete

/-- The same in the reverse direction: in the comparison world the verdict "yes" occurs no more
often than in the real one, with the same tolerance. Together with `retry_upper` this is
indistinguishability in both directions. -/
theorem retry_lower (xu : ExactXU keys hash share) (S : List MSym) {r : Nat}
    (plan : Exp g w m r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + (w + w)))^r * idealSum keys hash S plan ≤
      (keys.length * 2^(g + (w + w)))^r * (2^g)^r * realSum keys hash S plan +
        cellsSize (mconc w) S * slack keys share g w m r := by
  have up := retry_upper xu S plan.neg (Exp.neg_incomplete plan incomplete)
  have cp := congrArg (fun t => (keys.length * 2^(g + (w + w)))^r * (2^g)^r * t)
    (realSum_compl keys hash S plan)
  have ci := congrArg (fun t => (keys.length * 2^(g + (w + w)))^r * t)
    (idealSum_compl keys hash S plan)
  simp only [Nat.mul_add] at cp ci
  have tot : (keys.length * 2^(g + (w + w)))^r * (2^g)^r *
      (keys.length * (cellsSize (mconc w) S * (roundSize (g + (w + w)) m)^r)) =
      (keys.length * 2^(g + (w + w)))^r *
        (keys.length * (cellsSize (mconc w) S * (roundSize (g + (w + w)) m * 2^g)^r)) := by
    rw [Nat.mul_pow (roundSize (g + (w + w)) m) (2^g) r]
    ac_rfl
  rw [tot] at cp
  omega

end Main

/-! ## Tolerance in closed form -/

private theorem closed_arith (Dr Kn G W Rn E s r P Rr Gr : Nat) (hP : P = Rr * Gr)
    (ih : s * (Kn * (G * (W * W))) = 4 * (r * (E * (Dr * (Kn * P))))) :
    (Dr * (2 * (G * P) * (Rn * Kn) * E) + Dr * (Gr * G) * (2 * Rr * (Rn * Kn) * E) +
        Rn * Kn * (G^2 * W^2 * s)) * (Kn * (G * (W * W))) =
      4 * ((r + 1) * (E * (Dr * (Kn * (G * (W * W))) * (Kn * (P * (Rn * G)))))) := by
  have t1 : Dr * (2 * (G * P) * (Rn * Kn) * E) * (Kn * (G * (W * W))) =
      2 * (E * (Dr * (Kn * (G * (W * W))) * (Kn * (P * (Rn * G))))) := by ac_rfl
  have t2 : Dr * (Gr * G) * (2 * Rr * (Rn * Kn) * E) * (Kn * (G * (W * W))) =
      2 * (E * (Dr * (Kn * (G * (W * W))) * (Kn * (P * (Rn * G))))) := by
    rw [hP]
    ac_rfl
  have t3 : Rn * Kn * (G^2 * W^2 * s) * (Kn * (G * (W * W))) =
      4 * (r * (E * (Dr * (Kn * (G * (W * W))) * (Kn * (P * (Rn * G)))))) := by
    have e : Rn * Kn * (G^2 * W^2 * s) * (Kn * (G * (W * W))) =
        Rn * Kn * (G^2 * W^2) * (s * (Kn * (G * (W * W)))) := by ac_rfl
    rw [e, ih, Nat.pow_two, Nat.pow_two]
    ac_rfl
  rw [Nat.add_mul, Nat.add_mul, t1, t2, t3, Nat.add_mul r 1, Nat.one_mul]
  omega

/-- The tolerance in closed form: `slack · D = 4r · (keys.length + 2^L · share) · D^r · N`, where
`L = g + 2w`, `D = keys.length · 2^L` and `N = keys.length · (roundSize · 2^g)^r` is the number of
variants of the comparison world per unit of reserve size. As a fraction:
`4r · (1 / 2^L + share / keys.length)`; for an exact family this is `4r · (1 / 2^L + 1 / 2^w)`. -/
theorem slack_closed {K : Type} (keys : List K) (share g w m r : Nat) :
    slack keys share g w m r * (keys.length * 2^(g + (w + w))) =
      4 * (r * ((keys.length + 2^(g + (w + w)) * share) *
        ((keys.length * 2^(g + (w + w)))^r *
          (keys.length * (roundSize (g + (w + w)) m * 2^g)^r)))) := by
  induction r with
  | zero => simp [slack]
  | succ r ih =>
    rw [slack, Nat.pow_succ (2^g) r, Nat.pow_succ (keys.length * 2^(g + (w + w))) r,
      Nat.pow_succ (roundSize (g + (w + w)) m * 2^g) r]
    rw [two_pow] at ih ⊢
    exact closed_arith _ _ _ _ _ _ _ _ _ _ _ (Nat.mul_pow _ _ _) ih

/-! ## Examples -/

/-- The adversary spoils everything: the single packet is replaced by zero, the tag too. -/
def demoDestroy : Attack (1 + (1 + 1)) 0 1 :=
  ⟨.cons false .nil, fun _ _ => (.cons (.overwrite 0) .nil, 0)⟩

/-- An honest confirmation: Alice receives it exactly when Bob accepted the round. -/
def demoAck : View (1 + (1 + 1)) 0 1 → BitVec 1 → BitVec 1 → Bool := fun v _ _ => v.2.2

/-- Example: the first attempt is spoiled, the second goes under a spare mask without interference.
The verdict "yes": the second attempt is accepted and the parties' outputs coincide. -/
def demoRetry : Exp 1 1 0 2 :=
  .round 0 demoDestroy demoAck (fun _ _ _ =>
    .round 1 (Attack.passive (.cons false .nil)) demoAck
      (fun v a b => .leaf (v.2.2 && a == b)) (.leaf false)) (.leaf false)

theorem demoRetry_incomplete : demoRetry.Incomplete :=
  ⟨Nat.le_refl 0, fun _ _ _ => ⟨Nat.le_refl 0, fun _ _ _ => trivial, trivial⟩, trivial⟩

/-- The definitions are non-empty: the session survives a spoiled attempt. In the first attempt the
packet and the tag are replaced by zeros; for this hash Bob accepts such a forgery exactly when the
mask is zero, that is, in half of the variants, and rejects in the rest. With two shared masks in
the reserve the second attempt of `demoRetry` is accepted whatever the outcome of the first: in all
2048 variants of the real world and in all 8192 variants of the comparison world. -/
theorem demoRetry_counts :
    realSum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.both, .both] demoRetry = 2048 ∧
    idealSum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.both, .both] demoRetry = 8192 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.both, .both] * (roundSize (1 + (1 + 1)) 0)^2) = 2048 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.both, .both] * (roundSize (1 + (1 + 1)) 0 * 2^1)^2) = 8192 := by
  decide

/-- Example: the adversary itself sends Bob an own sending under the mask with number 0, then Alice
makes an attempt under the same mask. The verdict "yes": Bob accepted the adversary's own sending or
Alice's attempt. -/
def demoSolo : Exp 1 1 0 2 :=
  .solo 0 5 1 true (.round 0 (Attack.passive (.cons false .nil)) demoAck
    (fun v _ _ => .leaf v.2.2) (.leaf false))

theorem demoSolo_incomplete : demoSolo.Incomplete :=
  ⟨Nat.le_refl 0, fun _ _ _ => trivial, trivial⟩

/-- The tolerance cannot be replaced by zero. In the experiment `demoSolo` the adversary's own
sending is accepted in 512 variants of the real world out of 1024, that is, with probability `1 /
2^w` for `w = 1`; in the rest Bob consumed the mask, and Alice's attempt under it is rejected. In
the comparison world the verdict "yes" is given in none of the 4096 variants. One own sending gives
a gap of exactly `1 / 2^w`, so the order of this summand in the tolerance cannot be improved;
`slack` itself exceeds the gap by a constant factor, and for such small parameters it exceeds one,
so `retry_upper` states nothing here. -/
theorem demoSolo_counts :
    realSum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.both] demoSolo = 512 ∧
    idealSum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.both] demoSolo = 0 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.both] * (roundSize (1 + (1 + 1)) 0)^2) = 1024 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.both] * (roundSize (1 + (1 + 1)) 0 * 2^1)^2) = 4096 := by
  decide

/-- An example on the boundary of the assumption of incomplete observation. The adversary reads the
single channel and compares the output computed from the packet it saw with Alice's output. The
verdict "yes": they are equal. -/
def demoSpy : Exp 1 1 0 1 :=
  .round 0 (Attack.passive (.cons true .nil)) demoAck (fun v a _ =>
    .leaf (match v.1 with
      | .cons (some p) _ => outOf (g := 1) (w := 1 + 1) p == a
      | _ => false)) (.leaf false)

/-- The condition `Exp.Incomplete` does not hold for `demoSpy`: one channel of one is read. -/
theorem demoSpy_complete : ¬ demoSpy.Incomplete :=
  fun h => absurd h.1 (by decide)

/-- What the bound rests on. Without the condition `Exp.Incomplete` the output is distinguishable
from an independent one: an adversary that has read all channels gets the verdict "yes" in all 128
variants of the real world and in only 128 of 256 in the comparison world. For these parameters the
tolerance exceeds one, so the example does not refute `retry_upper` without this condition, but
shows that a distinction appears as soon as the observation is complete. -/
theorem demoSpy_counts :
    realSum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.both] demoSpy = 128 ∧
    idealSum (WC.matrixKeys 1 (1 + (1 + 1))) bitHash [.both] demoSpy = 128 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.both] * (roundSize (1 + (1 + 1)) 0)^1) = 128 ∧
    (WC.matrixKeys 1 (1 + (1 + 1))).length *
      (cellsSize (mconc 1) [.both] * (roundSize (1 + (1 + 1)) 0 * 2^1)^1) = 256 := by
  decide

/-! ## The initial reserve and an honest attempt -/

/-- The initial reserve: `p` shared masks. -/
def start (p : Nat) : List MSym := List.replicate p .both

/-- The initial reserve of `p` masks has `(2^w)^p` variants. -/
theorem start_size (w : Nat) : ∀ p : Nat, cellsSize (mconc w) (start p) = (2^w)^p
  | 0 => rfl
  | p+1 => by
    show (mconc w .both).length * cellsSize (mconc w) (start p) = (2^w)^(p+1)
    rw [start_size w p, mconc_length w .both (fun h => MSym.noConfusion h), Nat.pow_succ,
      Nat.mul_comm]

section Honest

variable {K : Type} {g w m : Nat}

/-- An honest attempt under a shared mask. If the adversary changes nothing, Bob accepts the round
and collects Alice's key for any hash key, mask, key and split masks. Nothing is required of the
hash. -/
theorem honest_try (hash : K → BitVec (g + (w + w)) → BitVec w) (taps : Tape Bool (m+1))
    (k : K) (x : BitVec w) (key : BitVec (g + (w + w)))
    (masks : Tape (BitVec (g + (w + w))) m) :
    bobAccepts hash (Attack.passive taps) k x (some x) key masks = true ∧
      theirKey hash (Attack.passive taps) k x (some x) key masks = key := by
  have h := honest_round hash taps k x key masks
  have acc : bobAccepts hash (Attack.passive taps) k x (some x) key masks = true := h.2
  refine ⟨acc, ?_⟩
  unfold theirKey
  rw [ite_eq_left acc]
  exact h.1

/-- The session continues after any rejections. If under the attempt's number the parties have a
shared mask and the adversary does not interfere in this attempt, then, whatever happened before,
Bob accepts the round, the continuation receives one and the same output for both parties, and the
same two new masks are appended to the reserve of both parties (for Alice, if she received the
confirmation). -/
theorem honest_round_step (hash : K → BitVec (g + (w + w)) → BitVec w)
    (taps : Tape Bool (m+1)) {r : Nat}
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r)
    (idle : Exp g w m r) (k : K) (pre post : List (MCell w)) (x : BitVec w) :
    realX hash (.round pre.length (Attack.passive taps) ack next idle) k
        (pre ++ (some x, some x) :: post) =
      mass (words (g + (w + w))) fun key => mass (tapes (words (g + (w + w))) m) fun masks =>
        realX hash
          (next (observe taps (split key masks), tag (hash k) x key, true)
            (outOf key) (outOf key)) k
          (grown (pre ++ (none, none) :: post)
            (ack (observe taps (split key masks), tag (hash k) x key, true)
              (outOf key) (outOf key)) true key key) := by
  show tryRound _ _ hash (Attack.passive taps) k
    (modifyAt takeRound (none, none) pre.length (pre ++ (some x, some x) :: post)).1
    (modifyAt takeRound (none, none) pre.length (pre ++ (some x, some x) :: post)).2 = _
  rw [Confirm.Loss.modifyAt_append]
  show mass (words (g + (w + w))) (fun key => mass (tapes (words (g + (w + w))) m)
    (fun masks => afterR ack (fun v a b ps => realX hash (next v a b) k ps)
      (pre ++ (none, none) :: post)
      (tryView hash (Attack.passive taps) k x (some x) key masks) key
      (theirKey hash (Attack.passive taps) k x (some x) key masks))) = _
  apply mass_congr
  intro key
  apply mass_congr
  intro masks
  have h := honest_try hash taps k x key masks
  have hv : tryView hash (Attack.passive taps) k x (some x) key masks =
      (observe taps (split key masks), tag (hash k) x key, true) := by
    unfold tryView
    rw [h.1]
    rfl
  rw [hv, h.2]
  rfl

end Honest

end Retry
